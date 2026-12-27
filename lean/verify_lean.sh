#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# Read-only clean-room Layer 1 Lean 4.36.0 verifier across 3 independent proof kernels in 4 runs:
#   Run 1: lake --wfail build CuboidChromaticCert
#   Gate 2: Strict #print axioms check (exact 53-theorem coverage, <= {propext, Classical.choice, Quot.sound})
#   Run 2: leanchecker --fresh -v CuboidChromaticCert
#   Run 3: nanoda_bin (independent Rust kernel)
#   Run 4: con-ron --verified --jobs=2 (independent verified Rust kernel)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
BUNDLE_ROOT="$(cd "$SCRIPT_DIR/.." && pwd -P)"
PYTHON_BIN="${PYTHON_BIN:-python3}"

check_kernel_counts() {
  local nd_log="$1"
  local na_log="$2"
  local cr_log="$3"
  "$PYTHON_BIN" -O -B - "$nd_log" "$na_log" "$cr_log" << 'PYEOF2'
import re, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

nd = open(sys.argv[1], encoding="utf-8").read()
na = open(sys.argv[2], encoding="utf-8").read()
cr = open(sys.argv[3], encoding="utf-8").read()
m_nd = re.search(r"unique_decls=(\d+), top_level=(\d+), ctors=(\d+), recs=(\d+), quots=(\d+)", nd)
m_na = re.search(r"Checked\s+(\d+)\s+declarations", na)
m_cr = re.search(r"accepted\s+(\d+)\s+declarations", cr)
require(bool(m_nd and m_na and m_cr), f"KERNEL_COUNT_PARSE_ERROR: nd={nd!r}, na={na!r}, cr={cr!r}")
u_decls, top_lvl, ctors, recs, quots = map(int, m_nd.groups())
n_na = int(m_na.group(1))
n_cr = int(m_cr.group(1))
require(n_na == u_decls, f"KERNEL_COUNT_MISMATCH: nanoda ({n_na}) != unique_decls ({u_decls})")
require(n_cr == top_lvl, f"KERNEL_COUNT_MISMATCH: con-ron ({n_cr}) != top_level ({top_lvl})")
require(
    n_na - n_cr == ctors + recs + quots,
    f"KERNEL_COUNT_DECOMPOSITION_MISMATCH: {n_na} - {n_cr} != {ctors}+{recs}+{quots}",
)
print(f"KERNEL_COUNT_DECOMPOSITION_OK: nanoda={n_na}, con-ron={n_cr}, diff={n_na-n_cr} == ctors({ctors}) + recs({recs}) + quots({quots})")
PYEOF2
}

if [ "${1:-}" = "--check-kernel-counts" ]; then
  if [ "$#" -ne 4 ]; then
    echo "Usage: verify_lean.sh --check-kernel-counts <ndjson_log> <nanoda_log> <con_ron_log>" >&2
    exit 1
  fi
  check_kernel_counts "$2" "$3" "$4"
  exit 0
fi

resolve_toolchain() {
  if [ -n "${LEAN_TOOLCHAIN_BIN:-}" ] && [ -x "$LEAN_TOOLCHAIN_BIN/lean" ]; then
    echo "$LEAN_TOOLCHAIN_BIN"
    return 0
  fi
  local tc="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
  if [ -x "$tc/lean" ]; then
    echo "$tc"
    return 0
  fi
  echo "ERROR: Could not locate Lean 4.36.0 toolchain bin directory." >&2
  exit 1
}

TOOLCHAIN="$(resolve_toolchain)"
for bin in lean lake leanchecker leanexport nanoda_bin con-ron; do
  if [ ! -x "$TOOLCHAIN/$bin" ]; then
    echo "ERROR: Missing required toolchain binary: $TOOLCHAIN/$bin" >&2
    exit 1
  fi
done

TMP_BASE="$(cd "${TMPDIR:-/tmp}" && pwd -P)"
TMP_WORK="$(mktemp -d "$TMP_BASE/cuboid_chromatic_lean_verify.XXXXXX")"
TMP_WORK="$(cd "$TMP_WORK" && pwd -P)"
trap 'rm -rf "$TMP_WORK"' EXIT

OUT="$TMP_WORK/out"
mkdir -p "$OUT"

(cd "$SCRIPT_DIR" && find . -maxdepth 4 -not -path './.lake/*' -not -path './.lake' -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_before.sha256"

WORK="$TMP_WORK/lean_proj"
mkdir -p "$WORK/CuboidChromaticCert"
cp "$SCRIPT_DIR/lean-toolchain" "$WORK/"
cp "$SCRIPT_DIR/lakefile.toml" "$WORK/"
cp "$SCRIPT_DIR/lake-manifest.json" "$WORK/"
cp "$SCRIPT_DIR/CuboidChromaticCert.lean" "$WORK/"
cp "$SCRIPT_DIR/CheckAxioms.lean" "$WORK/"
cp "$SCRIPT_DIR"/CuboidChromaticCert/*.lean "$WORK/CuboidChromaticCert/"

: > "$OUT/summary.log"

echo "=== [1/5] Run 1 — Official Lean 4.36.0 kernel (lake --wfail build) ==="
EXPECTED_LEAN_VER="$(sed -E 's/^.*:v?([0-9.]+).*$/\1/' "$SCRIPT_DIR/lean-toolchain" | tr -d '[:space:]')"
"$TOOLCHAIN/lean" --version | tee "$OUT/toolchain.log"
echo "  checker binary digests (runtime SHA-256):" | tee -a "$OUT/toolchain.log"
for bin in lean lake leanchecker leanexport nanoda_bin con-ron; do
  bin_sha="$("$PYTHON_BIN" -O -B -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$TOOLCHAIN/$bin")"
  printf "    %-12s sha256=%s\n" "$bin" "$bin_sha" | tee -a "$OUT/toolchain.log"
done
ACTUAL_LEAN_VER="$(sed -nE 's/^Lean \(version ([^,]+),.*$/\1/p' "$OUT/toolchain.log" | head -n 1)"
if [ "$ACTUAL_LEAN_VER" != "$EXPECTED_LEAN_VER" ]; then
  echo "ERROR: Lean toolchain mismatch! Expected literal version '${EXPECTED_LEAN_VER}', got '${ACTUAL_LEAN_VER}'" >&2
  exit 1
fi
(cd "$WORK" && "$TOOLCHAIN/lake" --wfail build CuboidChromaticCert) 2>&1 | tee "$OUT/lake_build.log"
echo "GATE_1_LAKE_WFAIL_BUILD: PASS" | tee -a "$OUT/summary.log"

echo "=== [2/5] Strict axiom allowlist & duplicate-rejecting CheckAxioms gate ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/lean" CheckAxioms.lean) 2>&1 | tee "$OUT/axioms.log"
"$PYTHON_BIN" -O -B "$BUNDLE_ROOT/verifiers/check_axioms_output.py" "$OUT/axioms.log"
echo "GATE_2_AXIOMS_STRICT: PASS" | tee -a "$OUT/summary.log"

echo "=== [3/5] Run 2 — Fresh official Lean 4.36.0 kernel replay (leanchecker --fresh) ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanchecker" --fresh -v CuboidChromaticCert) 2>&1 | tee "$OUT/leanchecker_fresh.log"
echo "GATE_3_LEANCHECKER_FRESH: PASS" | tee -a "$OUT/summary.log"

TARGETS=(
  CuboidChromaticCert.touch_symm
  CuboidChromaticCert.touch_irrefl
  CuboidChromaticCert.touch_implies_intDisjoint
  CuboidChromaticCert.mode1_implies_mode2
  CuboidChromaticCert.mode2_implies_mode3
  CuboidChromaticCert.proper_coloring_subfamily
  CuboidChromaticCert.slab_contains_midplane
  CuboidChromaticCert.same_slab_projXY_intDisjoint
  CuboidChromaticCert.same_slab_not_touchZ
  CuboidChromaticCert.same_slab_touch_iff_sideContact2D
  CuboidChromaticCert.same_parity_distinct_slabs_gap
  CuboidChromaticCert.same_parity_distinct_slabs_no_touch
  CuboidChromaticCert.fixed_height_finite_config_le_8
  CuboidChromaticCert.slab_planarity_chi2_le_8
  CuboidChromaticCert.slab_planarity_chi3_le_24
  CuboidChromaticCert.slab_planarity_chi3_two_distinct_le_16
  CuboidChromaticCert.ediv_pow2_parity_flip
  CuboidChromaticCert.ediv_self_parity_flip
  CuboidChromaticCert.two_adic_noncongruent_8_coloring
  CuboidChromaticCert.two_adic_chi2_le_8
  CuboidChromaticCert.two_adic_chi3_le_8
  CuboidChromaticCert.two_adic_chi3_two_match_le_24
  CuboidChromaticCert.two_adic_chi3_2_3_25_le_24
  CuboidChromaticCert.octant_chi1_le_8
  CuboidChromaticCert.chi2_2_1_c_le_8
  CuboidChromaticCert.rescale_coord_add
  CuboidChromaticCert.rescale_coord_injective
  CuboidChromaticCert.rescale_preserves_intDisjoint
  CuboidChromaticCert.rescale_preserves_touch
  CuboidChromaticCert.inherited_monotonicity_coloring
  CuboidChromaticCert.cc1_1_1_1_le_2
  CuboidChromaticCert.cc1_2_1_1_le_3
  CuboidChromaticCert.cc1_a_1_1_le_4
  CuboidChromaticCert.cc1_2_2_1_le_5
  CuboidChromaticCert.cc1_a_2_1_le_6
  CuboidChromaticCert.cc1_a_3_1_le_7
  CuboidChromaticCert.cc1_a_4_1_le_7
  CuboidChromaticCert.cc1_plate_upper_classification
  CuboidChromaticCert.cc1_1_1_1_not_1_colorable
  CuboidChromaticCert.cc1_2_1_1_not_2_colorable
  CuboidChromaticCert.fcc3_index_eq_iff_in_lattice
  CuboidChromaticCert.fcc3_block_distinct
  CuboidChromaticCert.fcc3_block_independent
  CuboidChromaticCert.sat_coloring_cnf_sound
  CuboidChromaticCert.clique_symmetry_breaking_sound
  CuboidChromaticCert.clique_pinned_coloring_cnf_sound
  CuboidChromaticCert.touchB_iff
  CuboidChromaticCert.witness421_length
  CuboidChromaticCert.witness421_edge_count
  CuboidChromaticCert.witness421_valid_6col
  CuboidChromaticCert.witness331_length
  CuboidChromaticCert.witness331_edge_count
  CuboidChromaticCert.witness331_valid_6col
)

echo "=== Exporting declarations via leanexport & checking structural Name-tuple coverage ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanexport" CuboidChromaticCert -- "${TARGETS[@]}") > "$TMP_WORK/cuboid_chromatic.ndjson"
"$PYTHON_BIN" -O -B "$BUNDLE_ROOT/verifiers/check_ndjson_export.py" "$TMP_WORK/cuboid_chromatic.ndjson" "${TARGETS[@]}" | tee "$OUT/ndjson_check.log"

echo "=== [4/5] Run 3 — Independent Rust kernel (nanoda_bin) ==="
cat > "$TMP_WORK/nanoda.json" <<JSONEOF
{
  "export_file_path": "$TMP_WORK/cuboid_chromatic.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true,
  "print_axioms": true
}
JSONEOF
"$TOOLCHAIN/nanoda_bin" "$TMP_WORK/nanoda.json" 2>&1 | tee "$OUT/nanoda.log"
grep -q "with no errors" "$OUT/nanoda.log" || { echo "ERROR: nanoda_bin did not report zero errors" >&2; exit 1; }
echo "GATE_4_NANODA_RUST_KERNEL: PASS" | tee -a "$OUT/summary.log"

echo "=== [5/5] Run 4 — Independent verified Rust kernel (con-ron --verified) ==="
"$TOOLCHAIN/con-ron" --verified --jobs=2 "$TMP_WORK/cuboid_chromatic.ndjson" 2>&1 | tee "$OUT/con_ron.log"
grep -q "accepted .* declarations (--verified)" "$OUT/con_ron.log" || { echo "ERROR: con-ron --verified did not accept declarations" >&2; exit 1; }
echo "GATE_5_CON_RON_VERIFIED_KERNEL: PASS" | tee -a "$OUT/summary.log"

check_kernel_counts "$OUT/ndjson_check.log" "$OUT/nanoda.log" "$OUT/con_ron.log"

rm -f "$TMP_WORK/cuboid_chromatic.ndjson"

(cd "$SCRIPT_DIR" && find . -maxdepth 4 -not -path './.lake/*' -not -path './.lake' -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_after.sha256"
cmp -s "$TMP_WORK/src_before.sha256" "$TMP_WORK/src_after.sha256" || { echo "ERROR: Lean source tree was mutated during verification!" >&2; exit 1; }
echo "POST_CHECK_LEAN_TREE_IMMUTABLE: PASS" | tee -a "$OUT/summary.log"
echo "=== ALL 3 INDEPENDENT LEAN KERNELS ACROSS 4 RUNS PASSED ==="
