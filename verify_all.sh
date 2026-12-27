#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# Complete read-only clean-room verification pipeline:
#   0. Pre-run MANIFEST.sha256 LF-only framing, lexical normpath symlink rejection,
#      exact regular-file & directory inventory (rejects unexpected empty directories),
#      strict file/dir permission check (rejects world-writable/special modes),
#      strict decimal < 10,000,000-byte size check, optional EXPECTED_MANIFEST_SHA256
#      anchor (rejects blank/malformed values), and direct Python O_NONBLOCK|O_NOFOLLOW
#      SHA-256 verification (rejects FIFOs)
#   1. Layer 1: Pure Zero-Mathlib Lean 4.36.0 across 3 independent proof kernels in 4 runs
#               (lake --wfail build, leanchecker --fresh, nanoda_bin, con-ron --verified)
#   2. Layer 2: Dual independent zero-float exact verifiers + dual independent LRAT proof checks
#               (a) Standalone C++17 verifier (-O3 == ASan/UBSan == receipts/verifiers/cpp17_summary.json)
#               (b) Standalone C++17 LRAT proof checker (-O3 & ASan/UBSan) + system lrat-check
#               (c) Independent pure Python stdlib verifier (regenerates all 10 UNSAT CNFs,
#                   checks every LRAT refutation with BOTH C++17 lrat_check AND system lrat-check,
#                   verifies all 142+119=261 vertex-criticality 5-colorings, matches
#                   receipts/verifiers/python_summary.json & bit-exact SHA-256 parity with C++17)
#   3. Layer 3: Adversarial tamper, manifest security, and deep text/PDF hygiene suite
#   4. Layer 4: 2/2 bit-exact deterministic Tectonic PDF reproducibility & 0-warning check
#   5. Post-run MANIFEST.sha256 inventory, O_NONBLOCK|O_NOFOLLOW hash, & INIT==FINAL continuity
set -euo pipefail
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}"
export PYTHONDONTWRITEBYTECODE=1

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
if [ -n "${PYTHON_BIN:-}" ] && [ -x "$PYTHON_BIN" ]; then
  PY="$PYTHON_BIN"
elif [ -x "$HOME/.local/bin/python3" ]; then
  PY="$HOME/.local/bin/python3"
else
  PY="python3"
fi

resolve_bin() {
  local env_val="$1"
  local name="$2"
  if [ -n "$env_val" ] && [ -x "$env_val" ]; then
    echo "$env_val"
    return 0
  fi
  if command -v "$name" >/dev/null 2>&1; then
    command -v "$name"
    return 0
  fi
  if [ -x "$HOME/.local/bin/$name" ]; then
    echo "$HOME/.local/bin/$name"
    return 0
  fi
  echo "ERROR: Could not locate required binary: $name" >&2
  exit 1
}

resolve_cxx() {
  if [ -n "${CXX_BIN:-}" ] && [ -x "$CXX_BIN" ]; then
    echo "$CXX_BIN"
    return 0
  fi
  if command -v clang++ >/dev/null 2>&1; then
    command -v clang++
    return 0
  fi
  if command -v g++ >/dev/null 2>&1; then
    command -v g++
    return 0
  fi
  echo "ERROR: Could not locate C++17 compiler (clang++ or g++)." >&2
  exit 1
}

sha256_regular_file() {
  local target_file="$1"
  "$PY" -O -B - "$target_file" << "PYEOF"
import hashlib, os, stat, sys
p = sys.argv[1]
lst = os.lstat(p)
if not stat.S_ISREG(lst.st_mode) or stat.S_ISLNK(lst.st_mode):
    raise RuntimeError(f"Not a regular non-symlink file: {p}")
flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
fd = os.open(p, flags)
try:
    st = os.fstat(fd)
    if not stat.S_ISREG(st.st_mode):
        raise RuntimeError(f"Opened fd is not a regular file: {p}")
    h = hashlib.sha256()
    while True:
        chunk = os.read(fd, 65536)
        if not chunk:
            break
        h.update(chunk)
finally:
    os.close(fd)
print(h.hexdigest())
PYEOF
}

verify_manifest_and_inventory() {
  local target_root="$1"

  "$PY" -O -B - "$target_root" << "PYEOF"
import hashlib, os, pathlib, re, stat, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

def check_safe_mode(st_mode, path_obj, is_dir):
    perm = stat.S_IMODE(st_mode)
    require((perm & 0o7002) == 0,
            f"Unsafe world-writable or special mode ({oct(perm)}) on {path_obj}")
    if is_dir:
        require((perm & 0o500) == 0o500,
                f"Directory lacks owner read/traverse bits ({oct(perm)}): {path_obj}")
    else:
        require((perm & 0o400) == 0o400,
                f"File lacks owner read bit ({oct(perm)}): {path_obj}")

def read_regular_file_bytes(path_obj):
    lst = os.lstat(path_obj)
    require(stat.S_ISREG(lst.st_mode) and not stat.S_ISLNK(lst.st_mode),
            f"Target is not a regular non-symlink file: {path_obj}")
    check_safe_mode(lst.st_mode, path_obj, is_dir=False)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(str(path_obj), flags)
    try:
        st = os.fstat(fd)
        require(stat.S_ISREG(st.st_mode), f"Opened fd is not a regular file: {path_obj}")
        chunks = []
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            chunks.append(chunk)
        return b"".join(chunks), st.st_size
    finally:
        os.close(fd)

raw_arg = sys.argv[1]
lexical_root = os.path.normpath(os.path.abspath(raw_arg))
rst = os.lstat(lexical_root)
require(stat.S_ISDIR(rst.st_mode) and not stat.S_ISLNK(rst.st_mode),
        f"Target root is not a real non-symlink directory: {lexical_root}")
check_safe_mode(rst.st_mode, lexical_root, is_dir=True)
root = pathlib.Path(lexical_root)

manifest_path = root / "MANIFEST.sha256"
manifest_bytes, manifest_size = read_regular_file_bytes(manifest_path)

manifest_sha = hashlib.sha256(manifest_bytes).hexdigest()
anchor_env = os.environ.get("EXPECTED_MANIFEST_SHA256")
if anchor_env is not None:
    require(
        re.fullmatch(r"[0-9a-f]{64}", anchor_env) is not None,
        f"Malformed EXPECTED_MANIFEST_SHA256 (must be exactly 64 lowercase hex chars when set): {anchor_env!r}",
    )
    require(
        manifest_sha == anchor_env,
        f"MANIFEST.sha256 anchor mismatch: got {manifest_sha} expected {anchor_env}",
    )
    anchored_str = "yes"
else:
    anchored_str = "no"

require(len(manifest_bytes) > 0, "Empty MANIFEST.sha256")
require(b"\r" not in manifest_bytes, "Non-LF CR character forbidden in MANIFEST.sha256")
require(manifest_bytes.endswith(b"\n"), "MANIFEST.sha256 must be LF-terminated")

manifest_text = manifest_bytes.decode("utf-8")
FORBIDDEN_SEPS = ("\x0b", "\x0c", "\x1c", "\x1d", "\x1e", "\x85", "\u2028", "\u2029")
for sep in FORBIDDEN_SEPS:
    require(sep not in manifest_text, f"Non-LF line separator {sep!r} forbidden in MANIFEST.sha256")

raw_lines = manifest_text[:-1].split("\n")
require(len(raw_lines) > 0, "Empty MANIFEST.sha256")

line_pat = re.compile(r"^([0-9a-f]{64})  ([^\x00-\x1f\x7f]+)$")
listed = []
expected_digests = {}
expected_dirs = set()
for idx, ln in enumerate(raw_lines, 1):
    require(len(ln) > 0, f"Blank line forbidden in MANIFEST.sha256 at line {idx}")
    m = line_pat.match(ln)
    require(m is not None, f"Malformed MANIFEST.sha256 line {idx}: {ln!r}")
    digest_hex, rel = m.group(1), m.group(2)
    require(not rel.startswith("/") and not rel.endswith("/") and "//" not in rel,
            f"Unsafe path in MANIFEST.sha256 line {idx}: {rel!r}")
    require(rel != "-", f"Forbidden dash relative path - in MANIFEST.sha256 line {idx}")
    parts = pathlib.PurePosixPath(rel).parts
    require(len(parts) > 0, f"Empty path components in MANIFEST.sha256 line {idx}")
    for comp in parts:
        require(comp not in (".", "..", "-") and not comp.startswith("-"),
                f"Unsafe path component {comp!r} in MANIFEST.sha256 line {idx}: {rel!r}")
    require(rel != "MANIFEST.sha256", "MANIFEST.sha256 must not list itself")
    listed.append(rel)
    require(rel not in expected_digests, f"Duplicate file entry in MANIFEST.sha256: {rel!r}")
    expected_digests[rel] = digest_hex
    for k in range(1, len(parts)):
        expected_dirs.add("/".join(parts[:k]))

require(listed == sorted(listed), "MANIFEST.sha256 entries are not canonically sorted")

def on_walk_error(err):
    raise RuntimeError(f"Filesystem traversal error during manifest verification: {err}")

actual = []
actual_dirs = set()
total_bytes = manifest_size
for dirpath, dirnames, filenames in os.walk(root, onerror=on_walk_error, followlinks=False):
    dp = pathlib.Path(dirpath)
    for dname in list(dirnames):
        full_d = dp / dname
        dst = os.lstat(full_d)
        require(stat.S_ISDIR(dst.st_mode) and not stat.S_ISLNK(dst.st_mode),
                f"Forbidden non-directory or symlink directory in release bundle: {full_d}")
        check_safe_mode(dst.st_mode, full_d, is_dir=True)
        actual_dirs.add(full_d.relative_to(root).as_posix())
    for fname in filenames:
        full_f = dp / fname
        fst = os.lstat(full_f)
        require(stat.S_ISREG(fst.st_mode) and not stat.S_ISLNK(fst.st_mode),
                f"Forbidden symlink or non-regular file in release bundle: {full_f}")
        check_safe_mode(fst.st_mode, full_f, is_dir=False)
        rel = full_f.relative_to(root).as_posix()
        if rel == "MANIFEST.sha256":
            continue
        actual.append(rel)
        total_bytes += fst.st_size

require(total_bytes < 10_000_000,
        f"Release bundle exceeds strict decimal 10,000,000-byte limit: {total_bytes} bytes")

unexpected_dirs = sorted(actual_dirs - expected_dirs)
require(not unexpected_dirs, f"Unexpected empty or unlisted directory(ies) in release bundle: {unexpected_dirs}")

actual.sort()
nested_sha = [
    rel for rel in actual
    if rel.lower().endswith(".sha256") or pathlib.Path(rel).name.lower().startswith("manifest")
]
require(not nested_sha, f"Unexpected nested SHA/manifest file(s): {nested_sha}")
require(listed == actual,
        f"MANIFEST.sha256 inventory mismatch: unlisted={sorted(set(actual) - set(listed))}, "
        f"missing={sorted(set(listed) - set(actual))}")

mismatches = []
for rel in listed:
    full_f = root / rel
    raw, _ = read_regular_file_bytes(full_f)
    got = hashlib.sha256(raw).hexdigest()
    exp = expected_digests[rel]
    if got != exp:
        print(f"{rel}: FAILED", file=sys.stderr)
        mismatches.append((rel, exp, got))
require(not mismatches, f"SHA-256 verification FAILED for {len(mismatches)} file(s): {[x[0] for x in mismatches]}")

print(f"MANIFEST_EXACT_INVENTORY_OK: {len(actual)}/{len(actual)} regular files, {len(actual_dirs)} dirs, {total_bytes} bytes (< 10,000,000), anchored={anchored_str}, 0 unlisted, 0 empty dirs, 0 unsafe modes, 0 duplicates, 0 symlinks, 0 FIFOs, 0 nested manifests")
PYEOF
}

verify_receipts_and_parity() {
  local cpp_json="$1"
  local py_json="$2"
  cmp -s "$cpp_json" "$ROOT/receipts/verifiers/cpp17_summary.json" \
    || { echo "ERROR: RECEIPT_MISMATCH: C++17 output does not match archived receipts/verifiers/cpp17_summary.json!" >&2; exit 1; }
  cmp -s "$py_json" "$ROOT/receipts/verifiers/python_summary.json" \
    || { echo "ERROR: RECEIPT_MISMATCH: Python output does not match archived receipts/verifiers/python_summary.json!" >&2; exit 1; }

  "$PY" -O -B - "$cpp_json" "$py_json" << "PYEOF"
import json, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

c = json.load(open(sys.argv[1], encoding="utf-8"))
p = json.load(open(sys.argv[2], encoding="utf-8"))
require(c["verifier"] != p["verifier"], "Verifiers must identify distinctly")
require(c["analytical_box_edges_checked"] == p["analytical_box_edges_checked"],
        "Analytical finite-box edge count mismatch across C++17 and Python")
require(p.get("lean_witness_sync_verified") is True,
        "Lean-vs-data witness table synchronization check was not verified")
require(len(c["witnesses"]) == len(p["witnesses"]) == 2, "Expected 2 headline witnesses")
for cw, pw in zip(c["witnesses"], p["witnesses"]):
    for k in ("name", "dims", "vertices", "edges", "max_clique", "k_unsat", "pure_cnf", "cnf_vars", "cnf_clauses", "cnf_sha256"):
        require(cw[k] == pw[k], f"Witness {cw['name']} mismatch on {k}")
    require(pw["dual_lrat_verified"] is True, f"Dual LRAT check not verified for {pw['name']}")
    require(cw["vertex_critical_deletions_verified"] == pw["vertices"],
            f"C++17 vertex criticality incomplete for {cw['name']}")
    require(pw["vertex_critical_deletions_verified"] == pw["vertices"],
            f"Python vertex criticality incomplete for {cw['name']}")
require(len(c["obstructions"]) == len(p["obstructions"]) == 8, "Expected 8 inherited obstructions")
for co, po in zip(c["obstructions"], p["obstructions"]):
    for k in ("name", "dims", "mode", "box", "vertices", "edges", "k_unsat", "pure_cnf", "clique_size", "clique_verts", "cnf_vars", "cnf_clauses", "cnf_sha256"):
        require(co[k] == po[k], f"Obstruction {co['name']} mismatch on {k}")
    require(po["dual_lrat_verified"] is True, f"Dual LRAT check not verified for {po['name']}")
print("LAYER2B_CROSS_VERIFIER_SHA256_DUAL_LRAT_261_CRITICALITY: PASS")
PYEOF
}

if [ "${1:-}" = "--check-manifest-only" ]; then
  shift
  TARGET_DIR="${1:-$ROOT}"
  verify_manifest_and_inventory "$TARGET_DIR"
  exit 0
fi

if [ "${1:-}" = "--check-receipts-only" ]; then
  if [ "$#" -ne 3 ]; then
    echo "Usage: $0 --check-receipts-only <cpp_json> <py_json>" >&2
    exit 2
  fi
  verify_receipts_and_parity "$2" "$3"
  exit 0
fi

TECTONIC="$(resolve_bin "${TECTONIC_BIN:-}" tectonic)"
CADICAL="$(resolve_bin "${CADICAL_BIN:-}" cadical)"
SYS_LRAT="$(resolve_bin "${LRAT_CHECK_BIN:-}" lrat-check)"
CXX="$(resolve_cxx)"
ANCHORED_FLAG="no"
if [ -n "${EXPECTED_MANIFEST_SHA256+x}" ]; then
  ANCHORED_FLAG="yes"
fi

TMP_BASE="$(cd "${TMPDIR:-/tmp}" && pwd -P)"
TMP_WORK="$(mktemp -d "$TMP_BASE/cuboid_chromatic_verify_all.XXXXXX")"
TMP_WORK="$(cd "$TMP_WORK" && pwd -P)"
trap 'rm -rf "$TMP_WORK"' EXIT

echo "=== [0/5] Pre-run MANIFEST.sha256 inventory, permission, size, & O_NONBLOCK|O_NOFOLLOW hash check ==="
verify_manifest_and_inventory "$ROOT"
INIT_MANIFEST_SHA256="$(sha256_regular_file "$ROOT/MANIFEST.sha256")"

echo "=== [1/5] Layer 1: Pure Zero-Mathlib Lean 4.36.0 (3 independent proof kernels across 4 runs) ==="
PYTHON_BIN="$PY" "$ROOT/lean/verify_lean.sh"

echo "=== [2/5] Layer 2: Dual independent zero-float verifiers + dual independent LRAT proof checking ==="
"$CXX" -std=c++17 -O3 -Wall -Wextra -Werror "$ROOT/verifiers/lrat_check.cpp" -o "$TMP_WORK/lrat_check_o3"
"$CXX" -std=c++17 -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -Wall -Wextra -Werror \
  "$ROOT/verifiers/lrat_check.cpp" -o "$TMP_WORK/lrat_check_san"
"$CXX" -std=c++17 -O3 -Wall -Wextra -Werror "$ROOT/verifiers/verify_cuboids_cpp.cpp" -o "$TMP_WORK/verify_cuboids_o3"
"$CXX" -std=c++17 -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -Wall -Wextra -Werror \
  "$ROOT/verifiers/verify_cuboids_cpp.cpp" -o "$TMP_WORK/verify_cuboids_san"

"$TMP_WORK/verify_cuboids_o3" --data-dir "$ROOT/data" --out-json "$TMP_WORK/cpp_o3.json" 2> "$TMP_WORK/cpp_o3.err"
if [ -s "$TMP_WORK/cpp_o3.err" ]; then
  echo "ERROR: C++17 -O3 verifier wrote unexpected stderr:" >&2; cat "$TMP_WORK/cpp_o3.err" >&2; exit 1
fi
"$TMP_WORK/verify_cuboids_san" --data-dir "$ROOT/data" --out-json "$TMP_WORK/cpp_san.json" 2> "$TMP_WORK/cpp_san.err"
if [ -s "$TMP_WORK/cpp_san.err" ]; then
  echo "ERROR: C++17 ASan/UBSan verifier wrote unexpected stderr:" >&2; cat "$TMP_WORK/cpp_san.err" >&2; exit 1
fi
cmp -s "$TMP_WORK/cpp_o3.json" "$TMP_WORK/cpp_san.json" \
  || { echo "ERROR: C++17 -O3 and ASan/UBSan outputs differ!" >&2; exit 1; }
cmp -s "$TMP_WORK/cpp_o3.json" "$ROOT/receipts/verifiers/cpp17_summary.json" \
  || { echo "ERROR: RECEIPT_MISMATCH: Fresh C++17 output does not match archived receipt!" >&2; exit 1; }
echo "LAYER2A_CPP17_O3_EQ_ASAN_EQ_RECEIPT_EMPTY_STDERR: PASS"

"$PY" -O -B "$ROOT/verifiers/verify_cuboids_python.py" \
  --data-dir "$ROOT/data" \
  --lean-witness-file "$ROOT/lean/CuboidChromaticCert/WitnessAndCNF.lean" \
  --run-sat \
  --cadical "$CADICAL" \
  --cpp-lrat "$TMP_WORK/lrat_check_o3" \
  --sys-lrat "$SYS_LRAT" \
  --out-json "$TMP_WORK/py_out.json" 2> "$TMP_WORK/py.err"
if [ -s "$TMP_WORK/py.err" ]; then
  echo "ERROR: Python verifier wrote unexpected stderr:" >&2; cat "$TMP_WORK/py.err" >&2; exit 1
fi
verify_receipts_and_parity "$TMP_WORK/cpp_o3.json" "$TMP_WORK/py_out.json"

echo "=== [3/5] Layer 3: Adversarial tamper, manifest security, & deep text/PDF hygiene suite ==="
OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}" "$PY" -O -B "$ROOT/audit/tamper_suite.py" \
  --bundle-root "$ROOT" \
  --out-json "$TMP_WORK/tamper_summary.json"

echo "=== [4/5] Layer 4: 2/2 bit-exact deterministic Tectonic PDF & 0-warning check ==="
mkdir -p "$TMP_WORK/pdf1" "$TMP_WORK/pdf2"
cp "$ROOT/paper/congruent_cuboids_chromatic_cert.tex" "$TMP_WORK/pdf1/"
cp "$ROOT/paper/congruent_cuboids_chromatic_cert.tex" "$TMP_WORK/pdf2/"

(cd "$TMP_WORK/pdf1" && TZ=UTC SOURCE_DATE_EPOCH=1798329600 "$TECTONIC" -X compile --reruns 2 --keep-logs congruent_cuboids_chromatic_cert.tex) \
  > "$TMP_WORK/tectonic_run1_stdout.log" 2>&1
(cd "$TMP_WORK/pdf2" && TZ=UTC SOURCE_DATE_EPOCH=1798329600 "$TECTONIC" -X compile --reruns 2 --keep-logs congruent_cuboids_chromatic_cert.tex) \
  > "$TMP_WORK/tectonic_run2_stdout.log" 2>&1

cmp -s "$TMP_WORK/pdf1/congruent_cuboids_chromatic_cert.pdf" "$TMP_WORK/pdf2/congruent_cuboids_chromatic_cert.pdf" \
  || { echo "ERROR: Tectonic PDF builds 1 and 2 are NOT bit-exact!" >&2; exit 1; }
cmp -s "$TMP_WORK/pdf1/congruent_cuboids_chromatic_cert.pdf" "$ROOT/paper/congruent_cuboids_chromatic_cert.pdf" \
  || { echo "ERROR: Fresh Tectonic PDF does NOT match archived paper/congruent_cuboids_chromatic_cert.pdf!" >&2; exit 1; }

for logf in \
  "$TMP_WORK/tectonic_run1_stdout.log" \
  "$TMP_WORK/tectonic_run2_stdout.log" \
  "$TMP_WORK/pdf1/congruent_cuboids_chromatic_cert.log" \
  "$TMP_WORK/pdf2/congruent_cuboids_chromatic_cert.log"; do
  set +e
  grep -iE "warning:|overfull|underfull|undefined reference|multiply-defined|rerun to get" "$logf"
  grc=$?
  set -e
  if [ "$grc" -eq 0 ]; then
    echo "ERROR: LaTeX/Tectonic warning or box issue detected in $logf" >&2
    exit 1
  elif [ "$grc" -ne 1 ]; then
    echo "ERROR: grep failed (rc=$grc) while inspecting $logf" >&2
    exit 1
  fi
done
PDF_SHA="$(sha256_regular_file "$ROOT/paper/congruent_cuboids_chromatic_cert.pdf")"
echo "PDF_REPRODUCIBILITY_2OF2_BIT_EXACT_ZERO_WARNINGS: PASS (sha256=$PDF_SHA)"

echo "=== [5/5] Post-run MANIFEST.sha256 hash, continuity, & exact inventory verification ==="
verify_manifest_and_inventory "$ROOT"
FINAL_MANIFEST_SHA256="$(sha256_regular_file "$ROOT/MANIFEST.sha256")"
if [ "$INIT_MANIFEST_SHA256" != "$FINAL_MANIFEST_SHA256" ]; then
  echo "ERROR: MANIFEST.sha256 changed during read-only run ($INIT_MANIFEST_SHA256 != $FINAL_MANIFEST_SHA256)" >&2
  exit 1
fi
echo "MANIFEST_DIGEST_CONTINUITY_OK: $FINAL_MANIFEST_SHA256 (anchored=$ANCHORED_FLAG)"
echo "=== ALL VERIFICATION GATES PASSED (100% READ-ONLY CLEAN-ROOM REPLAY, anchored=$ANCHORED_FLAG) ==="
