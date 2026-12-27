#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Strict #print axioms parser: enforces exact 53-theorem coverage, no duplicates,
strict LF-only framing (rejects bare CR and Unicode line separators), rejects empty
comma-separated axiom entries, and enforces allowlist <= {propext, Classical.choice, Quot.sound}."""
import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_LINE_SEPS = ("\r", "\u2028", "\u2029", "\x85", "\x0b", "\x0c")

EXPECTED_THEOREMS = [
    "CuboidChromaticCert.touch_symm",
    "CuboidChromaticCert.touch_irrefl",
    "CuboidChromaticCert.touch_implies_intDisjoint",
    "CuboidChromaticCert.mode1_implies_mode2",
    "CuboidChromaticCert.mode2_implies_mode3",
    "CuboidChromaticCert.proper_coloring_subfamily",
    "CuboidChromaticCert.slab_contains_midplane",
    "CuboidChromaticCert.same_slab_projXY_intDisjoint",
    "CuboidChromaticCert.same_slab_not_touchZ",
    "CuboidChromaticCert.same_slab_touch_iff_sideContact2D",
    "CuboidChromaticCert.same_parity_distinct_slabs_gap",
    "CuboidChromaticCert.same_parity_distinct_slabs_no_touch",
    "CuboidChromaticCert.fixed_height_finite_config_le_8",
    "CuboidChromaticCert.slab_planarity_chi2_le_8",
    "CuboidChromaticCert.slab_planarity_chi3_le_24",
    "CuboidChromaticCert.slab_planarity_chi3_two_distinct_le_16",
    "CuboidChromaticCert.ediv_pow2_parity_flip",
    "CuboidChromaticCert.ediv_self_parity_flip",
    "CuboidChromaticCert.two_adic_noncongruent_8_coloring",
    "CuboidChromaticCert.two_adic_chi2_le_8",
    "CuboidChromaticCert.two_adic_chi3_le_8",
    "CuboidChromaticCert.two_adic_chi3_two_match_le_24",
    "CuboidChromaticCert.two_adic_chi3_2_3_25_le_24",
    "CuboidChromaticCert.octant_chi1_le_8",
    "CuboidChromaticCert.chi2_2_1_c_le_8",
    "CuboidChromaticCert.rescale_coord_add",
    "CuboidChromaticCert.rescale_coord_injective",
    "CuboidChromaticCert.rescale_preserves_intDisjoint",
    "CuboidChromaticCert.rescale_preserves_touch",
    "CuboidChromaticCert.inherited_monotonicity_coloring",
    "CuboidChromaticCert.cc1_1_1_1_le_2",
    "CuboidChromaticCert.cc1_2_1_1_le_3",
    "CuboidChromaticCert.cc1_a_1_1_le_4",
    "CuboidChromaticCert.cc1_2_2_1_le_5",
    "CuboidChromaticCert.cc1_a_2_1_le_6",
    "CuboidChromaticCert.cc1_a_3_1_le_7",
    "CuboidChromaticCert.cc1_a_4_1_le_7",
    "CuboidChromaticCert.cc1_plate_upper_classification",
    "CuboidChromaticCert.cc1_1_1_1_not_1_colorable",
    "CuboidChromaticCert.cc1_2_1_1_not_2_colorable",
    "CuboidChromaticCert.fcc3_index_eq_iff_in_lattice",
    "CuboidChromaticCert.fcc3_block_distinct",
    "CuboidChromaticCert.fcc3_block_independent",
    "CuboidChromaticCert.sat_coloring_cnf_sound",
    "CuboidChromaticCert.clique_symmetry_breaking_sound",
    "CuboidChromaticCert.clique_pinned_coloring_cnf_sound",
    "CuboidChromaticCert.touchB_iff",
    "CuboidChromaticCert.witness421_length",
    "CuboidChromaticCert.witness421_edge_count",
    "CuboidChromaticCert.witness421_valid_6col",
    "CuboidChromaticCert.witness331_length",
    "CuboidChromaticCert.witness331_edge_count",
    "CuboidChromaticCert.witness331_valid_6col",
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def check_axioms_bytes(raw_bytes: bytes) -> int:
    require(b"\r" not in raw_bytes, "CR character forbidden in #print axioms output")
    text = raw_bytes.decode("utf-8")
    for ch in FORBIDDEN_LINE_SEPS:
        require(ch not in text, f"Forbidden line separator {ch!r} in #print axioms output")
    raw_lines = text.split("\n")
    lines = [ln.strip() for ln in raw_lines if ln.strip() != ""]
    require(len(lines) > 0, "Empty #print axioms output")

    pat_deps = re.compile(r"^'([A-Za-z0-9_.]+)' depends on axioms: \[([^\]]*)\]$")
    pat_none = re.compile(r"^'([A-Za-z0-9_.]+)' does not depend on any axioms$")

    seen = {}
    for ln in lines:
        m1 = pat_deps.match(ln)
        m2 = pat_none.match(ln)
        require(m1 is not None or m2 is not None, f"Unrecognized #print axioms line: {ln!r}")
        if m1 is not None:
            thm = m1.group(1)
            raw_ax = m1.group(2)
            require(raw_ax.strip() != "", f"Empty axiom brackets in 'depends on axioms' line for {thm}")
            parts = raw_ax.split(",")
            axioms = []
            for part in parts:
                tok = part.strip()
                require(tok != "", f"Empty comma-separated axiom entry for {thm}: {raw_ax!r}")
                axioms.append(tok)
            require(len(axioms) == len(set(axioms)), f"Duplicate axioms in line for {thm}: {axioms}")
            bad = sorted(set(axioms) - ALLOWED_AXIOMS)
            require(not bad, f"Forbidden axiom(s) for {thm}: {bad}")
        else:
            thm = m2.group(1)
            axioms = []
        require(thm not in seen, f"Duplicate theorem entry in #print axioms output: {thm}")
        seen[thm] = axioms

    expected_set = set(EXPECTED_THEOREMS)
    seen_set = set(seen.keys())
    missing = sorted(expected_set - seen_set)
    extra = sorted(seen_set - expected_set)
    require(not missing, f"Missing expected theorem(s) in #print axioms output: {missing}")
    require(not extra, f"Unexpected extra theorem(s) in #print axioms output: {extra}")
    return len(seen)


def main() -> None:
    if len(sys.argv) != 2:
        raise RuntimeError("Usage: check_axioms_output.py <axioms_log_path>")
    raw_bytes = open(sys.argv[1], "rb").read()
    n = check_axioms_bytes(raw_bytes)
    print(f"AXIOMS_STRICT_OK: {n}/{len(EXPECTED_THEOREMS)} theorems verified, all <= {{propext, Classical.choice, Quot.sound}}")


if __name__ == "__main__":
    main()
