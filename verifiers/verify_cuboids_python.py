#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Separate pure Python stdlib exact integer verifier for congruent cuboid contact graphs.

Zero floats, zero bare asserts (100% safe under `python3 -O -B`), empty stderr on success.
Independently verifies:
  1. Geometry, congruence, pairwise interior disjointness, edge counts, clique numbers,
     proper 6-colorings, and pure zero-symmetry-breaking k=5 CNFs for the 142-cuboid [4,2,1]
     and 119-cuboid [3,3,1] mode-1 witnesses.
  2. All 8 inherited-graph obstructions from first-principles integer geometry (pure CNF for
     k <= 5; explicitly verified K_4 clique symmetry breaking for k >= 6).
  3. Exhaustive finite-box verification of non-congruent 2-adic uniformity (r=0,1,2, all (dx,dy,dz) in {2^r, 3*2^r}^3),
     mode-3 24-coloring on [3,25,2] and [6,2,4], infinite-family King-graph 8-coloring for
     CC_2([2,1,c]) (c=1..5), FCC-3 8-fold 54-coloring for CC_1([2,2,2]) over [-2..3]^3, and
     all 7 closed-form CC_1([a,b,1]) upper-bound coloring regimes.
  4. When --run-sat is enabled: regenerates LRAT refutations for all 10 UNSAT CNFs via CaDiCaL,
     checks every LRAT proof with BOTH the standalone C++17 lrat_check binary AND system
     lrat-check, and verifies full vertex-criticality (142/142 + 119/119 = 261 single-vertex
     deletions with independently verified proper 5-colorings).
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def overlap1d(a: int, da: int, b: int, db: int) -> bool:
    return (a < b + db) and (b < a + da)


def touch1d(a: int, da: int, b: int, db: int) -> bool:
    return (a + da == b) or (b + db == a)


def interior_overlap(a, b) -> bool:
    return (
        overlap1d(a[0], a[3], b[0], b[3])
        and overlap1d(a[1], a[4], b[1], b[4])
        and overlap1d(a[2], a[5], b[2], b[5])
    )


def boxes_touch(a, b) -> bool:
    ox = overlap1d(a[0], a[3], b[0], b[3])
    oy = overlap1d(a[1], a[4], b[1], b[4])
    oz = overlap1d(a[2], a[5], b[2], b[5])
    tx = touch1d(a[0], a[3], b[0], b[3])
    ty = touch1d(a[1], a[4], b[1], b[4])
    tz = touch1d(a[2], a[5], b[2], b[5])
    return (tx and oy and oz) or (ox and ty and oz) or (ox and oy and tz)


def load_colored_witness(path: pathlib.Path):
    require(path.is_file(), f"Cannot open witness file: {path}")
    boxes = []
    for line_no, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        s = raw.strip()
        if not s:
            continue
        parts = s.split()
        require(len(parts) == 7, f"Malformed witness line {line_no} in {path}")
        vals = [int(p) for p in parts]
        x1, x2, y1, y2, z1, z2, col = vals
        require(x2 > x1 and y2 > y1 and z2 > z1, f"Non-positive box dimensions on line {line_no}")
        boxes.append([x1, y1, z1, x2 - x1, y2 - y1, z2 - z1, col])
    require(len(boxes) > 0, f"Empty witness file: {path}")
    return boxes


def compute_exact_max_clique(n: int, adj) -> int:
    best = 1 if n > 0 else 0

    def dfs(cands, depth):
        nonlocal best
        if depth + len(cands) <= best:
            return
        if not cands:
            if depth > best:
                best = depth
            return
        for idx, v in enumerate(cands):
            av = adj[v]
            nxt = [w for w in cands[idx + 1:] if w in av]
            dfs(nxt, depth + 1)

    for u in range(n):
        cands = sorted(v for v in adj[u] if v > u)
        dfs(cands, 1)
    return best


def build_coloring_cnf(n: int, edges, k: int, clique):
    lines = []
    for ci, u in enumerate(clique):
        lines.append(f"{u * k + ci + 1} 0")
    for u in range(n):
        lines.append(" ".join(str(u * k + col + 1) for col in range(k)) + " 0")
    for u, v in edges:
        for col in range(k):
            lines.append(f"-{u * k + col + 1} -{v * k + col + 1} 0")
    cnf_vars = n * k
    cnf_clauses = len(lines)
    text = f"p cnf {cnf_vars} {cnf_clauses}\n" + "\n".join(lines) + "\n"
    return text, cnf_vars, cnf_clauses


def find_deterministic_clique(n: int, adj, max_sz: int):
    best_clq = []
    step = max(1, n // 15)
    for st in range(0, n, step):
        clq = [st]
        while len(clq) < max_sz:
            best_v = -1
            best_deg = 0
            for v in range(n):
                if v in clq:
                    continue
                if all(v in adj[w] for w in clq):
                    deg = len(adj[v])
                    if best_v == -1 or deg > best_deg:
                        best_v = v
                        best_deg = deg
            if best_v == -1:
                break
            clq.append(best_v)
        if len(clq) > len(best_clq):
            best_clq = clq
    return best_clq


def is_sys_lrat_verified(res: subprocess.CompletedProcess) -> bool:
    if res.returncode != 0:
        return False
    combined = (res.stdout or "") + "\n" + (res.stderr or "")
    upper = combined.upper()
    if "NOT VERIFIED" in upper or "FAILED" in upper or "ERROR" in upper:
        return False
    lines = [ln.strip() for ln in combined.splitlines()]
    return any(ln in ("c VERIFIED", "s VERIFIED") for ln in lines)


def parse_lean_witness_tables(lean_path: pathlib.Path):
    require(lean_path.is_file(), f"LEAN_DATA_WITNESS_MISMATCH: missing Lean witness file: {lean_path}")
    src = lean_path.read_text(encoding="utf-8")
    chunks = {}
    for m in re.finditer(r"def\s+(w(?:421|331)_c\d+)\s*:\s*List\s+BoxRec\s*:=\s*\[(.*?)\]", src, re.DOTALL):
        cname = m.group(1)
        body = m.group(2)
        recs = [
            (int(t.group(1)), int(t.group(2)), int(t.group(3)), int(t.group(4)))
            for t in re.finditer(r"⟨\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*⟩", body)
        ]
        require(cname not in chunks, f"LEAN_DATA_WITNESS_MISMATCH: duplicate chunk {cname}")
        chunks[cname] = recs

    def assemble(def_name: str, prefix: str):
        m = re.search(rf"def\s+{def_name}\s*:\s*List\s+BoxRec\s*:=\s*([^\n]+)", src)
        require(m is not None, f"LEAN_DATA_WITNESS_MISMATCH: missing def {def_name} in {lean_path}")
        chunk_names = re.findall(rf"\b{prefix}_c\d+\b", m.group(1))
        require(len(chunk_names) > 0, f"LEAN_DATA_WITNESS_MISMATCH: empty chunk list for {def_name}")
        out = []
        for cn in chunk_names:
            require(cn in chunks, f"LEAN_DATA_WITNESS_MISMATCH: missing chunk definition {cn}")
            out.extend(chunks[cn])
        return out

    return {
        "witness_4_2_1_m1_142": assemble("witness421", "w421"),
        "witness_3_3_1_m1_119": assemble("witness331", "w331"),
    }


def verify_lean_data_witness_sync(lean_path: pathlib.Path, data_boxes_by_name: dict) -> None:
    lean_tables = parse_lean_witness_tables(lean_path)
    for wname, data_boxes in data_boxes_by_name.items():
        require(wname in lean_tables, f"LEAN_DATA_WITNESS_MISMATCH: missing Lean table for {wname}")
        lrecs = lean_tables[wname]
        require(
            len(lrecs) == len(data_boxes),
            f"LEAN_DATA_WITNESS_MISMATCH in {wname}: Lean len {len(lrecs)} != data len {len(data_boxes)}",
        )
        for idx, (db, lb) in enumerate(zip(data_boxes, lrecs)):
            data_tuple = (db[0], db[1], db[2], db[6])
            lean_tuple = (lb[0], lb[1], lb[2], lb[3] + 1)
            require(
                data_tuple == lean_tuple,
                f"LEAN_DATA_WITNESS_MISMATCH in {wname} at index {idx}: data={data_tuple} != lean={lean_tuple}",
            )


def run_sat_and_dual_lrat(
    cnf_text: str,
    label: str,
    cadical_bin: str,
    cpp_lrat_bin: str,
    sys_lrat_bin: str,
    work_dir: pathlib.Path,
):
    cnf_path = work_dir / f"{label}.cnf"
    lrat_path = work_dir / f"{label}.lrat"
    cnf_path.write_text(cnf_text, encoding="utf-8")
    r_sat = subprocess.run(
        [cadical_bin, "--lrat", "--no-binary", str(cnf_path), str(lrat_path)],
        capture_output=True,
        text=True,
        timeout=120,
    )
    require(r_sat.returncode == 20, f"SAT_UNEXPECTED_RC for {label}: rc={r_sat.returncode}")
    require(lrat_path.is_file() and lrat_path.stat().st_size > 0, f"Missing LRAT proof for {label}")

    r_cpp = subprocess.run(
        [cpp_lrat_bin, str(cnf_path), str(lrat_path)],
        capture_output=True,
        text=True,
        timeout=120,
    )
    require(
        r_cpp.returncode == 0 and "LRAT_VERIFIED:" in r_cpp.stdout,
        f"CPP_LRAT_CHECK_FAIL for {label}: rc={r_cpp.returncode} err={r_cpp.stderr}",
    )

    r_sys = subprocess.run(
        [sys_lrat_bin, str(cnf_path), str(lrat_path)],
        capture_output=True,
        text=True,
        timeout=120,
    )
    require(
        is_sys_lrat_verified(r_sys),
        f"SYS_LRAT_CHECK_FAIL for {label}: rc={r_sys.returncode} out={r_sys.stdout} err={r_sys.stderr}",
    )
    lrat_path.unlink(missing_ok=True)
    cnf_path.unlink(missing_ok=True)


def verify_vertex_criticality(
    name: str,
    n: int,
    edges,
    k_sub: int,
    cadical_bin: str,
    work_dir: pathlib.Path,
    tamper: str,
) -> int:
    verified_count = 0
    for drop_v in range(n):
        idx_map = {}
        cur = 0
        for u in range(n):
            if u != drop_v:
                idx_map[u] = cur
                cur += 1
        sub_n = n - 1
        sub_edges = [(idx_map[u], idx_map[v]) for (u, v) in edges if u != drop_v and v != drop_v]
        cnf_text, _, _ = build_coloring_cnf(sub_n, sub_edges, k_sub, [])
        cnf_path = work_dir / f"crit_{name}_{drop_v}.cnf"
        cnf_path.write_text(cnf_text, encoding="utf-8")
        r = subprocess.run([cadical_bin, str(cnf_path)], capture_output=True, text=True, timeout=60)
        cnf_path.unlink(missing_ok=True)
        if r.returncode == 20:
            raise RuntimeError(
                f"CRITICALITY_UNSAT in {name}: G - {drop_v} proved not {k_sub}-colorable (rc=20)"
            )
        if r.returncode != 10:
            raise RuntimeError(
                f"CRITICALITY_INCONCLUSIVE in {name}: CaDiCaL returned unexpected rc={r.returncode} for G - {drop_v}"
            )
        # Parse explicit model and independently verify proper k_sub-coloring!
        trues = set()
        for ln in r.stdout.splitlines():
            if ln.startswith("v "):
                for tok in ln[2:].split():
                    lit = int(tok)
                    if lit > 0:
                        trues.add(lit)
        colors = []
        for u in range(sub_n):
            assigned = [c for c in range(k_sub) if (u * k_sub + c + 1) in trues]
            require(len(assigned) >= 1, f"CRITICALITY_MODEL_FAIL: uncolored vertex {u} in {name} - {drop_v}")
            colors.append(assigned[0])
        if tamper == "corrupt_critical_model" and name == "witness_4_2_1_m1_142" and drop_v == 0:
            colors[sub_edges[0][1]] = colors[sub_edges[0][0]]
        for u, v in sub_edges:
            require(
                colors[u] != colors[v],
                f"CRITICALITY_MODEL_CONFLICT in {name} - {drop_v} on edge ({u},{v})",
            )
        verified_count += 1
    return verified_count


def verify_analytical_boxes(tamper: str) -> int:
    checked_edges = 0

    # 1. Non-congruent 2-adic uniformity (r=0,1,2)
    for r in range(3):
        d = 1 << r
        sides = [d, 3 * d]
        step_x = d if r == 0 else d // 2
        boxes = []
        x = -2 * d
        while x <= 2 * d:
            y = -d
            while y <= d:
                z = -d
                while z <= d:
                    for dx in sides:
                        for dy in sides:
                            for dz in sides:
                                boxes.append((x, y, z, dx, dy, dz, 0))
                    z += d
                y += d
            x += step_x

        def col_fn(b):
            if tamper == "corrupt_2adic" and r == 1:
                return 0
            return 4 * ((b[0] // d) % 2) + 2 * ((b[1] // d) % 2) + ((b[2] // d) % 2)

        cols = [col_fn(b) for b in boxes]
        m = len(boxes)
        for i in range(m):
            for j in range(i + 1, m):
                if boxes_touch(boxes[i], boxes[j]):
                    require(cols[i] != cols[j], f"ANALYTICAL_COLORING_FAIL in 2-adic non-congruent r={r}")
                    checked_edges += 1

    # 2a. Two-matching-v2 mode-3 24-coloring on [3, 25, 2] (r=0, d=1, c=2):
    #     covers odd & even roots, explicit contacts at offsets 2, 3, and 25, all 3 axes, and all 24 palette colors.
    d, c = 1, 2
    orients = [(3, 25, 2), (25, 3, 2), (3, 2, 25), (25, 2, 3), (2, 3, 25), (2, 25, 3)]
    boxes = [
        (x, y, z, dx, dy, dz, 0)
        for x in range(-1, 4)
        for y in range(-1, 4)
        for z in range(-1, 4)
        for (dx, dy, dz) in orients
    ]
    for hi in (24, 25):
        for u in (0, 1):
            for v in (0, 1):
                for (dx, dy, dz) in orients:
                    boxes.append((hi, u, v, dx, dy, dz, 0))
                    boxes.append((u, hi, v, dx, dy, dz, 0))
                    boxes.append((u, v, hi, dx, dy, dz, 0))

    def col24_a(b):
        if b[5] == c:
            return 4 * ((b[0] // d) % 2) + 2 * ((b[1] // d) % 2) + ((b[2] // c) % 2)
        if b[4] == c:
            return 8 + 4 * ((b[0] // d) % 2) + 2 * ((b[1] // c) % 2) + ((b[2] // d) % 2)
        return 16 + 4 * ((b[0] // c) % 2) + 2 * ((b[1] // d) % 2) + ((b[2] // d) % 2)

    cols = [col24_a(b) for b in boxes]
    for ci in cols:
        require(0 <= ci < 24, "ANALYTICAL_COLORING_FAIL range 24 [3,25,2]")
    seen_colors = set()
    seen_axes = set()
    seen_offsets = set()
    seen_odd_root = False
    seen_even_root = False
    for i in range(len(boxes)):
        bi = boxes[i]
        ci = cols[i]
        for j in range(i + 1, len(boxes)):
            bj = boxes[j]
            if boxes_touch(bi, bj):
                cj = cols[j]
                require(ci != cj, "ANALYTICAL_COLORING_FAIL in mode3 24-coloring [3,25,2]")
                seen_colors.add(ci)
                seen_colors.add(cj)
                if touch1d(bi[0], bi[3], bj[0], bj[3]):
                    seen_axes.add(0)
                    seen_offsets.add(abs(bj[0] - bi[0]))
                elif touch1d(bi[1], bi[4], bj[1], bj[4]):
                    seen_axes.add(1)
                    seen_offsets.add(abs(bj[1] - bi[1]))
                else:
                    seen_axes.add(2)
                    seen_offsets.add(abs(bj[2] - bi[2]))
                if (bi[0] % 2) != 0 or (bj[0] % 2) != 0:
                    seen_odd_root = True
                if (bi[0] % 2) == 0 or (bj[0] % 2) == 0:
                    seen_even_root = True
                checked_edges += 1
    require(len(seen_colors) == 24, f"ANALYTICAL_COVERAGE_FAIL: [3,25,2] only exercised {len(seen_colors)}/24 colors")
    require(seen_axes == {0, 1, 2}, f"ANALYTICAL_COVERAGE_FAIL: [3,25,2] axes={seen_axes}")
    require({2, 3, 25}.issubset(seen_offsets), f"ANALYTICAL_COVERAGE_FAIL: [3,25,2] offsets={seen_offsets}")
    require(seen_odd_root and seen_even_root, "ANALYTICAL_COVERAGE_FAIL: [3,25,2] missing odd/even roots")

    # 2b. Two-matching-v2 mode-3 24-coloring on [6, 2, 4] (r=1, d=2, c=4)
    d, c = 2, 4
    orients = [(6, 2, 4), (2, 6, 4), (6, 4, 2), (2, 4, 6), (4, 6, 2), (4, 2, 6)]
    boxes = [
        (x, y, z, dx, dy, dz, 0)
        for x in range(-2, 7, 2)
        for y in range(-2, 7, 2)
        for z in range(-2, 7, 2)
        for (dx, dy, dz) in orients
    ]

    def col24(b):
        if b[5] == c:
            return 4 * ((b[0] // d) % 2) + 2 * ((b[1] // d) % 2) + ((b[2] // c) % 2)
        if b[4] == c:
            return 8 + 4 * ((b[0] // d) % 2) + 2 * ((b[1] // c) % 2) + ((b[2] // d) % 2)
        return 16 + 4 * ((b[0] // c) % 2) + 2 * ((b[1] // d) % 2) + ((b[2] // d) % 2)

    cols = [col24(b) for b in boxes]
    for ci in cols:
        require(0 <= ci < 24, "ANALYTICAL_COLORING_FAIL range 24")
    for i in range(len(boxes)):
        for j in range(i + 1, len(boxes)):
            if boxes_touch(boxes[i], boxes[j]):
                require(cols[i] != cols[j], "ANALYTICAL_COLORING_FAIL in mode3 24-coloring")
                checked_edges += 1

    # 3. Infinite family King-graph 8-coloring for mode2 [2, 1, c], c = 1..5
    for c_val in range(1, 6):
        boxes = []
        for x in range(-3, 5):
            for y in range(-3, 5):
                for z in range(-c_val, c_val + 1):
                    boxes.append((x, y, z, 2, 1, c_val, 0))
                    boxes.append((x, y, z, 1, 2, c_val, 0))

        def king_col(b):
            ex, ey = b[0], b[1]
            if (b[0] + b[1]) % 2 != 0:
                if b[3] == 2:
                    ex = b[0] + 1
                else:
                    ey = b[1] + 1
            u = (ex + ey) // 2
            v = (ex - ey) // 2
            return 4 * (u % 2) + 2 * (v % 2) + ((b[2] // c_val) % 2)

        cols = [king_col(b) for b in boxes]
        for i in range(len(boxes)):
            for j in range(i + 1, len(boxes)):
                if boxes_touch(boxes[i], boxes[j]):
                    require(cols[i] != cols[j], f"ANALYTICAL_COLORING_FAIL in kingColor21c c={c_val}")
                    checked_edges += 1

    # 4. FCC-3 8-fold 54-coloring for CC_1([2,2,2]) over [-2..3]^3
    def fcc3_idx(x, y, z):
        rx, ry, rz = x % 3, y % 3, z % 3
        par = (x // 3 + y // 3 + z // 3) % 2
        return (((rx * 3 + ry) * 3 + rz) * 2) + par

    boxes = []
    csets = []
    for x in range(-2, 4):
        for y in range(-2, 4):
            for z in range(-2, 4):
                boxes.append((x, y, z, 2, 2, 2, 0))
                cs = []
                for bx in (0, 1):
                    for by in (0, 1):
                        for bz in (0, 1):
                            shift = 2 if (tamper == "corrupt_fcc3" and bx == 1 and by == 1 and bz == 1) else bx
                            cs.append(fcc3_idx(x - shift, y - by, z - bz))
                require(len(set(cs)) == 8, "FCC3_FAIL non-distinct 8-color set")
                csets.append(set(cs))
    for i in range(len(boxes)):
        for j in range(i + 1, len(boxes)):
            if boxes_touch(boxes[i], boxes[j]):
                require(csets[i].isdisjoint(csets[j]), "FCC3_FAIL overlapping color sets on touching [2,2,2] pair")
                checked_edges += 1

    # 5. All 7 closed-form CC_1([a,b,1]) upper-bound periodic colorings on finite test boxes
    def check_plate(a, b, k, xlo, xhi, ylo, yhi, col_fn, label):
        nonlocal checked_edges
        pboxes = [
            (x, y, z, a, b, 1, 0)
            for x in range(xlo, xhi + 1)
            for y in range(ylo, yhi + 1)
            for z in range(-1, 2)
        ]
        pcols = [col_fn(bx[0], bx[1], bx[2]) for bx in pboxes]
        for ci in pcols:
            require(0 <= ci < k, f"ANALYTICAL_COLORING_FAIL range in {label}")
        m = len(pboxes)
        for i in range(m):
            for j in range(i + 1, m):
                if boxes_touch(pboxes[i], pboxes[j]):
                    require(pcols[i] != pcols[j], f"ANALYTICAL_COLORING_FAIL in {label}")
                    checked_edges += 1

    check_plate(1, 1, 2, -2, 2, -2, 2, lambda x, y, z: (x + y + z) % 2, "plate_1_1_1")
    check_plate(2, 1, 3, -2, 4, -2, 2, lambda x, y, z: ((x + 3 * (y % 2) + 3 * (z % 2)) % 6) // 2, "plate_2_1_1")
    for a_val in (3, 4):
        check_plate(a_val, 1, 4, -3, 4, -2, 2,
                    lambda x, y, z, a=a_val: 2 * ((x // a) % 2) + ((y + z) % 2), f"plate_{a_val}_1_1")
    check_plate(2, 2, 5, -2, 4, -2, 4,
                lambda x, y, z: (((y % 10) // 2) + 3 * ((x % 10) // 2)) % 5
                if (z % 2) == 0
                else ((((y + 1) % 10) // 2) + 3 * (((x + 1) % 10) // 2) + 3) % 5,
                "plate_2_2_1")
    for a_val in (3, 4):
        check_plate(a_val, 2, 6, -3, 5, -2, 4,
                    lambda x, y, z, a=a_val: ((y + 6 * ((x // a) % 2) + 3 * (z % 2)) % 12) // 2,
                    f"plate_{a_val}_2_1")
    for a_val in (3, 4):
        check_plate(a_val, 3, 7, -3, 5, -3, 5,
                    lambda x, y, z, a=a_val: ((y + 10 * ((x // a) % 2) + 5 * (z % 2)) % 21) // 3,
                    f"plate_{a_val}_3_1")
    for a_val in (4, 5):
        check_plate(a_val, 4, 7, -4, 6, -4, 6,
                    lambda x, y, z, a=a_val: ((y + 14 * ((x // a) % 2) + 7 * (z % 2)) % 28) // 4,
                    f"plate_{a_val}_4_1")
    check_plate(5, 5, 8, -4, 6, -4, 6,
                lambda x, y, z: 4 * ((x // 5) % 2) + 2 * ((y // 5) % 2) + (z % 2), "plate_5_5_1")

    return checked_edges


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--data-dir", required=True)
    ap.add_argument("--lean-witness-file", default="")
    ap.add_argument("--out-json", default="")
    ap.add_argument("--run-sat", action="store_true")
    ap.add_argument("--cadical", default="")
    ap.add_argument("--cpp-lrat", default="")
    ap.add_argument("--sys-lrat", default="")
    ap.add_argument("--tamper", default="")
    args = ap.parse_args()

    valid_tampers = {
        "",
        "overlap_box",
        "wrong_dims",
        "rotate_mode1",
        "bad_6color",
        "bad_color_range",
        "bad_clique",
        "corrupt_2adic",
        "corrupt_fcc3",
        "corrupt_critical_model",
    }
    require(args.tamper in valid_tampers, f"UNKNOWN_TAMPER: {args.tamper}")

    data_dir = pathlib.Path(args.data_dir)
    cadical_bin = args.cadical or shutil.which("cadical") or str(pathlib.Path.home() / ".local/bin/cadical")
    sys_lrat_bin = args.sys_lrat or shutil.which("lrat-check") or str(pathlib.Path.home() / ".local/bin/lrat-check")
    cpp_lrat_bin = args.cpp_lrat

    if args.run_sat:
        require(os.access(cadical_bin, os.X_OK), f"Missing executable cadical: {cadical_bin}")
        require(os.access(sys_lrat_bin, os.X_OK), f"Missing executable lrat-check: {sys_lrat_bin}")
        require(bool(cpp_lrat_bin) and os.access(cpp_lrat_bin, os.X_OK), f"Missing executable cpp lrat_check: {cpp_lrat_bin}")

    witness_specs = [
        ("witness_4_2_1_m1_142", data_dir / "witness_4_2_1_m1_142.txt", (4, 2, 1), 142, 672),
        ("witness_3_3_1_m1_119", data_dir / "witness_3_3_1_m1_119.txt", (3, 3, 1), 119, 541),
    ]
    obs_specs = [
        ("OBS_CC1_311_5x2x2_k3", 3, 1, 1, 1, 5, 2, 2, 3, False),
        ("OBS_CC1_221_4x4x2_k4", 2, 2, 1, 1, 4, 4, 2, 4, False),
        ("OBS_CC1_321_6x4x2_k5", 3, 2, 1, 1, 6, 4, 2, 5, False),
        ("OBS_CC1_331_6x6x2_k6", 3, 3, 1, 1, 6, 6, 2, 6, True),
        ("OBS_CC1_431_8x6x2_k6", 4, 3, 1, 1, 8, 6, 2, 6, True),
        ("OBS_CC1_551_10x10x2_k7", 5, 5, 1, 1, 10, 10, 2, 7, True),
        ("OBS_CC2_311_4x4x2_k5", 3, 1, 1, 2, 4, 4, 2, 5, False),
        ("OBS_CC2_212_4x4x4_k6", 2, 1, 2, 2, 4, 4, 4, 6, True),
    ]

    with tempfile.TemporaryDirectory(prefix="cuboid_py_verify_") as td_str:
        work_dir = pathlib.Path(td_str)
        witness_reports = []
        raw_witness_boxes = {}
        for name, path, (ea, eb, ec), exp_v, exp_e in witness_specs:
            boxes = load_colored_witness(path)
            raw_witness_boxes[name] = [list(b) for b in boxes]
            require(len(boxes) == exp_v, f"{name}: unexpected vertex count {len(boxes)}")
            if name == "witness_4_2_1_m1_142":
                if args.tamper == "overlap_box":
                    boxes[1][0], boxes[1][1], boxes[1][2] = boxes[0][0], boxes[0][1], boxes[0][2]
                elif args.tamper == "wrong_dims":
                    boxes[0][3] = ea + 1
                elif args.tamper == "rotate_mode1":
                    boxes[0][3], boxes[0][4] = boxes[0][4], boxes[0][3]
                elif args.tamper == "bad_color_range":
                    boxes[0][6] = 7
            for i, b in enumerate(boxes):
                require((b[3], b[4], b[5]) == (ea, eb, ec), f"ILLEGAL_DIMENSIONS in {name} at cuboid {i}")
                require(1 <= b[6] <= 6, f"COLOR_OUT_OF_RANGE in {name} at cuboid {i}")
            n = len(boxes)
            edges = []
            adj = [set() for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    require(not interior_overlap(boxes[i], boxes[j]), f"INTERIOR_OVERLAP in {name} between {i} and {j}")
                    if boxes_touch(boxes[i], boxes[j]):
                        edges.append((i, j))
                        adj[i].add(j)
                        adj[j].add(i)
            if name == "witness_4_2_1_m1_142" and args.tamper == "bad_6color":
                boxes[edges[0][1]][6] = boxes[edges[0][0]][6]
            for u, v in edges:
                require(boxes[u][6] != boxes[v][6], f"INVALID_6_COLORING in {name} on edge ({u},{v})")
            require(len(edges) == exp_e, f"{name}: edge count mismatch {len(edges)} != {exp_e}")
            max_clq = compute_exact_max_clique(n, adj)
            require(max_clq == 4, f"{name}: unexpected exact clique number {max_clq}")
            cnf_text, cnf_vars, cnf_clauses = build_coloring_cnf(n, edges, 5, [])
            cnf_sha = hashlib.sha256(cnf_text.encode("utf-8")).hexdigest()

            lrat_dual_verified = False
            crit_verified = 0
            if args.run_sat:
                run_sat_and_dual_lrat(cnf_text, f"{name}_pure_k5", cadical_bin, cpp_lrat_bin, sys_lrat_bin, work_dir)
                lrat_dual_verified = True
                crit_verified = verify_vertex_criticality(name, n, edges, 5, cadical_bin, work_dir, args.tamper)

            witness_reports.append({
                "name": name,
                "dims": [ea, eb, ec],
                "vertices": n,
                "edges": len(edges),
                "max_clique": max_clq,
                "k_unsat": 5,
                "pure_cnf": True,
                "cnf_vars": cnf_vars,
                "cnf_clauses": cnf_clauses,
                "cnf_sha256": cnf_sha,
                "dual_lrat_verified": lrat_dual_verified,
                "vertex_critical_deletions_verified": crit_verified,
            })

        obs_reports = []
        for name, a, b, c, mode, Bx, By, Bz, k_unsat, use_clq in obs_specs:
            orients = [(a, b, c)] if mode == 1 else sorted({(a, b, c), (b, a, c)})
            verts = [
                (x, y, z, dx, dy, dz, 0)
                for x in range(Bx)
                for y in range(By)
                for z in range(Bz)
                for (dx, dy, dz) in orients
            ]
            n = len(verts)
            adj = [set() for _ in range(n)]
            edges = []
            for i in range(n):
                for j in range(i + 1, n):
                    if boxes_touch(verts[i], verts[j]):
                        adj[i].add(j)
                        adj[j].add(i)
                        edges.append((i, j))
            clq = []
            if use_clq:
                clq = find_deterministic_clique(n, adj, k_unsat)
                if name == "OBS_CC1_331_6x6x2_k6" and args.tamper == "bad_clique":
                    for cand in range(n):
                        if cand != clq[0] and cand not in adj[clq[0]]:
                            clq[-1] = cand
                            break
                require(2 <= len(clq) <= k_unsat, f"INVALID_CLIQUE size in {name}")
                for i in range(len(clq)):
                    for j in range(i + 1, len(clq)):
                        require(clq[i] != clq[j] and clq[j] in adj[clq[i]], f"INVALID_CLIQUE missing edge in {name}")
            cnf_text, cnf_vars, cnf_clauses = build_coloring_cnf(n, edges, k_unsat, clq)
            cnf_sha = hashlib.sha256(cnf_text.encode("utf-8")).hexdigest()
            lrat_dual_verified = False
            if args.run_sat:
                run_sat_and_dual_lrat(cnf_text, name, cadical_bin, cpp_lrat_bin, sys_lrat_bin, work_dir)
                lrat_dual_verified = True
            obs_reports.append({
                "name": name,
                "dims": [a, b, c],
                "mode": mode,
                "box": [Bx, By, Bz],
                "vertices": n,
                "edges": len(edges),
                "k_unsat": k_unsat,
                "pure_cnf": not use_clq,
                "clique_size": len(clq),
                "clique_verts": clq,
                "cnf_vars": cnf_vars,
                "cnf_clauses": cnf_clauses,
                "cnf_sha256": cnf_sha,
                "dual_lrat_verified": lrat_dual_verified,
            })

        lean_witness_sync_verified = False
        if args.lean_witness_file:
            verify_lean_data_witness_sync(pathlib.Path(args.lean_witness_file), raw_witness_boxes)
            lean_witness_sync_verified = True
        else:
            default_lean = data_dir.parent / "lean/CuboidChromaticCert/WitnessAndCNF.lean"
            if default_lean.is_file():
                verify_lean_data_witness_sync(default_lean, raw_witness_boxes)
                lean_witness_sync_verified = True

        analytical_edges = verify_analytical_boxes(args.tamper)

    payload = {
        "verifier": "python_stdlib_exact_cuboids",
        "analytical_box_edges_checked": analytical_edges,
        "lean_witness_sync_verified": lean_witness_sync_verified,
        "sat_and_dual_lrat_executed": bool(args.run_sat),
        "witnesses": witness_reports,
        "obstructions": obs_reports,
    }
    out_text = json.dumps(payload, indent=2) + "\n"
    if args.out_json:
        pathlib.Path(args.out_json).write_text(out_text, encoding="utf-8")
    else:
        sys.stdout.write(out_text)


if __name__ == "__main__":
    main()
