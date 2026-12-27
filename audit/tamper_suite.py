#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Adversarial tamper, dual-LRAT, manifest security, and deep text/PDF hygiene suite.

Zero bare asserts, zero floats (100% safe under `python3 -O -B`):
  - Positive hygiene regex self-test + full manifest-derived text inventory (including
    suffixless `lean/lean-toolchain`), raw PDF, decompressed Flate stream, and
    font-resource-aware `/ToUnicode` page-text leak scan (plus indirect `/Length` and
    split-glyph / font-switch leak fixtures).
  - Pure zero-Mathlib Lean 4.36.0 source hygiene scan & LF-only whitespace parity.
  - Strict #print axioms parser controls (1 positive + 9 negative, 53 headline theorems).
  - Kernel declaration-count decomposition controls (1 positive + 3 negative).
  - NDJSON structural export parser controls (1 positive + 6 negative).
  - Dual independent LRAT proof checker controls (C++17 -O3 & ASan/UBSan + strict system
    lrat-check recognition: valid pure UNSAT proof, valid non-RUP RAT proof, valid
    fresh-variable empty-hint RAT proof, satisfiable RAT omitted-clause exploit, truncated
    proof, wrong hint clause, deleted-clause hint, `c NOT VERIFIED` rc=0 rejection, plus
    C++17 -O3 and ASan/UBSan INT64_MIN hint overflow and oversized num_vars cap controls).
  - Dual verifier (C++17 ASan/UBSan + Python stdlib) adversarial controls:
    overlapping cuboids, wrong dimensions, rotated mode-1 cuboid, invalid 6-coloring,
    out-of-range color, invalid K_4 clique, corrupted 2-adic coloring, corrupted FCC-3
    block, unknown tamper directive, corrupted vertex-criticality 5-coloring model,
    checked __int128 dimension-overflow rejection, Lean-vs-data witness coordinate mismatch
    rejection, and live verify_all.sh --check-receipts-only positive & tampered receipt rejection.
  - Manifest security controls (17 controls: 3 positive + 14 negative — valid,
    missing/extra/corrupted file, CRLF, unsorted, symlink, FIFO, empty dir, world-writable
    mode, nested manifest, exact 9,999,999 vs 10,000,000 byte limit, valid/blank/malformed/
    wrong anchor).
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import zlib

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
DEFAULT_BUNDLE_ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(DEFAULT_BUNDLE_ROOT / "verifiers"))
from check_axioms_output import EXPECTED_THEOREMS  # noqa: E402
from verify_cuboids_python import is_sys_lrat_verified  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def require_rejected_with(res: subprocess.CompletedProcess, pattern: str, label: str) -> None:
    require(res.returncode != 0, f"{label}: expected non-zero exit code, got 0")
    combined = (res.stdout or "") + "\n" + (res.stderr or "")
    require(
        re.search(pattern, combined, re.IGNORECASE) is not None,
        f"{label}: expected diagnostic matching {pattern!r}, got: {combined[-600:]!r}",
    )


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def clean_env_without_anchor(extra=None):
    env = dict(os.environ)
    env.pop("EXPECTED_MANIFEST_SHA256", None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if extra:
        env.update(extra)
    return env


def run_cmd(cmd, cwd=None, env=None, timeout=180):
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env if env is not None else clean_env_without_anchor(),
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def resolve_cxx() -> str:
    cand = os.environ.get("CXX_BIN")
    if cand and os.access(cand, os.X_OK):
        return cand
    for name in ("clang++", "g++"):
        found = shutil.which(name)
        if found:
            return found
    raise RuntimeError("Could not locate C++17 compiler")


def resolve_tool(env_name: str, name: str) -> str:
    cand = os.environ.get(env_name)
    if cand and os.access(cand, os.X_OK):
        return cand
    found = shutil.which(name)
    if found:
        return found
    local = pathlib.Path.home() / ".local/bin" / name
    if os.access(local, os.X_OK):
        return str(local)
    raise RuntimeError(f"Could not locate required tool: {name}")


def _decode_utf16be_hex(hex_bytes: bytes) -> str:
    return bytes.fromhex(hex_bytes.decode("ascii")).decode("utf-16-be", errors="replace")


def _parse_tounicode_cmap(cmap_bytes: bytes):
    mapping = {}
    code_len = 2
    csr = re.search(rb"begincodespacerange(.*?)endcodespacerange", cmap_bytes, re.DOTALL)
    if csr:
        m = re.search(rb"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", csr.group(1))
        if m:
            code_len = max(1, len(m.group(1)) // 2)
    for sec in re.finditer(rb"beginbfchar(.*?)endbfchar", cmap_bytes, re.DOTALL):
        for m in re.finditer(rb"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", sec.group(1)):
            mapping[int(m.group(1), 16)] = _decode_utf16be_hex(m.group(2))
    for sec in re.finditer(rb"beginbfrange(.*?)endbfrange", cmap_bytes, re.DOTALL):
        body = sec.group(1)
        for m in re.finditer(
            rb"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*(?:<([0-9A-Fa-f]+)>|\[([^\]]+)\])",
            body,
            re.DOTALL,
        ):
            lo, hi = int(m.group(1), 16), int(m.group(2), 16)
            if m.group(3):
                base_val = int(m.group(3), 16)
                out_len = len(m.group(3))
                for offset in range(hi - lo + 1):
                    mapping[lo + offset] = _decode_utf16be_hex(
                        f"{base_val + offset:0{out_len}x}".encode("ascii")
                    )
            else:
                entries = re.findall(rb"<([0-9A-Fa-f]+)>", m.group(4))
                for offset, hbytes in enumerate(entries):
                    if lo + offset <= hi:
                        mapping[lo + offset] = _decode_utf16be_hex(hbytes)
    return code_len, mapping


def _unescape_pdf_literal(raw: bytes) -> bytes:
    out = bytearray()
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        if ch == 0x5C and i + 1 < n:  # backslash
            nxt = raw[i + 1]
            if nxt in (0x6E,):  # n
                out.append(0x0A); i += 2
            elif nxt in (0x72,):  # r
                out.append(0x0D); i += 2
            elif nxt in (0x74,):  # t
                out.append(0x09); i += 2
            elif nxt in (0x62,):  # b
                out.append(0x08); i += 2
            elif nxt in (0x66,):  # f
                out.append(0x0C); i += 2
            elif nxt in (0x28, 0x29, 0x5C):  # ( ) \
                out.append(nxt); i += 2
            elif nxt in (0x0A, 0x0D):
                i += 2
                if nxt == 0x0D and i < n and raw[i] == 0x0A:
                    i += 1
            elif 0x30 <= nxt <= 0x37:
                oct_digits = bytes([nxt])
                j = i + 2
                while j < n and len(oct_digits) < 3 and 0x30 <= raw[j] <= 0x37:
                    oct_digits += bytes([raw[j]])
                    j += 1
                out.append(int(oct_digits, 8) & 0xFF)
                i = j
            else:
                out.append(nxt); i += 2
        else:
            out.append(ch); i += 1
    return bytes(out)


def _decode_glyph_bytes(raw: bytes, cmap_info) -> str:
    if cmap_info is None:
        return raw.decode("latin-1")
    clen, cmap = cmap_info
    if clen <= 0 or (len(raw) % clen != 0 and clen > 1):
        return raw.decode("latin-1")
    chars = []
    for i in range(0, len(raw), clen):
        code = int.from_bytes(raw[i:i + clen], "big")
        if code in cmap:
            chars.append(cmap[code])
        elif clen == 1 and 32 <= code <= 126:
            chars.append(chr(code))
    return "".join(chars)


def _extract_balanced_dict(data: bytes, start_idx: int) -> bytes:
    """Extract bytes from '<<' at start_idx through its matching '>>'."""
    depth = 0
    i = start_idx
    n = len(data)
    while i + 1 < n:
        if data[i:i + 2] == b"<<":
            depth += 1
            i += 2
        elif data[i:i + 2] == b">>":
            depth -= 1
            i += 2
            if depth == 0:
                return data[start_idx:i]
        else:
            i += 1
    return data[start_idx:]


def _decode_content_stream_font_aware(content: bytes, font_cmaps: dict) -> str:
    """Font-resource-aware PDF content-stream Unicode text extractor.
    Tracks active /Font via `Tf`, decodes hex and literal strings in `Tj`, `'`, `"`,
    and `TJ` arrays using ONLY the active font's `/ToUnicode` CMap, and joins contiguous
    glyph runs and font switches on the same line without spurious line breaks."""
    out = []
    cur_font = None
    tokens = []
    i = 0
    n = len(content)

    def read_literal(pos: int):
        depth = 1
        pos += 1
        buf = bytearray()
        while pos < n and depth > 0:
            ch = content[pos]
            if ch == 0x5C and pos + 1 < n:
                buf.append(ch)
                buf.append(content[pos + 1])
                pos += 2
            elif ch == 0x28:  # (
                depth += 1
                buf.append(ch)
                pos += 1
            elif ch == 0x29:  # )
                depth -= 1
                if depth > 0:
                    buf.append(ch)
                pos += 1
            else:
                buf.append(ch)
                pos += 1
        return ("lit", _unescape_pdf_literal(bytes(buf))), pos

    while i < n:
        ch = content[i]
        if ch in b" \t\r\n\x00\x0c":
            i += 1
            continue
        if ch == 0x25:  # % comment
            nl = content.find(b"\n", i)
            i = n if nl == -1 else nl + 1
            continue
        if ch == 0x28:  # (literal string)
            tok, i = read_literal(i)
            tokens.append(tok)
            continue
        if ch == 0x3C:  # <hex> or <<dict>>
            if i + 1 < n and content[i + 1] == 0x3C:
                end_d = content.find(b">>", i + 2)
                i = n if end_d == -1 else end_d + 2
                continue
            end_h = content.find(b">", i + 1)
            if end_h == -1:
                break
            hx = re.sub(rb"\s+", b"", content[i + 1:end_h])
            if len(hx) % 2 == 1:
                hx += b"0"
            try:
                tokens.append(("hex", bytes.fromhex(hx.decode("ascii"))))
            except ValueError:
                pass
            i = end_h + 1
            continue
        if ch == 0x5B:  # [ array start
            tokens.append(("arr_start", None))
            i += 1
            continue
        if ch == 0x5D:  # ] array end
            items = []
            while tokens and tokens[-1][0] != "arr_start":
                items.append(tokens.pop())
            if tokens and tokens[-1][0] == "arr_start":
                tokens.pop()
            items.reverse()
            tokens.append(("arr", items))
            i += 1
            continue
        if ch == 0x2F:  # /Name
            j = i + 1
            while j < n and content[j] not in b" \t\r\n\x00\x0c()<>[]{}/%":
                j += 1
            tokens.append(("name", content[i:j]))
            i = j
            continue
        # Number or operator
        j = i
        while j < n and content[j] not in b" \t\r\n\x00\x0c()<>[]{}/%":
            j += 1
        word = content[i:j]
        i = j
        if word == b"Tf":
            if len(tokens) >= 2 and tokens[-2][0] == "name":
                cur_font = tokens[-2][1]
            tokens.clear()
        elif word in (b"BT", b"ET"):
            if out and not out[-1].endswith("\n"):
                out.append("\n")
            tokens.clear()
        elif word in (b"Td", b"TD", b"T*", b"Tm"):
            if out and not out[-1].endswith((" ", "\n")):
                out.append(" ")
            tokens.clear()
        elif word in (b"Tj", b"'", b'"'):
            if word in (b"'", b'"') and out and not out[-1].endswith("\n"):
                out.append("\n")
            if tokens and tokens[-1][0] in ("hex", "lit"):
                cmap_info = font_cmaps.get(cur_font)
                out.append(_decode_glyph_bytes(tokens[-1][1], cmap_info))
            tokens.clear()
        elif word == b"TJ":
            if tokens and tokens[-1][0] == "arr":
                cmap_info = font_cmaps.get(cur_font)
                for kind, val in tokens[-1][1]:
                    if kind in ("hex", "lit"):
                        out.append(_decode_glyph_bytes(val, cmap_info))
                    elif kind == "num":
                        # Standard PDF TJ negative displacement <= -180 indicates word space
                        if val <= -180:
                            out.append(" ")
            tokens.clear()
        else:
            # Check if numeric (integer/decimal, parsed without float)
            mnum = re.fullmatch(rb"([+-]?\d+)(?:\.\d*)?", word)
            if mnum is not None:
                tokens.append(("num", int(mnum.group(1))))
            else:
                tokens.clear()
    return "".join(out)


def extract_pdf_flate_and_tounicode_text(pdf_bytes: bytes):
    obj_int = {}
    for m in re.finditer(rb"(\d+)\s+\d+\s+obj\s+(\d+)\s+endobj", pdf_bytes):
        obj_int[int(m.group(1))] = int(m.group(2))

    objs = {}
    streams = {}
    decompressed = []

    for m in re.finditer(rb"(\d+)\s+\d+\s+obj\b", pdf_bytes):
        oid = int(m.group(1))
        start = m.end()
        e_idx = pdf_bytes.find(b"endobj", start)
        if e_idx == -1:
            continue
        s_idx = pdf_bytes.find(b"stream", start)
        if s_idx != -1 and s_idx < e_idx:
            dict_start = pdf_bytes.rfind(b"<<", start, s_idx)
            require(dict_start != -1, f"PDF stream in obj {oid} without preceding dictionary")
            dict_bytes = pdf_bytes[dict_start:s_idx]
            after = s_idx + 6
            if pdf_bytes[after:after + 2] == b"\r\n":
                data_start = after + 2
            elif pdf_bytes[after:after + 1] == b"\n":
                data_start = after + 1
            else:
                objs[oid] = pdf_bytes[start:e_idx]
                continue

            len_ref = re.search(rb"/Length\s+(\d+)\s+\d+\s+R", dict_bytes)
            len_dir = re.search(rb"/Length\s+(\d+)(?!\s+\d+\s+R)", dict_bytes)
            if len_ref:
                ref_id = int(len_ref.group(1))
                require(ref_id in obj_int, f"PDF indirect /Length {ref_id} 0 R not resolved")
                slen = obj_int[ref_id]
            elif len_dir:
                slen = int(len_dir.group(1))
            else:
                raise RuntimeError("PDF stream missing /Length")

            data_end = data_start + slen
            require(data_end <= len(pdf_bytes), f"PDF stream /Length {slen} exceeds EOF")
            tail = pdf_bytes[data_end:data_end + 16]
            require(
                tail.lstrip(b"\r\n").startswith(b"endstream"),
                f"PDF stream /Length {slen} does not align with endstream",
            )
            raw_stream = pdf_bytes[data_start:data_end]
            dec = zlib.decompress(raw_stream) if b"/FlateDecode" in dict_bytes else raw_stream
            decompressed.append(dec)
            objs[oid] = dict_bytes
            streams[oid] = dec

            # Unpack PDF 1.5 compressed object streams (/Type /ObjStm)
            if b"/ObjStm" in dict_bytes:
                nm = re.search(rb"/N\s+(\d+)", dict_bytes)
                fm = re.search(rb"/First\s+(\d+)", dict_bytes)
                if nm and fm:
                    n_cnt = int(nm.group(1))
                    first_off = int(fm.group(1))
                    hdr = dec[:first_off].split()
                    pairs = [(int(hdr[2 * k]), int(hdr[2 * k + 1])) for k in range(n_cnt)]
                    for k, (sub_id, off) in enumerate(pairs):
                        end_off = pairs[k + 1][1] if k + 1 < len(pairs) else len(dec) - first_off
                        objs[sub_id] = dec[first_off + off : first_off + end_off]
        else:
            objs[oid] = pdf_bytes[start:e_idx]

    # Map font object ID -> parsed /ToUnicode CMap
    font_obj_cmaps = {}
    for oid, body in objs.items():
        mt = re.search(rb"/ToUnicode\s+(\d+)\s+\d+\s+R", body)
        if mt:
            cid = int(mt.group(1))
            if cid in streams:
                font_obj_cmaps[oid] = _parse_tounicode_cmap(streams[cid])

    def resolve_font_map(res_bytes: bytes) -> dict:
        fmap = {}
        fref = re.search(rb"/Font\s+(\d+)\s+\d+\s+R", res_bytes)
        if fref:
            fdict = objs.get(int(fref.group(1)), b"")
        else:
            fi = res_bytes.find(b"/Font")
            if fi == -1:
                return fmap
            dstart = res_bytes.find(b"<<", fi)
            fdict = _extract_balanced_dict(res_bytes, dstart) if dstart != -1 else b""
        for fm in re.finditer(rb"(/[A-Za-z0-9_.-]+)\s+(\d+)\s+\d+\s+R", fdict):
            fname = fm.group(1)
            foid = int(fm.group(2))
            if foid in font_obj_cmaps:
                fmap[fname] = font_obj_cmaps[foid]
        return fmap

    # Decode every /Page content stream using its own active /Resources /Font map
    page_texts = []
    handled_streams = set()
    for oid, body in sorted(objs.items()):
        if not re.search(rb"/Type\s*/Page\b", body):
            continue
        rref = re.search(rb"/Resources\s+(\d+)\s+\d+\s+R", body)
        if rref:
            res_bytes = objs.get(int(rref.group(1)), b"")
        else:
            ri = body.find(b"/Resources")
            dstart = body.find(b"<<", ri) if ri != -1 else -1
            res_bytes = _extract_balanced_dict(body, dstart) if dstart != -1 else b""
        fmap = resolve_font_map(res_bytes)

        cids = []
        cm_arr = re.search(rb"/Contents\s*\[([^\]]+)\]", body)
        cm_one = re.search(rb"/Contents\s+(\d+)\s+\d+\s+R", body)
        if cm_arr:
            cids = [int(x) for x in re.findall(rb"(\d+)\s+\d+\s+R", cm_arr.group(1))]
        elif cm_one:
            cids = [int(cm_one.group(1))]
        for cid in cids:
            if cid in streams:
                handled_streams.add(cid)
                page_texts.append(_decode_content_stream_font_aware(streams[cid], fmap))

    # Complementary fallback for any BT..ET stream outside /Page objects (e.g. Form XObjects)
    global_fmap = {}
    for oid, body in objs.items():
        if b"/Font" in body:
            global_fmap.update(resolve_font_map(body))
    for sid, dec in sorted(streams.items()):
        if sid not in handled_streams and b"BT" in dec and b"ET" in dec:
            page_texts.append(_decode_content_stream_font_aware(dec, global_fmap))

    return decompressed, "\n".join(page_texts)


FORBIDDEN_PATTERNS = [
    re.compile(r"/Users/[A-Za-z0-9._-]+/", re.IGNORECASE),
    re.compile(r"/home/[A-Za-z0-9._-]+/", re.IGNORECASE),
    re.compile(r"\brc[0-9]+_release\b", re.IGNORECASE),
]

FORBIDDEN_TOKEN_SHA256 = frozenset({
    "b41561cf03183c9187b6f1351b452fc7cd335f48380664f405e2686cd02d6f3e",
    "60965168ce762e949600281ba6d01fee136e5b6e8257b1f216f9025ed324474c",
    "6f7ac1823da81d2e52d1a1549ee69c85bbf8bb56d06682849e7c09da2785ce3b",
    "1d0832235bcf0d2b81976b9f79d311fd101775a30bf1b2963a74570462898276",
    "a9d48915c29eeafbede2d657e30f748b9d8a523d064db7ccc5e5a9a03213f8a2",
    "1fe428ac8f00fa31cbdae8440aee5ec6a3105f1bf0beb1df1d820d637592bbc1",
    "5f69bd24a43ba19099db9c59504a7ae95055282bad9312be48ccd1d926d36e7c",
    "4ab7afca6a87958692eacefdbbc143046b1cd9f9988f2fad9198586136d476e0",
    "f371ebaf4c667c2a1bb00b28a02935e96bc801b1a0f680191512dff57a361303",
    "0921606861bea6ab908d3bcc5fe67ce4b23da93c2e1d4cf8353dc60828c1beed",
    "a09c612e3ccd35de062e3e1ae7579b68b5c795d04c8b0515779350c4c96a6621",
    "f6b3f24ca5501d749e5f5a903039b8b87486d96478489fcc9fad5db7181401c9",
    "15befd3103b1e37d2bf79828868eed5cc4d80405470f172bb85ab2b705571d62",
    "d2dae6d1b4625413eade8cafcb06d6d000fdb57d963fc3c5c497084d42288319",
    "48005e0120a777525c649f0b4d5ed69e4b8510d95822eddcc4ae7f9b7f222d65",
    "1a7d51b460af7d7bce67bfece34357af3668454ac32edb62c4624a6de86bbbd5",
    "075ab687aecc6793c4b6fdd693fb94a6086e0daad494a0f775445b948317cda3",
    "53581ff88d870ad1c172f57c67a03230a52715877c05df2f5c32d8cdcb5778f5",
    "62f8e1ec095e1857446d403d1431007de8813aea9553a56ccd4552a131b1f297",
    "b4210ac5d2f7533329d7c9cc9de402c5bfe65375384582bc52e9ea0e487fe42c",
    "ef18e7d4b7985e28deb1b36fb0359a316a289e6737d93d527752c8bd3240a46a",
    "11154069f5570c2082aa291de136e988128f2328a5dd60e9ae4cc32d8904f795",
})

FORBIDDEN_BIGRAM_SHA256 = frozenset({
    "3872adf6b361630c96e1462e51bf48417f90d51e4b3765eb2dbe1242a8e47fe8",
})

_TOKEN_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]*")


def scan_forbidden_text(
    text: str,
    label: str,
    extra_token_hashes=None,
    extra_bigram_hashes=None,
) -> None:
    for pat in FORBIDDEN_PATTERNS:
        m = pat.search(text)
        if m is not None:
            raise RuntimeError(f"HYGIENE_LEAK in {label}: matched {pat.pattern!r} -> {m.group(0)!r}")
    tok_set = FORBIDDEN_TOKEN_SHA256 if extra_token_hashes is None else (FORBIDDEN_TOKEN_SHA256 | extra_token_hashes)
    big_set = FORBIDDEN_BIGRAM_SHA256 if extra_bigram_hashes is None else (FORBIDDEN_BIGRAM_SHA256 | extra_bigram_hashes)
    prev_tok = None
    for m in _TOKEN_RE.finditer(text):
        tok = m.group(0).lower()
        dig = hashlib.sha256(tok.encode("utf-8")).hexdigest()
        if dig in tok_set:
            raise RuntimeError(f"HYGIENE_LEAK in {label}: matched hashed forbidden token sha256={dig[:16]}...")
        if prev_tok is not None:
            bg = f"{prev_tok} {tok}"
            bdig = hashlib.sha256(bg.encode("utf-8")).hexdigest()
            if bdig in big_set:
                raise RuntimeError(f"HYGIENE_LEAK in {label}: matched hashed forbidden bigram sha256={bdig[:16]}...")
        prev_tok = tok


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bundle-root", default=str(DEFAULT_BUNDLE_ROOT))
    ap.add_argument("--out-json", default="")
    args = ap.parse_args()

    root = pathlib.Path(args.bundle_root).resolve()
    py = sys.executable
    cxx = resolve_cxx()
    cadical = resolve_tool("CADICAL_BIN", "cadical")
    sys_lrat = resolve_tool("LRAT_CHECK_BIN", "lrat-check")

    controls = []

    def record(cid: str, kind: str, area: str, note: str = "") -> None:
        controls.append({"id": cid, "kind": kind, "area": area, "note": note})

    # === 1. Hygiene & PDF Flate/ToUnicode Leak Controls ===
    leak_caught = 0
    canary_tok_hash = frozenset({sha256_bytes(b"hygiene_canary_tok_9x7")})
    canary_big_hash = frozenset({sha256_bytes(b"hygiene_canary_a hygiene_canary_b")})
    synth_cases = [
        ("/Users/" + "exampleuser/work", None, None),
        ("/home/" + "exampleuser/work", None, None),
        ("rc" + "9_release note", None, None),
        ("prefix hygiene_canary_tok_9x7 suffix", canary_tok_hash, None),
        ("prefix hygiene_canary_a hygiene_canary_b suffix", None, canary_big_hash),
    ]
    for synth, etok, ebig in synth_cases:
        try:
            scan_forbidden_text(synth, "synth", extra_token_hashes=etok, extra_bigram_hashes=ebig)
        except RuntimeError:
            leak_caught += 1
    require(leak_caught == len(synth_cases), f"Hygiene self-test caught only {leak_caught}/{len(synth_cases)}")
    record("pos_hygiene_regex_selftest", "positive", "hygiene", f"{leak_caught}/{len(synth_cases)} synthetic leaks caught")

    # Derive exact text-file inventory from MANIFEST.sha256 (every non-PDF file + MANIFEST.sha256 itself)
    manifest_file = root / "MANIFEST.sha256"
    require(manifest_file.is_file(), "Missing MANIFEST.sha256 for exact text hygiene inventory")
    manifest_raw = manifest_file.read_bytes()
    require(b"\r" not in manifest_raw, "Non-LF CR byte found in MANIFEST.sha256")
    manifest_lines = [ln for ln in manifest_raw.decode("utf-8").splitlines() if ln.strip()]
    manifest_rels = [ln.split("  ", 1)[1] for ln in manifest_lines]
    expected_text_rels = sorted([rel for rel in manifest_rels if not rel.lower().endswith(".pdf")] + ["MANIFEST.sha256"])
    require("lean/lean-toolchain" in expected_text_rels, "Expected lean/lean-toolchain in manifest text inventory")

    scanned_rels = []
    for rel in expected_text_rels:
        p = root / rel
        require(p.is_file(), f"Missing manifest text file during hygiene scan: {rel}")
        raw = p.read_bytes()
        require(b"\r" not in raw, f"Non-LF CR byte found in text file: {rel}")
        txt = raw.decode("utf-8")
        scan_forbidden_text(txt, rel)
        scanned_rels.append(rel)
    require(len(scanned_rels) == len(expected_text_rels),
            f"Text hygiene inventory count mismatch: {len(scanned_rels)} != {len(expected_text_rels)}")
    record("pos_bundle_text_lf_and_hygiene_scan", "positive", "hygiene",
           f"{len(scanned_rels)}/{len(expected_text_rels)} manifest non-PDF files + manifest clean")

    pdf_path = root / "paper/congruent_cuboids_chromatic_cert.pdf"
    if pdf_path.is_file():
        pdf_bytes = pdf_path.read_bytes()
        scan_forbidden_text(pdf_bytes.decode("latin-1"), "pdf_raw")
        decs, page_text = extract_pdf_flate_and_tounicode_text(pdf_bytes)
        require(len(decs) > 0, "PDF contained 0 streams")
        require(
            "Anders Houlberg" in page_text and "Theorem" in page_text,
            "Font-aware PDF Unicode extractor did not recover expected document text",
        )
        for idx, d in enumerate(decs):
            scan_forbidden_text(d.decode("latin-1"), f"pdf_stream_{idx}")
        scan_forbidden_text(page_text, "pdf_tounicode_text")
        record("pos_pdf_raw_flate_tounicode_hygiene", "positive", "pdf_hygiene",
               f"streams={len(decs)}, chars={len(page_text)}")

    # Negative PDF font-aware fixture: forbidden canary split across TJ glyph run AND /F1 -> /F2 font switch
    cmap1 = zlib.compress(
        b"/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n"
        b"1 begincodespacerange\n<0001> <00FF>\nendcodespacerange\n"
        b"12 beginbfchar\n"
        b"<0001> <0068>\n<0002> <0079>\n<0003> <0067>\n<0004> <0069>\n"
        b"<0005> <0065>\n<0006> <006E>\n<0007> <005F>\n<0008> <0063>\n"
        b"<0009> <0061>\n<000A> <0072>\n<000B> <0074>\n<000C> <006F>\n"
        b"endbfchar\nendcmap\nend\nend\n"
    )
    cmap2 = zlib.compress(
        b"/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n"
        b"1 begincodespacerange\n<0001> <00FF>\nendcodespacerange\n"
        b"5 beginbfchar\n"
        b"<0001> <006B>\n<0002> <005F>\n<0003> <0039>\n<0004> <0078>\n<0005> <0037>\n"
        b"endbfchar\nendcmap\nend\nend\n"
    )
    # Encodes "hygiene_canary_to" via /F1 in a TJ array with small kerns, then switches to /F2 for "k_9x7"
    split_content = zlib.compress(
        b"BT /F1 10 Tf [<000100020003> -15 <0004000500060005> 10 <00070008000900060009000A00020007000B000C>] TJ "
        b"/F2 10 Tf <00010002> Tj <000300040005> Tj ET\n"
    )
    split_pdf = (
        b"%PDF-1.4\n"
        b"1 0 obj <</Type /Page /Resources <</Font <</F1 2 0 R /F2 3 0 R>>>> /Contents 6 0 R>> endobj\n"
        b"2 0 obj <</Type /Font /ToUnicode 4 0 R>> endobj\n"
        b"3 0 obj <</Type /Font /ToUnicode 5 0 R>> endobj\n"
        + f"4 0 obj <</Filter /FlateDecode /Length {len(cmap1)}>>\nstream\n".encode("ascii") + cmap1 + b"\nendstream\nendobj\n"
        + f"5 0 obj <</Filter /FlateDecode /Length {len(cmap2)}>>\nstream\n".encode("ascii") + cmap2 + b"\nendstream\nendobj\n"
        + f"6 0 obj <</Filter /FlateDecode /Length {len(split_content)}>>\nstream\n".encode("ascii") + split_content + b"\nendstream\nendobj\n%%EOF\n"
    )
    _, split_text = extract_pdf_flate_and_tounicode_text(split_pdf)
    split_caught = False
    try:
        scan_forbidden_text(split_text, "split_pdf", extra_token_hashes=canary_tok_hash)
    except RuntimeError:
        split_caught = True
    require(split_caught, f"Font-aware PDF extractor failed to catch split-glyph/font-switch canary: {split_text!r}")
    record("neg_pdf_split_glyph_font_switch_leak", "negative", "pdf_hygiene")

    body_stream = zlib.compress(b"BT (clean indirect stream test) Tj ET\n")
    valid_pdf = (
        b"%PDF-1.4\n"
        b"1 0 obj << /Filter /FlateDecode /Length 12 0 R >>\nstream\n"
        + body_stream
        + b"\nendstream\nendobj\n"
        + f"12 0 obj {len(body_stream)} endobj\n%%EOF\n".encode("ascii")
    )
    decs_ok, _ = extract_pdf_flate_and_tounicode_text(valid_pdf)
    require(len(decs_ok) == 1 and b"clean indirect stream test" in decs_ok[0], "Valid indirect PDF fixture failed")
    record("pos_pdf_indirect_length_fixture", "positive", "pdf_hygiene")

    bad_pdf = (
        b"%PDF-1.4\n"
        b"1 0 obj << /Filter /FlateDecode /Length 12 0 R >>\nstream\n"
        + body_stream
        + b"\nendstream\nendobj\n"
        + f"12 0 obj {len(body_stream) + 5} endobj\n%%EOF\n".encode("ascii")
    )
    bad_pdf_rejected = False
    try:
        extract_pdf_flate_and_tounicode_text(bad_pdf)
    except RuntimeError:
        bad_pdf_rejected = True
    require(bad_pdf_rejected, "Wrong indirect /Length PDF fixture was not rejected")
    record("neg_pdf_wrong_indirect_length", "negative", "pdf_hygiene")

    # === 2. Pure Zero-Mathlib Lean 4.36.0 Source Hygiene Scan ===
    lean_dir = root / "lean"
    lakefile = (lean_dir / "lakefile.toml").read_text(encoding="utf-8")
    require("autoImplicit = false" in lakefile and "warningAsError = true" in lakefile, "Lean options missing")
    lman = json.loads((lean_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    require(lman.get("packages") == [] and lman.get("name") == "CuboidChromaticCert", "Invalid lake-manifest.json")
    forbidden_lean = re.compile(r"\b(sorry|admit|axiom|native_decide|Float|unsafe|implemented_by|extern)\b")
    lean_files = sorted(lean_dir.rglob("*.lean"))
    require(len(lean_files) >= 9, f"Expected >= 9 lean files, got {len(lean_files)}")
    for lf in lean_files:
        if lf.name == "CheckAxioms.lean":
            continue
        txt = lf.read_text(encoding="utf-8")
        txt_nc = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
        txt_nc = re.sub(r"--[^\n]*", "", txt_nc)
        m = forbidden_lean.search(txt_nc)
        if m is not None:
            raise RuntimeError(f"Forbidden Lean token {m.group(0)!r} in {lf.name}")
    record("pos_lean_pure_zero_mathlib_hygiene", "positive", "lean_hygiene", f"{len(lean_files)} lean files")

    with tempfile.TemporaryDirectory(prefix="cuboid_tamper_") as td_str:
        tmp = pathlib.Path(td_str)

        # === 3. Strict #print axioms Parser Controls (1 pos + 9 neg) ===
        ax_checker = root / "verifiers/check_axioms_output.py"
        good_ax_lines = [f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]" for t in EXPECTED_THEOREMS]
        f_ok = tmp / "ax_ok.log"
        f_ok.write_bytes(("\n".join(good_ax_lines) + "\n").encode("utf-8"))
        r = run_cmd([py, "-O", "-B", str(ax_checker), str(f_ok)])
        require(r.returncode == 0 and "AXIOMS_STRICT_OK:" in r.stdout, f"pos axioms failed: {r.stderr}")
        record("pos_axioms_strict_valid_53", "positive", "axioms_parser")

        ax_neg_cases = [
            ("neg_axioms_missing_thm", "\n".join(good_ax_lines[:-1]) + "\n", "Missing expected theorem"),
            ("neg_axioms_extra_thm", "\n".join(good_ax_lines + ["'CuboidChromaticCert.fake' does not depend on any axioms"]) + "\n", "Unexpected extra theorem"),
            ("neg_axioms_dup_thm", "\n".join(good_ax_lines + [good_ax_lines[0]]) + "\n", "Duplicate theorem"),
            ("neg_axioms_forbidden_axiom", "\n".join([f"'{EXPECTED_THEOREMS[0]}' depends on axioms: [propext, Lean.ofReduceBool]"] + good_ax_lines[1:]) + "\n", "Forbidden axiom"),
            ("neg_axioms_dup_axiom", "\n".join([f"'{EXPECTED_THEOREMS[0]}' depends on axioms: [propext, propext]"] + good_ax_lines[1:]) + "\n", "Duplicate axioms"),
            ("neg_axioms_empty_brackets", "\n".join([f"'{EXPECTED_THEOREMS[0]}' depends on axioms: []"] + good_ax_lines[1:]) + "\n", "Empty axiom brackets"),
            ("neg_axioms_empty_comma", "\n".join([f"'{EXPECTED_THEOREMS[0]}' depends on axioms: [propext, ]"] + good_ax_lines[1:]) + "\n", "Empty comma-separated"),
            ("neg_axioms_crlf", "\r\n".join(good_ax_lines) + "\r\n", "CR character forbidden"),
            ("neg_axioms_unicode_sep", "\u2028".join(good_ax_lines) + "\n", "Forbidden line separator"),
        ]
        for cid, content, pat in ax_neg_cases:
            fp = tmp / f"{cid}.log"
            fp.write_bytes(content.encode("utf-8"))
            require_rejected_with(run_cmd([py, "-O", "-B", str(ax_checker), str(fp)]), pat, cid)
            record(cid, "negative", "axioms_parser")

        # === 4. Kernel Declaration-Count Decomposition Controls (1 pos + 3 neg) ===
        vlean = root / "lean/verify_lean.sh"
        nd_ok = tmp / "nd_ok.log"; na_ok = tmp / "na_ok.log"; cr_ok = tmp / "cr_ok.log"
        nd_ok.write_text("NDJSON_STRUCTURAL_EXPORT_OK: unique_decls=2520, top_level=2321, ctors=105, recs=90, quots=4\n")
        na_ok.write_text("Checked 2520 declarations with no errors\n")
        cr_ok.write_text("con-ron: accepted 2321 declarations (--verified)\n")
        r = run_cmd([str(vlean), "--check-kernel-counts", str(nd_ok), str(na_ok), str(cr_ok)])
        require(r.returncode == 0 and "KERNEL_COUNT_DECOMPOSITION_OK" in r.stdout, f"pos kernel counts failed: {r.stderr}")
        record("pos_kernel_counts_decomposition", "positive", "kernel_counts")

        na_bad = tmp / "na_bad.log"; na_bad.write_text("Checked 2519 declarations with no errors\n")
        require_rejected_with(run_cmd([str(vlean), "--check-kernel-counts", str(nd_ok), str(na_bad), str(cr_ok)]),
                              "KERNEL_COUNT_MISMATCH", "neg_kernel_nanoda_mismatch")
        record("neg_kernel_nanoda_mismatch", "negative", "kernel_counts")

        cr_bad = tmp / "cr_bad.log"; cr_bad.write_text("con-ron: accepted 2320 declarations (--verified)\n")
        require_rejected_with(run_cmd([str(vlean), "--check-kernel-counts", str(nd_ok), str(na_ok), str(cr_bad)]),
                              "KERNEL_COUNT_MISMATCH", "neg_kernel_conron_mismatch")
        record("neg_kernel_conron_mismatch", "negative", "kernel_counts")

        nd_bad = tmp / "nd_bad.log"
        nd_bad.write_text("NDJSON_STRUCTURAL_EXPORT_OK: unique_decls=2520, top_level=2321, ctors=105, recs=90, quots=3\n")
        require_rejected_with(run_cmd([str(vlean), "--check-kernel-counts", str(nd_bad), str(na_ok), str(cr_ok)]),
                              "KERNEL_COUNT_DECOMPOSITION_MISMATCH", "neg_kernel_diff_mismatch")
        record("neg_kernel_diff_mismatch", "negative", "kernel_counts")

        # === 5. NDJSON Structural Export Parser Controls (1 pos + 6 neg) ===
        nd_chk = root / "verifiers/check_ndjson_export.py"
        base_nd = [
            json.dumps({"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"}, "format": {"version": "3.1.0"}, "lean": {"githash": "abc123", "version": "4.36.0"}}}),
            json.dumps({"in": 1, "str": {"pre": 0, "str": "CuboidChromaticCert"}}),
            json.dumps({"in": 2, "str": {"pre": 1, "str": "demo"}}),
            json.dumps({"in": 3, "str": {"pre": 0, "str": "propext"}}),
            json.dumps({"ie": 0, "sort": 0}),
            json.dumps({"axiom": {"isUnsafe": False, "name": 3, "levelParams": [], "type": 0}}),
            json.dumps({"thm": {"all": [2], "name": 2, "levelParams": [], "type": 0, "value": 0}}),
        ]
        nd_f = tmp / "valid.ndjson"
        nd_f.write_bytes(("\n".join(base_nd) + "\n").encode("utf-8"))
        r = run_cmd([py, "-O", "-B", str(nd_chk), str(nd_f), "CuboidChromaticCert.demo"])
        require(r.returncode == 0 and "NDJSON_STRUCTURAL_EXPORT_OK" in r.stdout, f"pos ndjson failed: {r.stderr}")
        record("pos_ndjson_valid_minimal", "positive", "ndjson_parser")

        nd_neg = [
            ("neg_ndjson_wrong_meta_version", [json.dumps({"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"}, "format": {"version": "2.0.0"}, "lean": {"githash": "abc123", "version": "4.36.0"}}})] + base_nd[1:], "3.1.0"),
            ("neg_ndjson_dup_name_id", base_nd[:2] + [json.dumps({"in": 1, "str": {"pre": 0, "str": "Dup"}})] + base_nd[2:], "Duplicate"),
            ("neg_ndjson_forbidden_axiom", base_nd[:3] + [json.dumps({"in": 3, "str": {"pre": 0, "str": "badAxiom"}})] + base_nd[4:], "Unpermitted axiom"),
            ("neg_ndjson_missing_target", base_nd[:-1], "Missing"),
            ("neg_ndjson_dot_spoof", base_nd[:1] + [json.dumps({"in": 1, "str": {"pre": 0, "str": "CuboidChromaticCert.demo"}})] + base_nd[2:], "Dotted str component spoof"),
            ("neg_ndjson_bare_cr", None, "CR"),
        ]
        for cid, lines_list, pat in nd_neg:
            fp = tmp / f"{cid}.ndjson"
            if cid == "neg_ndjson_bare_cr":
                fp.write_bytes(("\r".join(base_nd) + "\n").encode("utf-8"))
            else:
                fp.write_bytes(("\n".join(lines_list) + "\n").encode("utf-8"))
            require_rejected_with(run_cmd([py, "-O", "-B", str(nd_chk), str(fp), "CuboidChromaticCert.demo"]), pat, cid)
            record(cid, "negative", "ndjson_parser")

        # === 6. Dual Independent LRAT Proof Checker Controls (6 pos + 14 neg) ===
        lrat_o3 = tmp / "lrat_check_o3"
        r = run_cmd([cxx, "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                     str(root / "verifiers/lrat_check.cpp"), "-o", str(lrat_o3)])
        require(r.returncode == 0, f"Compile lrat_check -O3 failed: {r.stderr}")

        lrat_san = tmp / "lrat_check_san"
        r = run_cmd([cxx, "-std=c++17", "-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                     "-Wall", "-Wextra", "-Werror", str(root / "verifiers/lrat_check.cpp"), "-o", str(lrat_san)])
        require(r.returncode == 0, f"Compile lrat_check ASan failed: {r.stderr}")

        k3_cnf = tmp / "k3_2col.cnf"
        k3_lrat = tmp / "k3_2col.lrat"
        k3_cnf.write_text(
            "p cnf 6 9\n"
            "1 2 0\n3 4 0\n5 6 0\n"
            "-1 -3 0\n-2 -4 0\n"
            "-1 -5 0\n-2 -6 0\n"
            "-3 -5 0\n-4 -6 0\n",
            encoding="utf-8",
        )
        r = run_cmd([cadical, "--lrat", "--no-binary", str(k3_cnf), str(k3_lrat)])
        require(r.returncode == 20, f"CaDiCaL failed on K3 2-col: rc={r.returncode}")

        r1 = run_cmd([str(lrat_san), str(k3_cnf), str(k3_lrat)])
        require(r1.returncode == 0 and "LRAT_VERIFIED:" in r1.stdout, f"pos cpp lrat failed: {r1.stderr}")
        record("pos_lrat_cpp_asan_valid_proof", "positive", "dual_lrat")

        r2 = run_cmd([sys_lrat, str(k3_cnf), str(k3_lrat)])
        require(is_sys_lrat_verified(r2), f"pos sys lrat failed: {r2.stdout} {r2.stderr}")
        record("pos_lrat_sys_valid_proof", "positive", "dual_lrat")

        fake_not_verified = subprocess.CompletedProcess(["lrat-check"], 0, "c NOT VERIFIED\n", "")
        require(not is_sys_lrat_verified(fake_not_verified), "is_sys_lrat_verified accepted 'c NOT VERIFIED' with rc=0")
        record("neg_lrat_sys_not_verified_rc0_rejected", "negative", "dual_lrat")

        lrat_lines = k3_lrat.read_text(encoding="utf-8").splitlines()
        trunc_lrat = tmp / "k3_trunc.lrat"
        trunc_lrat.write_text("\n".join(lrat_lines[:-1]) + "\n", encoding="utf-8")
        require_rejected_with(run_cmd([str(lrat_san), str(k3_cnf), str(trunc_lrat)]), "empty clause", "neg_lrat_cpp_truncated")
        record("neg_lrat_cpp_truncated_proof", "negative", "dual_lrat")
        require_rejected_with(run_cmd([sys_lrat, str(k3_cnf), str(trunc_lrat)]), "not verified|empty|fail|error", "neg_lrat_sys_truncated")
        record("neg_lrat_sys_truncated_proof", "negative", "dual_lrat")

        bad_hint_lrat = tmp / "k3_bad_hint.lrat"
        bad_hint_lrat.write_text("10 0 1 0\n", encoding="utf-8")
        require_rejected_with(run_cmd([str(lrat_san), str(k3_cnf), str(bad_hint_lrat)]), "not unit|failed", "neg_lrat_cpp_bad_hint")
        record("neg_lrat_cpp_wrong_hint", "negative", "dual_lrat")
        require_rejected_with(run_cmd([sys_lrat, str(k3_cnf), str(bad_hint_lrat)]), "not verified|fail|error", "neg_lrat_sys_bad_hint")
        record("neg_lrat_sys_wrong_hint", "negative", "dual_lrat")

        del_ref_lrat = tmp / "k3_del_ref.lrat"
        del_ref_lrat.write_text("9 d 1 0\n10 0 1 2 0\n", encoding="utf-8")
        require_rejected_with(run_cmd([str(lrat_san), str(k3_cnf), str(del_ref_lrat)]), "not active", "neg_lrat_cpp_del_ref")
        record("neg_lrat_cpp_deleted_clause_hint", "negative", "dual_lrat")
        require_rejected_with(run_cmd([sys_lrat, str(k3_cnf), str(del_ref_lrat)]), "not verified|fail|error|deleted|unknown", "neg_lrat_sys_del_ref")
        record("neg_lrat_sys_deleted_clause_hint", "negative", "dual_lrat")

        # Positive RAT control: genuine non-RUP RAT step verified by both checkers
        rat_ok_cnf = tmp / "rat_valid.cnf"
        rat_ok_lrat = tmp / "rat_valid.lrat"
        rat_ok_cnf.write_text(
            "p cnf 3 5\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n-3 2 0\n",
            encoding="utf-8",
        )
        rat_ok_lrat.write_text(
            "6 3 0 -5 1 2 0\n7 2 0 1 2 0\n8 0 7 3 4 0\n",
            encoding="utf-8",
        )
        r1 = run_cmd([str(lrat_san), str(rat_ok_cnf), str(rat_ok_lrat)])
        require(r1.returncode == 0 and "LRAT_VERIFIED:" in r1.stdout, f"pos cpp RAT failed: {r1.stderr}")
        record("pos_lrat_cpp_asan_valid_rat_proof", "positive", "dual_lrat")

        r2 = run_cmd([sys_lrat, str(rat_ok_cnf), str(rat_ok_lrat)])
        require(is_sys_lrat_verified(r2), f"pos sys RAT failed: {r2.stdout} {r2.stderr}")
        record("pos_lrat_sys_valid_rat_proof", "positive", "dual_lrat")

        # Mandatory negative RAT control: satisfiable 2-var 3-clause RAT omission exploit
        rat_exp_cnf = tmp / "rat_exploit.cnf"
        rat_exp_lrat = tmp / "rat_exploit.lrat"
        rat_exp_cnf.write_text(
            "p cnf 2 3\n-1 0\n-1 2 0\n2 0\n",
            encoding="utf-8",
        )
        rat_exp_lrat.write_text(
            "4 1 0 -2 3 0\n5 0 4 1 0\n",
            encoding="utf-8",
        )
        require_rejected_with(run_cmd([str(lrat_o3), str(rat_exp_cnf), str(rat_exp_lrat)]),
                              "omitted active clause", "neg_lrat_cpp_o3_rat_exploit")
        record("neg_lrat_cpp_o3_rat_omitted_clause_exploit", "negative", "dual_lrat")
        require_rejected_with(run_cmd([str(lrat_san), str(rat_exp_cnf), str(rat_exp_lrat)]),
                              "omitted active clause", "neg_lrat_cpp_asan_rat_exploit")
        record("neg_lrat_cpp_asan_rat_omitted_clause_exploit", "negative", "dual_lrat")
        require_rejected_with(run_cmd([sys_lrat, str(rat_exp_cnf), str(rat_exp_lrat)]),
                              "not verified|fail|error", "neg_lrat_sys_rat_exploit")
        record("neg_lrat_sys_rat_omitted_clause_exploit", "negative", "dual_lrat")

        # Positive empty-hint RAT control: fresh-variable clause with no active -pivot clauses
        rat_fresh_cnf = tmp / "rat_fresh.cnf"
        rat_fresh_lrat = tmp / "rat_fresh.lrat"
        rat_fresh_cnf.write_text(
            "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n",
            encoding="utf-8",
        )
        rat_fresh_lrat.write_text(
            "5 3 0 0\n6 2 0 1 2 0\n7 0 6 3 4 0\n",
            encoding="utf-8",
        )
        r1 = run_cmd([str(lrat_san), str(rat_fresh_cnf), str(rat_fresh_lrat)])
        require(r1.returncode == 0 and "LRAT_VERIFIED:" in r1.stdout, f"pos cpp fresh-var empty-hint RAT failed: {r1.stderr}")
        record("pos_lrat_cpp_asan_empty_hint_rat_fresh_var", "positive", "dual_lrat")

        r2 = run_cmd([sys_lrat, str(rat_fresh_cnf), str(rat_fresh_lrat)])
        require(is_sys_lrat_verified(r2), f"pos sys fresh-var empty-hint RAT failed: {r2.stdout} {r2.stderr}")
        record("pos_lrat_sys_empty_hint_rat_fresh_var", "positive", "dual_lrat")

        # Negative LRAT controls: INT64_MIN hint overflow & oversized num_vars safety cap
        int64min_cnf = tmp / "int64min.cnf"
        int64min_lrat = tmp / "int64min.lrat"
        int64min_cnf.write_text("p cnf 1 1\n1 0\n", encoding="utf-8")
        int64min_lrat.write_text("2 -1 0 -9223372036854775808 0\n", encoding="utf-8")
        res_i64_o3 = run_cmd([str(lrat_o3), str(int64min_cnf), str(int64min_lrat)])
        require(res_i64_o3.returncode == 1, f"neg_lrat_cpp_o3_int64_min_hint expected rc=1, got {res_i64_o3.returncode}")
        require_rejected_with(res_i64_o3, "hint integer overflow", "neg_lrat_cpp_o3_int64_min_hint")
        record("neg_lrat_cpp_o3_int64_min_hint", "negative", "dual_lrat")

        res_i64_san = run_cmd([str(lrat_san), str(int64min_cnf), str(int64min_lrat)])
        require(res_i64_san.returncode == 1, f"neg_lrat_cpp_asan_int64_min_hint expected clean rc=1, got {res_i64_san.returncode}")
        require_rejected_with(res_i64_san, "hint integer overflow", "neg_lrat_cpp_asan_int64_min_hint")
        record("neg_lrat_cpp_asan_int64_min_hint", "negative", "dual_lrat")

        huge_cnf = tmp / "huge_vars.cnf"
        huge_lrat = tmp / "huge_vars.lrat"
        huge_cnf.write_text("p cnf 999999999999 0\n", encoding="utf-8")
        huge_lrat.write_text("1 0 0\n", encoding="utf-8")
        res_hv_o3 = run_cmd([str(lrat_o3), str(huge_cnf), str(huge_lrat)])
        require(res_hv_o3.returncode == 1, f"neg_lrat_cpp_o3_huge_num_vars expected rc=1, got {res_hv_o3.returncode}")
        require_rejected_with(res_hv_o3, "num_vars exceeds safety bound", "neg_lrat_cpp_o3_huge_num_vars")
        record("neg_lrat_cpp_o3_huge_num_vars", "negative", "dual_lrat")

        res_hv_san = run_cmd([str(lrat_san), str(huge_cnf), str(huge_lrat)])
        require(res_hv_san.returncode == 1, f"neg_lrat_cpp_asan_huge_num_vars expected clean rc=1, got {res_hv_san.returncode}")
        require_rejected_with(res_hv_san, "num_vars exceeds safety bound", "neg_lrat_cpp_asan_huge_num_vars")
        record("neg_lrat_cpp_asan_huge_num_vars", "negative", "dual_lrat")

        # === 7. Dual Verifier Adversarial Controls (C++17 ASan/UBSan + Python stdlib) ===
        vc_san = tmp / "verify_cuboids_san"
        r = run_cmd([cxx, "-std=c++17", "-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                     "-Wall", "-Wextra", "-Werror", str(root / "verifiers/verify_cuboids_cpp.cpp"), "-o", str(vc_san)])
        require(r.returncode == 0, f"Compile verify_cuboids_cpp ASan failed: {r.stderr}")

        py_ver = root / "verifiers/verify_cuboids_python.py"
        data_dir = root / "data"

        r = run_cmd([str(vc_san), "--data-dir", str(data_dir), "--out-json", str(tmp / "vc_pos.json")])
        require(r.returncode == 0 and r.stderr == "", f"pos cpp verifier failed: {r.stderr}")
        record("pos_cpp_asan_clean_verify", "positive", "dual_verifiers")

        r = run_cmd([py, "-O", "-B", str(py_ver), "--data-dir", str(data_dir), "--out-json", str(tmp / "py_pos.json")])
        require(r.returncode == 0 and r.stderr == "", f"pos py verifier failed: {r.stderr}")
        record("pos_python_o_clean_verify", "positive", "dual_verifiers")

        tamper_cases = [
            ("overlap_box", "INTERIOR_OVERLAP"),
            ("wrong_dims", "ILLEGAL_DIMENSIONS"),
            ("rotate_mode1", "ILLEGAL_DIMENSIONS"),
            ("bad_6color", "INVALID_6_COLORING"),
            ("bad_color_range", "COLOR_OUT_OF_RANGE"),
            ("bad_clique", "INVALID_CLIQUE"),
            ("corrupt_2adic", "ANALYTICAL_COLORING_FAIL"),
            ("corrupt_fcc3", "FCC3_FAIL"),
            ("bogus_directive", "UNKNOWN_TAMPER"),
        ]
        for tname, pat in tamper_cases:
            require_rejected_with(
                run_cmd([str(vc_san), "--data-dir", str(data_dir), "--tamper", tname]),
                pat, f"neg_cpp_{tname}",
            )
            record(f"neg_cpp_asan_{tname}", "negative", "dual_verifiers")

            require_rejected_with(
                run_cmd([py, "-O", "-B", str(py_ver), "--data-dir", str(data_dir), "--tamper", tname]),
                pat, f"neg_py_{tname}",
            )
            record(f"neg_python_{tname}", "negative", "dual_verifiers")

        require_rejected_with(
            run_cmd([str(vc_san), "--data-dir", str(data_dir), "--tamper", "corrupt_critical_model"]),
            "CRITICALITY_MODEL_CONFLICT", "neg_cpp_corrupt_critical_model",
        )
        record("neg_cpp_asan_corrupt_criticality_5color", "negative", "dual_verifiers")

        require_rejected_with(
            run_cmd([py, "-O", "-B", str(py_ver), "--data-dir", str(data_dir),
                     "--run-sat", "--cadical", cadical, "--cpp-lrat", str(lrat_san), "--sys-lrat", sys_lrat,
                     "--tamper", "corrupt_critical_model"]),
            "CRITICALITY_MODEL_CONFLICT", "neg_py_corrupt_critical_model",
        )
        record("neg_python_corrupt_criticality_5color", "negative", "dual_verifiers")

        # Negative m9 control: checked __int128 dimension subtraction overflow rejection under ASan/UBSan
        ovf_dir = tmp / "ovf_data"
        ovf_dir.mkdir()
        (ovf_dir / "witness_4_2_1_m1_142.txt").write_text("-9223372036854775800 9223372036854775800 0 2 0 1 1\n", encoding="utf-8")
        (ovf_dir / "witness_3_3_1_m1_119.txt").write_text("0 3 0 3 0 1 1\n", encoding="utf-8")
        res_ovf = run_cmd([str(vc_san), "--data-dir", str(ovf_dir)])
        require(res_ovf.returncode == 1, f"neg_cpp_asan_dimension_overflow expected clean rc=1, got {res_ovf.returncode}")
        require_rejected_with(res_ovf, "DIMENSION_OVERFLOW", "neg_cpp_asan_dimension_overflow")
        record("neg_cpp_asan_dimension_overflow_rejected", "negative", "dual_verifiers")

        # Negative m6 control: mutated Lean WitnessAndCNF.lean coordinate rejected by Lean-vs-data sync check
        lean_wit_orig = (root / "lean/CuboidChromaticCert/WitnessAndCNF.lean").read_text(encoding="utf-8")
        require("⟨12, 6, 2, 0⟩" in lean_wit_orig, "Expected first witness421 record in WitnessAndCNF.lean")
        lean_wit_bad = tmp / "WitnessAndCNF_bad.lean"
        lean_wit_bad.write_text(lean_wit_orig.replace("⟨12, 6, 2, 0⟩", "⟨13, 6, 2, 0⟩", 1), encoding="utf-8")
        require_rejected_with(
            run_cmd([py, "-O", "-B", str(py_ver), "--data-dir", str(data_dir),
                     "--lean-witness-file", str(lean_wit_bad)]),
            "LEAN_DATA_WITNESS_MISMATCH",
            "neg_python_lean_witness_coord_tamper",
        )
        record("neg_python_lean_witness_coord_tamper", "negative", "dual_verifiers")

        verify_all = root / "verify_all.sh"
        py_archived_rec = root / "receipts/verifiers/python_summary.json"
        r_rec_ok = run_cmd([str(verify_all), "--check-receipts-only", str(tmp / "vc_pos.json"), str(py_archived_rec)])
        require(
            r_rec_ok.returncode == 0 and "LAYER2B_CROSS_VERIFIER_SHA256_DUAL_LRAT_261_CRITICALITY: PASS" in r_rec_ok.stdout,
            f"pos verify_all --check-receipts-only failed: {r_rec_ok.stderr}",
        )
        record("pos_verify_all_receipts_check", "positive", "dual_verifiers")

        good_rec = (root / "receipts/verifiers/cpp17_summary.json").read_bytes()
        bad_rec_path = tmp / "bad_cpp17_summary.json"
        bad_rec_path.write_bytes(good_rec.replace(b"672", b"671", 1))
        require_rejected_with(
            run_cmd([str(verify_all), "--check-receipts-only", str(bad_rec_path), str(py_archived_rec)]),
            "RECEIPT_MISMATCH",
            "neg_tampered_archived_receipt_rejected",
        )
        record("neg_tampered_archived_receipt_rejected", "negative", "dual_verifiers")

        # === 8. Manifest Security Controls (17 controls: 3 pos + 14 neg) ===

        def build_valid_manifest_dir(dest: pathlib.Path) -> pathlib.Path:
            (dest / "sub").mkdir(parents=True)
            (dest / "alpha.txt").write_bytes(b"alpha\n")
            (dest / "sub" / "beta.txt").write_bytes(b"beta\n")
            entries = []
            for rel in sorted(["alpha.txt", "sub/beta.txt"]):
                entries.append(f"{sha256_bytes((dest / rel).read_bytes())}  {rel}")
            (dest / "MANIFEST.sha256").write_bytes(("\n".join(entries) + "\n").encode("utf-8"))
            return dest

        mdir_ok = build_valid_manifest_dir(tmp / "m_ok")
        r = run_cmd([str(verify_all), "--check-manifest-only", str(mdir_ok)])
        require(r.returncode == 0 and "MANIFEST_EXACT_INVENTORY_OK" in r.stdout, f"pos manifest failed: {r.stderr}")
        record("pos_manifest_valid_fixture", "positive", "manifest_fixture")

        d = build_valid_manifest_dir(tmp / "m_missing"); (d / "alpha.txt").unlink()
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "inventory mismatch", "neg_manifest_missing")
        record("neg_manifest_missing_file", "negative", "manifest_fixture")

        d = build_valid_manifest_dir(tmp / "m_extra"); (d / "extra.txt").write_bytes(b"x\n")
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "inventory mismatch", "neg_manifest_extra")
        record("neg_manifest_extra_unlisted_file", "negative", "manifest_fixture")

        d = build_valid_manifest_dir(tmp / "m_corrupt"); (d / "alpha.txt").write_bytes(b"corrupted\n")
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "SHA-256 verification FAILED", "neg_manifest_corrupt")
        record("neg_manifest_corrupted_file", "negative", "manifest_fixture")

        d = build_valid_manifest_dir(tmp / "m_crlf")
        (d / "MANIFEST.sha256").write_bytes((d / "MANIFEST.sha256").read_bytes().replace(b"\n", b"\r\n"))
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "Non-LF CR", "neg_manifest_crlf")
        record("neg_manifest_crlf", "negative", "manifest_fixture")

        d = build_valid_manifest_dir(tmp / "m_unsorted")
        lines_m = (d / "MANIFEST.sha256").read_text(encoding="utf-8").splitlines()
        (d / "MANIFEST.sha256").write_bytes(("\n".join(reversed(lines_m)) + "\n").encode("utf-8"))
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "canonically sorted", "neg_manifest_unsorted")
        record("neg_manifest_unsorted", "negative", "manifest_fixture")

        d = build_valid_manifest_dir(tmp / "m_sym"); os.symlink(d / "alpha.txt", d / "link.txt")
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "Forbidden symlink", "neg_manifest_symlink")
        record("neg_manifest_symlink_file", "negative", "manifest_fixture")

        d = build_valid_manifest_dir(tmp / "m_fifo"); os.mkfifo(d / "pipe.fifo")
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "non-regular file", "neg_manifest_fifo")
        record("neg_manifest_fifo_named_pipe", "negative", "manifest_fixture")

        d = build_valid_manifest_dir(tmp / "m_emptydir"); (d / "empty_sub").mkdir()
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "Unexpected empty", "neg_manifest_empty_dir")
        record("neg_manifest_unexpected_empty_dir", "negative", "manifest_fixture")

        d = build_valid_manifest_dir(tmp / "m_ww"); os.chmod(d / "alpha.txt", 0o666)
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "Unsafe world-writable", "neg_manifest_ww")
        record("neg_manifest_world_writable_mode", "negative", "manifest_fixture")

        d = build_valid_manifest_dir(tmp / "m_nested")
        (d / "sub" / "extra.sha256").write_bytes(b"x\n")
        entries = [f"{sha256_bytes((d / rel).read_bytes())}  {rel}" for rel in sorted(["alpha.txt", "sub/beta.txt", "sub/extra.sha256"])]
        (d / "MANIFEST.sha256").write_bytes(("\n".join(entries) + "\n").encode("utf-8"))
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "nested SHA/manifest", "neg_manifest_nested")
        record("neg_manifest_nested_manifest", "negative", "manifest_fixture")

        def build_sized_dir(dest: pathlib.Path, target_total: int) -> pathlib.Path:
            dest.mkdir(parents=True)
            dummy_line = "0" * 64 + "  payload.bin\n"
            p_len = target_total - len(dummy_line.encode("utf-8"))
            (dest / "payload.bin").write_bytes(b"A" * p_len)
            dig = sha256_bytes((dest / "payload.bin").read_bytes())
            (dest / "MANIFEST.sha256").write_bytes(f"{dig}  payload.bin\n".encode("utf-8"))
            return dest

        d_999 = build_sized_dir(tmp / "m_9999999", 9_999_999)
        r = run_cmd([str(verify_all), "--check-manifest-only", str(d_999)])
        require(r.returncode == 0 and "9999999 bytes" in r.stdout, f"9,999,999-byte manifest failed: {r.stderr}")
        record("pos_manifest_size_limit_9999999_bytes", "positive", "manifest_fixture")

        d_10m = build_sized_dir(tmp / "m_10000000", 10_000_000)
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d_10m)]), "10,000,000-byte limit", "neg_manifest_10m")
        record("neg_manifest_size_limit_10000000_bytes", "negative", "manifest_fixture")

        good_anchor = sha256_bytes((mdir_ok / "MANIFEST.sha256").read_bytes())
        r = run_cmd([str(verify_all), "--check-manifest-only", str(mdir_ok)],
                    env=clean_env_without_anchor({"EXPECTED_MANIFEST_SHA256": good_anchor}))
        require(r.returncode == 0 and "anchored=yes" in r.stdout, f"Valid anchor failed: {r.stderr}")
        record("pos_manifest_valid_anchor", "positive", "manifest_fixture")

        require_rejected_with(
            run_cmd([str(verify_all), "--check-manifest-only", str(mdir_ok)],
                    env=clean_env_without_anchor({"EXPECTED_MANIFEST_SHA256": ""})),
            "Malformed EXPECTED_MANIFEST_SHA256", "neg_manifest_blank_anchor",
        )
        record("neg_manifest_blank_anchor", "negative", "manifest_fixture")

        require_rejected_with(
            run_cmd([str(verify_all), "--check-manifest-only", str(mdir_ok)],
                    env=clean_env_without_anchor({"EXPECTED_MANIFEST_SHA256": "not-hex"})),
            "Malformed EXPECTED_MANIFEST_SHA256", "neg_manifest_malformed_anchor",
        )
        record("neg_manifest_malformed_anchor", "negative", "manifest_fixture")

        wrong_anchor = ("0" if good_anchor[0] != "0" else "1") + good_anchor[1:]
        require_rejected_with(
            run_cmd([str(verify_all), "--check-manifest-only", str(mdir_ok)],
                    env=clean_env_without_anchor({"EXPECTED_MANIFEST_SHA256": wrong_anchor})),
            "anchor mismatch", "neg_manifest_wrong_anchor",
        )
        record("neg_manifest_wrong_anchor", "negative", "manifest_fixture")

    pos_n = sum(1 for c in controls if c["kind"] == "positive")
    neg_n = sum(1 for c in controls if c["kind"] == "negative")
    summary = {
        "total_controls": len(controls),
        "positive_controls": pos_n,
        "negative_controls": neg_n,
        "all_passed": True,
        "controls": controls,
    }
    if args.out_json:
        pathlib.Path(args.out_json).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"TAMPER_SUITE_PASS: {len(controls)}/{len(controls)} controls passed ({pos_n} positive, {neg_n} negative)")


if __name__ == "__main__":
    main()
