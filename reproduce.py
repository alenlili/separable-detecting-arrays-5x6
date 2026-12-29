"""Reproduce certificates from this repository, using only explicit local inputs."""
from __future__ import annotations
import argparse
from collections import Counter
import csv
import gzip
import hashlib
from itertools import combinations, product
import json
import lzma
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "delivery"
WORK = ROOT / "tools/scratch"
CENSUS = ROOT / "tools/census"
UPPER = "c72bd794331a9bb137b659d543f76a9c1e46385e19148cd4dcb7b13d242920e4"
MC = "f3838d57a70ca5455a799b7a68b4450a9d66f6563ae780fb30777894fd5ede55"
MC_RAW = "fc477ab36072dbd559173a3bf31350360a6cd4088ccc80e6ce31f178bc52e5f8"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def install(path, data):
    """Never replace differing existing bytes."""
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        require(path.read_bytes() == data, f"conflicting file {path}")
    else:
        with path.open("xb") as f:
            f.write(data)


def verify_files():
    count = 0
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines():
        expected, name = line.split("  ", 1)
        require(sha((ROOT / name).read_bytes()) == expected, name)
        count += 1
    print("SHA-256 OK", count, flush=True)


def call(*args):
    subprocess.run(list(map(str, args)), cwd=ROOT, check=True)


def py(name, *args):
    call(sys.executable, "-B", SRC / name, *args)


def compile_one(name, folder, compiler):
    target = folder / (Path(name).stem + (".exe" if os.name == "nt" else ""))
    call(compiler, "-O3", "-std=c++14", "-march=native", SRC / name, "-o", target)
    return target


def quick(folder):
    checked = SRC / "upper_1086.csv"
    rebuilt = folder / "rebuilt.csv"
    py("generate_1086.py", rebuilt)
    data = rebuilt.read_bytes()
    require(sha(data) == UPPER and data == checked.read_bytes(), "upper bound bytes")
    # Independent of the seed code. Test the stronger projected multiplicity claim too.
    rows = [tuple(map(int, t)) for t in csv.reader(data.decode("ascii").splitlines())]
    require(len(set(rows)) == len(rows) == 1086, "distinct row count")
    for coords in combinations(range(5), 3):
        counts = Counter(tuple(w[i] for i in coords) for w in rows)
        for a, b, c in product(range(6), repeat=3):
            require(counts[a, b, c] == 5 + (a == b == c), (coords, a, b, c))
    for coords in combinations(range(5), 4):
        require(len({tuple(w[i] for i in coords) for w in rows}) == 1086, coords)
    py("verify.py", checked, "--rows", 1086)
    cnf = folder / "decision.cnf"
    py("exact.py", cnf)
    lengths, positive = Counter(), Counter()
    with cnf.open(encoding="ascii") as f:
        require(next(f).split() == ["p", "cnf", "14256", "211680"], "DIMACS header")
        for i, line in enumerate(f, 2):
            *clause, end = map(int, line.split())
            k = len(clause)
            require(end == 0 and len(set(clause)) == k, f"bad clause at {i}")
            require(all(1 <= abs(v) <= 14256 for v in clause), f"bad index at {i}")
            require((k == 2 and max(clause) < 0) or (k in (6, 7) and min(clause) > 0),
                    f"unexpected clause at {i}")
            lengths[k] += 1
            if k > 2:
                positive.update(clause)
    require(lengths == {2: 200880, 6: 4320, 7: 6480}, lengths)
    require(len(positive) == 14256 and set(positive.values()) == {5}, "coverage")
    print("CNF", dict(sorted(lengths.items())), "file", cnf)


def prepare():
    manifest = json.loads((ROOT / "data/census6.json").read_text(encoding="ascii"))
    all_records = lzma.decompress((ROOT / "data/census6.xz").read_bytes())
    require(sha(all_records) == manifest["sha256"] and len(all_records) == 264248 * 216,
            "bad catalogue")
    offset = 0
    for i, part in enumerate(manifest["parts"]):
        end = offset + 216 * part["count"]
        buf = all_records[offset:end]
        require(part["name"] == f"c{i}.bin" and sha(buf) == part["sha256"], part)
        install(CENSUS / part["name"], buf)
        offset = end
    require(i == 11 and offset == len(all_records), "bad partition")
    dest = CENSUS / "combined.bin"
    install(dest, all_records)
    print("local census", sha(all_records), dest, flush=True)
    return dest


def rebuild(folder, compiler):
    # Compare with recorded hashes only. Do not read the compressed snapshot.
    spec = json.loads((ROOT / "data/census6.json").read_text(encoding="ascii"))
    exe = compile_one("census6.cpp", folder, compiler)
    total = hashlib.sha256()
    for i, part in enumerate(spec["parts"]):
        out = folder / f"c{i}.bin"
        call(exe, i, i + 1, out)
        data = out.read_bytes()
        require(len(data) == part["count"] * 216 and sha(data) == part["sha256"], part)
        total.update(data)
    require(i == 11 and total.hexdigest() == spec["sha256"], "full catalogue")
    print("regenerated", total.hexdigest())


def external(path):
    gz = path.read_bytes()
    require(sha(gz) == MC, "unexpected mc666.txt.gz")
    buf = bytearray()
    with gzip.open(path, "rb") as src:
        for line in src:
            word = b"".join(line.split()[:-2])
            require(len(word) == 216, "bad record")
            buf.extend(word)
    require(sha(buf) == MC_RAW, "unexpected catalogue order")
    install(ROOT / "tools/slices/mc666.txt.gz", gz)
    install(ROOT / "tools/blocks/cubes.bin", buf)
    print("external ordering", MC_RAW)


def layers(folder, compiler):
    cubes = prepare()
    for src in ("check_plex.cpp", "check_sixteen.cpp", "check_layer_support.cpp",
                "check_layer_alternate.cpp"):
        print("checking", src, flush=True)
        exe = compile_one(src, folder, compiler)
        call(exe, *([] if src == "check_plex.cpp" else [cubes]))


def samples(folder, compiler):
    gate = SRC / "gate"
    exe = compile_one("gate/project_verify.cpp", folder, compiler)
    for name, count, probes in [("cross6.in", 121, 7), ("xcheck20.in", 20, 5)]:
        inp, cert = gate / name, gate / f"double{probes}.dat"
        require(len(inp.read_bytes().splitlines()) == count, name)
        require(len(cert.read_bytes().splitlines()) == probes, cert)
        call(exe, inp, cert)
        py("gate/project_check.py", inp, cert)
    py("gate/audit_orbits.py")
    py("sparse_frame.py", SRC / "moments_local_slices.dat", "--export", folder / "sparse.json")
    model = json.loads((folder / "sparse.json").read_text(encoding="utf8"))
    keys = ("tree", "chords", "plane_parity", "extra_pairs")
    require([len(model[k]) for k in keys] == [1079, 7561, 171, 210], "sparse export")
    py("solve/rebuild_faces.py")
    py("solve/minimum.py", "--read", SRC / "solve/minimum.dat")
    ext = compile_one("solve/extend.cpp", folder, compiler)
    py("solve/check.py", ext, folder / "three", "--only", "three")
    py("solve/audit_three.py", folder / "three")
    py("cyclic/reconstruct.py", "ranks")
    for kind, command in (("local", ["distinct.py"]), ("rank", ["reconstruct.py", "export"])):
        output = folder / (kind + ".txt")
        with output.open("xb") as f:
            script, *args = command
            subprocess.run([sys.executable, "-B", SRC / "cyclic" / script, *args],
                           cwd=ROOT, stdout=f, check=True)
        py("cyclic/audit_" + kind + ".py", output)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stage", choices=("hash", "quick", "prepare", "rebuild", "external",
                                     "layers", "samples", "cyclic"))
    p.add_argument("archive", type=Path, nargs="?", help="local mc666.txt.gz for external")
    p.add_argument("--compiler", default="g++")
    a = p.parse_args()
    if (a.stage == "external") != (a.archive is not None):
        p.error("provide a catalogue file only with external")
    require(__debug__, "keep assertions enabled")
    verify_files()
    if a.stage == "hash":
        return
    WORK.mkdir(exist_ok=True, parents=True)
    if a.stage == "external":
        external(a.archive)
    elif a.stage == "prepare":
        prepare()
    elif a.stage == "cyclic":
        py("cyclic/replay.py", "quick", WORK, "--compiler", a.compiler)
    else:
        folder = Path(tempfile.mkdtemp(prefix=a.stage + "-", dir=WORK))
        print("work", folder, flush=True)
        if a.stage == "quick":
            quick(folder)
        else:
            {"layers": layers, "samples": samples, "rebuild": rebuild}[a.stage](folder, a.compiler)
    print("PASS", a.stage)


if __name__ == "__main__":
    main()
