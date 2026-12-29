"""Read the 478 source list and check it against the term, host and trace inputs.

Paths in the manifest are relative to the directory containing this program.
Only the Python standard library is needed. No producer code is loaded.
"""
import ast
from dataclasses import dataclass
from fractions import Fraction
import hashlib
from math import comb
from pathlib import Path
import re

V = Path("..")
L = V / "joint478/.work/src/QED/FourLoop/GroupV"
K = V / "kernel/k2/hosts17/repo/QED/FourLoop/GroupV"
F = V / "fourloop"
T = V / "target"
R = V / "ideas/r2/n/o"
SETS = {1: "One", 2: "Two", 4: "Four", 5: "Five", 6: "Six"}
HOSTS = range(17)
SOURCE = V / "link/p2/pm/host/joint/sources478.tsv"
FACTORS = V / "ideas/check-count/pm/whole/read2/factors/factors.txt"
inputs = {}


def source(path):
    if path not in inputs:
        inputs[path] = path.stat()
    return path


def read(path):
    return source(path).read_text()


def manifest(outputs):
    # Separate live documentation and contextual references from the data.
    references = [K / "TargetRows.lean", K / "Relations/CertificateFiles.lean",
                  V / "traces/PRICE.md", V / "traces/labelled/PLAN.md",
                  L / "HostTarget.lean", F / "traces/FORMAT.md", F / "src/tr.cpp",
                  F / "src/latt.cpp", F / "src/qredm.cpp", F / "NOTE.md",
                  T / "tgte.py", T / "serl.cpp", T / "serw.cpp", T / "one/make.sh",
                  T / "set1/make.sh", R / "c478/flist.sh", R / "c478/mkf.py",
                  R / "c478/fun.sh", R / "prod.sh", R / "c478/comb478.cpp",
                  T / "one/Y/t80.log", T / "set1/Y/1.log"]
    for p in [Path("compare.py"), Path("sources.py"), *outputs]:
        source(p)
    for target, files in [("REFERENCES.sha256", references), ("SHA256SUMS", inputs)]:
        lines = []
        for p in sorted(files):
            st = inputs[p] if p in inputs else p.stat()
            with p.open("rb") as f:
                digest = hashlib.file_digest(f, "sha256").hexdigest()
            now = p.stat()
            assert (st.st_ino, st.st_size, st.st_mtime_ns) == (
                now.st_ino, now.st_size, now.st_mtime_ns), f"input changed: {p}"
            lines.append(f"{digest}  {p}\n")
        Path(target).write_text("".join(lines))


def sector_map(path):
    """The first two fields of a sector record describe its original host and mask."""
    it = iter(read(path).split())
    assert [int(next(it)) for _ in range(4)] == [17, 4, 14, 11]
    forms = []
    for _ in HOSTS:
        forms.append([[int(next(it)) for _ in range(14)] for _ in range(14)])
        assert [next(it) for _ in range(11)] == ["0:0"] * 4 + ["1:1"] * 7
    live = set()
    for host in it:
        m, dest, other, extra = (int(next(it)) for _ in range(4))
        pair = int(host), m
        assert pair not in live and pair[0] in HOSTS and 0 <= m < 2048 and extra >= 0
        live.add(pair)
        for _ in range((1 + extra) * 4 * 5):
            int(next(it))
    return forms, live


def hosts():
    forms, live = sector_map(T / "w/ball.map")
    assert (forms, live) == sector_map(F / "w/hosts.map")
    text = read(K / "Hosts.lean")
    for prefix in ("host", "zeros"):
        definition = "hosts" if prefix == "host" else "zeros"
        seq = re.search(rf"def {definition} : .*?:= !?\[([^\]]+)\]", text)[1]
        assert seq.replace(",", " ").split() == [f"{prefix}{i}" for i in HOSTS]
    marks, electron = [], []
    for h in HOSTS:
        # Expand each pair of vectors as a symmetric quadratic form, omitting p^2.
        block = text.split(f"def host{h} : Sec := ⟨11, 3, [", 1)[1].split("]⟩\n", 1)[0]
        rows = re.findall(r"⟨(\d+), 0, (\[[^\]]+\]), (\[[^\]]+\])⟩", block)
        assert len(rows) == 14
        indices = [(i, j) for i in range(4) for j in range(i, 4)] + [(i, 4) for i in range(4)]
        by_active = {}
        for line, (c, a, b) in enumerate(rows):
            a, b = ast.literal_eval(a), ast.literal_eval(b)
            assert len(a) == len(b) == 5
            assert a[4] * b[4] == int(c) == int(4 <= line < 11)
            assert [a[i]*b[j] + (i != j)*b[i]*a[j] for i, j in indices] == forms[h][line]
            if line < 4:
                assert a == b == [int(i == line) for i in range(5)]
            elif line < 11:
                assert a == b and set(a) <= {0, 1}
                by_active[sum(v << i for i, v in enumerate(a[:4]))] = line
        assert len(by_active) == 7
        electron.append(by_active)
        z = ast.literal_eval(re.search(rf"def zeros{h} .*?:= (\[[^\]]+\])", text)[1])
        assert 0 < len(z) < 256
        tag = []
        for m in range(2048):
            # TargetRows.zeroMark is one-based. An unmarked row has mark zero.
            k = next((i for i, (upper, _) in enumerate(z, 1) if m & upper == m), 0)
            assert bool(k) == ((h, m) not in live), (h, m, k)
            tag.append(k)
        marks.append(tag)
    print(f"All 17 host bases and 34816 sector masks agree, {len(live)} live.")
    return marks, electron


def lean_terms():
    """Resolve the literal concatenations, then preserve their order under host filtering."""
    def rhs(file, name):
        body = read(L / (file + ".lean")).split("def " + name + " :", 1)[1]
        return "".join(body.split(":=", 1)[1].split("\n\n", 1)[0].split())
    assert rhs("OtherFiveSetsValue", "otherFiveTerms") == "Word.setOneTerms++remainingTerms"
    assert rhs("RemainingSetsValue", "remainingTerms") == "++".join(
        f"Word.set{x}Terms" for s, x in SETS.items() if s != 1)
    expected = [[] for _ in HOSTS]
    for s, name in SETS.items():
        file, base = "Set" + name + "Terms", "set" + name + "Terms"
        for part in rhs(file, base).split("++"):
            literal = rhs(file, part)
            assert literal.startswith("[(") and literal.endswith(")]")
            for body in literal[2:-2].split("),("):
                host, coef, factors = body.split(",", 2)
                expected[int(host)].append((s, int(coef), factors))
    return expected


@dataclass(frozen=True)
class Job:
    number: int
    kind: str
    canonical: str
    gap: int
    j: int
    k: int
    host: int
    perm: str

    @property
    def word(self):
        return "".join(self.perm[ord(x) - 65] for x in self.canonical)

    @property
    def description(self):
        digits = list(map(int, self.word))
        if self.kind == "S":
            return f"mass {digits} j {self.j}"
        name = {"P": "pauli", "C": "charge"}[self.kind]
        return f"{name} {digits} place {self.gap+1} j {self.j} k {self.k}"

    @property
    def lean(self):
        digits = "[" + ",".join(self.word) + "]"
        if self.kind == "S":
            return f".mass{digits}{self.j}"
        value = "true" if self.kind == "P" else "false"
        return f".vertex{value}{digits}{self.gap+1}{self.j}{self.k}"


def jobs(name):
    for line in read(F / "w" / name).splitlines():
        n, kind, w, gap, j, k, h, p = line.split()
        assert len(set(p)) == len(p) == len(w)//2 and set(p) <= set("0123")
        assert all(w.count(chr(i+65)) == 2 for i in range(len(p)))
        assert (kind == "S") == (int(gap) == -1)
        yield Job(int(n), kind, w, int(gap), int(j), int(k), int(h), p)


def check_lines(job, lines, line_map):
    """Verify all unit insertions in factors.txt, including the repeated host lines."""
    w = job.word
    if job.kind == "S":
        plain = w
        count = comb(len(w)-2 + job.j, job.j)
        assert job.k == 0
    else:
        l = job.gap + 1
        plain = w[:l] + "*" + w[l:]
        count = comb(l-1 + job.j, job.j) * comb(len(w)-l-1 + job.k, job.k)
    seen = set()
    for line in lines.split("; "):
        points, ns = line.split(" = ")
        assert points not in seen and points.replace("o", "") == plain
        assert points[0].isdigit() and points[-1].isdigit()
        a, _, b = points.partition("*")
        assert (a.count("o"), b.count("o")) == (job.j, job.k)
        seen.add(points)
        active, actual = 0, []
        for point in points[:-1]:
            if point.isdigit():
                active ^= 1 << int(point)
            actual.append(line_map[active])
        assert actual == ast.literal_eval(ns)
    assert len(seen) == count
    return count


@dataclass(frozen=True)
class Term:
    group: int
    weight: int
    registers: tuple


def sources(electron):
    bare = {f"D{job.number:04}": job for job in jobs("bare.jobs")}
    runs = {}
    for s in SETS:
        for line in read(V / f"traces/pm/set{s}.lst").splitlines():
            label, info, _ = line.split()
            assert label not in runs
            runs[label] = s, *info.split(":")[:2]
    mirrors = {}
    for line in read(T / "study/mirror-orbits.tsv").splitlines()[1:]:
        d, partner, wt, _, word, gap, *_ = line.split("\t")
        assert int(wt) == 1 + (d != partner)
        mirrors[d] = int(wt), word, gap

    ct = list(jobs("ct.jobs"))
    index = {(j.host, j.description): j for j in ct}
    assert len(index) == len(ct) == len({j.number for j in ct})
    codes, sets, counts = {}, {}, {}
    for line in read(FACTORS).splitlines()[1:]:
        number, key, h, groups, name, lines = line.split(" | ")
        label = f"F{int(number):03}"
        job = index.pop((int(h), name))
        codes[label], sets[label] = job, ast.literal_eval(groups)
        counts[label] = check_lines(job, lines, electron[int(h)])
    assert not index
    expected = lean_terms()
    result = [[] for _ in HOSTS]
    words, factors = set(), set()
    weight = 0
    for line in read(SOURCE).splitlines()[1:]:
        h, place, s, typ, c, ids, literal = line.split("\t")
        h, place, s, c = map(int, (h, place, s, c))
        ids = tuple(ids.split())
        assert place == len(result[h])
        if typ == "word":
            (d,) = ids
            job = bare[d]
            assert job.kind == "P" and job.j == job.k == 0 and d not in words
            assert runs[d] == (s, job.canonical, str(job.gap))
            assert mirrors[d] == (c, job.canonical, str(job.gap))
            source(F / f"traces/{d}.d")
            words.add(d)
            weight += c
            js = [job]
        else:
            assert typ == "product" and 2 <= len(ids) <= 4
            assert all(s in sets[x] for x in ids)
            factors.update(ids)
            js = [codes[x] for x in ids]
        assert sum(j.kind == "P" for j in js) == 1
        assert all(j.host == h for j in js)
        assert sorted("".join(j.perm for j in js)) == list("0123")
        text = ",".join(j.lean for j in js)
        assert text == "".join(literal.split())
        assert expected[h][place] == (s, c, f"[{text}]"), (h, place)
        result[h].append(Term(s, c, ids))
    assert list(map(len, result)) == list(map(len, expected))
    assert words == runs.keys() and len(words) == 249 and weight == 478
    assert sum(map(len, result)) == 618 and len(factors) == 295
    print(f"618 ordered terms, 249 words of weight {weight}, 369 products, "
          f"{len(factors)} factors with {sum(counts[x] for x in factors)} lines.")
    return result, {x: codes[x] for x in factors}


def plan():
    # The notes evolve. Check the actual numeric columns before and after the run.
    text = (V / "traces/labelled/PLAN.md").read_text()
    section = text.split("## The 478 diagrams as one sum")[1]
    result = {}
    for row in section.split("| **all**")[0].splitlines():
        if re.match(r"\| \d+ \|", row):
            fields = [x.strip().replace(",", "") for x in row.split("|")[1:-1]]
            result[int(fields[0])] = tuple(int(fields[i] or 0) for i in (1, 2, 6, 7))
    assert len(result) == 17
    return result


def combinations():
    """Exact weights from the independent input to latt. Return weights at 16x scale."""
    names = read(F / "w/comb.all.names").splitlines()
    rows = read(F / "w/comb.all").splitlines()
    data = {}
    for i, (name, row) in enumerate(zip(names, rows, strict=True), 1):
        no, key = name.split(" ", 1)
        assert int(no) == i
        n, *terms = map(int, row.split())
        assert len(terms) == 3*n
        weights = {a: Fraction(b, c) for a, b, c in zip(terms[::3], terms[1::3], terms[2::3])}
        assert len(weights) == n
        data[key] = weights
    scale = {}
    for s in range(1, 7):
        group = data[f"set {s} complete"]
        for i, f in group.items():
            assert i not in scale and f == data["complete"][i]
            assert f == (Fraction(1, 16) if i == s else 1) and (i == s or i >= 11)
            scale[i] = s, int(f*16)
    assert scale.keys() == data["complete"].keys()
    assert set(scale) == set(range(1, 7)) | set(range(11, 140))
    assert sum(1 for s, _ in scale.values() if s in SETS) == 116
    for directory, shift in [("one", 17), ("set1", 14)]:
        assert list(map(int, read(T / directory / f"q{shift}.txt").split())) == [0]*shift + [1]
    return scale


def check_chain():
    """Identify the pre-elimination files. Only check forwarding of the saved residue."""
    one = read(R / "c478/one.sh")
    assert "$T/one/q17.txt - T/$1.part $T/one/tgt.t < $T/one/rows.bin" in one
    assert "$T/one/tgt.t < rows.bin" in read(R / "polesT.sh")
    assert "q14.txt Y/$c.part Y/$c.left tgt.t < rows.bin" in read(T / "set1/run.sh")
    post = read(T / "one/Y/t80.left")
    assert post == read(R / "c478/T/1.left")
    assert len(post.splitlines()) == 295
    assert all(line.startswith("0 ") for line in post.splitlines())
    assert "".join(line[2:] for line in post.splitlines(True)) == read(R / "c478/D/1/1.left")
    print("Saved 295-label output forwarded intact from t80.left via T/1.left to D/1/1.left.")
