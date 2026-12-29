#!/usr/bin/env python3
"""Rebuild and check the joint target with integer polynomial arithmetic.

Run in this folder via the off wrapper, with Python 3.11+ and -B. Use --pilot
for just host 0. A host is always part of the key, implicit within its own dict.
"""
import argparse
from collections import Counter, defaultdict
from contextlib import ExitStack
from dataclasses import replace
from fractions import Fraction
from functools import lru_cache
import gzip
from itertools import groupby
from math import prod
from operator import add
from pathlib import Path

from sources import (F, T, HOSTS, SETS, check_chain, combinations, hosts, manifest,
                     plan, source, sources)

if not __debug__:
    raise SystemExit("Run with assertions enabled")

ZERO = (0,) * 7
ONE = (1,) + ZERO[1:]
ZERO_EXP = (0,) * 14
DIVISOR = {"P": 2, "C": 8, "S": 4}


def exact(n, den):
    q, r = divmod(n, den)
    return Fraction(n, den) if r else q


@lru_cache(65536)
def polynomial(fields, scale):
    """Sparse .d data, exponents of d and M, with the given row multiplier."""
    assert len(fields) == 1 + 3*int(fields[0])
    p = list(ZERO)
    for i in range(1, len(fields), 3):
        a, b, c = fields[i:i+3]
        exp = int(a)
        assert 0 <= exp <= 6 and int(b) == 0
        u, sep, v = c.partition(b"/")
        p[exp] += exact(int(u)*scale, int(v)) if sep else int(u)*scale
    return tuple(p)


def d_rows(stream, number, h, scale, count=None):
    """The scalar label is the ordered tuple of all fourteen exponents."""
    header = str(number).encode(), str(h).encode()
    for line in stream if count is None else (next(stream) for _ in range(count)):
        w = line.split()
        assert (w[0], w[1]) == header
        yield tuple(map(int, w[2:16])), polynomial(tuple(w[16:]), scale)


@lru_cache(65536)
def translate(p):
    """Horner evaluation at 4+x in Z[x]. No moduli or order cutoff."""
    r = []
    for a in reversed(p):
        r = [x + 4*y for x, y in zip([a] + r, r + [0])]
    return tuple(r)


@lru_cache(32768)
def multiply(a, b):
    c = [0] * 13
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    assert not any(c[7:]), (a, b, c)
    return tuple(c[:7])


def insert(rows, key, p):
    old = rows.get(key)
    if old is not None:
        p = tuple(map(add, old, p))
    if p == ZERO:
        rows.pop(key, None)
    else:
        rows[key] = p


def load_factors(codes):
    """ct.tr is dense in d. The 2^12 trace scale divides every input integer."""
    needed = {job.number: code for code, job in codes.items()}
    tables = {code: {} for code in codes}
    with source(F / "w/ct.tr").open("rb") as stream:
        for line in stream:
            w = list(map(int, line.split()))
            if w[0] not in needed:
                continue
            rows = tables[needed[w[0]]]
            n, p = w[15], w[16:]
            assert n == len(p) and 0 < n <= 7 and all(x % 4096 == 0 for x in p)
            key = tuple(w[1:15])
            assert key not in rows
            rows[key] = tuple(x//4096 for x in p) + (0,)*(7-n)
    assert all(tables.values())
    return tables


def counterterm(ids, codes, tables):
    """Each factor shifts all 14 exponents and multiplies the coefficient in Z[d]."""
    rows = {ZERO_EXP: ONE}
    for name in sorted(ids, key=lambda k: len(tables[k])):
        out = {}
        for offset, a in rows.items():
            for key, b in tables[name].items():
                insert(out, tuple(map(add, offset, key)), multiply(a, b))
        rows = out
    # The target is 16 times the term reading. Keep rational contributions
    # until after collecting the identical labels of a sum.
    divisor = prod(DIVISOR[codes[k].kind] for k in ids)
    return {k: tuple(exact(x*16, divisor) for x in p) for k, p in rows.items()}


def trace(h, terms, codes, tables, saved=None):
    """Sum directly in the source order. Also accumulate set 1 and the other sets."""
    joint, parts = {}, {s: {} for s in SETS}
    for term in terms:
        ids = term.registers
        if saved is not None and ids in saved:
            component = saved[ids]
        elif len(ids) == 1:
            (name,) = ids
            component = {}
            with source(F / f"traces/{name}.d").open("rb") as f:
                for k, p in d_rows(f, int(name[1:]), h, 1):
                    assert k not in component and p != ZERO
                    component[k] = p
            assert component
        else:
            component = counterterm(ids, codes, tables)
        if saved is not None:
            saved[ids] = component
        for k, p in component.items():
            if term.weight != 1:
                p = tuple(term.weight*x for x in p)
            insert(joint, k, p)
            insert(parts[term.group], k, p)
    return joint, parts


def d_index(path):
    """Locate each contiguous component/host run, without holding the file in RAM."""
    result = defaultdict(list)
    position = 0
    with source(path).open("rb") as f:
        for fields, lines in groupby(f, lambda line: line.split(None, 2)[:2]):
            number, h = map(int, fields)
            assert h in HOSTS
            start = position
            for n, line in enumerate(lines, 1):
                position += len(line)
            result[h].append((number, start, n))
        assert position == f.tell()
    return result


def independent(h, sections, weights):
    """Accumulate selected A.d components by set, using comb.all exactly."""
    parts = {s: {} for s in SETS}
    with (F / "w/A.d").open("rb") as f:
        for number, start, n in sections:
            group, scale = weights[number]
            if group not in SETS:
                continue
            f.seek(start)
            for k, p in d_rows(f, number, h, scale, n):
                insert(parts[group], k, p)
    joint = {}
    for group in parts.values():
        for k, p in group.items():
            insert(joint, k, p)
    return joint, parts


def raw_target(path, h, sections):
    rows = {}
    with path.open("rb") as f:
        for number, start, n in sections:
            assert number == 1
            f.seek(start)
            for k, p in d_rows(f, number, h, 1, n):
                assert k not in rows and p != ZERO
                rows[k] = p
    return rows


def solver_targets(path):
    """Read the actual seven columns at orders 0..6. The host is the high byte."""
    with source(path).open("rb") as f:
        rows, host = {}, 0
        for line in f:
            packed, *values = map(int, line.split())
            h = packed >> 56
            assert host <= h < 17 and len(values) == 7 and any(values)
            while host < h:
                yield rows
                rows, host = {}, host + 1
            assert packed not in rows
            rows[packed] = tuple(values)
        yield rows
        for _ in range(host + 1, 17):
            yield {}


def projection(h, rows, marks, omitted=None, name="joint"):
    """Select live rows by the Lean zero table, independently of tgte.py.

    Lean puts the first exponent in the LOW nibble. Solver text puts it in the HIGH
    nibble of the low 56 bits. Both use exponent + 6. Keep the host byte.
    """
    result, maximum = {}, 0
    for exps, p in rows.items():
        assert len(exps) == 14 and max(exps[11:]) <= 0 and p != ZERO
        key, mask = h, 0
        for i, x in enumerate(exps):
            assert -6 <= x <= 9
            key = key*16 + x+6
            if x > 0:
                mask |= 1 << i
        v = translate(p)
        assert all(isinstance(x, int) for x in v)
        maximum = max(maximum, *map(abs, v))
        mark = marks[h][mask]
        if mark:
            if omitted is not None:
                lean = (h << 56) + sum((x+6) << (4*i) for i, x in enumerate(exps))
                fields = (name, h, mask, mark, key, lean, *v)
                omitted.write(("\t".join(map(str, fields)) + "\n").encode())
        else:
            assert key not in result
            result[key] = v
    return result, maximum


def differences(h, label, left, right, log=None):
    """Compare both supports and every coefficient, including interior zeros."""
    total, first = 0, None
    def record(k, a, b):
        nonlocal total, first
        total += 1
        if first is None:
            first = (k, a, b)
        if log is not None:
            print(label, h, k, a, b, sep="\t", file=log)
    for k, a in left.items():
        b = right.get(k)
        if a != b:
            record(k, a, b)
    for k, b in right.items():
        if k not in left:
            record(k, None, b)
    if first:
        print(f"{label} host {h}, {total} differences. First (key, trace, other) {first}")
    return total


def controls(terms, saved, d, solver, marks):
    """Re-sum the entire affected host from the unchanged individual components."""
    assert terms[0].registers == ("D0424",)
    assert terms[4].registers == ("F074", "F003") and terms[4].weight == -1
    assert (terms[8].weight, terms[50].weight) == (1, 2)
    signed, swapped = terms.copy(), terms.copy()
    signed[4] = replace(terms[4], weight=1)
    swapped[8] = replace(terms[8], registers=terms[50].registers)
    swapped[50] = replace(terms[50], registers=terms[8].registers)
    for test, changed in [("omit D0424", terms[1:]), ("reverse sign at 4", signed),
                          ("exchange products 8 and 50 at fixed weights", swapped)]:
        joint, _ = trace(0, changed, {}, {}, saved)
        kept, _ = projection(0, joint, marks)
        assert differences(0, "CONTROL " + test + " (d)", joint, d)
        assert differences(0, "CONTROL " + test + " (solver)", kept, solver)


def check_host(h, terms, codes, tables, marks, expected, sections, weights,
               raw, solvers, omitted, log):
    saved = {} if h == 0 else None
    joint, parts = trace(h, terms, codes, tables, saved)
    independent_sum, groups = independent(h, sections[h], weights)
    diffs = differences(h, "16 times A", joint, independent_sum, log)
    group_sizes = {}
    for s in SETS:
        diffs += differences(h, f"16 times A set {s}", parts[s], groups[s], log)
        group_sizes[f"set{s}"] = len(parts[s])
    words = sum(len(t.registers) == 1 for t in terms)
    report = dict(words=words, products=len(terms)-words, **group_sizes)
    report["A"] = len(independent_sum)
    report["A1"] = len(groups[1])
    if h == 0:
        key = (-2, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0)
        # The first live row fixes the scale uniquely. The dictionary comparisons
        # use the very same multiplier on every row, including marked ones.
        a = Fraction(translate(independent_sum.get(key, ZERO))[0], 16)
        b = translate(joint.get(key, ZERO))[0]
        print(f"Host 0, {key}, at d=4: trace {b}, independent {a}.")
    del groups, independent_sum
    for name, rows in [("joint", joint), ("set1", parts[1])]:
        path, blocks = raw[name]
        d = raw_target(path, h, blocks[h])
        solver = next(solvers[name])
        keep, maximum = projection(h, rows, marks, omitted, name)
        diffs += differences(h, path.name, rows, d, log)
        diffs += differences(h, name + "/tgt.t", keep, solver, log)
        report.update({name+"_trace": len(rows), name+"_d": len(d),
                       name+"_marked": len(rows)-len(keep), name+"_kept": len(keep),
                       name+"_solver": len(solver)})
        if name == "joint":
            report["bits"] = maximum.bit_length()
            # The parser and product checks exclude higher coefficients.
            assert any(p[6] for p in joint.values()) and maximum < 2**23
            observed = (words, len(terms)-words, len(rows), report["bits"])
            if observed != expected:
                print(f"PLAN host {h} expected {expected}, found {observed}")
                diffs += 1
            if h == 0:
                controls(terms, saved, d, solver, marks)
    report["differences"] = diffs
    print(f"host {h:2}   trace {len(joint):6}   zero {report['joint_marked']:5}"
          f"   solver {report['joint_solver']:6}   differences {diffs}", flush=True)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pilot", action="store_true", help="test host 0, write no files")
    args = parser.parse_args()
    check_chain()
    marks, electron = hosts()
    terms, codes = sources(electron)
    expected, weights = plan(), combinations()
    tables = load_factors(codes)
    sections = d_index(F / "w/A.d")
    assert {i for lst in sections.values() for i, _, _ in lst} == weights.keys()
    raw = {name: (p, d_index(p)) for name, p in [
        ("joint", T / "w/d12456.d"), ("set1", T / "w/d1.d")]}
    solvers = {"joint": solver_targets(T / "one/tgt.t"), "set1": solver_targets(T / "set1/tgt.t")}
    reports = []
    with ExitStack() as stack:
        omitted = log = None
        if not args.pilot:
            omitted = stack.enter_context(gzip.GzipFile(
                "omitted.tsv.gz", "wb", compresslevel=3, mtime=0))
            omitted.write(b"sum\thost\tmask\tmark\tsolver_key\tlean_key\tx0\tx1\tx2\tx3\tx4\tx5\tx6\n")
            log = stack.enter_context(open("differences.tsv", "w"))
            print("comparison\thost\tkey\ttrace\tother", file=log)
        for h in [0] if args.pilot else HOSTS:
            reports.append(check_host(h, terms[h], codes, tables, marks, expected[h],
                                      sections, weights, raw, solvers, omitted, log))
    totals = Counter()
    for rec in reports:
        totals.update(rec)
    totals["bits"] = max(x["bits"] for x in reports)
    print("Totals", dict(totals))
    assert expected == plan(), "numeric columns of PLAN changed"
    if not args.pilot:
        assert all(next(it, None) is None for it in solvers.values())
        with open("counts.tsv", "w") as f:
            print("host", *totals, file=f, sep="\t")
            for h, rec in enumerate(reports):
                print(h, *rec.values(), file=f, sep="\t")
            print("all", *totals.values(), file=f, sep="\t")
        manifest([Path(p) for p in ("omitted.tsv.gz", "counts.tsv", "differences.tsv")])
    if totals["differences"]:
        raise SystemExit("DIFFERENT")
    print("Host 0 passed" if args.pilot else "EQUAL")


if __name__ == "__main__":
    main()
