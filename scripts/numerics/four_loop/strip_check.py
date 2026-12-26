#!/usr/bin/env python3
"""Produce lower-grade representatives and exact incidence witnesses.

Every grade-seven target is an actual entry of the charge list. The
thirteen other targets are written explicitly. Lean checks the keys,
the level of every removed vertex and the grouped coefficients.
"""
import argparse
import csv
import io
import math
import re
from collections import defaultdict
from pathlib import Path

import row_check
import probe_check
import source_check
from catalogue import ROOT, DEGREE, decode


def header(modules):
    return (row_check.header(modules).replace("row_check.py", "strip_check.py")
            .replace("Campaign.Ledger", "Campaign.Charge")
            .replace("maxHeartbeats 2500000", "maxHeartbeats 8000000")
            .replace("maxRecDepth 8192", "maxRecDepth 24000")
            + 'open VertexReduction Source\n\n')


FOOTER = row_check.FOOTER.replace("Campaign.Ledger", "Campaign.Charge")


def inventory():
    gamma = {r['signature']: r['id'] for r in source_check.read()
             if r['source'] == 'Gamma' and r['status'] == 'input'}
    rows = defaultdict(list)
    requests = defaultdict(list)
    for n, group, seq in probe_check.ordered_rows():
        if group == 'cancel':
            continue
        for r, real in seq:
            sign = r['signature']
            vertices = sign.split('|')
            tags = tuple(int(vertices[i].split(':')[0][1:]) for i in real if vertices[i][0] == 'G')
            if not tags:
                continue
            base = re.sub('G[0-9]+', 'A', sign)
            rows[base].append((r, tags))
            requests[n].append((base, tags))
    assert len(rows) == 156 and sum(map(len, rows.values())) == 969
    keys = sorted(rows, key=lambda s: row_check.number(decode(s).key()))
    slots = {s: i for i, s in enumerate(keys)}
    entries, uses = [], []
    for s in keys:
        ix = slots[s]
        g = decode(s)
        k = sum(DEGREE[i] for i in g.kind)
        loops = g.check(k)
        a = g.kind.count('A')
        plan = {7: [(0,)]*a, 5: [(1,)]*a+[(0, 0)]*math.comb(a, 2),
                3: [(2,)]*3+[(0, 1)]*3+[(1, 0)]*3+[(0, 0, 0)],
                1: [(3,)]}
        assert sorted(plan[k]) == sorted(t for r, t in rows[s])
        assert (k == 7) == (s in gamma)
        tag = f'R{ix:03d}'
        groups = sorted(set(r['group'] for r, _ in rows[s]))
        signs = {r['fermion_sign'] for r, _ in rows[s]}
        assert len(signs) == 1
        entries.append(dict(id=tag, index=ix, grade=k, vertices=len(g.kind), gauges=a,
                            loops=loops, fermion_sign=signs.pop(), source=gamma.get(s, ''),
                            uses=len(rows[s]), groups=','.join(groups), signature=s))
        for r, levels in rows[s]:
            assert int(r['loops']) == loops
            uses.append(dict(id=r['id'], group=r['group'], core=tag, grade=k,
                             source=gamma.get(s, ''), levels=','.join(map(str, levels))))
    return entries, sorted(uses, key=lambda r: r['id']), {
        n: [(slots[s], t) for s, t in qs] for n, qs in requests.items()}


def tsv(rows):
    s = io.StringIO()
    w = csv.DictWriter(s, fieldnames=rows[0].keys(), delimiter='\t', lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
    return s.getvalue()


def cores(entries):
    out = header('StripRows SourceGamma')
    out += '''def ofSource {n : ℕ} (s : Source.Entry 1 1 7 n) : Core :=
  ⟨n,⟨s.kinds,s.rep,s.grad⟩,s.irreducible⟩

'''
    items = []
    for r in entries:
        tag = r['id']
        if r['source']:
            items.append('ofSource item'+r['source'])
        else:
            data = dict(r, group='Lower vertex', recipe='grade '+str(r['grade']))
            out += row_check.graph_literal(data, decode(r['signature']), source='cores.tsv')
            items.append(f'⟨{r["vertices"]},⟨k{tag},graph{tag},grade{tag}⟩,onePI{tag}⟩')
    out += 'def basis : List Core :=\n  '+row_check.listing(items, 1)+'\n\n'
    out += '''def basisAt (i : ℕ) : Core := basis[i]?.getD (ofSource itemG001)

def ids := List.range 156

theorem read : ids.map basisAt = basis := by
  have he : ids = List.range basis.length := by decide +kernel
  rw [he]
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp [basisAt,hj]

theorem distinct : (basis.map Core.key).Nodup := by
  have h : ((basis.map Core.key).map number).IsChain (· < ·) := by decide +kernel
  exact List.Nodup.of_map _ h.pairwise.nodup

theorem sizes :
    basis.length = 156 ∧
    (basis.filter fun r => r.grade == 7).length = 143 ∧
    (basis.filter fun r => r.grade == 5).length = 11 ∧
    (basis.filter fun r => r.grade == 3).length = 1 ∧
    (basis.filter fun r => r.grade == 1).length = 1 ∧
    (∀ r ∈ basis, marked r.row = false) := by decide +kernel

'''
    return out + FOOTER


def traces(requests):
    imports = []
    for n in range(8):
        name = 'StripCheck' + str(n)
        imports.append(name)
        items = ['('+str(i)+',['+','.join(map(str, t))+'])' for i, t in requests.get(n, [])]
        out = header('StripCores RosterLive')
        out += 'def requests' + str(n) + ' : List Request :=\n  ' + (
            row_check.listing(items, 5) if items else '[]') + '\n\n'
        out += f'''theorem verified{n} :
    ((survivors Ledger.roster {n}).filter marked).map identify =
      requests{n}.map (ref basisAt) := by decide +kernel

'''
        yield name, out + FOOTER
    out = header(imports)
    out += 'def requests : ℕ → List Request\n'
    out += ''.join(f'  | {i} => requests{i}\n' for i in range(8))
    out += '''  | _ => []

theorem large (n : ℕ) (le : 8 ≤ n) (lt : n < 10) :
    ((survivors Ledger.roster n).filter marked).map identify = [] := by
  have h : (survivors Ledger.roster n).filter marked = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr hm
    obtain ⟨i,hi⟩ := (marked_iff r).mp hm
    have hp := space r.grad hi
    rw [(surviving Ledger.roster lt hr).1.2] at hp
    omega
  rw [h,List.map_nil]

theorem verified : ∀ n, n < 10 →
    ((survivors Ledger.roster n).filter marked).map identify =
      (requests n).map (ref basisAt)
'''
    out += ''.join(f'  | {i} => fun _ => verified{i}\n' for i in range(8))
    out += '''  | 8 => large 8 (by decide)
  | 9 => large 9 (by decide)
  | _+10 => by omega

'''
    yield 'StripAll', out + FOOTER



def fresh_tickets(uses):
    data = {r['id']: r for r in uses}
    traces = defaultdict(list)
    weights = defaultdict(lambda: defaultdict(lambda: defaultdict(int)))
    for n, branch, seq in probe_check.ordered_rows():
        if branch != 'other':
            continue
        for r, _ in seq:
            if r['id'] not in data:
                continue
            s = data[r['id']]
            j = row_check.group_code(s['group'])
            i = int(s['core'][1:])
            labels = s['levels']
            assert n < 8 and labels in ('0', '1', '0,0')
            traces[n].append(f'(.{j},{i},[{labels}])')
            weights[j][i][labels] += 1
    assert sum(map(len, traces.values())) == 359
    assert sum(map(len, weights.values())) == 94
    out = header('StripTickets')
    out += 'def tickets : ℕ → List Ticket\n'
    for n in sorted(traces):
        out += f'  | {n} =>\n    '+row_check.listing(traces[n], 4).replace('\n','\n  ')+'\n'
    out += '''  | _ => []

theorem tracked_all : ∀ n, n < 10 → Tracks n (tickets n)
'''
    out += ''.join(f'  | {n} => fun _ => by decide +kernel\n' for n in range(8))
    out += '''  | 8 => tracks_large 8 (by decide)
  | 9 => tracks_large 9 (by decide)
  | _+10 => by omega

'''
    yield 'StripAssigned', out + FOOTER
    out = header('StripBill')
    out += 'def accounts : Job → List Bill\n'
    for j in sorted(weights):
        items = [f'⟨{i},{w["0"]},{w["1"]},{w["0,0"]}⟩' for i,w in sorted(weights[j].items())]
        out += f'  | .{j} =>\n    '+row_check.listing(items, 5).replace('\n','\n  ')+'\n'
    out += '''  | _ => []

theorem balanced (j : Job) : (claims j).Perm ((accounts j).flatMap Bill.tasks) := by
  have he : sort 18 (claims j) = sort 18 ((accounts j).flatMap Bill.tasks) := by
    cases j <;> decide +kernel
  exact (sorted _ 18).symm.trans (he.symm ▸ sorted _ _)

def shared := (fresh.flatMap (fun j => (accounts j).map Bill.index)).dedup

theorem totals :
    (fresh.map fun j => ((accounts j).flatMap Bill.tasks).length) =
      [0,19,55,0,27,216,0,24,18,0] ∧
    (fresh.map fun j => (accounts j).length) = [0,6,22,0,9,45,0,6,6,0] ∧
    (∀ j ∈ fresh, ((accounts j).map Bill.index).Nodup) ∧
    (∀ i ∈ shared, i ∈ ids) ∧ shared.length = 67 ∧
    (shared.filter fun i => (basisAt i).grade == 7).length = 64 ∧
    (shared.filter fun i => (basisAt i).grade != 7).Perm [4,8,13] := by decide +kernel

'''
    yield 'StripAccounts', out + FOOTER



def regraded(entries):
    """Call the same lower diagrams with shifted level-zero photon/fermion data."""
    basis = {r['signature']: r for r in entries}
    uses = []
    stream = defaultdict(list)
    for n, branch, seq in probe_check.ordered_rows():
        if branch != 'other':
            continue
        for r, _ in seq:
            s = r['signature']
            if 'G' in s or not re.search('[DF][1-9]', s):
                continue
            base = basis[re.sub('([DF])[0-9]+', r'\g<1>0', s)]
            levels = {}
            for kind in ['F', 'D']:
                ls = set(int(x) for x in re.findall(kind+'([0-9]+)', s))
                assert len(ls) <= 1
                levels[kind] = ls.pop() if ls else 0
            f, d = levels['F'], levels['D']
            assert n < 7 and int(r['fermion_sign']) == int(base['fermion_sign'])
            uses.append(dict(id=r['id'], group=r['group'], core=base['id'], grade=base['grade'],
                             source=base['source'], fermion=f, photon=d))
            stream[n, row_check.group_code(r['group'])].append(f'⟨{base["index"]},⟨{f},{d}⟩⟩')
    assert len(uses) == 38 and len({u['core'] for u in uses}) == 34
    out = header('RegradeSplit')
    out += 'def changes : ℕ → Job → List Reuse\n'
    for (n,j), a in sorted(stream.items()):
        out += f'  | {n}, .{j} =>\n    '+row_check.listing(a,5).replace('\n','\n  ')+'\n'
    out += '''  | _, _ => []

theorem compares : ∀ n, checks n (changes n)
'''
    out += ''.join(f'  | {n} => by intro j; cases j <;> decide +kernel\n' for n in range(7))
    out += '''  | _+7 => by intro j; rw [borrowed_nil _ (by omega)]; rfl

def calls (j : Job) := (List.range 10).flatMap fun n => changes n j

theorem valid_calls (j : Job) : ∀ u ∈ calls j, u.Valid := by cases j <;> decide +kernel

theorem distribution :
    (fresh.map fun j => (calls j).length) = [0,4,28,0,0,6,0,0,0,0] ∧
    ((fresh.flatMap calls).map Reuse.index).dedup.length = 34 ∧
    ((fresh.flatMap calls).filter fun u => decide (2 ≤ u.change.photon)).map Reuse.index =
      [4,8] := by decide +kernel

'''
    return sorted(uses, key=lambda r:r['id']), out + FOOTER


def generate():
    entries, uses, requests = inventory()
    yield 'cores.tsv', tsv(entries)
    yield 'charge-rows.tsv', tsv(uses)
    yield 'StripCores.lean', cores(entries)
    tests, typed = regraded(entries)
    yield 'regraded.tsv', tsv(tests)
    yield 'RegradeTable.lean', typed
    for m, data in fresh_tickets(uses):
        yield m+'.lean', data
    for m, data in traces(requests):
        yield m+'.lean', data


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--dir', type=Path, default=ROOT)
    args = ap.parse_args()
    for name, data in generate():
        path = args.dir / name
        if args.list:
            print(name)
            continue
        if args.write:
            path.write_bytes(data.encode())
        if data.encode() != path.read_bytes():
            raise SystemExit('Data mismatch in '+str(path))
        print(name, len(data.encode()), 'bytes')


if __name__ == '__main__':
    main()
