#!/usr/bin/env python3
"""Propose concrete Lean witnesses for the source and Ward parent tables.

The search upper bounds use only free fields. Here we give the independent
lower bounds by writing down a contraction, a grading and labels for each
row. Dropped terms and all order-k trees remain in scope for the census.
"""
import argparse
import csv
from collections import Counter, defaultdict
from pathlib import Path

import row_check
from catalogue import ROOT, Graph, serialize
from sources import key, validate

SHAPES = {'Sigma': (1, 0, 6), 'Pi': (0, 2, 6), 'Gamma': (1, 1, 7), 'Ward': (1, 0, 8),
          'SigmaTwo': (1, 0, 4), 'PiTwo': (0, 2, 4), 'GammaTwo': (1, 1, 5)}


def read():
    with (ROOT / 'sources.tsv').open() as f:
        yield from csv.DictReader(f, delimiter='\t')
    with (ROOT / 'parents.tsv').open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            if row['order'] == '8':
                yield dict(row, source='Ward')


def decode(r):
    nf, _, grade = SHAPES[r['source']]
    g = Graph()
    fields = [t.split(':') for t in r['signature'].split('|')]
    g.kind = [k for k, _, _ in fields]
    if nf:
        g.f[-1] = 0
    for i, (_, f, photons) in enumerate(fields):
        if f:
            g.f[i] = int(f) - 1
        if photons:
            for j, slot in enumerate(map(int, photons.split(','))):
                a = i, j
                b = (-2, 0) if slot == -1 else (slot // 2 - 1, slot % 2)
                if a not in g.p:
                    g.wire(a, b)
                assert g.p[a] == b
    kind = r['source'].removesuffix('Two') if r['source'] != 'Ward' else 'Sigma'
    sign, parity = validate(g, kind, int(r['loops']), grade // 2)
    assert sign == int(r['fermion_sign'])
    assert any(p % 2 for p in parity) == (r['status'] == 'odd')
    code = key(g, kind)
    assert serialize(code) == r['signature']
    return g, code


def stamp(r):
    # Slot 1 is unused by internal photons. Give it to exterior photon 1.
    _, code = decode(r)
    return row_check.number((k, f, tuple(1 if i == -1 else i for i in p)) for k, f, p in code)


def header(imports='SourceSheet'):
    return (row_check.header(imports)
            .replace('Campaign.Ledger', 'Campaign.Source')
            .replace('row_check.py', 'source_check.py'))


FOOTER = row_check.FOOTER.replace('Campaign.Ledger', 'Campaign.Source')


def literal(r):
    nf, na, grade = SHAPES[r['source']]
    g, _ = decode(r)
    ident = r['id']
    file = 'parents.tsv' if r['source'] == 'Ward' else 'sources.tsv'
    if r['source'].endswith('Two'):
        file = 'lower.tsv'
    text = row_check.graph_literal(dict(r, group=r['source'], recipe=r['status']),
                                   g, nf, na, file)
    return text + f'''def item{ident} : Entry {nf} {na} {grade} {len(g.kind)} where
  kinds := k{ident}
  rep := graph{ident}
  grad := grade{ident}
  serial := {int(ident[1:])}
  loops := {r["loops"]}
  sign := {r["fermion_sign"]}
  stamp := {stamp(r)}
  discard := {str(r["status"] == 'odd').lower()}
  irreducible := onePI{ident}
  degree := by decide +kernel
  grades := by decide +kernel
  counted := Orient.loops onePI{ident} (by decide) (by decide +kernel)
  actual := by decide +kernel
  computed := by decide +kernel
  parity := by decide +kernel

'''


def generate(tag, seq):
    nf, na, grade = SHAPES[tag]
    shape = f'{nf} {na} {grade}'
    prefix = 'Source' + tag
    by_size = defaultdict(list)
    for r in seq:
        by_size[int(r['vertices'])].append(r)
    assert {int(r['id'][1:]) for r in seq} == set(range(1, len(seq) + 1))
    assert len(set(map(stamp, seq))) == len(seq)
    names = []
    eqs = []
    proofs = []
    for n, rows in sorted(by_size.items()):
        parts = []
        for j, chunk in enumerate(row_check.chunks(sorted(rows, key=stamp), 36)):
            name = f'{prefix}{n}{j:02d}'
            part = f'rows{tag}{n}_{j}'
            batch = header() + ''.join(map(literal, chunk))
            items = row_check.listing(['item' + r['id'] for r in chunk])
            batch += f'def {part} : List (Entry {shape} {n}) :=\n  {items}\n\n'
            yield name, batch + FOOTER
            names.append(name)
            parts.append(part)
        eqs.append(f'  | {n} => ' + ' ++ '.join(parts))
        proofs.append(f'  | {n} => separate (by decide +kernel)')
    missing = [str(n) for n in range(grade + 1) if n not in by_size] + [f'_ + {grade+1}']
    assert max(by_size) <= grade
    eqs.append('  | _ => []')
    proofs.append('  | ' + ' | '.join(missing) + ' => by simp [rows]')
    loops = Counter(int(r['loops']) for r in seq if r['status'] != 'odd')
    odd = sum(r['status'] == 'odd' for r in seq)
    details = [f'(table.labels (fun r => !r.discard && r.loops == {i})).length = {loops[i]}'
               for i in range(grade // 2 + 1)]
    details.append(f'(table.labels (fun r => r.discard)).length = {odd}')
    details.append(f'(table.labels (fun r => !r.discard && r.loops != 0)).length = '
                   f'{sum(loops.values()) - loops[0]}')
    decl = ' ∧\n    '.join(details)
    main = header(names + ['Search' + tag + 'Total']) + f'''namespace {tag}

def rows : ∀ N, List (Entry {shape} N)
{chr(10).join(eqs)}

theorem checked : ∀ N, ((rows N).map Entry.key).Nodup
{chr(10).join(proofs)}

def table : Table {shape} := ⟨rows,checked⟩

theorem size : table.allKeys.length = {len(seq)} := by decide +kernel

theorem breakdown :
    {decl} := by decide +kernel

theorem complete : table.Complete := by
  obtain ⟨l,hl,h⟩ := Search.list_bound (by decide) Search.{tag}.count_bound
  exact table.match_bound h (hl.trans_eq size.symm)

end {tag}

'''
    yield prefix, main + FOOTER


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true', help='write generated source files')
    ap.add_argument('--dir', type=Path, default=ROOT)
    ap.add_argument('--list', action='store_true', help='print module names in order')
    ap.add_argument('--table', choices=list(SHAPES))
    args = ap.parse_args()
    rows = list(read())
    with (ROOT / 'lower.tsv').open() as f:
        rows += list(csv.DictReader(f, delimiter='\t'))
    for tag in SHAPES:
        if args.table and tag != args.table:
            continue
        for name, data in generate(tag, [r for r in rows if r['source'] == tag]):
            path = args.dir / (name + '.lean')
            if args.list:
                print(name)
                continue
            if args.write:
                path.write_bytes(data.encode())
            if data.encode() != path.read_bytes():
                raise SystemExit('Data mismatch in ' + str(path))
            print(f'{name}.lean  {len(data.encode()):>7} bytes')


if __name__ == '__main__':
    main()
