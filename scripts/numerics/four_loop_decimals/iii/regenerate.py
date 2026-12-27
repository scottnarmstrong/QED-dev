#!/usr/bin/env python3
"""Regenerates the generated Lean files of group III that README.md lists, QED/FourLoop/SetThree/Num/,
and compares them with the repository byte for byte.

usage: regenerate.py [--work DIR] [PART ...]    (no argument: all parts; --list shows them)

The generators run in a temporary directory, or in DIR if intermediate files should be kept. They
read files of the repository and write nothing into it. The exit status is 1 if a file differs or is
missing. This is not a proof check."""
import argparse, os, pathlib, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TARGET = ROOT / 'QED/FourLoop/SetThree/Num'
SMALL = 'b0 b1 b2 g0 g2 h0 h1 j0 j1 j2'.split()
LARGE = 'a0 a1 c0 c1 d0 d1 d2 i0 i1'.split()
CHECKED = {'system'}     # reads its numbers from the files which it writes: a test, not a regeneration
GROUPS = [('a0', 6), ('a1', 4), ('c0', 8), ('c1', 5)]


def lean(folder, skip=()):
    return sorted(f'{folder}/{p.name}' for p in (TARGET / folder).glob('*.lean') if p.name not in skip)


def parts():
    """part -> (commands, files which it writes)"""
    r = {
        'exist': ([['exist.py']], [f'Exist{f}.lean' for f in 'ABCDGHIJ'] + ['ExistCt.lean', 'Ct/Exist.lean']),
        'families': ([['families.py']], [f'Family{f}.lean' for f in 'ABCDGIJ']),
        'mirror': ([['mirror.py', f] for f in 'acghi'],
                   [f'Mirror/{f}.lean' for f in ('A', 'C', 'CTree1', 'CTree2', 'G', 'H', 'I')]),
        'constants': ([['constants.py']], ['Constants.lean']),
        'special_rows': ([['special_rows.py']], [f'FinStep/Spec{x}.lean' for x in ('Red', 'Rows', 'Slope')]),
        'row_table': ([['row_table.py']], [f'RowTable/{x}.lean' for x in ('A0', 'A1', 'C0', 'C1')] + ['RowTable.lean']),
    }
    for n in ('PoleAll', 'PoleBGHJ', 'PoleKey'):
        r[n] = ([['poles.py', n]], lean(n, ['Orders.lean']))
    for t in SMALL + LARGE:
        a = 'small' if t in SMALL else 'large'
        b = 'small' if t in SMALL or t[0] == 'i' else 'large'
        r[t] = ([['solve_pair.py', t], [f'pair_{a}.py', t], [f'value_{b}.py', t], ['pair_pole.py', t]],
                lean(f'Cut{t.upper()}'))
    for t, n in GROUPS:
        for i in range(1, n + 1):
            r[f'rows_{t}_G{i}'] = ([['rows.py', t, f'G{i}']], lean(f'Rows{t.upper()}/G{i}'))
    r['PoleH0'] = ([['pole_h0.py']], lean('PoleH0'))
    ct = [['counterterms/certificates.py'], ['counterterms/products.py']]
    r['counterterms'] = (ct + [['counterterms/generate.py']],
                         lean('CtRed', ['Basic.lean', 'Limit.lean', 'Slope.lean']))
    r['start'] = ([['start/certificate.py'], ['start/shell.py'], ['start/reduction.py', 'b6', 'b58']]
                  + [[f'start/{x}.py'] for x in ('labels', 'masters', 'products', 'b58')],
                  [f'Start{x}.lean' for x in ('Sectors', 'Tables', 'TablesLow', 'Labels', 'Masters', 'Products', 'B58')]
                  + lean('StartRed', ['Basic.lean']))
    names = 'factors product_rows keys pairs equal_labels equal orders level_products level_classes level_links far'
    r['assembly'] = (ct + [[f'assembly/{x}.py'] for x in names.split()],
                     ['ProductRows.lean', 'FarSectors.lean', 'FarTables.lean', 'FarLabels.lean']
                     + [f'Assembly{x}.lean' for x in ('Keys', 'Pairs', 'Equal', 'Orders')]
                     + [f'FinStep/Lev{x}.lean' for x in ('Prod', 'Holds', 'Link')])
    r['final_tables'] = ([['solution/final_tables.py'], ['solution/residues.py'], ['solution/joins.py']],
                         ['FinalA.lean', 'FinalRows.lean', 'FinalTables.lean', 'FinalTablesFirst.lean', 'CentreData.lean']
                         + [f'Join/Link{x}.lean' for x in ('Disc', 'Inf', 'Inner', 'Zero')])
    ends = [x.split() for x in ('end_cert.py inf 50 51 14 53 6 16', 'end_cert.py zero 0 96 16 47 5 16', 'end_lean.py inf',
                                'end_lean.py zero', 'inner_rows.py one 16 1 455 3 292', 'inner_rows.py sixteen 16 6 400 8 296',
                                'inner_lean.py one', 'inner_lean.py sixteen')]
    ends = [[f'solution/{x[0]}', *x[1:]] for x in ends]
    points = ('AtInfinity', 'AtZero', 'AtOne', 'AtSixteen')
    r['end_rows'] = (ends, [f for p in points for f in lean(f'EndRows/{p}') if '/Sol' not in f])
    steps = [x.split() for x in ('chain.py', 'lattice4.py', 'columns.py 300 140 8', 'gen_discs.py 1 4 4down 59 16 63 31',
                                 'centre.py', 'truth.py', 'fit.py inf 8 440', 'fit.py zero 9 440', 'lattice.py inf 8',
                                 'lattice.py zero 9', 'sol_lean.py inf 300 146', 'sol_lean.py zero 300 276', 'errors.py',
                                 'points.py', 'gen_paths.py', 'make_system.py')]
    r['solution'] = (ends + [[f'solution/{x[0]}', *x[1:]] for x in steps],
                     [f for p in points for f in lean(f'EndRows/{p}') if '/Sol' in f]
                     + [f for d in sorted((TARGET / 'Disc').glob('D*/')) for f in lean(f'Disc/{d.name}')]
                     + lean('Disc') + ['CentreKernelData.lean', 'CentreNumbers.lean', 'LinearSystem.lean'])
    r['finstep'] = ([['finstep.py']], [f'FinStep/{x}.lean' for x in
                                       ['Red', 'Slopes', 'Lev', 'Pairs', 'CheckV', 'CtRow', 'PairCerts']
                                       + [f'Check{i}' for i in range(19)] + [f'PairCert{i}' for i in range(8)]])
    r['reductions'] = ([['reductions.py']], [f for t, _ in GROUPS for f in lean(f'FinStep/Red{t.upper()}')])
    r['system'] = ([['solution/system.py']], ['System/Key.lean', 'System/Data.lean', 'System/DataV.lean']
                   + [f'System/Data{x}{i}.lean' for x, n in (('B', 2), ('C', 11), ('D', 3)) for i in range(n)])
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--work')
    ap.add_argument('--list', action='store_true')
    ap.add_argument('part', nargs='*')
    arg, table = ap.parse_args(), parts()
    if arg.list:
        print(*table)
        return 0
    unknown = [a for a in arg.part if a not in table]
    if unknown:
        raise SystemExit(f'unknown part {unknown[0]}; --list shows the parts')
    same, bad = 0, []
    with tempfile.TemporaryDirectory() as tmp:
        base = pathlib.Path(arg.work or tmp).resolve()
        out, work = base / 'out', base / 'work'
        out.mkdir(parents=True, exist_ok=True)
        work.mkdir(exist_ok=True)
        env = {**os.environ, 'PYTHONDONTWRITEBYTECODE': '1', 'QED_REPO': str(ROOT),
               'QED_OUT': str(out), 'QED_WORK': str(work)}
        for name in ('MASTERS', 'PAY', 'THREE', 'SALT', 'TEST'):
            env.pop(name, None)
        for part in arg.part or table:
            commands, files = table[part]
            for f in files:
                (out / f).unlink(missing_ok=True)
            start = time.time()
            for script, *args in commands:
                with open(work / f'{part}.log', 'a') as log:
                    done = subprocess.run([sys.executable, str(HERE / script), *args], env=env, cwd=work, stdout=log, stderr=subprocess.STDOUT)
                if done.returncode:
                    bad.append(part)
                    print(f'  {script} failed')
                    break
            agree = 0
            for name in files:
                if (out / name).is_file() and (out / name).read_bytes() == (TARGET / name).read_bytes():
                    agree += 1
                else:
                    bad.append(name)
                    print(f'  DIFFERS OR NOT WRITTEN {name}')
            if part in CHECKED:
                print(f'{part}: {agree} of {len(files)} files checked, not regenerated ({time.time() - start:.0f} s)', flush=True)
                continue
            same += agree
            print(f'{part}: {agree} of {len(files)} files agree ({time.time() - start:.0f} s)', flush=True)
    print(f'{same} generated files agree, {len(bad)} failures')
    return 1 if bad else 0


if __name__ == '__main__':
    raise SystemExit(main())
