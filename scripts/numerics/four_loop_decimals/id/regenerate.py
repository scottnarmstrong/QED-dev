#!/usr/bin/env python3
"""Regenerates some of the generated Lean files of group I(d), QED/FourLoop/SetOneD/, and compares them
with the repository byte for byte.

usage: regenerate.py [PART ...]    (no argument: all parts; the parts are listed in README.md)

The generators run in a temporary directory, read Lean files of the repository and write nothing
into it. The exit status is 1 if a file differs or is missing. This is not a proof check."""
import os, pathlib, shutil, subprocess, sys, tempfile, time

sys.dont_write_bytecode = True
import chain

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TARGET = ROOT / 'QED/FourLoop/SetOneD'
TWO = '001122 001212 001221 010122 010212 011022 012012 012021'.split()
ONE = '00113 00131 00311 01013 01031 01103 01130 01301 01310 03011 03101 03110'.split()
# part: (command, the files which it writes)
PARTS = {
    'table_checks': (['table_checks.py', '{repo}', '{out}'],
                     [f'ElectronTable{w}Check.lean' for w in TWO]
                     + [f'ElectronMassTable{w}Check.lean' for w in ONE]),
    'inner_terms_d4': (['inner_terms_d4.py'], [f'InnerTerms{w}.lean' for w in TWO]),
    'inner_terms_d': (['inner_terms_d.py'],
                      [f'Num/InnerTerms{w}.lean' for w in ('001122', '010122', '011022')]
                      + ['Num/InnerOneLeg.lean', 'Num/InnerOneMass.lean']),
    'word_one_data': (['word_one_data.py'], [f'Num/WordOneData{g}.lean' for g in 'ABC']),
    'red_independence': (['red_independence.py'], ['Num/RedIndepData.lean']),
    'still_sectors': (['still_sectors.py'], ['Num/Rel/StillSectors.lean']),
    'poles': (['poles.py'], ['Num/Rel/Poles.lean']),
}


def run_chain(selected):
    """Runs the selected stages of chain/ and the stages they need, in a temporary workspace with a copy
    of QED/. The files which a stage writes are removed from the copy before it runs."""
    same, bad = 0, []
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        shutil.copytree(HERE / 'chain', work, dirs_exist_ok=True)
        for f in work.rglob('*.py'):
            f.write_text(f.read_text().replace('@W@', tmp))
        shutil.copytree(ROOT / 'QED', work / 'repo/QED')
        new_root = work / 'repo/QED/FourLoop/SetOneD'
        shutil.copy(TARGET / 'TraceMassTable.lean', work / 'id/link/kernel/massTable.lean.txt')
        for d in ('tab/fac/red/stat', 'tab/fac/small/stat', 'id/dec/red/stat', 'id/dec/relations/words/stat'):
            (work / d).mkdir(parents=True, exist_ok=True)
        stages = chain.stages(work)
        need = set()
        def add(name):
            need.add(name)
            for other in stages[name][0]:
                add(other)
        for name in selected:
            add(name)
        order = [n for n in stages if n in need]
        files = {n: sorted({f.relative_to(TARGET).as_posix() for p in stages[n][2] for f in TARGET.glob(p)})
                 for n in order}
        env = {**os.environ, 'PYTHONDONTWRITEBYTECODE': '1', 'PYTHONPATH': tmp, 'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1'}
        for name in order:
            for f in files[name]:
                (new_root / f).unlink()
            start, failed = time.time(), False
            for step in stages[name][1]:
                cwd, command = step[0], step[1]() if callable(step[1]) else step[1]
                stdout = step[2] if len(step) > 2 else None
                extra = step[3] if len(step) > 3 else {}
                if command[0] == 'rels.py' and command[1] == 'moves':
                    for f in (work / 'id/dec/red/stat').glob('CWord*'):
                        f.unlink()
                log = work / 'log.txt'
                with open(work / cwd / stdout if stdout else log, 'w') as out:
                    done = subprocess.run([sys.executable, *command], cwd=work / cwd, env={**env, **extra},
                                          stdout=out, stderr=subprocess.PIPE, text=True)
                if done.returncode:
                    print(f'  {cwd}: {" ".join(command)[:80]} failed\n{done.stderr[-1500:]}')
                    failed = True
                    break
            if name == 'certificates' and not failed:
                write_cert_all(new_root)
            agree = 0
            for f in files[name]:
                new, old = new_root / f, TARGET / f
                if new.is_file():
                    text = new.read_text()
                    for a, b in chain.HAND_EDITS.get(f, []):
                        text = text.replace(a, b)
                if new.is_file() and text.encode() == old.read_bytes():
                    agree += 1
                else:
                    bad.append(f)
                    print(f'  DIFFERS {f}' if new.is_file() else f'  NOT WRITTEN {f}')
            if failed:
                bad.append(name)
            same += agree
            print(f'{name}: {agree} of {len(files[name])} files agree ({time.time() - start:.0f} s)', flush=True)
    return same, bad


def write_cert_all(new_root):
    rel = new_root / 'Num/Rel'
    names = [n for pattern in ('CD*.lean', 'CL*.lean')
             for n in sorted(f.stem for f in rel.glob(pattern) if '_' not in f.stem)]
    header = (HERE / 'cert_all_head.lean.txt').read_text()
    footer = (HERE / 'cert_all_foot.lean.txt').read_text()
    imports = ''.join(f'public import QED.FourLoop.SetOneD.Num.Rel.{n}\n' for n in names + ['Good'])
    (rel / 'CertAll.lean').write_text(header + imports + footer)


def main(argv):
    with tempfile.TemporaryDirectory() as probe:
        stage_names = list(chain.stages(pathlib.Path(probe)))
    unknown = [a for a in argv if a not in PARTS and a not in stage_names]
    if unknown:
        raise SystemExit(f'unknown part {unknown[0]}; the parts are {", ".join([*PARTS, *stage_names])}')
    parts = [a for a in argv if a in PARTS] if argv else list(PARTS)
    selected = [a for a in argv if a in stage_names] if argv else stage_names
    same, bad = 0, []
    with tempfile.TemporaryDirectory() as tmp:
        (pathlib.Path(tmp) / 'Num/Rel').mkdir(parents=True)
        env = {**os.environ, 'PYTHONDONTWRITEBYTECODE': '1', 'QED_REPO': str(ROOT), 'QED_OUT': tmp}
        for part in parts:
            command, files = PARTS[part]
            args = [a.format(repo=ROOT, out=tmp) for a in command[1:]]
            start = time.time()
            done = subprocess.run([sys.executable, str(HERE / command[0]), *args], env=env,
                                  cwd=tmp, stdout=subprocess.DEVNULL)
            agree = 0
            for name in files:
                new, old = pathlib.Path(tmp) / name, TARGET / name
                if new.is_file() and old.is_file() and new.read_bytes() == old.read_bytes():
                    agree += 1
                else:
                    bad.append(name)
                    print(f'  DIFFERS {name}' if new.is_file() else f'  NOT WRITTEN {name}')
            if done.returncode:
                bad.append(part)
                print(f'  {command[0]} failed')
            same += agree
            print(f'{part}: {agree} of {len(files)} files agree ({time.time() - start:.0f} s)', flush=True)
    if selected:
        chain_same, chain_bad = run_chain(selected)
        same, bad = same + chain_same, bad + chain_bad
    print(f'{same} generated files agree, {len(bad)} failures')
    return 1 if bad else 0


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
