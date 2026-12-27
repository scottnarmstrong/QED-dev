"""Runs the programs in ends/, which wrote the generated files of the end points, and compares
their output with QED/FourLoop/SetTwoB/.

    python run_ends.py WORK [t] [u] [y]

WORK is the directory kept by  python regenerate.py --keep WORK  (the programs below read some of
its intermediate files).  The arguments select chains, default all three:
    t   the ends t = infinity and t = s   (TwinStartFarEnd*, TwinStartNearEnd*)
    u   the end s = infinity              (TwinEndFar*)
    y   the end s = 0                     (TwinEndNear*)
The output is written to WORK/out_ends; nothing is written into the repository."""
import os, pathlib, shutil, subprocess, sys, time

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[3]
work = pathlib.Path(sys.argv[1]).resolve()
chains = sys.argv[2:] or ['t', 'u', 'y']
ends = work / 'ends'
out = work / 'out_ends'
shutil.copytree(HERE / 'ends', ends, dirs_exist_ok=True)
env0 = dict(os.environ, QED_DIR=str(REPO / 'QED'), OUT_ROOT=str(out), PYTHONDONTWRITEBYTECODE='1')
DIR = 'QED/FourLoop/SetTwoB'
(out / DIR).mkdir(parents=True, exist_ok=True)


def run(script, *args, **extra):
    t0 = time.time()
    r = subprocess.run([sys.executable, '-W', 'ignore', script + '.py', *map(str, args)], cwd=ends,
                       env=dict(env0, **{k: str(v) for k, v in extra.items()}),
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (ends / (script + '.log')).open('a').write(r.stdout)
    print('%6.0f s  %s %s' % (time.time() - t0, script, ' '.join(map(str, args))), flush=True)
    if r.returncode:
        print(r.stdout[-3000:])
        sys.exit(1)


def chain_t():
    run('t_normal_form', 0, 30, 'nf16_%d.pkl')
    run('t_normal_form', 1, 30, 'nf16_%d.pkl')
    run('t_far_equations', 32)
    for at, ns, n, n0, ts, sc, dl, p, q, pre, mod, title in (
            (0, 215, 187, 14, 488, 540, 427, 720, 420, 'TwinStartFarEnd', 'FarData',
             'The end t = infinity of the integration in t'),
            (1, 230, 200, 14, 396, 432, 342, 432, 400, 'TwinStartNearEnd', 'NearData',
             'The end t = s of the integration in t')):
        run('t_normal_form', at, ns, 'nf_%d.pkl')
        run('t_data', at, n, n0, ts)
        run('t_tables', at, 2, sc, dl)
        run('t_start', at, dl, p, q)
        for flag in ([], ['--start']):
            run('t_write', at, pre, 'QED.ChainPilot.Twin.Space.Start.' + mod, title, *flag)
    run('t_wrap', *sorted((out / DIR).glob('TwinStart*End*.lean')))


def chain_u():
    for at in (0, 1):
        run('end_lattice', at, 100)
    run('end_series', 0, 54)
    run('end_series', 1, 62)
    run('end_normal_form')
    run('end_start_vector', 0, 10)
    run('end_data', 0, 10, 44, 17, 17, 330, 260, CLASS=1, SAVE='end_0.pkl')
    run('end_integers', 'end_0.pkl', 'unused', 3, 2, SIGX=70, TX=14)
    run('end_write', 'data2_0.pkl', 'TwinEndFar', 'QED.ChainPilot.Twin.Space.EndFar', 3, DIR,
        'The end point at infinity')
    run('end_write_start', 320, 250, 195, out / DIR / 'TwinEndFarStart.lean')


def chain_y():
    if not (ends / 'normal_1.pkl').exists():
        for at in (0, 1):
            run('end_lattice', at, 100)
        run('end_series', 0, 54)
        run('end_series', 1, 62)
        run('end_normal_form')
    run('end_start_vector', 1, 6)
    run('near_data', 44, 39, 26, 0, 275, 62)
    run('near_widen')
    run('near_tables', 3, SIGX=110, TX=24)
    run('near_write', 3)
    run('near_write_start', 320, 250, 200)
    run('near_split')


for c in chains:
    {'t': chain_t, 'u': chain_u, 'y': chain_y}[c]()

names = []
for c in chains:
    pats = {'t': ('TwinStartFarEnd', 'TwinStartNearEnd'), 'u': ('TwinEndFar',), 'y': ('TwinEndNear',)}[c]
    for pat in pats:
        names += sorted({p.name for p in (REPO / DIR).glob(pat + '*.lean')}
                        | {p.name for p in (out / DIR).glob(pat + '*.lean')})
same, blank, differ, absent = [], [], [], []
for n in names:
    a, b = REPO / DIR / n, out / DIR / n
    if not b.exists():
        absent.append(n)
    elif a.exists() and a.read_bytes() == b.read_bytes():
        same.append(n)
    elif a.exists() and [l for l in a.read_text().split('\n') if l] == [l for l in b.read_text().split('\n') if l]:
        blank.append(n)
    else:
        differ.append(n)
print('%d files agree byte for byte' % len(same))
print('%d files agree except for empty lines: %s' % (len(blank), ' '.join(blank)))
print('%d files differ: %s' % (len(differ), ' '.join(differ)))
print('%d files of the repository are not written by these programs: %s' % (len(absent), ' '.join(absent)))
