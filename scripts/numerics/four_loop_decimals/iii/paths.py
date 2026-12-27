"""Places used by the generators of group III, and the ten families of the three-loop set.

QED_REPO   the repository (default: found from the place of this file); it is only read
QED_OUT    where the Lean files are written, a copy of the tree QED/FourLoop/SetThree/Num
QED_WORK   intermediate files: relations, exact solutions
"""
import ast, functools, glob, json, os, pathlib, pickle, re, sys
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
HERE = pathlib.Path(__file__).resolve().parent
REPO = pathlib.Path(os.environ.get('QED_REPO') or HERE.parents[3])
SRC = REPO / 'QED/FourLoop/SetThree/Num'
OUT = pathlib.Path(os.environ.get('QED_OUT') or 'out').resolve()
WORK = pathlib.Path(os.environ.get('QED_WORK') or 'work').resolve()
IBP, SOL, RAW = WORK / 'ibp', WORK / 'sol', WORK / 'raw'
for p in (IBP, SOL, RAW):
    p.mkdir(parents=True, exist_ok=True)


def _tables():
    """The definitions of the label tables of the three-loop files: name -> text."""
    defs = {}
    d = str(REPO / 'QED/ThreeLoopE') + '/'
    for fn in glob.glob(d + 'SetECertF*.lean') + glob.glob(d + 'SetETraceRemainder*.lean'):
        t = open(fn).read()
        for m in re.finditer(r'^(?:@\[expose\] )?(?:noncomputable )?def (\w+Target(?:_\d+)?)\b[^\n]*?(?::=)?', t, re.M):
            start = t.index(':=', m.start()) + 2
            end = re.search(r'\n\n|\n/--|\nend ', t[start:])
            defs[m[1]] = (t[start:start + end.start()] if end else t[start:]).strip()
    return defs


def _value(defs, name):
    s = re.sub(r'\.negSucc (\d+)', lambda m: str(-int(m[1]) - 1), defs[name]).replace('.ofNat ', '')
    try:
        return ast.literal_eval(' '.join(s.split()))
    except (ValueError, SyntaxError):
        return [x for p in re.findall(r'\b(\w+_\d+)\b', defs[name]) for x in _value(defs, p)]


@functools.lru_cache(None)
def families():
    """family -> (momenta of the nine lines, their masses, table {label: coefficients in d}, completion)"""
    cache = WORK / 'families.pkl'
    if cache.is_file():
        return pickle.loads(cache.read_bytes())
    txt = (REPO / 'QED/ThreeLoopE/SetETraceKinematics.lean').read_text()

    def nums(name):
        s = txt[txt.index('def ' + name):]
        return [int(x) for x in re.findall(r'-?\d+', s[s.index(':=\n  ![') + 3:s.index('] fam') + 1])]
    mom, mass, defs, out = nums('seTraceMomentumCoeffs'), nums('seTraceMassSq'), _tables(), {}
    for i, f in enumerate('abcdefghij'):
        if f in 'ef':
            continue
        table = {tuple(nu): [int(x) for x in c] for nu, c in _value(defs, f'f3{f}Target')}
        comp = json.loads((REPO / f'scripts/numerics/set_e_completions/data/f3{f}_completion.json').read_text())
        out[f] = ([tuple(mom[36 * i + 4 * j:36 * i + 4 * j + 4]) for j in range(9)], mass[9 * i:9 * i + 9], table, comp)
    cache.write_bytes(pickle.dumps(out))
    return out
