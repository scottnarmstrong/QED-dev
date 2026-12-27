"""Places of the numerical part, and the closed system read from System/Data.lean and System/DataB*.lean."""
import ast, math, pathlib, re, sys
sys.path.append(str(pathlib.Path(__file__).resolve().parents[1]))
from paths import OUT, REPO, SRC, WORK
STORE = str(WORK / 'numbers') + '/'
pathlib.Path(STORE).mkdir(parents=True, exist_ok=True)
FACTORS = [[0, 1], [-1, 1], [-2, 1], [-4, 1], [-16, 1]]


def output(name):
    """the place of a Lean file that is written"""
    p = OUT / name
    p.parent.mkdir(parents=True, exist_ok=True)
    return str(p)


def lean(name):
    """the text of a file of the group: the one just written if there is one, otherwise the one of the repository"""
    p = OUT / name
    return (p if p.is_file() else SRC / name).read_text()


def unpack(v):
    """polyOfNat: digits of w bits with the offset 2^(w-1); the outer list belongs to e = d - 4, the inner lists to T"""
    w, n, k = v & 255, v >> 8 & 255, v >> 16 & 255
    v >>= 24
    r = [[(v >> w * (n * a + j) & (1 << w) - 1) - (1 << w - 1) for j in range(n)] for a in range(k)]
    for x in r:
        while x and not x[-1]:
            x.pop()
    return r


def _field(text, name):
    return ast.literal_eval(' '.join(re.search(rf'^  {name} := (.*?)(?=^  \S+ := )', text, re.M | re.S)[1].split()))


def limit_matrix():
    """The part A of the matrix A + e B1 + e^2 B2 of the closed system: row i is am[i] / (ak[i] prod F^ae[i]), reduced."""
    from flint import fmpq, fmpq_poly
    t = (SRC / 'System/Data.lean').read_text()
    n, bk, be = _field(t, 'n'), _field(t, 'bk'), _field(t, 'be')
    b = ''.join(p.read_text() for p in sorted((SRC / 'System').glob('DataB*.lean')))
    pts = [-f[0] for f in FACTORS]
    lin = [fmpq_poly(f) for f in FACTORS]
    ak, ae, am = [], [], []
    for i in range(n):
        words = re.findall(r'0x[0-9a-f]+|\b0\b', re.search(rf'def bNat{i} : List ℕ := (\[.*?\])', b, re.S)[1])
        row = []
        for x in words:
            x = unpack(int(x, 0))
            p, e = fmpq_poly(x[0] if x else []) / bk[i], list(be[i])
            if not p:
                e = [0] * 5
            for k, z in enumerate(pts):
                while p and e[k] and p(fmpq(z)) == 0:
                    p, e[k] = divmod(p, lin[k])[0], e[k] - 1
            row.append((p, e))
        ex = [max([e[k] for _, e in row] + [0]) for k in range(5)]
        num = []
        for p, e in row:
            for k in range(5):
                p = p * lin[k] ** (ex[k] - e[k]) if p else p
            num.append(p)
        q = math.lcm(1, *[int(c.q) for p in num for c in p.coeffs()])
        ak.append(q)
        ae.append(ex)
        am.append([[int((c * q).p) for c in p.coeffs()] for p in num] + [[]] * (n - len(num)))
    return dict(n=n, i0=0, F=[[f] for f in FACTORS], ak=ak, ae=ae, am=am)


def closed_system():
    """The matrix A from FinalA.lean."""
    t = lean('FinalA.lean')
    val = lambda s: ast.literal_eval(' '.join(s.split()))
    get = lambda name: val(re.search(rf'def {name} :[^=]*:= (.*?)\n(?=\n|def )', t, re.S)[1])
    small = {m[1]: val(m[2]) for m in re.finditer(r'def (am\d+_\d+) : List ℤ := (\[.*?\])', t, re.S)}
    am = []
    ak, ae = get('ak'), get('ae')
    for i in range(len(ak)):
        s = re.search(rf'def am{i} : [^=]*:= (.*?)\n(?=\n|def )', t, re.S)[1]
        am.append(val(re.sub(r'am\d+_\d+', lambda m: str(small[m[0]]), s)))
    return dict(n=len(ak), i0=0, F=[[f] for f in FACTORS], ak=ak, ae=ae, am=am)
