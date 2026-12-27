"""Rows of the derivatives modulo p for QED/Quadrature/ObservableRows.lean (structure Rows).
rows(E, M, i0, p): E list of coefficients in x = s - r, M dict (i,j) -> list, N the size.
Returns the tables as packed numbers (one byte for each coefficient), or None if the matrix of the
values is singular modulo p."""
def pack(l):
    r = 0
    for c in reversed(l): r = r*256 + c
    return r
def mul(a, b, n, p):
    r = [0]*n
    for i, x in enumerate(a[:n]):
        if x:
            for j, y in enumerate(b[:n-i]): r[i+j] = (r[i+j] + x*y) % p
    return r
def der(a): return [i*a[i] for i in range(1, len(a))]
def inverse(V, p):
    N = len(V); A = [V[i][:] + [int(i == j) for j in range(N)] for i in range(N)]
    for c in range(N):
        k = next((i for i in range(c, N) if A[i][c] % p), None)
        if k is None: return None
        A[c], A[k] = A[k], A[c]
        f = pow(A[c][c], -1, p); A[c] = [x*f % p for x in A[c]]
        for i in range(N):
            if i != c and A[i][c]:
                g = A[i][c]; A[i] = [(x - g*y) % p for x, y in zip(A[i], A[c])]
    return [r[N:] for r in A]
def rows(E, M, i0, N, p):
    E = [c % p for c in E]; M = {k: [c % p for c in v] for k, v in M.items()}
    R = [[[int(j == i0)] + [0]*(N-1) for j in range(N)]]
    for k in range(N-1):
        n = N-1-k; S = R[-1]; dE = der(E); new = []
        cols = {}
        for (i, j), m in M.items(): cols.setdefault(j, []).append((i, m))
        for j in range(N):
            v = [0]*n
            for t in [mul(E, der(S[j]), n, p), [-k*c for c in mul(dE, S[j], n, p)]] + \
                     [mul(m, S[i], n, p) for i, m in cols.get(j, []) if any(S[i])]:
                for a, c in enumerate(t): v[a] = (v[a] + c) % p
            new.append(v)
        R.append(new)
    V = [[R[k][j][0] for j in range(N)] for k in range(N)]
    W = inverse(V, p)
    if W is None: return None
    q = max([len(E)] + [len(m) for m in M.values()]) - 1
    return dict(q=q, E=pack(E), tab=[[pack(M.get((i, j), [])) for i in range(N)] for j in range(N)],
        rows=[[pack(x) for x in r] for r in R], inv=[[W[j][l] for j in range(N)] for l in range(N)])
def lean(name, T, w=98):
    """One definition for each row, then the table."""
    out = ""
    for m, r in enumerate(T):
        ls = []; cur = "  ["
        for n, x in enumerate(r):
            t = (hex(x) if x > 9 else str(x)) + ("]" if n == len(r)-1 else ",")
            if len(cur) + len(t) + 1 > w and cur.strip() not in ("[", ""): ls.append(cur.rstrip()); cur = "   "
            cur += t + ("" if t.endswith("]") else " ")
        ls.append(cur); out += f"def {name}{m} : List ℕ :=\n" + "\n".join(ls) + "\n"
    cur = f"def {name} : List (List ℕ) := ["; ls = []
    for m in range(len(T)):
        t = f"{name}{m}" + ("]" if m == len(T)-1 else ",")
        if len(cur) + len(t) + 1 > w: ls.append(cur.rstrip()); cur = "  "
        cur += t + ("" if t.endswith("]") else " ")
    return out + "\n".join(ls + [cur]) + "\n"
