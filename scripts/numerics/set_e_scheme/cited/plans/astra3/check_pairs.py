"""Independent two-soft test. No imports from the project.

Coefficient arithmetic over a prime field. Keep the hard photon parameter b
AND the total hard electron parameter alpha fixed. Cancel the common hard
Gaussian weight. Use Clifford basis blades and a charge vs spin measurement,
with explicit first derivatives. Keep all formal leading soft denominators.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
import random, sys

P = (1 << 61) - 1
half = pow(2, -1, P)
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 812743
rng = random.Random(seed)
d, b, alpha = (rng.randrange(7, P) for _ in range(3))
w = pow(b+alpha, -1, P)
x = alpha*w % P
t = (1-x) % P
delta = (b*x) % P
sigma = (d + (2-d)*t) % P  # on-shell hard self-energy numerator
# Gamma generators have squares +1 (complexified metric). p, q direction,
# magnetic index. Remaining directions are dealt with by counting.
p, Q, R = 1, 2, 4
# Notation for the two soft chords and one hard chord. M is the current.
A, B, H, M, I, U, V = 'abHmIuv'
# I = removed H (unit insertion), u and v = removed a and b.
row = {A: U, B: V, H: I}
bit = {A: 1, B: 2, H: 4}

def words(n):
    """Generate inequivalent pairings, rejecting reducible electron cuts."""
    def f(prefix, used, opened):
        if not opened and prefix:
            if used == n:
                yield prefix
            return
        for i in sorted(opened):
            yield from f(prefix+str(i), used, opened-{i})
        if used < n:
            yield from f(prefix+str(used), used+1, opened|{used})
    return sorted(f('', 0, set()))

@cache
def signs(a, b):
    # order generators with smaller index to the left
    parity = 0
    while a:
        i = a & -a
        parity += (b & (i-1)).bit_count()
        a ^= i
    return -1 if parity % 2 else 1

# A term has basis blade m and jet j = eps_flag + 2*soft_index.
# eps is momentum transfer. Only one soft derivative can be needed here.
def mul(a, b):
    out = defaultdict(int)
    for (m,j), v in a.items():
        for (n,k), u in b.items():
            if j & k & 1 or (j >= 2 and k >= 2):
                continue
            out[m^n, j+k] += v*u*signs(m,n)
    return {key:r%P for key,r in out.items() if r%P}

def el(sign, soft, direction=0, ratio=1):
    # 1 + ratio*(p + sign*eps Q/2 - K)
    out = {(0,0):1, (p,0):ratio, (Q,1):sign*half*ratio % P}
    if direction:
        for i in [1,2]:
            if soft&i:
                out[direction,2*i] = -ratio
    return out

def gamma(g):
    return {(g,0):1}

def sandwich(poly):
    # gamma_i L gamma_i summed for a homogeneous blade L
    return {key:v*(-1)**key[0].bit_count()*(d-2*key[0].bit_count()) % P
            for key, v in poly.items()}

def hard_line(legs, center, direction):
    """Integrate the hard Gaussian before projecting. For two propagators
    only order zero in k is needed. Linear q averages over the Feynman split
    by taking the midpoint, with covariance -w*g/2 in Minkowski notation.
    Strip exp(-alpha*x)*(b+alpha)^(-d/2), retain relative Wick signs.
    """
    if len(legs)==1:
        s,k = legs[0]
        mat = el(s,k,direction,t)
        if direction==p:
            mat = mul(mat,{(0,0):1,**{(0,2*i):-2*delta for i in (1,2) if k&i}})
        # eps*K in the exponent multiplies a vanishing magnetic trace at zero.
        return sandwich(mat)
    assert len(legs)==2 and not direction
    (s1,_),(s2,_) = legs
    def num(s):
        return {(0,0):1,(p,0):t,(Q,1):(s*half-x*(s1+s2)*half*half) % P}
    v = gamma(center)
    mat = mul(mul(num(s1),v),num(s2))
    for key,val in sandwich(v).items():
        mat[key] = mat.get(key,0) - half*w*val
    return {key:-alpha*z % P for key,z in sandwich(mat).items()}

def axes(tags, used=3, weight=1):
    # Orbits of all ordered assignments of photon indices. At each step
    # one representative carries the multiplicity d-used of fresh indices.
    if not tags:
        yield {}, weight
        return
    for n in range(used+1):
        f = int(n==used)
        for a,c in axes(tags[1:],used+f,weight*(d-used if f else 1)%P):
            yield {tags[0]:1<<n, **a}, c

def prepare(word):
    chi = 0
    legs=[]
    # Order is outgoing to incoming. Summing all words also sums the reverse.
    high = 1
    for z in word[:-1]:
        chi ^= bit.get(z,0)
        assert chi, word
        if z==M:
            high = -1
        legs.append((high,chi))
    hard = [i for i,(s,k) in enumerate(legs) if k&4]
    sites = Counter(k for s,k in legs if not k&4)
    ex = (sites[1]+word.count(U), sites[2]+word.count(V), sites[3])
    return legs,hard,ex

@cache
def project(word, current, direction):
    legs, hard, ex = prepare(word)
    assert sum(ex) >= 4 or word in ('HmH','m')
    sums=defaultdict(int)
    for assignment, weight in axes(''.join(z for z in (A,B) if z in word)):
        idx = {**assignment,I:0,U:0,V:0,M:current}
        mat=el(1,0)
        i=0
        while i < len(word):
            if word[i]==H:
                end=word.rindex(H)
                center=idx[word[i+1]] if end==i+2 else None
                block=hard_line(legs[i:end],center,direction)
                mat=mul(mat,block)
                i=end
            else:
                mat=mul(mat,gamma(idx[word[i]]))
            if i < len(legs):
                s,k=legs[i]
                assert k<4
                mat=mul(mat,el(s,k,direction))
            i+=1
        mat=mul(mat,el(-1,0))
        if current==R:
            mat=mul(gamma(R),mul(gamma(Q),mat))
        for (m,j),v in mat.items():
            if not m:
                sums[j]+=v*weight
    if current==R:
        assert sums[0]%P==0  # no magnetic trace for eps=0, K=0
    norm = half if current==p else 1  # trace /8 (charge) or /4 (spin)
    return [norm*sums[j]%P for j in range(6)]

def base(word):
    q0=project(word,p,0)[0]
    spin=project(word,R,0)[1]
    return q0,(spin-q0)%P

# Monomials D1^-i D2^-j D12^-k times at most one scalar k_i.k_j
# (D12 = D1+D2+2*k1.k2). Photon propagators implicit.
def shift(ex, i, step):
    return tuple(v+step*(n==i) for n,v in enumerate(ex,1))

def joint(word, pauli):
    legs,hard,ex=prepare(word)
    n=sum(ex)
    if n < 4:
        return {}
    assert n<=5
    direction=p if n==5 else 0
    q0=project(word,p,direction)
    spin=project(word,R,direction) if pauli else None
    f=[(spin[j+1]-q0[j])%P if pauli else q0[j] for j in (0,2,4)]
    out=Counter({ex+(0,): f[0]})
    if n==5:
        # Longitudinal numerator, p.k_i = -D_i/2 + O(k^2).
        for i in [1,2]:
            out[shift(ex,i,-1)+(0,)]-=half*f[i]
        if pauli:
            perp=project(word,R,Q)
            # D_{S,sign} = D_S - sign*eps*Q.K_S. Average over the
            # transverse space, <Q.k_i Q.k_j> = (k_i.k_j - D_i D_j/4)/(d-1).
            for s,k in legs:
                if k&4: continue
                high=shift(ex,k,1)
                for i,j in product((1,2),repeat=2):
                    if k&j:
                        v=perp[2*i]*s*pow(d-1,-1,P)%P
                        out[high+(i+j-1,)]+=v
                        out[shift(shift(high,i,-1),j,-1)+(0,)]-=v*half*half
    for tag,i in ((U,1),(V,2)):
        if tag in word:
            # -Sigma_os(s) = -2/D_s + (d-2)/2 + O(k_s).
            old=out
            out=Counter({k:-2*c for k,c in old.items()})
            if n==5:
                out[shift(ex,i,-1)+(0,)]+=f[0]*(d-2)*half
    if I in word:
        out=Counter({k:-sigma*c for k,c in out.items()})
    return clean(out)

def clean(terms):
    return {k:c%P for k,c in terms.items() if c%P}

def nest(dct):
    # Expand for a much softer than b. No projection on the region b << a
    # here. It is supplied by the opposite assignment.
    from math import comb
    out=Counter()
    for (a,b_,z,tens),value in dct.items():
        assert not tens and a+b_+z==4, dct
        for j in range(a-1):
            f=((-1)**j*comb(z+j-1,j)) if z else int(j==0)
            out[a-j,b_+z+j]+=value*f
    return clean(out)

def variants(word):
    choices=[tag for tag in (H,A,B) if tag*2 in word]
    for which in product([0,1],repeat=len(choices)):
        w=word
        for z,i in zip(choices,which):
            if i:
                w=w.replace(z*2,row[z])
        yield w

def data(n,pauli,omit=''):
    from itertools import permutations
    out=defaultdict(Counter)
    stats=Counter()
    for family, pair in zip('ab' if n==2 else 'abehcdfigj',words(n)):
        for roles in permutations('abH'[:n]):
            order=''.join(roles[int(x)] for x in pair)
            for i in range(1,len(order)):
                stats['placements']+=1
                word=order[:i]+M+order[i:]
                for var in variants(word):
                    if any(tag in var for tag in omit): continue
                    stats['variants']+=1
                    if sum(prepare(var)[-1])>=4:
                        stats['kept']+=1
                    out[family].update(joint(var,pauli))
    return {k:clean(v) for k,v in out.items()},dict(stats)

def total(families,flip=None):
    out=Counter()
    for name,v in families.items():
        for k,c in v.items():
            out[k]+=(-1 if name==flip else 1)*c
    return clean(out)

def times(dct,factor):
    return clean({k:c*factor for k,c in dct.items()})

def report(subject,c):
    print(subject,dict(sorted(c.items())))

if __name__=='__main__':
    print('prime, seed, d, b, alpha:',P,seed,d,b,alpha)
    print('orders', dict(zip('abehcdfigj',words(3))))
    print('tree',base('m'))
    assert base('m')==(1,0)
    charge,F=base('HmH')
    print('hard one-loop F1, F2 (Gaussian scalar stripped):', charge,F)
    assert F
    inv=pow(F,-1,P)
    for omitted in ('uv',''):
        print('soft mass rows:', 'off' if omitted else 'on')
        f1,s1=data(2,False,omitted)
        z,s2=data(2,True,omitted)
        f2,s3=data(3,True,omitted)
        print('counts, F1 and F2:',s1,s3)
        for name,entries in f2.items():
            print(name, 'joint / F',times(entries,inv),'nested / F',nest(times(entries,inv)))
        print('P-d2 and P-d2-prime',z)
        assert not any(z.values())
        l,r=total(f2),times(total(f1),F)
        report('joint F1 (tree = 1)',total(f1))
        report('nested F1 (tree = 1)',nest(total(f1)))
        print('P-d1',l==r,'P-d3',nest(l)==nest(r))
        assert l and nest(l) and l==r and nest(l)==nest(r)
        assert times(f1['a'],F)==total({n:f2[n] for n in 'beg'})
        assert times(f1['b'],F)==total({n:f2[n] for n in 'hj'})
        if omitted:
            bare=nest(l)
        else:
            assert nest(l)=={(2,2):16*F%P}
            assert bare != nest(r)
            assert nest(total(f2,'e'))!=nest(r)
            assert total(f2,'g')!=r
            print('negative controls caught: omit soft rows only on F2, flip e (nested), flip g (joint)')
    print('OK')
