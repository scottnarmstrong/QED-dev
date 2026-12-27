"""Certificate data of one word (crit_WORD.lean, printed to standard output)."""
import sys,json,importlib,os; w=sys.argv[1]; part=sys.argv[2]; step=sys.argv[3] if len(sys.argv)>3 else '1'
os.chdir('@W@/id/link'); sys.argv=['x',f'y_{w}.json']; sys.path.insert(0,'.'); import braid as B; K=B.K; S=B.S; TT=S['terms']
P=[[(tuple(m),c) for m,c in p] for p in S['P']]
def u(us):
    q={(0,)*9:1}
    for a in us: q=K.pmul(q,dict(P[a]))
    q=sorted(q.items())
    for i,p in enumerate(P):
        if sorted(p)==q: return i
    P.append(q); return len(P)-1
terms=[(u(X['us']),X['ex'],[[[X['sign']*c for c in cf],m] for cf,m in X['num']]) for X in TT]
crit=[]
for b in B.SUBS:
    v=B.RAY[b]; T,oP,oA=K.order_table(S,[v])
    if min([min(K.dot(S['nu'],v)-2*K.kappa(X,oP[0])+sum(k*oA[0][a] for a,k in m) for _,m in X['num']) for X in TT if not K.flat(X,oP[0])] or [9])<=0: crit.append((b,B.classes(v,T,oP)))
f=lambda x:'['+', '.join(f(y) for y in x)+']' if isinstance(x,list) else '('+', '.join(f(y) for y in x)+')' if isinstance(x,tuple) else str(x)
pol=lambda p:[(list(m),c) for m,c in p]
import textwrap; W=lambda s:'\n'.join(textwrap.wrap(s,98,initial_indent='  ',subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))
print('''module
public import QED.ThreeLoopE.SetEThmRFastV
public import QED.ThreeLoopE.SetEThmRDec
@[expose] public section
namespace QED.ThreeLoopE.ThmR.Braid
open Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 0''')
names={}
def split(nm,ty,items,k):
    parts=[items[i:i+k] for i in range(0,len(items),k)] or [[]]
    for i,q in enumerate(parts): print(f'def {nm}_{i} : List ({ty}) :=\n'+W('['+', '.join(q)+']'))
    print(f'def {nm} : List ({ty}) := '+' ++ '.join(f'{nm}_{i}' for i in range(len(parts))))
split('polys','Poly',[f(pol(p)) for p in P],6)
split('ats','Poly × ℕ',[f((pol(N.items() if isinstance(N,dict) else N),b)) for N,b in S['atoms']],12)
for i,(a,ex,num) in enumerate(terms): split(f'num{i}','List ℤ × List (ℕ × ℕ)',[f((list(c),[tuple(z) for z in m])) for c,m in num],20)
print('def data : Data := ⟨polys, ats, '+f(S['nu'])+', ['+', '.join(f'⟨{a}, {f([tuple(e) for e in ex])}, num{i}⟩' for i,(a,ex,num) in enumerate(terms))+']⟩')
print(f'def crit : List (ℕ × List (List ℕ)) := {f(crit)}')
print('''def bit (b i : ℕ) : ℤ := if b.testBit i then 1 else 0
/-- The ray of the subset `b` of the eight parameters, `1/s` (bit 8) and `1` (bit 9). -/
def bv (b : ℕ) : List ℤ := (List.range 8).map (fun i => 2 * (bit b i - bit b 9)) ++ [bit b 9 - bit b 8]
def mn (v : List ℤ) (p : Poly) : ℤ := match p with
  | [] => 0
  | m :: p => p.foldl (fun s m => min s (idot m.1 v)) (idot m.1 v)
noncomputable def il {β : Type} (l : List ℤ) (f : List ℤ → β) : β := match l with
  | [] => f []
  | a :: l => is a fun a => il l fun l => f (a :: l)
/-- All orders are positive: no cancellation needed. -/
noncomputable def triv (S : Data) (b : ℕ) : Bool :=
  il (bv b) fun v => il (S.P.map fun p => mn v p) fun oP => il (S.atoms.map fun a => mn v a.1) fun oN =>
    let r : Ray := ⟨v, oP, [], oN, [], []⟩
    (tabO S r).strict fun T => S.margOK 1 6 1 34 r && S.terms.all fun X => r.flat X ||
      is (idot S.nu v - 2 * oP.getD X.u 0) fun p => X.num.all fun m => decide (0 < ordT 0 T p m.2)
/-- Exchange axiom for the supports without `y`; `y` is a common factor or absent. -/
def supp (m : List ℕ) : ℕ := (m.take 8).foldr (fun a s => 2 * s + a) 0
def exch (p : Poly) : Bool := let l := p.map fun m => supp m.1
  (p.all fun m => (m.1.take 8).all (· ≤ 1)) && (p.all fun m => m.1.getD 8 0 == ((p.headD ([], 0)).1.getD 8 0)) &&
  l.all fun a => l.all fun b => (List.range 8).all fun i => !(a.testBit i && !b.testBit i) ||
    (List.range 8).any fun j => b.testBit j && !a.testBit j && l.contains (a - 2 ^ i + 2 ^ j)
def sgn (S : Data) (ex : List (ℕ × ℕ)) (b : ℕ) : ℕ × ℕ := let v := bv b
  let o := ex.map fun e => mn v (S.p e.1) - mn v (S.p e.2)
  (o.foldr (fun x s => 2 * s + if 0 < x then 1 else 0) 0, o.foldr (fun x s => 2 * s + if x < 0 then 1 else 0) 0)
def exs (S : Data) : List (ℕ × ℕ) := (S.terms.flatMap fun X => X.ex).dedup
/-- No exponent piece has both signs on two nested subsets. -/
noncomputable def nest (T : Tab (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool
  | 0, b, c => let x := T.get (0, 0) b; let y := T.get (0, 0) c
    Nat.beq (Nat.land x.1 y.2) 0 && Nat.beq (Nat.land x.2 y.1) 0
  | n + 1, b, c => nest T n (2 * b) (2 * c) && nest T n (2 * b) (2 * c + 1) && nest T n (2 * b + 1) (2 * c + 1)
def grp (S : Data) (b : ℕ) (g : List (List ℕ)) (c : ℕ) : Bool :=
  !(Nat.land b c == b || Nat.land b c == c) || c == 0 || c == 1023 ||
    let v := bv c; let r : Ray := ⟨v, S.P.map fun p => mn v p, [], [], [], []⟩
    g.all fun g => let X := S.tm (g.headD 0); g.all fun i => r.flat (S.tm i) == r.flat X && r.oP.getD (S.tm i).u 0 == r.oP.getD X.u 0
set_option profiler true
''')
if part=='triv': print(f'theorem t_triv : ((List.range {1023//int(step)}).all fun k => (crit.any fun c => c.1 == {step} * k) || k == 0 || triv data ({step} * k)) = true := by decide +kernel')
if part=='all':
    for i in range(16): print(f'theorem t_all{i} : ((List.range 64).all fun k => (crit.any fun c => c.1 == {64*i} + k) || {64*i} + k == 0 || {64*i} + k == 1023 || triv data ({64*i} + k)) = true := by decide +kernel')
if part=='crit':
    ps=[dict(p) for p in P]; at=[(dict(map(lambda z:(tuple(z[0]),z[1]),N.items() if isinstance(N,dict) else N)),b) for N,b in S['atoms']]; rows=[]
    for b,cl in crit:
        v=B.RAY[b]; o=lambda m:sum(x*y for x,y in zip(m,v)); oP=[min(map(o,p)) for p in ps]; oN=[min(map(o,N)) for N,_ in at]
        LP=[{m:c for m,c in p.items() if o(m)==z} for p,z in zip(ps,oP)]; LN=[{m:c for m,c in N.items() if o(m)==z} for (N,_),z in zip(at,oN)]
        ms=[sum(1<<i for i,m in enumerate(p) if o(m)==z) for p,z in zip(ps,oP)]; eq=lambda x,y:{k:c for k,c in x.items() if c}=={k:c for k,c in y.items() if c}; rep=[]
        for i in range(len(at)):
            if eq(LN[i],LP[at[i][1]]): rep.append(0); continue
            j=next((j for j in range(i) if rep[j]==j+1 and oN[i]-oP[at[i][1]]==oN[j]-oP[at[j][1]] and eq(K.pmul(LN[i],LP[at[j][1]]),K.pmul(LN[j],LP[at[i][1]]))),i); rep.append(j+1)
        rows.append('⟨'+', '.join(map(f,[list(v),oP,ms,oN,rep,cl]))+'⟩')
    split('rays','Ray',rows,1)
    for i in range(len(rows)): print(f'theorem t_crit{i} : (rays_{i}.all fun r => data.rayF r && rayVF data r && data.margOK 1 6 1 34 r) = true := by decide +kernel')
if part=='comb': print('''theorem t_wf : data.wfOK 9 = true := by decide +kernel
theorem t_exch : (((data.terms.flatMap fun X => X.u :: X.ex.flatMap fun e => [e.1, e.2]) ++ data.atoms.map Prod.snd).dedup.all fun k => exch (data.p k)) = true := by decide +kernel
theorem t_grp : (crit.all fun c => (List.range 1023).all (grp data c.1 c.2)) = true := by decide +kernel''')
if part=='sgn': print('theorem t_sgn : (let T := Tab.of ((List.range 1024).map fun b => if b == 0 || b == 1023 then (0, 0) else sgn data (exs data) b); nest T 10 0 0) = true := by decide +kernel')
print('end QED.ThreeLoopE.ThmR.Braid')
