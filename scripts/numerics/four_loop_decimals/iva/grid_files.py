"""Writes the data files of the sum over the grid, SetFourA/Num/Grid/: Rules<k> (Gauss rules),
Constants<k>, Cells (grid and pieces), Rows<k> (one theorem per row), Sum, Final. The kernel tests all
numbers.

usage, with the grid file grid20.json in the current directory:
  grid_files.py N DIR count        prints the number of row theorems
  grid_files.py N DIR rows A B     computes the rows A <= q < B of the job list into DIR/rows/A.json
  grid_files.py N DIR some Q...    computes the rows numbered Q... into DIR/rows/
  grid_files.py N DIR files        writes all files into DIR/lean/ from the rows
  grid_files.py N DIR part K...    writes Rows<K>.lean into DIR/lean/ from the rows listed in
                                   DIR/parts.json (the rows of each such file)"""
import sys,json,os,glob,re
from fractions import Fraction
from flint import arb
from grid_rows import *
from repository import NUM
from lean_text import num,wrap,constants
import gauss_rules as rules
N=int(sys.argv[1]);D0=sys.argv[2];rest=sys.argv[3:]
G=Gen(N,share='.05');MARGIN=6       # half width of the bounds of a row: 6 * .05 * 10^-N * (its share of the nodes)
MOD='QED.FourLoop.SetFourA.Num.Grid.';NS='QED.FourLoop.SetFourA.Num.GridData'
SEC=(.25,.0232,.00499,.000628);LIMIT=150;MAXLINES=1500      # seconds per row, shape, node, node * (P/100)^2 (fit of 68 whole rows, 56 to 272 bits); aimed kernel time of a file; largest number of lines
MAXN=int(os.environ.get('MAXN','1300'))            # nodes in one theorem (working memory)
def cut(c):
    k=-(-c[4]*c[6]//MAXN);return [(c[4]*q//k,c[4]*(q+1)//k) for q in range(k)]
jobs=[(p,i,a,b) for p,c in enumerate(G.cells) for i in range(c[2]) for a,b in cut(c)]
sec=lambda r:SEC[0]+SEC[1]*r['shapes']+r['nodes']*(SEC[2]+SEC[3]*(r['P']/100)**2)
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

%s

/-!
%s

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
%s
namespace %s

'''
def lines(t):return t.count('\n')
def write(name,imports,doc,body):
    t=HEAD%('\n'.join('public import '+i for i in imports),wrap(doc),'open QED.Quadrature.Residual (join)\n' if '(join ' in body else '',NS)+wrap(body.strip('\n'))+'\n\nend %s\n'%NS
    assert lines(t)<=MAXLINES,(name,lines(t));open('%s/lean/%s.lean'%(D0,name),'w').write(t)
def rulename(n):return 'gaussRule%d'%n
def tree(L):                                      # balanced sum of neighbouring bounds
    if len(L)==1:return L[0]
    h=len(L)//2;return '(%s.join %s)'%(tree(L[:h]),tree(L[h:]))
def pack(items,size):                             # greedy distribution of (text, seconds, lines) in files
    out=[];cur=[]
    for q in items:
        if cur and (sum(x[1] for x in cur)+q[1]>LIMIT or sum(x[2] for x in cur)+q[2]>size):out.append(cur);cur=[]
        cur.append(q)
    return out+[cur]
def rowtext(r):
    return 'theorem rowBound%d : RowSum cellPiece%d %d %d 0x%x 0x%x :=\n  rowCheck_sound constants%d_valid (E := rowFormat %d %d %d %d)\n    (hints := %s) (by decide +kernel)\n\n'%(r['q'],r['p'],r['s'],r['u'],r['lo'],r['hi'],r['P'],r['D'],r['B'],r['W'],r['T'],num(r['hints']))
def constants_imports(f):
    """the Constants modules which hold the precisions of the rows f"""
    where=constants_files()
    return [MOD+c for c in sorted({where[r['P']] for r in f})]
def constants_files():
    """precision -> name of the Constants file: from the files written just before, or, for a part,
    from those in the repository"""
    out={}
    for d in (str(NUM/'Grid'),D0+'/lean') if rest[0]=='part' else (D0+'/lean',):
        for f in glob.glob(d+'/Constants*.lean'):
            for P in re.findall(r'def constants(\d+) : Constants',open(f).read()):out[int(P)]=os.path.basename(f)[:-5]
    return out
def row_file(k,f):
    """writes Rows<k>.lean for the rows f; returns the piece and the two bounds"""
    p=f[0]['p'];lo=sum(r['lo'] for r in f);hi=sum(r['hi'] for r in f)
    t=''.join(map(rowtext,f))+'theorem fileBound%d : RowSum cellPiece%d %d %d 0x%x 0x%x :=\n  %s.round (by decide +kernel) (by decide +kernel)\n'%(k,p,f[0]['s'],f[-1]['u'],lo,hi,tree(['rowBound%d'%r['q'] for r in f]))
    write('Rows%d'%k,[MOD+'Cells']+constants_imports(f),'# Group IV(a), the sum over the grid: rows of the piece %d, part %d'%(p,k),t)
    return p,lo,hi
def compute(qs):
    res=[]
    for q in qs:
        p,i,a,b=jobs[q];d=G.rowdata(p,i,a,b,margin=MARGIN);w=G.cells[p][4];d.update(q=q,p=p,s=i*w+a,u=i*w+b);res.append(d)
    os.makedirs(D0+'/rows',exist_ok=True);f='%s/rows/%06d.json'%(D0,qs[0]);json.dump(res,open(f+'.new','w'));os.replace(f+'.new',f)
def all_rows():
    return sorted(sum((json.load(open(f)) for f in glob.glob(D0+'/rows/*.json')),[]),key=lambda r:r['q'])
def write_all():
    R=all_rows()
    assert [r['q'] for r in R]==list(range(len(jobs))),'rows are missing'
    assert all((r['p'],r['shapes'])==(j[0],j[3]-j[2]) for r,j in zip(R,jobs))
    os.makedirs(D0+'/lean',exist_ok=True)
    K=N+23;ns=G.orders()
    Ps=sorted({r['P'] for r in R});parts={};mods=[]
    # rules
    it=[]
    for n in ns:
        pr=rules.rule(n,G.bits);E=rules.need(pr,G.bits,n-1);assert 2*(E+1)*10**K<=2**G.bits,('defect',n)
        t='/-- The rule with %d nodes: half of the nodes and weights, in units of `2 ^ (-%d)`. -/\ndef %s : Rule :=\n  ⟨%d, [%s]⟩\n\n'%(n,G.bits,rulename(n),G.bits,', '.join('⟨0x%x, 0x%x⟩'%q for q in pr))
        t+='theorem %s_fits :\n    IsRule %d %s.node %s.weight (1 / 10 ^ %d) :=\n  rule_fits (n := %d) (E := %d) (by decide +kernel) (by decide +kernel)\n\n'%(rulename(n),n,rulename(n),rulename(n),K,n-1,E)
        it.append((t,50*(n/446)**3+.3,lines(wrap(t))))
    fr=pack(it,1400)
    for k,f in enumerate(fr,1):write('Rules%d'%k,[MOD[:-5]+'NodeCheck'],'# Group IV(a), the sum over the grid: Gauss rules, part %d'%k,''.join(q[0] for q in f))
    # constants
    it=[(t,P/70,lines(t),P) for P in Ps for t in [constants(P)]];fc=pack(it,1400)
    for k,f in enumerate(fc,1):write('Constants%d'%k,[MOD[:-5]+'EvalLiteral',MOD[:-5]+'NodeCheck'],'# Group IV(a), the sum over the grid: logarithms, arctangents and series, part %d'%k,''.join(q[0] for q in f))
    # grid and pieces
    pan=lambda q:'.full' if q==-1 else '.step %d'%q if q<100 else '.last %d'%(q-100)
    ru=', '.join('(%d, ⟨%d, %d, %d, [%s]⟩)'%(c,s[0],s[1],s[2],', '.join('(%s, %d)'%(pan(q),n) for q,n in s[3])) for c,s in G.g['runs'])
    t='/-- The Gauss rules of the grid. -/\ndef gridRules : ℕ → Rule :=\n  lookupRule [%s]\n\n'%', '.join('(%d, %s)'%(n,rulename(n)) for n in ns)
    t+='/-- The grid. -/\ndef grid : Grid :=\n  gridOf (%d / %d) %d %d [%s]\n\n'%(G.a,G.b,G.g['left'],G.g['right'],ru)
    t+='/-- The formats of the rows. -/\ndef rowFormat (D B W T : ℕ) : Format := ⟨D, B, W, %d, %d, %d, T, %d, 2 ^ %d, %d⟩\n\n'%(GR,GS,SQ,G.Q,G.O,G.M)
    for k,c in enumerate(G.cells):
        t+='/-- The shapes number %d of the grid and their scales. -/\ndef cellPiece%d : Piece Cell := ⟨⟨%s, %d, %d, .%s, %d⟩, %d, %d⟩\n\n'%(k,k,'true' if c[0] else 'false',c[1],c[2],c[3],c[4],c[5],c[6])
    t+='/-- Bounds for the sum over neighbouring shapes of a piece. -/\nabbrev RowSum (p : Piece Cell) (s u lo hi : ℕ) : Prop :=\n  Between %d (2 ^ %d) (shapeTerm gridRules ((%d : ℕ) / (%d : ℕ)) p) s u lo hi\n\n'%(G.Q,G.O,G.a,G.b)
    t+='/-- The pieces of the grid. -/\ndef gridPieces : List (Piece Cell) :=\n  [%s]\n\n'%', '.join('cellPiece%d'%k for k in range(len(G.cells)))
    t+='theorem gridPieces_ok : piecesOk grid.left grid.right (fun k => cells (grid.shape k)) gridPieces =\n    true := by\n  decide +kernel\n\n'
    for n in ns:t+='theorem gridRule%d_fits : IsRule %d (gridRules %d).node (gridRules %d).weight (1 / 10 ^ %d) :=\n  %s_fits\n\n'%(n,n,n,n,K,rulename(n))
    t+='theorem gridRules_fit : (family gridRules).Fits grid ((1 / 10 ^ %d : ℚ) : ℝ) := by\n  have h := family_fits (F := gridRules) (g := grid) (δ := 1 / 10 ^ %d)\n    (O := [%s]) rfl (by\n    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]\n    exact ⟨%s⟩) (by decide +kernel)\n  push_cast\n  exact h\n'%(K,K,', '.join(map(str,ns)),', '.join('gridRule%d_fits'%n for n in ns))
    write('Cells',[MOD+'Rules%d'%k for k in range(1,len(fr)+1)]+['QED.Quadrature.ResidualCheck'],'# Group IV(a), the sum over the grid: the grid and its pieces',t)
    # rows
    files=[];cur=[];s=0
    for r in R:
        if cur and (s+sec(r)>LIMIT or cur[-1]['p']!=r['p']):files.append(cur);cur=[];s=0
        cur.append(r);s+=sec(r)
    files.append(cur);parts={}
    for k,f in enumerate(files,1):
        p,lo,hi=row_file(k,f);parts.setdefault(p,[]).append((k,lo,hi))
    # sum
    t='';lo=hi=n=0;T='Total.nil _ _ _ _';np=len(G.cells);tot=[]
    for p,c in enumerate(G.cells):
        l=sum(q[1] for q in parts[p]);h=sum(q[2] for q in parts[p]);m=c[2]*c[4];lo+=l;hi+=h;n+=m;tot.append((m,l,h))
        t+='theorem pieceBound%d : RowSum cellPiece%d 0 %d 0x%x 0x%x :=\n  %s.round (by decide +kernel) (by decide +kernel)\n\n'%(p,p,m,l,h,tree(['fileBound%d'%q[0] for q in parts[p]]))
    a=b=c0=0;S=8
    for q in reversed(range(0,np,S)):             # eight pieces in one step, so that no term is deep
        for p in reversed(range(q,min(q+S,np))):T='total_cons (%s) pieceBound%d (by decide +kernel)'%(T,p);a+=tot[p][0];b+=tot[p][1];c0+=tot[p][2]
        t+='theorem totalFrom%d : Total gridRules ((%d : ℕ) / (%d : ℕ)) %d (2 ^ %d)\n    (gridPieces.drop %d) %d 0x%x 0x%x :=\n  %s\n\n'%(q,G.a,G.b,G.Q,G.O,q,a,b,c0,T);T='totalFrom%d'%q
    q=G.Q+8;f=lambda x:Fraction(x-n*2**G.O,2**G.Q)*G.h;l,h=f(lo),f(hi);v=round((l+h)/2*2**q);e=int((h-l)/2*2**q)+2
    t+='/-- The value of the finite sum. -/\ntheorem gridSum_near : NodeSum (family gridRules) grid ((%d : ℤ) / 2 ^ %d) ((%d : ℤ) / 2 ^ %d) :=\n  nodeSum_of_total (a := %d) (b := %d) totalFrom0 (by norm_num [grid, gridOf]) gridPieces_ok\n    (by decide +kernel)\n'%(v,q,e,q,G.a,G.b)
    write('Sum',[MOD+'Rows%d'%k for k in range(1,len(files)+1)],'# Group IV(a), the sum over the grid: the finite sum',t)
    # result
    eps='6 / 10 ^ %d'%(N+1)
    t='theorem ruleError_check :\n    Budget.budgetCheck 256 Budget.provedBounds grid (1 / 10 ^ %d) (%s) = true := by\n  decide +kernel\n\n'%(K,eps)
    val='((%d : ℤ) / 2 ^ %d : ℝ)'%(v,q)
    M=N+2;dv=round(Fraction(v,2**q)*10**M);assert Fraction(6,10**(N+1))+Fraction(e,2**q)+abs(Fraction(v,2**q)-Fraction(dv,10**M))<=Fraction(1,10**N)
    t+='''/-- **The decimals of the coefficient of group IV(a)**, with the value as a binary fraction. -/
theorem coefficient_near {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVa C g) A) :
    |A - %s| ≤ 1 / 10 ^ %d :=
  coefficient_IVa_near_of hA ruleError_check gridRules_fit gridSum_near (by norm_num)

/-- **The coefficient of group IV(a) to %d decimals.** -/
theorem coefficient_decimals {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVa C g) A) :
    |A - %d / 10 ^ %d| ≤ 1 / 10 ^ %d := by
  have h : |A - %s| ≤ ((%s : ℚ) : ℝ) + ((%d : ℤ) / 2 ^ %d : ℝ) :=
    Link.coefficient_IVa_iff.1 hA ▸
      decimals (Budget.ruleError ruleError_check gridRules_fit) gridSum_near
  rw [abs_le] at h ⊢
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]
'''%(val,N,N,dv,M,N,val,eps,e,q)
    write('Final',[MOD+'Sum',MOD[:-5]+'Decimals'],'# Group IV(a): the decimals of the coefficient',t)
if rest[0]=='count':print(len(jobs))
elif rest[0]=='rows':compute(range(int(rest[1]),min(int(rest[2]),len(jobs))))
elif rest[0]=='some':compute([int(q) for q in rest[1:]])
elif rest[0]=='files':write_all()
elif rest[0]=='part':
    os.makedirs(D0+'/lean',exist_ok=True);R={r['q']:r for r in all_rows()};members=json.load(open(D0+'/parts.json'))
    for k,qs in members.items():
        if k in rest[1:]:row_file(int(k),[R[q] for q in qs])
