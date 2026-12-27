"""Writes the Lean data of an end (Num/Zero* or Num/Infinity*); arguments: end, output directory."""
import re
import sys,store,os,random; from math import lcm,factorial; from fractions import Fraction as F; import flint as fl
at,O=int(sys.argv[1]),sys.argv[2]; PX=['Zero','Infinity'][at]; NS='QED.FourLoop.QuenchedLoop.Num.'+PX; MOD='QED.FourLoop.SetOneD.Num'; TITLE='The end `y = %d`'%at
d=store.load(open('@W@/id/dec/num/data_%d.json'%at,'r')); n=30; random.seed(11+at)
num=lambda x:str(x) if x<10**6 else hex(x); iz=lambda x:num(x) if x>=0 else '-'+num(-x); ls=lambda x:'['+', '.join(x)+']'
salt=lambda x:num(x) if x<10**6 else '(Nat.shiftRight %s 64)'%hex(x<<64|random.getrandbits(64))
def wrap(s,ind='  '):
    o=[];cur=''
    for tk in s.split(' '):
        if cur and len(cur)+1+len(tk)>100: o.append(cur);cur=ind+tk
        else: cur=(cur+' '+tk) if cur else tk
    return '\n'.join(o+[cur])
def widths(P):
    cs=[c for q in P for c in q if any(c)]; return [max([abs(c[k]).bit_length() for c in cs if len(c)>k]+[1])+1 for k in range(max(map(len,cs)))]
def pk(c,ws):
    x=s=0
    for v,w in zip(c,ws): assert -(1<<(w-1))<=v<(1<<(w-1)); x|=(v+(1<<(w-1)))<<s; s+=w
    return x
uni=lambda c,w:'⟨%d, %s⟩'%(len(c),salt(pk(c,[w]*len(c)))) if any(c) else 'nil'
HEAD='/-\nReleased under Apache 2.0.\n-/\nmodule\n\n%s\n\n/-!\n# %s\n\n%s\n-/\n\n@[expose] public section\nnamespace %s\nopen QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check\n\n'
files={}
def mod(nm,imp,title,doc,body,nc=True):
    files[PX+nm]=HEAD%('\n'.join('public import '+i for i in imp),title,doc,NS)+('noncomputable section\n\n' if nc else '')+'\n'.join(body)+('\nend' if nc else '')+'\nend '+NS+'\nend\n'
def matrix(x,P,a,what,row):
    ws=widths(P); b=['/-- The widths of the stored coefficients of %s. -/\ndef width%s : List ℕ := %s\n'%(what,x,wrap(ls(map(str,ws))))]
    t=['/-- %s %d of %s. -/\ndef part%s%d : List Code := [\n  %s]\n'%(row,i,what,x,i,',\n  '.join('nil' if not any(c) else 'startUnpack %d width%s %d\n    %s'%(a,x,len(c),salt(pk(c,ws))) for c in q)) for i,q in enumerate(P)]
    doc='Integer data, read by the tests only. Each number is stored with 64 additional low bits, which are\nremoved by the shift; they only make the numbers easier to tell apart for the kernel.'
    gr=[[]]; 
    for z in t:
        if gr[-1] and sum(map(len,gr[-1]))+len(z)>900000: gr.append([])
        gr[-1].append(z)
    for q,z in enumerate(gr):
        last=q==len(gr)-1
        mod('%s%d'%(x,q),['QED.Quadrature.RegularEndWiden'] if q==0 else ['%s.%s%s%d'%(MOD,PX,x,q-1)],'%s: %s, part %d'%(TITLE,what,q+1),doc,(b if q==0 else [])+z+(['/-- %s, by %ss. -/\ndef mat%s : List (List Code) := %s\n'%(what[0].upper()+what[1:],row.lower(),x,wrap(ls('part%s%d'%(x,i) for i in range(n))))] if last else []))
    return '%s.%s%s%d'%(MOD,PX,x,len(gr)-1)
iS=matrix('S',d['S'],d['a'],'the matrix S','Row'); iU=matrix('U',d['U'],d['u'],'the matrix U','Column')
tbl=lambda T:'[\n    '+',\n    '.join(wrap(ls(map(str,x)),'      ') for x in T)+']'
b=['/-- Column %d of the numerators of the system. -/\ndef partN%d : List Code := %s\n'%(j,j,wrap(ls(uni(c,d['b']) for c in q))) for j,q in enumerate(d['N'])]+['/-- The numerators of the system, by columns. -/\ndef matN : List (List Code) :=\n  %s\n'%wrap(ls('partN%d'%j for j in range(n)))]
Fd=[(k,num(d[k])) for k in ('n','w','a','b','u','p','r','k','g')]+[('S','matS'),('N','matN'),('U','matU'),('D',uni(d['D'],d['b'])),('kap',wrap(ls(map(num,d['kap'])),'    ')),('res','[\n    '+',\n    '.join(wrap(ls('⟨%d, %s, %s⟩'%(q[0],num(q[1]),num(q[2])) for q in x),'      ') for x in d['res'])+']'),('f',wrap(ls(map(str,d['f'])))),('h',str(d['h'])),('tau',wrap(ls(map(num,d['tau'])),'    ')),('wt',wrap(ls(map(num,d['wt'])),'    '))]
for a_,e_ in (('nW','eW'),('nG','eG'),('nU','eU')): Fd+=[(a_,str(d[a_])),(e_,tbl(d[e_]))]
Fd+=[(k,num(d[k])) for k in ('tW','tG','tL','d','nD','eD','M','sq')]
b.append('/-- **The data of the end point.** -/\ndef data : Data where\n'+'\n'.join('  %s := %s'%x for x in Fd)+'\n')
mod('Data',[iS,iU,'QED.Quadrature.RegularEndData'],TITLE+': the system and all tables','The thirty functions in the order of `systemNum`.',b)
def test(nm,imp,th): mod(nm,['%s.%s%s'%(MOD,PX,i) if '.' not in i else i for i in imp],TITLE+': tests','Evaluated by the kernel.',['/-- %s -/\ntheorem %s : %s = true := by\n  decide +kernel\n'%x for x in th],False)
for q in range(3): test('One%d'%q,['Data'],[('The system, rows %d to %d.'%(10*q,10*q+9),'one%d'%q,'Data.block data.testOne %d 10 0 30'%(10*q))]); test('Two%d'%q,['Data'],[('The inverse, rows %d to %d.'%(10*q,10*q+9),'two%d'%q,'Data.block data.testTwo %d 10 0 30'%(10*q))])
test('Norm',['Data'],[('The size of U.','three','Data.block data.testThree 0 30 0 30'),('The weights and the normal form.','matrix_rows','all data.testRow 0 30'),('The denominator.','den','data.testD'),('The nilpotent matrix.','nil_','data.testNil')])
T=d['g']; Nt=1
for x in d['tau']: Nt=lcm(Nt,x)
nz=[[0 if i==j else (d['M']//d['kap'][i])*(d['res'][i][j][1]-d['res'][i][j][2]) for j in range(n)] for i in range(n)]; m=1<<d['sq']; pw=[fl.fmpz_mat([[int(i==j) for j in range(n)] for i in range(n)])]
for s in range(1,m): pw.append(pw[-1]*fl.fmpz_mat(nz))
f,h=d['f'],d['h']; u=lambda i,l,t:d['U'][l][i][t] if t<len(d['U'][l][i]) else 0
def eqz(q):
    i,a2,k=q; return [sum(u(i,l,(a2-f[l])//2)*(Nt//d['tau'][l])*int(pw[k][l,j]) for l in range(n) if f[l]<=a2 and (a2-f[l])//2<T) for j in range(n)]
if at==0:
    eqs=[(i,2*a+h,k) for i,a,k in store.load(open('@W@/id/dec/num/lead_0.json','r'))['eqs']]; R=fl.fmpz_mat([eqz(q) for q in eqs]); assert R.rank()==n; X=fl.fmpq_mat(R).inv(); dn=1
    for x in X.entries(): dn=lcm(dn,int(x.q))
    K=[[int(X[i,j].p)*(dn//int(X[i,j].q)) for j in range(n)] for i in range(n)]
    print('left inverse: N',Nt.bit_length(),'bits, K up to',max(abs(x).bit_length() for q in K for x in q),'bits, nonzero',sum(x!=0 for q in K for x in q),'den',dn.bit_length(),'bits')
else: eqs=[(29,h,0)]; K=[]; dn=1; print('row of J',sum(x!=0 for x in eqz(eqs[0])),'nonzero')
body=['/-- **The data of the leading terms.** The equations `(i, 2 a + %d, k)` compare the coefficients of\n`x ^ a (log x) ^ k` in the function `i`. -/\ndef leadData : LeadData where\n  T := %d\n  N := %s\n  pow := [\n    %s]\n  eqs := %s\n  K := [\n    %s]\n  den := %s\n'%(h,T,num(Nt),',\n    '.join('['+',\n      '.join(wrap(ls(iz(int(x)) for x in row),'        ') for row in q.tolist())+']' for q in pw),wrap(ls('(%d, %d, %d)'%q for q in eqs)),',\n    '.join(wrap(ls(map(iz,x)),'      ') for x in K),num(dn))]
mod('LeadData',['%s.%sData'%(MOD,PX),'QED.Quadrature.RegularEndTest'],TITLE+': the leading terms','The equations and the left inverse of their matrix.',body)
if at==0:
    Rl=[[int(x) for x in row] for row in R.tolist()]; ew=1+max(abs(x).bit_length() for r_ in Rl for x in r_); ww=2+max((sum(abs(K[i][t])*(30<<ew) for t in range(n))+dn).bit_length() for i in range(n)); print('table: width',ew,'products',ww)
    b_=['/-- The matrix of the integer equations, by rows. -/\ndef table : List Code := [\n  %s]\n'%',\n  '.join(uni(r_,ew) for r_ in Rl)]
    mod('Table',['%s.%sLeadData'%(MOD,PX),'QED.Quadrature.RegularEndInverse'],TITLE+': the matrix of the equations','The rows are tested in the next file.',b_)
    test('Pow',['LeadData'],[('The powers of the nilpotent matrix.','pow','data.testPow leadData'),('The equations.','equations','all (fun t => data.testEq (Data.eqn leadData t)) 0 30')])
    test('Lead',['Table'],[('The table of the equations.','table_rows','all (fun t => data.testTable leadData %d table t) 0 30'%ew),('The left inverse.','product','all (fun i => data.testProduct leadData %d %d table i) 0 30'%(ew,ww))])
else: test('Lead',['LeadData'],[('The powers of the nilpotent matrix.','pow','data.testPow leadData'),('The equation.','equations','data.testEq (29, data.h, 0)')])
os.makedirs(O,exist_ok=True)
def fold(s):
    o=[]
    for l in s.split('\n'):
        if len(l)>100 and ('0x' not in l or max(map(len,l.split()))<=90):
            i=' '*(len(l)-len(l.lstrip())); cur=''; r=[]; more=' ' if '0x' in l and l.lstrip().startswith('[') else '  '
            for tk in (re.split(r' (?=⟨)',l.strip()) if more==' ' and '⟨' in l else l.split()):
                if cur and len(i if not r else i+more)+len(cur)+1+len(tk)>((98 if '⟨' in l else 99) if more==' ' else 100): r.append((i if not r else i+more)+cur); cur=tk
                else: cur=(cur+' '+tk) if cur else tk
            o+=r+[(i if not r else i+more)+cur]
        else: o.append(l)
    return '\n'.join(o)
files={q:fold(s) for q,s in files.items()}
for q,s in files.items(): open(O+'/'+q+'.lean','w').write(s)
print({q:round(len(s.encode())/1e6,3) for q,s in files.items()},'total %.2f MB'%sum(len(s.encode())/1e6 for s in files.values()),'max lines',max(s.count('\n') for s in files.values()))
