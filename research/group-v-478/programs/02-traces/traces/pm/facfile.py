"""facfile.py ROOT PART ROW:LINE... : QED/FourLoop/GroupV/FactorRuns/Runs<PART>.lean (runs of lines of factors) and Lines<PART>.lean (their values, theorems of Lines.lean);
every row whose lines are all here is compared with ct.tr; every run is compared by program with its line"""
import sys,os,json,time; sys.dont_write_bytecode=True
import facgen,facmap,textgen4 as tg
from facgen import *
TMP=os.environ.get('TMPDIR',(os.getenv('QED_WORK') or os.getcwd())); BASE='QED.FourLoop.GroupV.FactorRuns'
class FF(File):
    def lean_notes(s,name):
        m=s.meta
        if m['X'] is not None: return super().lean_notes(name)
        nl=lambda l:'['+', '.join(map(str,l))+']'; pr=lambda l:'['+', '.join('(%d, %d)'%tuple(x) for x in l)+']'
        def cl(c):
            k=c[0]
            if k in ('dead','waste','fin'): return '.'+k
            if k=='start': return '.start %s .one'%pr(c[1])
            if k=='fld': return '.fld %d %s %s .one'%(c[1],pr(c[2]),'none' if c[3] is None else '(some %s)'%nl(c[3]))
            return '.%s .one'%k
        us=lambda u:'.'+' '.join(map(str,u)); A=s.notes[0][1]
        o=['/-- The scalar products of the momenta as sums of labels. -/\ndef %s.products : List (List (List (Nat × Int))) :=\n  [%s]\n'%(name,',\n    '.join('['+', '.join(pr(x) for x in r)+']' for r in A.G))]
        o.append('/-- The scalar products; there is no transfer. -/\ndef %s.par_0 : Par where\n  G := PackedSound.tab %s.products\n  W _ := []\n  ls := []\n'%(name,name))
        o.append('/-- The widths of the exponents in the register `r_%d`. -/\ndef %s.FY : List (Nat × Nat) := %s\n'%(m['Y'],name,pr(m['FY'])))
        for j,_,st0,tags,fin,en in s.notes:
            o.append('/-- The tags of the operations of the part %d. -/\ndef %s.tags_%d : List Tag := [%s]\n'%(j,name,j,',\n  '.join('.'+t if isinstance(t,str) else '.st (%s) [%s]'%(cl(t[0]),', '.join('(%s, %d)'%(us(u),i) for u,i in t[1])) for t in tags)))
            o.append('/-- The claims of the first registers of the part %d. -/\ndef %s.start_%d : List Cl := [%s]\n'%(j,name,j,', '.join(cl(c) for c in st0)))
        o.append('/-- The bits that must be zero in the register `r_%d` are zero. -/\ntheorem %s.clean_%d : clean %d (bad %s.FY .one) %s.r_%d = true := by decide +kernel\n'%(m['Y'],name,m['Y'],m['cleanY'],name,name,m['Y']))
        o.append('collect_run %s %d %d\n/-- The table of the scalar products has the right form. -/\ntheorem %s.gram_ok : PackedSound.okGram %s.products = true := by decide +kernel\n'%(name,m['runparts'],m['parts'],name,name))
        o.append('/-- The claims and the tags lead from the register `r_%d` to the labels in `r_%d`. -/\ntheorem %s.labels_ok : PackedSound.okLabC %s.par_0 %s.table [(%d, %s.FY)] %s.labels %d = true := by decide +kernel\n'%((m['Y'],m['end'])+(name,)*3+(m['Y'],name,name,m['end']))); return ''.join(o)
def text(J,name,lim=1e7):
    F=FF(); B=J.B; A=J.A; Y=J.Y; X=J.X
    B.hint={0:None,**{j+1:h for j,(_,_,h) in enumerate(B.steps)}}
    ids=F.program('r',B,[(j+1,'st',g_,prog,h,B.M[j][0]) for j,(g_,prog,h) in enumerate(B.steps)],{0:F.reg(('r',0),B.regs[0],*B.bd[0])},[Y] if X is None else [Y,X],lim); k=len(F.log)
    st={r:(prog,h,A.M[i][0]) for i,(r,_,prog,h) in enumerate(A.steps)}; A.hint={r:h for r,(_,h,_) in st.items()}; sr=[r for r in J.starts if r is not None]
    F.program('l',A,[(r,'rel',*A.rel[r]) if r in A.rel else (r,'st',0,*st[r]) for r in range(len(sr),J.end+1)],dict(zip(sr,[ids[Y]]+([] if X is None else [ids[X]]))),[r for r in (A.zero,J.end) if r is not None],lim)
    cl=[c for z in F.notes for c in z[2] if c[0]=='start']; FY=next(c[1] for c in cl if c[2][0]=='one'); FX=None if X is None else next(c[1] for c in cl if c[2][0]=='opn'); e=F.id['l',J.end]
    assert len(F.regs[e][3])==1 and F.regs[e][3][0][0]==0 and F.regs[e][3][0][1]>0,'the last register must be one block with head 0'     # table_of_register
    F.meta=dict(FY=FY,FX=FX,Y=ids[Y],X=None if X is None else ids[X],end=e,runparts=k,parts=len(F.log),cleanY=F.cleanN(ids[Y]),ls=A.ls); tg.name_[:]=['','','','']; h=tg.HEAD; tg.HEAD='%s%s%s%s'; fn='%s/fac_%d.txt'%(TMP,os.getpid())
    F.write(fn,name); tg.HEAD=h; t=open(fn).read(); os.remove(fn); return t,F.meta
HEAD1="""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

%s

/-!
%s
-/

set_option Elab.async false

@[expose] public section

"""
PT=lambda c:'.external' if c=='*' else '.unit' if c=='o' else '.photon %s'%c
def lemma(R,i,p,m,name):
    v='line%d_%d'%(R.n,i); h=R.host; q=name; ph='['+', '.join(sorted({c for c in p if c.isdigit()}))+']'; w='['+', '.join(map(str,R.w))+']'
    x={'mass':'(.mass %s %d)'%(w,R.j),'charge':'(.vertex false %s %s %d %d)'%(w,R.place,R.j,R.k),'pauli':'(.vertex true %s %s %d %d)'%(w,R.place,R.j,R.k)}[R.kind]
    o='/-- The line `%s` on the host %d. -/\ndef %s : List (Word.Point 4) := [%s]\n'%(p,h,v,', '.join(map(PT,p)))
    st='theorem value%d_%d (d : ℝ) :\n    (monomial (baseExponents %s\n        (lineNos Host%d.num (%s.map toLinePoint) ++ %s.par_0.ls)) : HostLabels) *\n        labelValue d %s.r_%d =\n      ((%d : ℚ) : ℝ) • lineLabels (hostPhotons %d) (hostDots %d) d %s %s :=\n'%(R.n,i,ph,h,v,q,q,m['end'],64 if m['X'] is not None else 16,h,h,x,v)
    K='(by decide +kernel)'
    if m['X'] is not None:
        b='  pauli_line (M := Host%d.products) (P := %s.par_0) (T := %s.table) (ps := %s.parts) (i := %d) (j := %d) (e := %d) (FY := %s.FY) (FX := %s.FX) (qs := %s.labels) (Host%d.matches_num d) (hostPhotons_spec %d).1 %s rfl %s.gram_ok %s %s %s %s.reg_zero %s.tested %s %s.entry_%d %s.entry_%d %s.entry_%d %s.clean_%d %s.clean_%d %s.labels_tested %s.labels_ok %s %s %d %d'%(h,q,q,q,m['Y'],m['X'],m['end'],q,q,q,h,h,K,q,K,K,K,q,q,K,q,m['Y'],q,m['X'],q,m['end'],q,m['Y'],q,m['X'],q,q,w,R.place,R.j,R.k)
    else:
        b='  %s_line (M := Host%d.products) (P := %s.par_0) (T := %s.table) (ps := %s.parts) (rs := [(%d, %s.FY)]) (qs := %s.labels) (e := %d) (Host%d.matches_num d) (hostPhotons_spec %d).1 %s %srfl %s.gram_ok %s %s.reg_zero %s.tested %s ⟨⟨_, by rw [%s.entry_%d]; exact %s.clean_%d⟩, trivial⟩ %s.labels_tested %s.labels_ok %s.entry_%d %s'%(R.kind,h,q,q,q,m['Y'],q,q,m['end'],h,h,K,'(by decide) ' if R.kind=='charge' else '',q,K,q,q,K,q,m['Y'],q,m['Y'],q,q,q,m['end'],w+(' %s %d %d'%(R.place,R.j,R.k) if R.kind=='charge' else ' %d'%R.j))
    return o+'/-- **The value of this line in the factor `%s`**, from its run. -/\n'%R.fac+wrap(st)+re.sub(r'\x01',' ',wrap(re.sub(r'\([^()]*(?:\([^()]*\)[^()]*)*\)|⟨.*⟩',lambda m:m[0].replace(' ','\x01'),b)))+'\n'
if __name__=='__main__':
    root,part=sys.argv[1:3]; q={r.n:r for r in facmap.rows()}; L=collections.OrderedDict()
    for a in sys.argv[3:]: n,_,i=a.partition(':'); L.setdefault(int(n),[]).extend([int(i)] if i else range(len(q[int(n)].lines)))
    o=[]; th=[]; log=[]; T=None
    for n,ii in L.items():
        R=q[n]; js=[]
        for i in ii:
            p,nos=R.lines[i]; J=run(line(R.kind,R.host,p,nos)); js.append(J); name='run%d_%d'%(n,i); t,m=text(J,name); o.append('/-! ### The line `%s` of the factor `%s` on the host %d -/\n'%(p,R.fac,R.host)+t); th.append(lemma(R,i,p,m,name)); log.append(dict(row=n,line=i,points=p,lanes=J.lanes,labels=J.lablanes,records=J.records,**m))
        if len(ii)==len(R.lines):
            T=T or table(); c=check(R,T,js); assert c[0]=='ratio' and len(c[1])==1,(n,c); print(n,*c)
        else: print(n,'lines',ii,'only, no comparison')
    d=root+'/QED/FourLoop/GroupV/FactorRuns'; os.makedirs(d,exist_ok=True); ns='namespace %s\nopen QED.FourLoop.LineTrace QED.FourLoop.LineTrace.PackedTest\nopen QED.FourLoop.LineTrace.PackedTest.Lab\n\n'%BASE
    open('%s/Runs%s.lean'%(d,part),'w').write(HEAD1%('public import QED.FourLoop.LineTrace.PackedClosedTests\npublic import QED.FourLoop.LineTrace.PackedReader',"# Runs of the factors of the counterterm products, part %s\n\nEach `run<n>_<i>` is a run of the packed test for the line `i` of the factor `n`: the trace and the\nchange from scalar products to labels, in the form of `PackedReader`. Written by a program."%part)+ns+'\n'.join(o)+'\nend %s\n'%BASE)
    open('%s/Lines%s.lean'%(d,part),'w').write(HEAD1%('public import QED.FourLoop.GroupV.TraceLabels.HostData\npublic import QED.FourLoop.GroupV.TraceLabels.FactorLines\npublic import %s.Runs%s'%(BASE,part),"# Values of the lines of factors from their runs, part %s\n\nFor each run of the part: its line, and the theorem that the last register is the value of the line,\nup to the monomial of the photons and lines and a number. Written by a program."%part)+'open QED.DimReg.GaussCert\nopen QED.FourLoop.LineTrace (lineNos massTerms chargeTerms)\nopen QED.FourLoop.LineTrace.PackedSound\nopen QED.FourLoop.GroupV.TraceLabels\nopen QED.FourLoop.GroupV.Word hiding Point\n\nnamespace %s\n\n'%BASE+'\n'.join(th)+'\nend %s\n'%BASE)
    json.dump(log,open(PM+'text/meta/fac%s.json'%part,'w')); print('OK',part,len(log),'runs, lanes',sum(x['lanes']+x['labels'] for x in log))
