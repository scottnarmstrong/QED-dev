"""Lean files of the reductions of labels of the sector 0 of `shell` to master integrals.
usage: reduction.py NAME...    NAME = b6 or b58; reads start/NAME.wire and start/NAME.in (certificate.py), writes StartRed/"""
import sys,re,os; sys.dont_write_bytecode=True
from shell import EMB,H,SECS,paths
import sympy as sp, emit as E, link as K
from exist import wrap,li
K.sectors=lambda:SECS
from perm import perm,key0,JO
e=sp.Symbol('d')
def pol(p):
    q=sum(c*e**a for a,b,z,c in p); assert all(b==z==0 for a,b,z,c in p); return q
def lean(q):
    c,fs=sp.factor_list(q,e); o=[]
    for f,m in fs:
        t=''
        for (a,),x in sp.Poly(f,e).terms():
            x=int(x); mon='' if a==0 else 'd' if a==1 else f'd ^ {a}'
            t+=(' - ' if x<0 else ' + ' if t else '')+(str(abs(x)) if not mon else mon if abs(x)==1 else f'{abs(x)} * {mon}')
        t=t.strip(); s='d' if f==e else f'({t})'; o.append(s if m==1 else f'{s} ^ {m}')
    c=int(c); neg=c<0; c=abs(c); s=' * '.join(([str(c)] if c!=1 or not o else [])+o); return neg,s
def master(n):
    N=sum(x>0 for x in n); assert max(n)==1
    for i,(m,v) in enumerate(EMB):
        if len(v)==N:
            try: return m,i+1,perm(0,n,i+1,(1,)*N)
            except Exception as x: assert 'no symmetry' in str(x)
    raise Exception(n)
def main(name):
    D=str(paths.WORK/'start')+'/'
    C=E.Cert(D+f'{name}.wire',D+f'{name}.in'); S,mv,sy,zr=K.link(C,0); a,b,z=K.texts(0,S,mv,sy,zr)
    L,args,R=E.emit(C,'explicit'); X=name.upper(); ns=f'QED.FourLoop.SetThree.Num.StartRed.{X}'
    (tn,tp),=C.tg; assert pol(tp)==1
    body='\n'.join(L).replace('\n/-- ','\n\n/-- ')
    body=body.replace('/-- The sectors which vanish, by the bits 3 of the digits of the components which are not positive. -/','/-- The sectors which vanish: bit 3 of a digit marks a component which is not positive. -/')
    for n,t in {'small':'The sizes.','arith':'The columns cancel, and the first rows carry the two sides of the result.','link':'The entries of the columns are entries of the relations.','count_cols':'The number of entries of the columns.','count_rows':'The number of entries of the relations.','labels_ok':'The labels of the columns differ.'}.items(): body=re.sub(rf'\n*\ntheorem {n} ',f'\n\n/-- {t} -/\ntheorem {n} ',body)
    body=body.replace('rels codes rows q ','rels codes rows q\n    ')
    body=re.sub(r'^/-- .*-/$|^  \[?.*$|^def .*$',lambda m:m[0],body,flags=re.M)
    def w(t):
        o=[]
        for l in t.split('\n'): o.append(l if len(l)<=100 else wrap(l))
        return '\n'.join(o)
    ls=lambda n,ty,xs,d:f'/-- {d} -/\n'+wrap(f'def {n} : {ty} := [\n  '+',\n  '.join(xs)+']')
    q=sp.factor(pol(C.q)); ms=[(n,pol(p)) for n,p in C.ms]; g=sp.gcd_list([q]+[p for _,p in ms]); s0=(-1)**sum(tn)
    if sp.LC(sp.Poly(sp.cancel(q/g),e))<0: g=-g
    rhs='';M=[]
    for n,p in ms:
        m,k,pm=master(n); N=sum(n); M.append((n,m,k,pm)); neg,s=lean(sp.cancel(p/g)*s0*(-1)**N); rhs+=(' - ' if neg else ' + ' if rhs else '')+f'{s} * shell.value d t {key0(k,(1,)*N)}'
    rhs=rhs.replace(' - ','-',1) if rhs.startswith(' - ') else rhs
    ne,qs=lean(sp.cancel(q/g)); assert not ne
    sg=lambda x:'-1' if x%2 else '1'
    doc=lambda n:', '.join(f'`I{m}`' for _,m,_,_ in M)
    tk=key0(0,tn)
    def sv(n): return f'secVal_shell (d := d) (t := t)\n    (l := {li(n)}) (κ := {key0(0,n)}) (s := {sum(n)})\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)'
    t=H+f'''public import QED.FourLoop.SetThree.Num.StartRed.Basic

/-!
# The label `{li(tn)}` on the mass shell: reduction to master integrals

The value of the label is a combination of the masters {doc(0)}, with rational functions
of the dimension as coefficients (`reduction`). The certificate is a list of multipliers for the
relations from moves of the loop momenta and from symmetries; it is checked by the kernel.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace {ns}

noncomputable section

'''
    t+=w(body)+'\n\nend\n\n'
    t+=ls('moves','List (ℕ × ℤ × Mov)',a,'The moves: the number of the relation, a sign, and the changes of the nine variables.')+'\n\n'
    t+=ls('syms','List (Perm × List (ℕ × ℕ))',b,'The symmetries, with the rows and the labels which they connect.')+'\n\n'
    t+=ls('vanish','List Zer',z,'The vanishing labels.')+'\n\n'
    for n,dd,s in (('moves_ok','Every template is the relation of a move.','moves.all (relOk shell 0 rels) = true'),('syms_ok','The symmetries hold.','syms.all (symOk shell 0 rels) = true'),('rows_ok','Every row belongs to a move or to a symmetry.','rows.all (rowOk (shell.sec 0).N moves syms) = true'),('vanish_ok','Every listed set of zeros is one of the sets of vanishing labels.','zeroOk shell 0 vanish zeros = true')):
        t+=f'/-- {dd} -/\ntheorem {n} : {s} := by\n  decide +kernel\n\n'
    t+=f'''/-- The checks of the certificate. -/
theorem checks : Checks {args} :=
  ⟨small, arith, link, count_cols, count_rows, labels_ok⟩

'''
    for n,m,k,pm in M:
        N=sum(n)
        t+=f'/-- The master `I{m}`: the label `{li(n)}`. -/\ntheorem value_I{m} {{d t : ℝ}} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :\n    shell.value d t {key0(0,n)} = shell.value d t {key0(k,(1,)*N)} :=\n  value_perm_shell (r := '+wrap(pm).replace('\n','\n    ')+')\n    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)\n\n'
    t+=f'''/-- **The reduction** of the label `{li(tn)}`. -/
'''+wrap(f'''theorem reduction {{d t : ℝ}} (hd : Irr d) (h4 : 4 < d) (h5 : d < 5) (ht : 0 < t) : ({qs} : ℂ) * shell.value d t {tk} = {rhs} := by''').replace('/--','/--')+'\n'
    gg=[sp.Poly(f,e) for f,_ in sp.factor_list(g,e)[1]]; fp=[lean(f.as_expr())[1].strip('()') for f in gg]
    ngs=''
    for i,(f,p) in enumerate(zip(gg,fp)):
        neg=f.eval(sp.Rational(9,2))<0; ngs+=f"  have g{i} : ({p} : ℂ) ≠ 0 := by\n    have h : ({p} : ℝ) ≠ 0 := by "+(f"{'nlinarith' if f.degree()>1 else 'linarith'}" if 0 else '')+f"exact ne_of_{'lt' if neg else 'gt'} (by {'nlinarith' if f.degree()>1 else 'linarith'})\n    exact_mod_cast h\n"
    cc,ffs=sp.factor_list(g,e)
    t+='  have h0 : 0 < d := by linarith\n'+ngs
    t+=f'''  have h := checks.reduction _ _ _ _ (solves_sector h0 hd ht.le (shell_fine hd ht (by norm_num))
    rfl le_rfl small moves_ok syms_ok rows_ok vanish_ok 0)
  have e0 := {sv(tn)}
'''
    for i,(n,m,k,pm) in enumerate(M): t+=f'  have e{i+1} := {sv(n)}\n'
    ms=''.join(f' {x},' for x in re.findall(r'def (masters\d+) ',t))+(' List.map_append, List.sum_append,' if 'def masters0' in t else '')
    t+=f'''  simp only [q, target, masters,{ms} List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Poly3.eval, {', '.join(f'e{i}' for i in range(len(M)+1))}, {', '.join(f'value_I{m} hd h0 ht' for _,m,_,_ in M)}] at h
  norm_num at h
  have g : ({' * '.join([str(cc)]+[f'({p}) ^ {m}' for p,(_,m) in zip(fp,ffs)])} : ℂ) ≠ 0 := by
    exact {'mul_ne_zero ('*len(fp)}by norm_num{''.join(f') (pow_ne_zero _ g{i})' for i in range(len(fp)))}
  refine mul_left_cancel₀ g ?_
  linear_combination ({s0} : ℂ) * h

end {ns}

end
'''
    os.makedirs(f'{paths.OUT}/StartRed',exist_ok=True)
    t='\n'.join(l if len(l)<=100 or l.startswith('/--') else wrap(l) for l in t.split('\n'))
    if t.count('\n')>1400:
        ST='noncomputable section\n\n'; i=t.index(ST)+len(ST); j=t.index('/-- The sizes. -/'); pre,dat,post=t[:i],t[i:j],t[j:]
        bl=re.split(r'\n(?=(?:/--|def ))',dat); parts=[[]]
        for k_,x in enumerate(bl):
            if sum(y.count('\n')+1 for y in parts[-1])+x.count('\n')>1300 and not parts[-1][-1].endswith('-/'): parts.append([])
            parts[-1].append(x)
        imp='public import QED.FourLoop.SetThree.Num.StartRed.'
        for k_,p_ in enumerate(parts):
            a_=pre.replace(imp+'Basic',imp+('Basic' if k_==0 else f'{X}Data{k_-1}')); a_=a_[:a_.index('/-!')]+f'/-!\n# The label `{li(tn)}` on the mass shell: data of the certificate, part {k_+1}\n\nThe data are read by the functions of `QED.Algebra.CompactCert.Core`.\n-/'+a_[a_.index('-/',a_.index('/-!'))+2:]
            open(f'{paths.OUT}/StartRed/{X}Data{k_}.lean','w').write(a_+'\n'.join(p_).strip()+f'\n\nend\n\nend {ns}\n\nend\n')
        t=pre.replace(imp+'Basic',imp+f'{X}Data{len(parts)-1}')+post
    open(f'{paths.OUT}/StartRed/{X}.lean','w').write('\n'.join(l if len(l)<=100 or l.startswith('/--') else wrap(l) for l in t.split('\n')))
    print(name,'gcd',g,'lines',t.count('\n'),'long',sum(len(l)>100 for l in t.split('\n')),'q',qs,'rhs',rhs)
if __name__=='__main__':
    for x in sys.argv[1:]: main(x)
