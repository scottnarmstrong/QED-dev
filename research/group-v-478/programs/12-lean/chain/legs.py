"""legs.py below|above system | below|above leg K : the data of the legs of a row in repository form (from genlegs.py). The cuts stand in the set file."""
import sys,json,os,pickle,textwrap
from conf import *; W=1000
HEAD='/-\nCopyright (c) 2026 Scott Armstrong. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: Scott Armstrong\n-/\nmodule\n\n'
def system(sub):
    t=json.load(open(V+'sys_%s.json'%sub)); return dict(N=t['N'],K=1,o=[0]*t['N'],cols=[dict(e=[[int(a) for a in q['e'][0]]],ent=[[i,[[int(a) for a in p[0]]]] for i,p in q['ent']]) for q in t['cols']])
pl=lambda p:','.join(map(str,p))
def top(imps,doc,r,opens=''): return HEAD+''.join('public import %s\n'%i for i in imps)+'\n/-!\n'+doc+'\n-/\n\n@[expose] public section\n\nset_option linter.style.longLine false\n\nnamespace QED.FourLoop.GroupV.%s.%s\n\nopen QED.FourLoop.Passage QED.FourLoop.Passage.Leg%s\n\nnoncomputable section\n\n'%(NS,r['dir'],opens)
def end(r): return 'end\n\nend QED.FourLoop.GroupV.%s.%s\n'%(NS,r['dir'])
def write(r,name,t):
    os.makedirs(T+r['dir'],exist_ok=True); p=T+r['dir']+'/'+name+'.lean'; open(p,'w',encoding='utf8').write(t); print(r['dir'],name,'%.2f MB'%(os.path.getsize(p)/1e6),flush=True)
def gen_system(r):
    S=system(r['sub']); m1,m2=rl.col_sums(S); N=S['N']
    cols=[';'.join([pl(c['e'][0])]+['%d:%s'%(i,pl(ps[0])) for i,ps in c['ent']]) for c in S['cols']]
    doc='''# The system of %s

The %d functions of this row satisfy a system of linear differential equations with polynomial
coefficients. One column belongs to each function: the leading polynomial, and the entries with
their polynomials; the lowest coefficient stands first. The columns are written as a text, in the
form that `QED.FourLoop.GroupV.Rows.StoredText` describes. The legs of the row are tested with
these columns.'''%(r['name'],N)
    t=top(['QED.FourLoop.Passage.RowLegCheck','QED.FourLoop.GroupV.Rows.StoredText'],doc,r)
    t+='stored_columns system "\n'+'\n'.join(cols)+'"\n\n'
    t+='/-- The number of the functions of the row. -/\nabbrev size : ℕ := %d\n\n'%N+('' if not r['parted'] else '/-- The system has one column for each function. -/\ntheorem length_system : system.all.length = size := by decide +kernel\n\n')
    t+='/-- A bound of the sum of the absolute coefficients of each leading polynomial. -/\ndef leadSum : ℕ := %d\n\n/-- A bound of the sum of the absolute coefficients of the entries of each column. -/\ndef entrySum : ℕ := %d\n\n'%(m1,m2)
    t+='/-- **The bounds of the sums of the coefficients** hold for all columns. -/\ntheorem sumTest_system : sumTest system.all leadSum entrySum = true := by decide +kernel\n\n'
    write(r,'System',t+end(r))
def leg(r,k):
    """the blocks of the leg k: (number, data, U as words, Block fields, A)"""
    S=system(r['sub']); L=pickle.load(open(V+'leg_%s.pkl'%r['legs'][k],'rb')); far=L['kind']=='far'; o=[]
    for b,B in enumerate(L['blocks']):
        x=rl.leg_data(S,B,far); us=[]
        for a,q,kk,n,v in x['U']:
            l=[]; assert not kk and n==1
            while v: l.append(str(v&((1<<W)-1))); v>>=W
            assert far or (a,q)==(0,x['D']+1)
            us.append(('%d:%d:'%(a,q) if far else '')+','.join(l or ['0']))
        o.append((x,us,B.get('A',0)))
    return S,far,o
def cuts(S,n):
    """the columns in n parts of nearly equal cost"""
    cost=[sum(len(q) for i,p in c['ent'] for q in p)+30 for c in S['cols']]; tot=sum(cost); cut=[0]; s=0
    for j,c in enumerate(cost):
        s+=c
        if s>=tot*len(cut)/n and len(cut)<n: cut.append(j+1)
    return cut+[S['N']]
def wrapped(t,ind):
    o=[]; l=''
    for w in t.split(' '):
        if len(l)+len(w)+1>98: o.append(l); l=ind+w
        else: l=(l+' '+w) if l else w
    return '\n'.join(o+[l])
def interval(r,k,far): p=r['pts']; return ('`t ≥ %s`'%p[k]) if far else '`%s ≤ t ≤ %s`'%(p[k],p[k+1])
def data_text(k,far,bs):
    t=''
    for b,(x,us,A) in enumerate(bs):
        t+='stored_polys polys%d_%d width %d %s"\n'%(k,b,W,'' if far else 'degree %d '%x['D'])+'\n'.join(us)+'"\n\n'
        f=tuple(x[q] for q in ('w','v','M','T','n','D','C','R','Q','h','s','s1'))
        body='⟨⟨%s, %s, %s, polys%d_%d.U⟩, %d, %d, %d⟩'%(', '.join(map(str,f)),x['shape'],x['es'],k,b,x['P'],x['s0'],x['a0'])
        t+='/-- The block %d of the leg %d. -/\ndef block%d_%d : Block :=\n%s\n\n'%(b,k,k,b,'  '+wrapped(body,'    ').replace('\n','\n'))
    return t
def part_thm(k,b,i,a,e,far): return '/-- The residual of the block %d: the columns from %d to %d. -/\ntheorem residual%d_%d_%d :\n    %sPart ((system.all.drop %d).take %d) block%d_%d.L %d = true := by\n  decide +kernel\n\n'%(b,a,e-1,k,b,i,'far' if far else 'fin',a,e-a,k,b,a)
def whole(k,b,far): return '/-- The residual of the block %d. -/\ntheorem residual%d_%d : %sPart system.all block%d_%d.L 0 = true := by\n  decide +kernel\n\n'%(b,k,b,'far' if far else 'fin',k,b)
def check_text(S,k,far,bs,cut,split,end):
    K='far' if far else 'fin'; t=''
    for b,(x,us,A) in enumerate(bs):
        P='%d_%d'%(k,b); n=len(cut[b])-1
        if n==1 and not split: t+=whole(k,b,far)
        if n>1: t+='/-- The residual of the block %d: all columns. -/\ntheorem residual%s : %sPart system.all block%s.L 0 = true := by\n  rw [← List.drop_zero (l := system.all)]\n'%(b,P,K,P)
        if n>1: t+=''.join('  refine %sPart_drop length_system (by decide) residual%s_%d ?_\n'%(K,P,i) for i in range(n-1))+'  exact %sPart_last length_system (by decide) residual%s_%d\n\n'%(K,P,n-1)
        arg=('%d size'%A if far else 'size')+' [] system.all leadSum entrySum'
        t+='/-- **The test of the block %d.** -/\ntheorem check%s : block%s.%sCheck %s = true :=\n  %sCheck_of_parts (by decide +kernel) (by decide +kernel) (by decide +kernel)\n    (by decide +kernel) residual%s\n\n'%(b,P,P,K,arg,K,P)
        if not end: continue
        if far: t+='/-- **The residual of the block %d is small**, and it decays. -/\ntheorem small%s : block%s.FarOk system.all (fun _ : Fin size => 0) ∧\n    block%s.FarPow %d :=\n  block%s.farCheck_sound check%s sumTest_system fun _ => rfl\n\n'%(b,P,P,P,A,P,P)
        else: t+='/-- **The residual of the block %d is small.** -/\ntheorem small%s : block%s.FinOk system.all (fun _ : Fin size => 0) ∧ block%s.FinPow :=\n  block%s.finCheck_sound check%s sumTest_system fun _ => rfl\n\n'%(b,P,P,P,P,P)
    return t
def gen_leg(r,k,n,per,split):
    """split = 0: everything in one file; 1: Polynomials<k>, Residual<k>_<b>_<i>, Leg<k>"""
    S,far,bs=leg(r,k); n=(n*len(bs))[:len(bs)]; per=(per*len(bs))[:len(bs)]; cut=[cuts(S,x) for x in n]; D='QED.FourLoop.GroupV.%s.%s.'%(NS,r['dir']); op=' QED.FourLoop.GroupV.Rows'; iv=interval(r,k,far); nb=len(bs)
    para=lambda *s:'\n\n'.join('\n'.join(textwrap.wrap(x,99,break_long_words=False,break_on_hyphens=False)) for x in s)
    form='The numbers are written by a program, as a text in the form that `QED.FourLoop.GroupV.Rows.StoredText` describes: pieces of %d binary digits in decimal digits, the lowest first.'%W
    logs=any(len(x['es'])>1 for x,_,_ in bs)
    what='On the leg %d, %s, the row is given by %s of polynomials%s with integer coefficients, divided by a power of `2`: for each function %s.'%(k,iv,'one block' if nb==1 else 'the sum of %s blocks'%{2:'two'}[nb],' in `1 / t`' if far else '','one polynomial for each power of the logarithm' if logs else 'one polynomial')
    use=lambda who,cmp:'%s the residual of the row in the system exactly and %s it with the stored bound; `check%d_0`%s the result. The module `%sRow` uses it.'%(who,cmp,k,' and `check%d_1` state'%k if nb==2 else ' states',D)+(' The conditions at %s use it in the form of `small%d_0`%s.'%(r['end'][k],k,' and `small%d_1`'%k if nb==2 else '') if k in r['end'] else '')
    title='# The leg %d of %s'%(k,r['name'])
    if not split:
        t=top([D+'System','QED.FourLoop.GroupV.Rows.LegParts'],title+'\n\n'+para(what+' '+form,use('The kernel computes','compares')),r,op)+data_text(k,far,bs)
        for b in range(nb):
            for i in range(n[b] if n[b]>1 else 0): t+=part_thm(k,b,i,cut[b][i],cut[b][i+1],far)
        write(r,'Leg%02d'%k,t+check_text(S,k,far,bs,cut,split,k in r['end'])+end(r))
    else:
        t=top(['QED.FourLoop.Passage.RowLegCheck','QED.FourLoop.GroupV.Rows.StoredText'],title+': the polynomials\n\n'+para(what+' '+form,'The files `Residual%02d_…` test them, and `Leg%02d` puts the tests together.'%(k,k)),r,op)
        write(r,'Polynomials%02d'%k,t+data_text(k,far,bs)+end(r)); im=[]
        for b in range(nb):
            w=per[b]; fs=[list(range(a,min(a+w,n[b]))) for a in range(0,n[b],w)]
            for q,ps in enumerate(fs):
                f='Residual%02d_%d'%(k,b)+('_%d'%q if len(fs)>1 else ''); im.append(D+f)
                cols='the columns of the system from %d to %d'%(cut[b][ps[0]],cut[b][ps[-1]+1]-1) if len(fs)>1 else 'all columns of the system'
                t=top([D+'System',D+'Polynomials%02d'%k,'QED.FourLoop.GroupV.Rows.LegParts'],title+(': a part of' if len(fs)>1 else ':')+' the test of the block %d\n\n'%b+para('The kernel computes the residual of the row exactly, for %s, and compares it with the stored bound.'%cols+(' Several short tests take less time than a long one.' if len(ps)>1 else '')),r,op).replace('set_option linter.style.longLine false\n\n','')
                write(r,f,t+(''.join(part_thm(k,b,i,cut[b][i],cut[b][i+1],far) for i in ps) if n[b]>1 else whole(k,b,far))+end(r))
        t=top(im,title+'\n\n'+para(what,use('The files `Residual%02d_…` compute'%k,'compare')),r,op).replace('set_option linter.style.longLine false\n\n','')
        write(r,'Leg%02d'%k,t+check_text(S,k,far,bs,cut,split,k in r['end'])+end(r))
if __name__=='__main__':
    r=ROWS[sys.argv[1]]
    if sys.argv[2]=='system': gen_system(r)
    else:
        k=int(sys.argv[3]); parts,split=r['leg_parts'].get(str(k),['1',0])
        gen_leg(r,k,*zip(*[(int(x[0]),int(x[1])) for x in ((y+':1').split(':') for y in parts.split(','))]),split)
