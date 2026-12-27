"""Writes Num/Red/Data012012_* and Red012012 with common factors; arguments: word, number of products."""
import sys; exec(open('@W@/tab/fac/genF.py').read().split("\nif __name__=='__main__'")[0])
import glob,time
R_=wcert(w); ns='W'+w; RED=NUM+'Red/'; it=[]; ps=[]
it.append('/-- The common factor of the reduction. -/\n'+wrap('def redQ : List (ℕ × ℕ × ℤ) := '+polS(R_['q'])))
for i,(l,p) in enumerate(sorted(R_['E'].items(),key=lambda x:key(*x[0]))):
    if len(p)>20: it.append(f'/-- A coefficient of the reduction. -/\n'+wrap(f'def redP{i} : List (ℕ × ℕ × ℤ) := '+polS(p))); ps.append(f'({key(*l)}, redP{i})')
    else: ps.append(f'({key(*l)}, {polS(p)})')
it.append('/-- **The right side of the reduction**: labels of the 44 sectors and coefficients. -/\n'+wrap('def redE : List (ℕ × List (ℕ × ℕ × ℤ)) := '+li(ps)))
it+=['/-- Labels of the check. -/\n'+x for x in treeDefs('redT',R_['labels'])]
d_,g=defs(R_); it+=d_
old={f:open(f).read() for f in glob.glob(RED+f'Data{w}_*.lean')+[RED+f'Red{w}.lean']}
names=lambda ss,p:{m[1]:re.sub(r'\s+',' ',m[2]) for s in ss for m in re.finditer(r'^def ('+p+r'\w*) (.*?)(?=\n\n|\Z)',s,re.S|re.M)}
a=names(old.values(),'red[QPET]'); b=names(it,'red[QPET]'); assert a==b,(set(a)^set(b),[k for k in a if a.get(k)!=b.get(k)][:5]); print('redQ, redP, redE, redT as before:',len(b),'definitions')
fs=split(it); own=[set(re.findall(r'^def (\w+)','\n'.join(f),re.M)) for f in fs]
need=[sorted(j for j in range(len(fs)) if j!=i and own[j]&set(re.findall(r'\bred\w+','\n'.join(f)))) for i,f in enumerate(fs)]; assert all(j<i for i,v in enumerate(need) for j in v),need
for f in old: 
    if '/Data' in f: os.remove(f)
size=0
for i,f in enumerate(fs):
    f[0]=f'open Moves{w}\n\n'+f[0]
    size+=write(f'Red/Data{w}_{i}',[f'FourLoop.SetOneD.Num.Red.Moves{w}']+[f'FourLoop.SetOneD.Num.Red.Data{w}_{j}' for j in need[i]],f'''# The word {w}: data of its reduction, part {i}

The common factor `redQ`, the right side `redE`, the labels `redT`, the common factors `redF` of
multipliers and the steps `redS` of the check.''',ns,f)
s=old[RED+f'Red{w}.lean']; i=s.index('theorem redC'); j=s.index('\n\n',i)
s=s[:i]+wrap(f'theorem redC : checkF {R_["W"]} {R_["D"]} {R_["A"]} redT {R_["key"]} redQ (wordData.redTerms redR) redE {g} = true := by~decide~+kernel')+s[j:]
assert s.count('  WordData.reduction redOK')==1; s=s.replace('  WordData.reduction redOK','  WordData.reductionF redOK').replace('Num.WordRel\n','Num.WordRelF\n')
s=re.sub(r'(public import QED\.FourLoop\.SetOneD\.Num\.Red\.Data\w+\n)+',''.join(f'public import QED.FourLoop.SetOneD.Num.Red.Data{w}_{i}\n' for i in range(len(fs))),s)
open(RED+f'Red{w}.lean','w').write(s); print('data files',len(fs),'bytes',sum(os.path.getsize(f) for f in glob.glob(RED+f'*{w}*')))
