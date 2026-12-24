"""value and error per family from prod4/5/6 (f3a: all 8 chunks of prod4 and prod6), and the sum of the ten in units 1/64"""
import re,collections,math
r=collections.defaultdict(list)
use={'prod4.out':'ahjig2b','prod5.out':'cdf','prod6.out':'abe'}
for fn,fs in use.items():
    for l in open(fn):
        m=re.match(r'integ4 S_(\w+).txt.*value (\S+) \+- (\S+)',l)
        if m and (m[1] in fs.replace('2b','') or (m[1]=='2b' and '2b' in fs)): r[m[1]].append((float(m[2]),float(m[3])))
def val(f,rows):
    v=[x for x,_ in rows]; k=len(v); s=1/3 if f=='2b' else -1/3; m=sum(v)/k
    e1=math.sqrt(sum(e*e for _,e in rows))/k; e2=math.sqrt(sum((x-m)**2 for x in v)/k/(k-1)); return m*s,max(e1,e2)/3,e1/3,e2/3,k
ref={'a':43.3614,'b':21.0862,'c':-121.4904,'d':76.1044,'e':21.2635,'f':76.1639,'g':4.3381,'h':33.7280,'i':17.7315,'j':7.6302}
rerr={'a':.004925,'b':.005173,'c':.001796,'d':.002530,'e':.003572,'f':.002557,'g':.003350,'h':.005729,'i':.004140,'j':.008760}
T=0;E2=0;chi=0
print('| family | own (a3) | error | chunks | he6 | diff/σ_comb |'); print('|---|---|---|---|---|---|')
for f in 'abcdefghij':
    m,e,e1,e2,k=val(f,r[f]); T+=m/64; E2+=(e/64)**2; s=math.hypot(e,64*rerr[f]); chi+=((m-ref[f])/s)**2
    print(f'| f3{f} | {m:.3f} | {e:.3f} | {k} | {ref[f]:.3f} | {(m-ref[f])/s:+.2f} |')
a2=val('a',[x for x in r['a']][4:]); a1=val('a',r['a'][:4]); print(f'f3a run 1 (201-204) {a1[0]:.3f} ± {a1[1]:.3f}; run 2 (401-404) {a2[0]:.3f} ± {a2[1]:.3f}')
mb,eb=val('b',r['b'])[:2]; me,ee=val('e',r['e'])[:2]; print(f'mirror f3b − f3e = {mb-me:+.3f} ± {math.hypot(eb,ee):.3f}')
E=math.sqrt(E2); print(f'**total of ten own values (1/64 units): {T:.5f} ± {E:.5f}; prediction 2.802738; difference {T-2.802738:+.5f} = {(T-2.802738)/E:+.2f}σ**;  χ² against he6 per family {chi:.1f} for 10')
