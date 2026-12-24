import io,contextlib,runpy,math
with contextlib.redirect_stdout(io.StringIO()): g=runpy.run_path('analyse.py')
A,M,T,C,M2,F=[g[k] for k in ('A','M','T','C','M2','F')]; U=64
print('new runs c,e,i against M and T (units 64 fin f)')
for f in 'cei':
    q=M2['T_'+f]; print(f,'M2 %.4f shift %.4f MC %.4f rms %.0f cuts-v %s'%(q['v'],q['e'],q['mc'],q['rms'],[round(c-q['v'],3) for c in q['cut']]),*['| %s %.4f (%.2f sigma, 1.46 MC / 2 MC)'%(n,X['T_'+f]['v'],(X['T_'+f]['v']-q['v'])/math.hypot(1.46*X['T_'+f]['mc'],2*q['mc'])) for n,X in (('A',A),('M',M),('T',T))])
p,pe=-154.106350-0.75,math.hypot(max(0.536103,2*0.3317),0.15); pe1=math.hypot(0.536103,0.15)
for n,q,k in (('M',M['T_c'],1.46),('M2',M2['T_c'],2)):
    d=(q['v']-p)/U; e=math.hypot(max(k*q['mc'],q['e']),pe)/U; e1=math.hypot(q['e'],pe1)/U; print('cSub: fin(sharp %s)-fin(pilot) = %.5f +- %.5f (shift %.5f) expected 0.515591: %.2f sigma (%.2f)'%(n,d,e,e1,(d-0.515591079)/e,(d-0.515591079)/e1))
print('f3j: ',(M['T_j']['v']-184.547141)/U, 'shift err',math.hypot(M['T_j']['e'],.430279)/U)
e2=lambda a,b:math.hypot(1.46*a['mc'],1.46*b['mc'])
for t in sorted({k[0] for k in C}):
    r=[(C[t,'T_'+f],A['T_'+f]) for f in F]; d=[(a['v']-b['v'])/U for a,b in r]; e=[e2(a,b)/U for a,b in r]
    print('cutoff',t,'change per family',[round(x,4) for x in d],'in sigma (as if independent)',[round(x/y,1) for x,y in zip(d,e)],' total change %.5f +- %.5f'%(sum(d),math.sqrt(sum(x*x for x in e))))
b,e,d,f=M['T_b'],M2['T_e'],M['T_d'],M['T_f']; print('mirror b-e(M2) %.3f +- %.3f, d-f %.3f +- %.3f'%(b['v']-e['v'],math.hypot(1.46*b['mc'],2*e['mc']),d['v']-f['v'],e2(d,f)))
