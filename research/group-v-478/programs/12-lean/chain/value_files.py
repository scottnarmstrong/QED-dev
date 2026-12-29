"""value_files.py: ValueBounds, TargetWeights, ErrorSum, WeightsAtZero and ValueErrors: the weights of the final integrals at t = 0 and the sum of all errors.
Reads the ends of the two rows, the joint, the final integrals (pathfiles.lists) and the bounds of the functions of the path.
Set file: path.scale = the common factor of the coefficients; joint.decimals = the error of the theorem is 1 / 10 ^ decimals; joint.weight_digits = a weight at t = 0 may differ by 1 / 10 ^ weight_digits, null = the best that holds; joint.number = the name of the number of the theorem in Number.lean, and joint.value = this number as a decimal text (only for the test here).
With an "error" in the entry "infinity" the files get the form for real limits: RowAbove.limitError is one more error. The program stops if the sum of the errors is too large, as the kernel would."""
import sys
import re
from joint_files import *
from closerows import end,frac,pathlist,up as few_digits
from pathfiles import lists
def weight_error(f,B):
    """the largest difference of a weight at t = 0 from the coefficient of the final integrals"""
    e=end('below')[1]; W={int(i):Fr(int(x.p),int(x.q)) for i,x in e['wF'].items()}; t={}; dev=Fr(0)
    for _,i,d,c in f: t[i]=t.get(i,0)+Fr(c[0],d)
    assert set(W)|set(t)<=set(range(NF))
    for i in range(NF):
        x=abs(W.get(i,0)-t.get(i,0))
        if B[i][1] and x: sys.exit('STOP: the function %d of the path may have a power of t at t = 0, but its weight there is not exact'%i)
        dev=max(dev,x)
    return dev
def row_error(k):
    """the error of a row, rounded up: errorBound in the file Bounds.lean of this run, or computed from the legs (minutes) if the run has no such file"""
    p=T+ROWS[k]['dir']+'/Bounds.lean'
    if os.path.exists(p): m=re.search(r'def errorBound : ℚ := (\d+) / 10 \^ (\d+)\n',open(p,encoding='utf8').read()); return Fr(int(m[1]),10**int(m[2]))
    import rownum; return rownum.row(k)['tot']
def limit():
    """limitValue and limitError, as closerows.py writes them"""
    e=end('above')[1]; w={i:Fr(int(x.p),int(x.q)) for i,x in e['wF'].items() if x!=0}; num=pathlist(); I={num[x['function']]:x for x in C['infinity']}; s=sum(w[i]*frac(I[i]['value']) for i in w)
    if not any('error' in x for x in C['infinity']): return s,Fr(0),False
    b=2**max(x['PP'] for x in e['blocks']); u=Fr(round(s*b),b); k=few_digits(sum(abs(w[i])*frac(I[i].get('error','0')) for i in w)+abs(s-u)).split(' / 10 ^ '); return u,Fr(int(k[0]),10**int(k[1]) if k[1:] else 1),True
def main():
    A,O,f=lists(); B=bounds(); r,e,v,names=end('below'); top=max(x[0] for x in B.values()); dev=weight_error(f,B); q=J.get('weight_digits'); scale=C['path']['scale']; dec=J['decimals']
    if q is None:
        if not dev: sys.exit('STOP: all weights at t = 0 are exact; choose joint.weight_digits')
        q=0
        while dev*10**(q+1)<=1: q+=1
    if dev*10**q>1: sys.exit('STOP: a weight at t = 0 differs by %.2e, more than 1 / 10 ^ %d'%(dev,q))
    u,ue,real=limit(); parts=dict(weights=NF*Fr(top,10**q),below=row_error('below'),joint=error(),above=row_error('above'),limit=ue); parts={k:Fr(-((-x*10**C['digits_of_the_sum']).__floor__()),10**C['digits_of_the_sum']) if k in('below','joint','above') else x for k,x in parts.items()}
    if J.get('value'): parts['number']=abs(u-scale*Fr(J['value']))
    s=sum(parts.values()); allowed=Fr(scale,10**dec); print('largest difference of a weight %.2e |'%dev,', '.join('%s %.2e'%(k,x) for k,x in parts.items()),'| sum %.3e, allowed %.3e'%(s,allowed),'| limit of the row / scale %.60s'%(lambda t:t[:-dec-16]+'.'+t[-dec-16:])(str(round(u/scale*10**(dec+16)))),'' if J.get('value') else '| the number of the theorem is not tested')
    if s>allowed: sys.exit('STOP: the sum of the errors is too large')
    n=dict(NF=NF); big=dict(n,largest_bound=top); num=dict(n,number=J['number'],factor=scale,digits=dec,real=real)
    put('ValueBounds','ValueBounds',dict(big,allfunctions=len(A)+len(O))); put('TargetWeights','TargetWeights',dict(n,final=len(f))); put('ValueErrors','ValueErrors',num)
    put('ErrorSum','ErrorSum',dict(big,**{k:x for k,x in num.items() if k!='NF'},weight_digits=q,final=len(f),N_below=r['N'])); put('WeightsAtZero','WeightsAtZero',dict(n,final=len(f),pairs=', '.join('(block0_%d, %s)'%(j,x) for j,x in enumerate(names)),**{k:v[k] for k in 'RQMd'}))
if __name__=='__main__': main(); close()
