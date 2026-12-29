"""closerows.py: RowBelow/FromZero.lean, RowAbove/ToInfinity.lean and RowAbove/Limit.lean, which put all data and tests of a row together.
Reads leg_*.pkl and end_*.pkl of the two ends, the used rows (work/rows_A.txt) and the list of the functions (functions in the set file).
The set file has the entry "infinity": for each function of the path with a weight at infinity its number, a name for the texts, and its limit `value` as a fraction; `error`, if the limit is known only up to an error. With one error the files get the form for real limits: the row is within limitError of limitValue, and that the limits of the functions are close to the numbers of the set file is a hypothesis of abs_limit_sub_le."""
import sys
from conf import *; import lay
frac=lambda s:Fr(s) if isinstance(s,str) else Fr(*s)
def pathlist():
    """number of the path function (from 0) for each number in the table of all functions"""
    return {int(l.split('|')[1]):int(l.split('|')[0]) for l in open(C['numbers']['functions'],encoding='utf8') if l.strip() and l[0]!='#'}
def end(k):
    r=ROWS[k]; e=pickle.load(open(V+'end_%s.pkl'%r['end_name'],'rb')); B=pickle.load(open(V+'leg_%s.pkl'%r['end_name'],'rb'))['blocks']; assert len(B)==len(e['blocks']) and len({(b['Q'],b['R']) for b in B})==1
    e0='atZero' if k=='below' else 'atInfinity'; names=[e0] if len(B)==1 else [e0+str(n) for n in range(len(B))]; return r,e,dict(ends=', '.join(names),R=B[0]['R'],Q=B[0]['Q'],M=e['M'],d=e['d']),names
def cases(n): return '\n'.join('  · exact sum_taylorBound_le_of_test (by norm_num) legBounds%d (by decide +kernel)\n      (by decide +kernel) (by decide +kernel)'%k for k in range(n))
def hexa(q):
    s,x='-' if q<0 else '',abs(q); return '  %s0x%x'%(s,x.numerator)+('' if q.denominator==1 else ' /\n    0x%x'%q.denominator)
def up(q,digits=4):
    """a decimal number not smaller than q: m / 10 ^ n with few digits"""
    if q==0: return '0'
    n=0
    while q*10**n<10**(digits-1): n+=1
    return '%d / 10 ^ %d'%(-((-q*10**n).__floor__()),n)
G=dict(NS=NS,NF=NF)
def form():
    """True: the limits are known up to errors (an entry of "infinity" has `error`); False: one function with an exact value"""
    I=C['infinity']; real=any('error' in x for x in I)
    if not real and len(I)>1: sys.exit('STOP: the form with an exact value is written for one function with a weight at infinity; here are %d. Give an error (0 is allowed) to get the general form.'%len(I))
    return real
def below():
    r,e,v,names=end('below'); n=len(r['legs']); used=sum(1 for l in open(WORK+'rows_A.txt',encoding='utf8') if l.strip()); assert used==len(e['use'])
    lay.write(T,{'RowBelow/FromZero.lean':'FromZero'},dict(G,**v,last=n-1,next=n,leg_cases=cases(n),further=used))
def above():
    r,e,v,names=end('above'); n=len(r['legs'])
    if len(names)!=1: sys.exit('STOP: %d blocks at infinity. AtInfinity.lean (ends.py) and the template ToInfinity have the weights of one block only.'%len(names))
    w={i:Fr(int(x.p),int(x.q)) for i,x in e['wF'].items() if x!=0}; num=pathlist(); I=C['infinity']; val={num[x['function']]:x for x in I}
    miss=sorted(set(w)-set(val)); 
    if miss: sys.exit('STOP: the functions %s of the path have a weight at infinity, but the entry "infinity" of the set file has no value for them'%miss)
    real=form(); s=sum(w[i]*frac(val[i]['value']) for i in w)
    t=dict(G,**v,last=n-1,leg_cases=cases(n-1),block='block%d_0'%(n-1),end=names[0],real=real,exact=not real)
    if not real:
        lay.write(T,{'RowAbove/ToInfinity.lean':'ToInfinity','RowAbove/Limit.lean':'Limit'},dict(t,limit=hexa(s),constant=I[0]['function'],constant_name=I[0]['name'],value=text(frac(I[0]['value']))))
    else:
        err=lambda i:frac(val[i].get('error','0')); b=2**max(x['PP'] for x in e['blocks']); u=Fr(round(s*b),b); k=sum(abs(w[i])*err(i) for i in w)+abs(s-u)
        c=',\n'.join('  (%d, %s, %s)'%(i,text(frac(val[i]['value'])),text(err(i))) for i in sorted(w))
        lay.write(T,{'RowAbove/ToInfinity.lean':'ToInfinity','RowAbove/Limit.lean':'LimitReal'},dict(t,limit=hexa(u),limit_error=up(k),centres=c))
if __name__=='__main__': below(); above()
