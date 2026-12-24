import re,sys,os
if 'QED_ROOT' not in os.environ: sys.exit('set QED_ROOT to a checkout of QED-dev')
B=os.path.abspath(os.environ['QED_ROOT'])+'/QED/ThreeLoopE/'
def conv(s):
    s=re.sub(r'\.ofNat\s+(\d+)',r'\1',s); return re.sub(r'\.negSucc\s+(\d+)',lambda m:str(-int(m[1])-1),s)
def target(fam='f3h'):
    import glob
    out=[]
    for f in sorted(glob.glob(B+'SetECertF3hData*.lean')):
        t=open(f).read()
        for m in re.finditer(r'def f3hTarget_\d+ [^=]*:=\s*(\[.*?\])\s*\n\n',t,re.S): out+=eval(conv(m[1]))
    return out
def remainder():
    t=open(B+'SetETraceRemainderHIJ.lean').read()
    return eval(re.search(r'def f3hScalelessRemainder : LinComb := (\[.*?\]\)\s*\])',t,re.S)[1])
if __name__=='__main__':
    T=target();R=remainder();print(len(T),len(R))
    al=T+R
    print([max(t[0][i] for t in al) for i in range(9)],[min(t[0][i] for t in al) for i in range(9)])
    print(set(tuple(t[0]) for t in T)&set(tuple(t[0]) for t in R))
    print(R[-3:])
def completion():
    t=open(B+'SetETraceCompletionHIJ.lean').read(); i=t.index('def f3hScalelessCompletion'); i=t.index('[',t.index(':=',i)); d=0
    for j in range(i,len(t)):
        d+=(t[j]=='[')-(t[j]==']')
        if d==0: return eval(conv(t[i:j+1]))
