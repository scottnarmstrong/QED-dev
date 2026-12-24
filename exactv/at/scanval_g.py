# reference values from the scan's own functions at alpha = random, w=0 (run in the frozen work folder, nothing written there)
import os,sys,json; W='../../sharp'; os.chdir(W); sys.path.insert(0,W); sys.dont_write_bytecode=True
os.environ['DIMD']=sys.argv[1]; X='g'; so=sys.stdout; sys.stdout=open(os.devnull,'w'); sys.argv=['scan.py',X,'1','0/1']
src=open('scan.py').read(); exec(compile(src[:src.index("t0=time.time(); ps,specs")],'scan','exec')); sys.stdout=so
out=[]
for seed in (1,2,3):
    al=f.eng([0]*9,seed)[3]; r={}
    for t_ in fo:
        k=''.join(x.name for x in t_) or '1'; w=[0]*9; q=[]
        a=tseries(f,t_,w,seed,0); so_,sc=soft(t_,w,al); r[k+':lead']=[a[0],a[1][0]*sc[0]%P,a[1][0]] if a else None
        if SEL in [x.name for x in t_]:
            er=tuple(eR[x_.name] for x_ in t_ if x_.name!=SEL); b=tseries(fI,er,w,seed,0); r[k+':I']=[b[0],b[1][0]*sc[0]%P,b[1][0]] if b else None
    out.append(dict(al=al,r=r))
json.dump(out,sys.stdout)
