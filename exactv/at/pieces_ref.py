# complete pieces of the frozen scan (os/fw prefactors, soft lift, exponent, sign) at random alpha, w=0; read only
import os,sys,json; W='../../sharp'; os.chdir(W); sys.path.insert(0,W); sys.dont_write_bytecode=True
os.environ['DIMD']=sys.argv[1]; X=sys.argv[2]; so=sys.stdout; sys.stdout=open(os.devnull,'w'); sys.argv=['scan.py',X,'1','0/1']
src=open('scan.py').read(); exec(compile(src[:src.index("t0=time.time(); ps,specs")],'scan','exec')); sys.stdout=so; out=[]
for seed in (11,12,13):
    al=f.eng([0]*9,seed)[3]; r=[]
    for t_ in fo:
        for v,ser,ph,(ul,ol) in pieces(t_,[0]*9,seed): r.append([''.join(x.name for x in t_) or '1',v,(-1)**len(t_)*ser[0]%P,ph,ul])
    out.append(dict(al=al,r=r))
json.dump(out,sys.stdout)
