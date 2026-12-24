"""f3b/f3e: are the four terms whose removal changes nothing identically zero? raw leading coefficient at generic points, wide window"""
import os,sys
fam,d,lst=sys.argv[1],sys.argv[2],sys.argv[3].split(','); os.environ['DIMD']=d; os.chdir('work'); sys.path.insert(0,'.'); so=sys.stdout; sys.stdout=open(os.devnull,'w'); sys.argv=['scan.py',fam,'2','0/1']; s=open('scan.py').read(); exec(s[:s.index("t0=time.time(); ps,specs=polys(fo)")]); sys.stdout=so
for t,q in zip(fo,names):
    if q in lst:
        r=[]
        for sd in (1,2,3):
            x=forest.raw(f,t,[0]*9,sd,8,(1,)*9)[0]; r.append(x is None or not any(x[1]))
            if SEL and e[SEL] in t:
                y=forest.raw(fI,tuple(eR[z.name] for z in t if z.name!=SEL),[0]*9,sd,8,(1,)*9)[0]; r.append(y is None or not any(y[1]))
        print('f3'+fam,'d',d,q,'graph and insertion parts zero at 3 random points:',all(r),r)
f.p.kill()
