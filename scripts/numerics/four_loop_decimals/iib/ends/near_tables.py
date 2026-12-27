"""end_integers.py for the end s = 0, with the sign of this end.  usage: near_tables.py BLOCKS   (environment SIGX, TX, TL)  Writes data2_1.pkl."""
import sys,os
t=open('end_integers.py').read()
t=t.replace("assert min(tW,tG,tE)>=0,(tW,tG,tE)","print('norms',tW,tG,tE,tQ,'T',T,'nE',nE,'g1',g1,'sc',bl(sc))")
a="g1=min(low(c) for o in rem for c in o if any(c))";assert t.count(a)==1;t=t.replace(a,a.replace("min(","min([g]+[")+"])" if False else "g1=min([g]+[low(c) for o in rem for c in o if any(c)])")
a="row[ix[j]]=[sc*sR*x<<";assert t.count(a)==1;t=t.replace(a,"row[ix[j]]=[-sc*sR*x<<")
sys.argv=['emit2','end_1w.pkl','unused',sys.argv[1] if len(sys.argv)>1 else '3',os.environ.get('TL','2')];exec(t)
