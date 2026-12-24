from forest import *
import forest
for mm,xx in ((48,12),(48,12)):
    forest.MM=mm;forest.XX=xx
    f=Fam('j');A=UVel(f,(2,5));B=UVel(f,(1,2,4,5));C=IRel(f,(0,),(3,))
    for els in [(B,),(B,A),(C,),(B,C),(B,A,C)]:
        t=time.time(); r=term(f,els,[0,0,1,0,0,1,0,0,0],1); print(mm,len(els),r[0],r[1][0]%9973,round(time.time()-t,2),flush=True)
fs=[(),(B,),(A,),(B,A)]
t=time.time(); print(len(fanrays(f,fs,pairs=False)),time.time()-t,flush=True)
t=time.time(); print(len(fanrays(f,fs[:3],pairs=True)),time.time()-t,flush=True)
