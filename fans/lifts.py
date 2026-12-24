import os,sys
fam=sys.argv[1]; os.environ['DIMD']='4'; os.chdir('work'); sys.path.insert(0,'.'); so=sys.stdout; sys.stdout=open(os.devnull,'w'); sys.argv=['scan.py',fam,'2','0/1']; s=open('scan.py').read(); exec(s[:s.index("t0=time.time(); ps,specs=polys(fo)")]); sys.stdout=so
sg=lambda q:{k:(v if v<P//2 else v-P) for k,v in q.items()}
for b,q in SB.items():
    U0=f.uf(frozenset(b))[0]; print('f3'+fam,'soft block',b,'lines',q['ln'],'m',q['m'],'| lift U support = block U:',set(q['U'])==set(U0),'| lU',sg(q['lU']),'| lN',sg(q['lN']) if len(q['lN'])<8 else len(q['lN']),'| N',len(q['N']),'all N coefficients > 0 at d=4:',all(v>0 for v in sg(q['N']).values()))
f.p.kill()
