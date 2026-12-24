"""getpolys.py FAMILY -> polys/FAMILY.txt : polynomials of the fan (F) for the letters of scan.py / hscan.py / scan_j2.py / scan2.py.
For every term and every exponent class of it: each block b with exponent F_b/U_b gives U_b, F_b, U_b+F_b ; each sharp block gives sum a_l, 1+sum a_l ; every block gives its weight U_b."""
import os,sys,json,io
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)),'work')); sys.path.insert(0,'.'); os.environ.setdefault('DIMD','4'); fam=sys.argv[1]
def out(lines,pl,note):
    n=len(lines); u={}
    for name,p in pl:
        k=tuple(sorted(p))
        assert all(c>0 for c in p.values()),('sign',name)
        if len(k)>1: u.setdefault(k,[]).append(name)
    os.makedirs('../polys',exist_ok=True)
    with open(f'../polys/{fam}.txt','w') as f:
        f.write(f'{n} {len(u)}\n')
        for k in sorted(u,key=len): f.write(str(len(k))+' '+' '.join(str(x) for e in k for x in e)+'\n')
    json.dump(dict(lines=lines,note=note,polys=[dict(names=v,exps=k) for k,v in u.items()]),open(f'../polys/{fam}.json','w'))
    print(fam,'lines',lines,'distinct polynomials',len(u),'sizes',sorted(map(len,u)),flush=True)
if fam!='h':
    if fam.startswith('j2') or fam.startswith('y2'):
        g=fam[2:]
        if fam[0]=='j': sys.argv=['scan_j2.py',g,'2','0/1']; s=open('scan_j2.py').read(); exec(s[:s.index("t0=time.time(); ps,specs=polys(fo)")])
        else: os.environ['KIND']='S'; sys.argv=['scan2.py',g,'2','0/1']; s=open('scan2.py').read(); exec(s[:s.index("t0=time.time(); ps,specs=polys(fo)")])
        if fam[0]=='y': f.L=[l for l in f.L if l!=2]; n=len(f.L); ix={l:i for i,l in enumerate(f.L)}
    else: sys.argv=['scan.py',fam,'2','0/1']; s=open('scan.py').read(); exec(s[:s.index("t0=time.time(); ps,specs=polys(fo)")])
    pl=[]; n=len(f.L); one={(0,)*n:1}; pos=lambda q:{k:(v if v<P//2 else v-P) for k,v in q.items()}
    for t in fo:
        for b in blocks(f,t): pl.append(('U'+str(sorted(b)),pos(emb(f.uf(b)[0],b))))
        for which,sp in parts(t):
            for k,b in sp:
                if k=='S': q={tuple(int(i==ix[l]) for i in range(n)):1 for l in b if l<3}; u=one
                else: q=pos(emb(f.uf(b)[1],b)); u=pos(emb(f.uf(b)[0],b))
                nm_=k+str(sorted(b)); pl+=[('num '+nm_,q),('den '+nm_,u),('num+den '+nm_,padd(q,u))]
    out(list(f.L),pl,'terms '+' '.join(''.join(x.name for x in t) or '1' for t in fo)); f.p.kill()
else:
    sys.argv=['hscan.py','4','2','all','0/1']; s=open('hscan.py').read(); exec(s[:s.index("t0=time.time(); rs=enumrays")]); pl=[]
    for sp in specs:
        for z in sp: u,q=ph(*z); pl+=[('den '+str(z),u),('num '+str(z),q),('num+den '+str(z),padd(q,u))]
    for i,b in enumerate(({1,4},{2,5})): pl.append(('U',emb(fm.uf(frozenset(b))[0],frozenset(b))))
    out(list(range(6)),pl,'9 mode classes')
