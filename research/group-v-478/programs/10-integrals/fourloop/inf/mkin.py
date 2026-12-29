"""mkin.py LIST.ix [id ...] : input lines of sch from a list; numbers of B1.ix or path884.ix"""
import sys; sys.argv,a=['x'],sys.argv; from regions import H,vec
want=set(a[2:])
for t in (l.split() for l in open(a[1])):
    if want and t[0] not in want: continue
    ls,m=H[int(t[2])]; nu=[int(x) for x in t[6].split(',')]; on=[i for i in range(len(ls)) if nu[i]]; n={'0':0,'C':1,'Q':2}[t[4]]
    V=[vec(x) for x in t[7].split('.')]*n if n else []; assert all(len(v)==5 for v in V)
    print(t[0],len(on),*[' '.join(map(str,(*ls[i],m[i],nu[i]))) for i in on],len(V),*[' '.join(map(str,v[:4])) for v in V])
