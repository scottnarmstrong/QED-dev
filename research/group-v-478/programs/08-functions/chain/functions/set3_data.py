"""set3_data.py OUT.json: the stored certificates of set 3 (plans/v/set3/ends/bounds) in the general form that function_files.py reads.
Only this program knows the old files and the numbers of set 3. For another set ends_search.py and bounds_search.py give the same form (join.py).
One entry per function, in the order of the list:
 shell {D, up, v, w}            conv = 1; circuits [weight, [[line, coefficient], ...]] of the first numerator 2 v.w (v with the factor 2)
 edge  {D, lines: [[weight, line], ...]}        conv = 0
 far   {form, D, ...}           plain: R; num: R, v, w; prod: R, v, w, R1, line, r, factor, a, b; grow: g, a, b, v, w, cc, cw, vc; const: nothing; rate = 16 times the exponent
 bound {method, text, c, pair}  text: certificate with the key of the function; c: shift; pair: the two electrons"""
import sys,os,json,re
B=((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/set3/ends/bounds/'); os.chdir(B); sys.path.insert(0,B); out=sys.argv[1]; sys.argv=['x']
from gentab import *
T=[l.split() for l in open(((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/pilot3/set3/w/B1.ix')) if l.strip() and l[0]!='#']; FREE=(342,386,431); CONST=(305,387,388,389,409,427,433)
J=json.load(open('shift_rows.json')); rows={int(k):v for k,v in J['rows'].items()}; R=[]
pl=lambda cs:[[w,[list(x) for x in l]] for w,l in cs]
def shell(i):
    f,n,_=FN[i]; t=term(i,'A'); D=t['D']; o=dict(D=D,up=int(Fr(t['up'])*D),v=[],w=[]); g={x[0]:x[2] for x in t['groups']}; b=next((a for a in range(11,14) if n[a]<0),None)
    if b is not None:
        for x,q in (('v',2),('w',3)): o[x]=pl([(w,comb(f,c,H['fam'][f][b][q])) for c,w in g[x]])
    return o
def far(i):
    f,n,c=FN[i]
    if i in CONST: return dict(form='const')
    TT=[t for t in C[i]['terms'] if t['term'][0]=='C']; D=lcm(*[t['D'] for t in TT]); m=TT[0]
    if m['term']=='C': return dict(form='plain',D=D,R=pl(rs(f,m,D)))
    b=next(a for a in range(11,14) if n[a]<0); v,w=H['fam'][f][b][2:4]; e0=None if i in FREE else 0
    cr=rs(f,m,D); cv,av=side(f,m,'v',v,D,e0); cw,aw=side(f,m,'w',w,D,e0); a,b1=min(av),min(aw); o=dict(D=D,v=pl(cv),w=pl(cw))
    if any(t['term']=='C product' for t in TT):
        t=term(i,'C product'); g=grp(t,'beta'); j=g[0][0][0]; x=H['fam'][f][j][2]; return dict(o,form='prod',R=pl(cr),R1=pl(rs(f,t,D)),line=j,r=g[0][1]*D//t['D'],factor=next(v[k]//x[k] for k in range(4) if x[k]),a=a,b=b1)
    if any(t['term']=='C const const' for t in TT):
        c1,c2,c3=(rs(f,term(i,'C '+x),D) for x in ('const const','const w','v const')); assert not cr; return dict(o,form='grow',g=D-sum(x for x,_ in c1),a=a,b=b1,cc=pl(c1),cw=pl(c2),vc=pl(c3))
    assert a==b1==0; return dict(o,form='num',R=pl(cr))
def bound(i):
    f,n,c=FN[i]
    if i in rows: c,k,t=rows[i]; m='shift'; x=dict(c=c)
    else:
        for d,m in (('cert_c','shell'),('cert_p','edge'),('cert_n','num')):
            if os.path.exists(f'{d}/{i}.txt'): t=open(f'{d}/{i}.txt').read(); x={}; break
        else: return None
        if m=='edge': x=dict(pair=json.load(open(f'{d}/{i}.json')))
        if m=='num' and os.path.exists(f'{d}/{i}.json') and json.load(open(f'{d}/{i}.json')).get('c'): m='num shift'; x=dict(c=json.load(open(f'{d}/{i}.json'))['c'])
    k0=int(re.match(r'⟨(0x[0-9a-f]+)',t)[1],16); return dict(method=m,text=t.replace(hex(k0),hex(key(i)),1),**x)
for i,t in enumerate(T):
    f,n,c=FN[i]; assert int(t[8])==int(c); x=far(i); rate=0 if x['form']=='const' else Fr(-x['g'],x['D']) if x['form']=='grow' else Fr(sum(w for w,_ in x['R']),x['D']); assert (rate*16).denominator==1; x['rate']=int(rate*16)
    R.append(dict(id=int(t[0]),shell=shell(i) if c else None,edge=None if c else dict(D=term(i,'B')['D'],lines=[[w,c[0]] for c,w in grp(term(i,'B'),'m')]),far=x,bound=bound(i)))
first=[]; seen=set()
for i,(c,k,_) in rows.items():
    if k not in seen: seen.add(k); first.append(int(T[i][0]))
json.dump(dict(functions=R,shifted_first=first),open(out,'w')); from collections import Counter
print(len(R),Counter(x['far']['form'] for x in R),Counter(x['bound'] and x['bound']['method'] for x in R),first)
