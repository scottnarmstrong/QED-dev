"""numerical comparison (evidence) of a2.json with dens.py of the author's folder a2glue at complex d: every forest term of f2a, f2b, and the glued density"""
import sys,os,json,random; H=os.path.dirname(os.path.abspath(__file__))+'/..'; sys.path.insert(0,H+'/trace')
import dens; from mpmath import mp,mpf,mpc; mp.dps=60; J=json.load(open(H+'/a2.json')); rnd=random.Random(2); worst=0
def val(J,al,d):
    ev=lambda p:mp.fsum(c*mp.fprod(x**e for x,e in zip(al,m)) for m,c in p); P=[ev(p) for p in J['P']]; at=[ev(a)/P[b] for a,b in J['atoms']]; pre=mp.fprod(x**(k-1) for x,k in zip(al,J['nu']))
    return {x['name']:pre*P[x['u']]**(-d/2)*mp.exp(-mp.fsum(P[a]/P[b] for a,b in x['ex']))*mp.fsum(mp.fsum(c*d**i for i,c in enumerate(co))*mp.fprod(at[a]**k for a,k in m) for co,m in x['num'])/J['scale'] for x in J['terms']}
for d in (mpf(4),mpf('3.9'),mpc('4.05','0.1'),mpf('3.7'),mpf('4.3'),mpf(6)):
    D=dens.Dens(d)
    for _ in range(4):
        a0,a1,e3,e4,e5=al=[mpf(10)**rnd.uniform(-1.5,1.5) for _ in range(5)]; v=val(J,al,d); ph=1/(1+e5)**2; fa=D.ga(*al,forests=True); fb=[ph*z for z in D.gb(a1,a0,e3,e4,forests=True)]; jf=-ph*D.jF(a1,a0,e3,e4)
        pr=[(v['Xa'],fa[0]),(v['Aa'],-fa[1]),(v['Ba'],-fa[2]),(v['Xb'],fb[0]),(v['AFb']+v['ASb'],-fb[1]),(v['Db'],-fb[2]),(v['DAb'],fb[3]),(v['JF']+v['JS'],jf),(mp.fsum(v.values()),D.glued(*al))]
        worst=max([worst]+[abs(x-y)/(abs(y) or 1) for x,y in pr])
print('a2.json / 4 against dens.py, 6 values of d, 24 points, 9 comparisons each: largest relative difference',mp.nstr(worst,3))
