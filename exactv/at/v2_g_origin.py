"""f3g_v2.json: f3g.json (numbers unchanged) + origin fields, claims from the construction in data_g.py / build2_g.py"""
import json,sys
sys.argv=['x']; exec(open('basis_g.py').read().split("if __name__")[0])
from add_lean import *
J=json.load(open('f3g.json')); n=7
V0=rebase(V,(0,1,5),(1,1,1)); G=[dict(label='full graph, loop momenta u0=k0, u1=k1, u2=q5 (line 5 momentum, with p)',lines=[list(map(int,v)) for v in V0],loops=[0,1,2],set=list(range(7))),
   dict(label='insertion / soft graph: lines 0,1,3,4,6, loops k0,k1 (block A removed)',lines=[list(map(int,v)) for v in V],loops=[0,1],set=[0,1,3,4,6])]
NEG={'r01','m1','m2','e01','f1'}
def base(z):
    sg='-1' if z in NEG else '1'
    if z[0] in 'rm' and len(z)<=3: return [[sg,['r',0,int(z[1]),int(z[2])] if z[0]=='r' else ['m',0,int(z[1])]]]
    if z in ('u0','u1'): return [['1',['sum',[[1,['r',0,0,0]],[1,['r',0,0,1]]]] if z=='u0' else ['sum',[[1,['r',0,0,1]],[1,['r',0,1,1]]]]]]
    if z[0] in 'ef': return [[sg,['r',1,int(z[1]),int(z[2])] if z[0]=='e' else ['m',1,int(z[1])]]]
    UA=[[[0,0,1,0,0,0,0],1],[[0,0,0,0,0,1,0],1]]
    if z=='q': return [['1',['frac',[[[0]*7,1]],UA]]]
    if z=='y': return [['1',['frac',[[[0,0,1,0,0,0,0],1]],UA]]]
    raise KeyError(z)
uS={'P':[0,1,1,0,1,1,1],'Q':[1,0,1,1,1,1,0],'A':[0,0,1,0,0,1,0]}; uS['PA']=uS['P']; uS['QA']=uS['Q']
def org(z):
    if '.' in z: s,r=z.split('.',1); return [['1',['lead',uS[s],r]]]
    return base(z)
J['graphs']=G; J['atom_origin']=[org(z) for z in J['atomnames']]; J['aux_atoms']={}; J['aux_origin']={}
P=J['Pnames']; J['P_origin']=[{'U:G':'U of the full graph','FG':'F of the full graph','UG':'U of the full graph','1':'constant 1','UA':'alpha_2+alpha_5 (U of block A)','FA':'alpha_5^2 (F of block A, on shell)','U2':'U of the graph 0,1,3,4,6','F2':'F of the graph 0,1,3,4,6'}.get(k, ('alpha_'+k[1:]) if k[0]=='a' else ('product of the U of the blocks '+k[2:].replace('*',', ')) if k.startswith('U:') else ('reduced denominator of the leading part of atom '+k[4:]) if k.startswith('den:') else ('%s of the block with the lines %s'%(k[0],','.join(k[1:])))) for k in P]
TO={'1':'unsubtracted term: Gaussian mean over the full graph (loop basis k0,k1,q5) of the lifted labels; on the ray (1,1,0,1,0,0,1) the 13 monomials of order -1 rewritten with u0=r00+r01, u1=r01+r11',
 'P':'order-0 part along u_P of term 1, leading atoms','Q':'order-0 part along u_Q of term 1, leading atoms','A':'order-0 part along u_A of term 1, leading atoms',
 'A:os':'on-shell part of T_A: 2 I (fw+rho), I = insertion graph mean (atoms e,f), x = 1-y, y = alpha_2/U_A, q = 1/U_A; exponent with the on-shell block A','A:fw':'sharp part of T_A: -2 I fw (sign in num), exponent with alpha_2',
 'PA':'order-0 part along u_P of term A, leading atoms','QA':'order-0 part along u_Q of term A, leading atoms',
 'D':'soft letter D on term 1: c_D(y,q,d) * E[D3 D4 D6] over the graph 0,1,3,4,6 (the lift identity; c_D = T_D N / lead of D3D4D6)','AD':'the same on term A (c_AD)'}
J['term_origin']=[TO[t['name']] for t in J['terms']]; J['conventions']=CONV if 'CONV' in dir() else ''
from gen import CONV; J['conventions']=CONV
json.dump(J,open('f3g_v2.json','w'),separators=(',',':')); add('f3g_v2.json','g','f3g_v2.json')
