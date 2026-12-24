from gen import *
import sys
def run(prodD,prodC,fn):
    s=B('j'); FD=s.FD; u={k:v[2][:s.n] for k,v in FD['els'].items()}; specs=json.load(open('specs_j.json')); tr=(0,1,5)
    Vb=s.rebase([s.V[t][:3] for t in tr],[s.V[t][3] for t in tr]); at,U,F=s.atoms(Vb); E,k,bad=s.test(Vb); assert len(bad)==1; w=bad[0][2]; oU=order(U,w); nm=AN[1:10]; oA=[order(at[z],w)-oU for z in nm]; b=sum(x*y for x,y in zip(s.NU,w))-2*oU
    lo={e:c for e,c in E.to_dict().items() if b+sum(int(x)*y for x,y in zip(e[1:10],oA))<0}; L=AT.from_dict(lo); g=list(AT.gens()); g[AN.index('r01')]=a_['s11']-a_['r00']; g[AN.index('r11')]=a_['s12']-a_['s11']+a_['r00']; E=E-L+L.compose(*g)
    fr={k:(v,U) for k,v in at.items()}; fr['s11']=(padd(at['r00'],at['r01']),U); fr['s12']=(padd(at['r01'],at['r11']),U); G=s.graph(Vb,(0,1,2),range(s.n),'full graph, loop basis of lines %s'%(tr,)); cl={k:(['r',G,int(k[1]),int(k[2])] if k[0]=='r' else ['m',G,int(k[1])]) for k in at}; cl['s11']=['sum',[[1,['r',G,0,0]],[1,['r',G,0,1]]]]; cl['s12']=['sum',[[1,['r',G,0,1]],[1,['r',G,1,1]]]]; N=s.subst(E,list(fr),fr,cl); s.how['1']='unsubtracted term: Gaussian mean over the full graph (loop basis of lines %s) of the lifted labels; on the ray %s the monomials of order -1 rewritten with r00+r01, r01+r11'%(tr,list(w))
    def UB(fo):
        r=s.ONE
        for bl in next(t for t in specs if set(t['f'])==set(fo))['blocks']: r=pmul(r,upoly(s,bl)[0])
        return r
    def step(src,fo,l):
        n,Uk=s.derive(*src,u[l]) if src[0] else ({},None); Un=UB(fo)
        if not n: return {},Un
        assert lead(Un,u[l])[1]==Uk,(fo,'U')
        if FD['els'][l][0]=='IR': L_=s.EL(*dict(D=((0,1),(0,1,3,4),prodD),C=((0,),(0,3),prodC))[l]); n=s.mul(s.div(n,s.leadE(L_,u[l])),L_)
        pass #('soft letter %s: order-0 part along u_%s=%s, divided by the leading part of its lift E[prod D] over the soft block, times the lift'%(l,l,list(u[l])) if FD['els'][l][0]=='IR' else 'order-0 part along u_%s=%s with leading atoms'%(l,list(u[l])))
        return n,Un
    C=scal(stein(toX(collect(FD['fI'])),(0,1),{0:{'p':-a_['f0']},1:{'p':-a_['f1']}},{(0,0):a_['e00'],(0,1):a_['e01'],(1,1):a_['e11']})); d=a_['d']; y=a_['x']; q=a_['q']; x=1-y; fw=q*(1+(d*d-4)*fmpq(1,4)*x); rh=x*(1+(d-2)*half*x)*(2-x); Ue,adj,nn,_=s.block((0,1),(0,1,3,4)); g_,q_=FD['AB']; UA=upoly(s,FD['AB'])[0]
    GI=s.graph(s.V,(0,1),(0,1,3,4),'insertion graph: two-loop quotient without the block A (loops k0,k1)'); clI=dict(e00=['r',GI,0,0],e01=['r',GI,0,1],e11=['r',GI,1,1],f0=['m',GI,0],f1=['m',GI,1],x=['frac',[[list(s.var(g_))[0],1]],[[list(e),c] for e,c in UA.items()]],q=['frac',[[[0]*s.n,1]],[[list(e),c] for e,c in UA.items()]]); fr=dict(e00=(adj[0][0],Ue),e01=(adj[0][1],Ue),e11=(adj[1][1],Ue),f0=(nn[0],Ue),f1=(nn[1],Ue),x=(s.var(g_),UA),q=(s.ONE,UA)); memo={('lead',()):(N,U),('os',('A',)):(s.subst(2*C*(fw+rh),list(fr),fr,clI),UB(('A',))),('fw',('A',)):(s.subst(2*C*fw,list(fr),fr,clI),UB(('A',)))}
    OR='PADC'
    def T(w,fo):
        fo=tuple(sorted(fo,key=OR.index)); k=(w,fo)
        if k not in memo and w=='os' and 'P' in fo:      # letters act on the insertion; the on-shell row (fw+rh) multiplies afterwards
            n,Un=T('fw',fo); memo[k]=(s.mul(s.div(n,s.subst(2*fw,list(fr),fr,clI)),s.subst(2*(fw+rh),list(fr),fr,clI)) if n else {},Un)
        if k not in memo: l=[z for z in fo if not(w!='lead' and z=='A')][-1]; memo[k]=step(T(w,tuple(z for z in fo if z!=l)),fo,l)
        return memo[k]
    TT=[]
    for t in specs:
        nm_=''.join(t['f']) or '1'
        for w_,_ in t['parts']:
            n,Un=T(w_,t['f'])
            if n:
                lt=[z for z in sorted(t['f'],key='PADC'.index) if not(w_!='lead' and z=='A')]
                base={'lead':'','os':'on-shell part of T_A: 2 I (fw+rho) with I the insertion graph and the on-shell exponent of A; ','fw':'sharp part of T_A: -2 I fw, exponent with the photon parameter of A; '}[w_]
                s.how[nm_+('' if w_=='lead' else ':'+w_)]=base+('from the unsubtracted term; ' if w_=='lead' else '')+('letters in this order: '+', then '.join(('%s (soft: order-0 part along u_%s, divided by the leading part of the lift E[prod D] over the soft block, times the lift)' if FD['els'][z][0]=='IR' else '%s (order-0 part along u_%s, leading atoms)')%(z,z) for z in lt) if lt else 'no letter')+('; for os after P: the letters act on 2 I fw, the row (fw+rho)/fw multiplies afterwards' if w_=='os' and 'P' in t['f'] else '')
                TT.append((nm_+('' if w_=='lead' else ':'+w_),Un,w_,t['f'],n,(-1)**len(t['f'])*(-1 if w_=='fw' else 1)))
    print({t[0]:len(t[4]) for t in TT}); print(write(s,TT,specs,fn))
if __name__=='__main__':
    for pD in ((3,4),(3,3,4),(3,4,4),(3,),(4,)):
        try: run(pD,(3,),'f3j.json'); print('soft label lift',pD); break
        except AssertionError as e: print(pD,'no:',e)
