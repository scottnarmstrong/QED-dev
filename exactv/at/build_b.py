from gen import *
BASIS=(0,1,6)
def run(X,BASIS,fn,names=None):
    s=B(X); FD=s.FD; u={k:v[2][:7] for k,v in FD['els'].items()}; Vb=s.rebase([s.V[t][:3] for t in BASIS],[s.V[t][3] for t in BASIS]); at,U,F=s.atoms(Vb); specs=json.load(open('specs_%s.json'%X))
    G=s.graph(Vb,(0,1,2),range(s.n),'full graph, loop basis of lines %s'%(BASIS,)); N=s.subst(s.full(Vb),AN[1:10],{k:(v,U) for k,v in at.items()},{k:(['r',G,int(k[1]),int(k[2])] if k[0]=='r' else ['m',G,int(k[1])]) for k in at}); s.how['1']='unsubtracted term: Gaussian mean over the full graph (loop basis of lines %s) of the lifted labels'%(BASIS,)
    def UB(fo):
        r=s.ONE
        for b in next(t for t in specs if set(t['f'])==set(fo))['blocks']: r=pmul(r,upoly(s,b)[0])
        return r
    def step(src,fo,letter):
        """apply one letter to (num,U) of the forest without it"""
        n,Uk=s.derive(*src,u[letter]) if src[0] else ({},None); Un=UB(fo)
        if not n: return {},Un
        assert lead(Un,u[letter])[1]==Uk,(fo,'U')
        if FD['els'][letter][0]=='IR':
            loops,lines,prod=dict(D=((0,1),(0,1,3,4,5),(3,4,5)),E=((1,),(1,5),(5,)))[letter]; L=s.EL(loops,lines,prod); n=s.mul(s.div(n,s.leadE(L,u[letter])),L)
        pass #('soft letter %s: order-0 part along u_%s=%s, divided by the leading part of its lift E[prod D] over the soft block, times the lift'%(l,l,list(u[l])) if FD['els'][l][0]=='IR' else 'order-0 part along u_%s=%s with leading atoms'%(l,list(u[l])))
        return n,Un
    C=scal(stein(toX(collect(FD['fI'])),(0,1),{0:{'p':-a_['f0']},1:{'p':-a_['f1']}},{(0,0):a_['e00'],(0,1):a_['e01'],(1,1):a_['e11']}))
    d=a_['d']; y=a_['x']; q=a_['q']; x=1-y; fw=q*(1+(d*d-4)*fmpq(1,4)*x); rh=x*(1+(d-2)*half*x)*(2-x); Ue,adj,nn,_=s.block((0,1),(0,1,3,4,5)); g_,q_=FD['AB']; UA=upoly(s,FD['AB'])[0]
    GI=s.graph(s.V,(0,1),(0,1,3,4,5),'insertion graph: two-loop quotient without the block A (loops k0,k1)'); clI=dict(e00=['r',GI,0,0],e01=['r',GI,0,1],e11=['r',GI,1,1],f0=['m',GI,0],f1=['m',GI,1],x=['frac',[[list(s.var(g_))[0],1]],[[list(e),c] for e,c in UA.items()]],q=['frac',[[[0]*s.n,1]],[[list(e),c] for e,c in UA.items()]]); fr=dict(e00=(adj[0][0],Ue),e01=(adj[0][1],Ue),e11=(adj[1][1],Ue),f0=(nn[0],Ue),f1=(nn[1],Ue),x=(s.var(g_),UA),q=(s.ONE,UA))
    memo={('lead',()):(N,U),('os',('A',)):(s.subst(2*C*(fw+rh),list(fr),fr,clI),UB(('A',))),('fw',('A',)):(s.subst(2*C*fw,list(fr),fr,clI),UB(('A',)))}
    OR='PBADE'            # ultraviolet first (P, B before A), then D, then E; for the insertion A is there from the start
    def T(w,fo):
        fo=tuple(sorted(fo,key=OR.index)); k=(w,fo)
        if k in memo: return memo[k]
        l=[z for z in fo if not(w!='lead' and z=='A')][-1]; memo[k]=step(T(w,tuple(z for z in fo if z!=l)),fo,l); return memo[k]
    TT=[]; info={}
    for t in specs:
        nm=''.join(t['f']) or '1'
        for w,_ in t['parts']:
            n,Un=T(w,t['f']); info[nm+('' if w=='lead' else ':'+w)]=len(n)
            if n:
                lt=[z for z in sorted(t['f'],key='PBADE'.index) if not(w!='lead' and z=='A')]
                base={'lead':'','os':'on-shell part of T_A: 2 I (fw+rho) with I the insertion graph and the on-shell exponent of A; ','fw':'sharp part of T_A: -2 I fw, exponent with the photon parameter of A; '}[w]
                s.how[nm+('' if w=='lead' else ':'+w)]=base+('from the unsubtracted term; ' if w=='lead' else '')+('letters in this order: '+', then '.join(('%s (soft: order-0 part along u_%s, divided by the leading part of the lift E[prod D] over the soft block, times the lift)' if FD['els'][z][0]=='IR' else '%s (order-0 part along u_%s, leading atoms)')%(z,z) for z in lt) if lt else 'no letter')+('; for os after P: the letters act on 2 I fw, the row (fw+rho)/fw multiplies afterwards' if w=='os' and 'P' in t['f'] else '')
                TT.append((nm+('' if w=='lead' else ':'+w),Un,w,t['f'],n,(-1)**len(t['f'])*(-1 if w=='fw' else 1)))
    print(info); print(write(s,TT,specs,fn)); return s,TT,specs
if __name__=='__main__': run('b',BASIS,'f3b.json')
