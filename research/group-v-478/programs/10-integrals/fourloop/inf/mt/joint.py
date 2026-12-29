"""joint.py : joint test of all rows. r_i = G_i' - sum_j A_ij G_j = E_i eps_i + sum_j B_ij u_j with independent eps, u (errors of the 857 functions u, independent part of the derivatives eps).
Scaled by E: covariance S = 1 + C C^T, C = B/E. Row i given all others: error e_i = E_i / sqrt((S^-1)_ii), deviation z_i = (S^-1 r/E)_i / sqrt((S^-1)_ii). Always e_i <= error of the row alone."""
import sys; sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/inf/mt')); from an import *
def joint(X,G,H,vG,vH,cGH):
    sg=np.sqrt(vG); rho=np.where(vG>0,cGH/np.where(vG>0,vG,1),0); E=np.sqrt(np.maximum(vH-rho*cGH,1e-30*H*H+1e-300)); B=-(X*sg); B[np.diag_indices(len(G))]+=rho*sg
    C=B/E[:,None]; U,s,_=np.linalg.svd(C); P=(U/(1+s*s))@U.T; r=(H-X@G)/E; Ur=U.T@r; Pr=U@(Ur/(1+s*s)); d=np.clip(np.diag(P),1e-300,None); return E/np.sqrt(d),Pr/np.sqrt(d),float((Ur**2/(1+s*s)).sum()),s,E,P
def data(D,T):
    M=Fr(-1/math.exp(float(T))).limit_denominator(10**5); X=mat(M); M=float(M); w=np.array([W[c] for c in cl]); Z=np.array([D[T,c] for c in cl]); m=M
    return X,m**w*Z[:,1],-m**(w-1)*Z[:,2],m**(2*w)*Z[:,3],m**(2*w-2)*Z[:,4],-(m**w)*(m**(w-1))*Z[:,5]
if __name__=='__main__':
    D=load(sys.argv[1:])
    for T in sorted({k[0] for k in D},key=float):
        X,G,H,vG,vH,c=data(D,T)
        if not np.isfinite(G).all() or not np.isfinite(X).all(): print(T,'not finite: functions',[cl[i] for i in np.where(~np.isfinite(G))[0]][:5],'matrix',(~np.isfinite(X)).sum()); continue
        e,z,ch,s,E,P=joint(X,G,H,vG,vH,c); rel=e/abs(H); q=np.sort(rel); ent=(abs(X*G)>4*e[:,None])&(X!=0)
        print('M %.3f joint: error/|G\'| median %.3g 75%% %.3g 90%% %.3g'%(-1/math.exp(float(T)),*q[[428,643,771]]),'rows below 2/5/10/25%%: %d %d %d %d'%tuple((rel<x).sum() for x in(.02,.05,.1,.25)),'entries seen %d'%ent.sum(),'| chi2 %.1f of 857, largest |z| %.2f'%(ch,abs(z).max()),flush=True)
