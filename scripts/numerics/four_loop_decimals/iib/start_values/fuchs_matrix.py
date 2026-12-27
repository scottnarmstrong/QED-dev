"""The matrix of the derivative system in Fuchsian form (library)."""
import pickle, sympy as sp
S,U,al=sp.symbols('s t al')
def build():
    sy=pickle.load(open('../angular/difft.pkl','rb'))
    F=[(0,0,1),(0,0,2),(0,-1,1),(1,0,1),(0,1,1),(1,1,1)]
    M=sp.zeros(9,9);h=sp.Rational(1,2)
    M[1,1]=-h/U+h/(U+4)
    M[2,2]=-h/U+h/(U+4);M[2,0]=1/U      # E=g*w, w'=1/sigma=1/(t g)
    for i,n in enumerate(F):
        r=3+i
        for (nn,m),e in sy.items():
            if nn!=n:continue
            e=e/U
            if m in F:M[r,3+F.index(m)]+=e
            elif m==(-1,0,1):M[r,5]+=e;M[r,0]+=e*(S-U)/U
            elif m==(0,0,0):M[r,0]+=e
            elif m==(1,0,0):M[r,0]+=al*e
            else:
                f=al if m==(1,1,0) else 1
                M[r,1]+=f*e*h;M[r,0]-=f*e*h
    return M.applyfunc(sp.factor)
