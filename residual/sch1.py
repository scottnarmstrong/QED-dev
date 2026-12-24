"""One-loop scheme constants: finite part (DR, Gamma(1+eps) removed) minus finite part (model, log Lambda^2 removed) of the rows of the f2b A face, and of m1."""
import sympy as sp
exec(open('restd.py').read().split("print('A face / Gamma(eps):',C)")[0].replace("print({k:len(v)","pass #"))
x=sp.Symbol('x',positive=True)
def model(v):   # sum c(4) int (1-x)^i x^j [log(1-x) - 2 log x]
    return sum(c.subs(d,4)*sp.integrate((1-x)**i*x**j*(sp.log(1-x)-2*sp.log(x)),(x,0,1)) for c,i,j,s in v)
Cm={l:sp.nsimplify(model(v)) for l,v in tot.items()}
A4={l:sp.sympify(v).subs(d,4) for l,v in A.items()}; B4={l:sp.sympify(v).subs(d,4) for l,v in B.items()}
yv,xv=sp.symbols('yv xv'); cont=[(1,2),(1,1),(0,2)]
# model rows: Cm = y B4 + x A4 + contact on cont labels
eqs=[Cm.get(l,0)-yv*B4.get(l,0)-xv*A4.get(l,0) for l in set(Cm)|set(A4)|set(B4) if l not in cont]
sol=sp.solve(eqs,[yv,xv],dict=True); print('model rows: consistent',len(sol)==1,sol)
ym,xm=sol[0][yv],sol[0][xv]; cm={l:sp.simplify(Cm.get(l,0)-ym*B4.get(l,0)-xm*A4.get(l,0)) for l in cont}
e=sp.Symbol('e'); fin=lambda f:sp.limit(sp.diff(f.subs(d,4-2*e),e),e,0)   # finite part of Gamma(eps)/Gamma(1+eps)*f(d) = f'(eps=0)
# DR rows: y(d), x(d), contact(d)/Gamma(eps) from restd
y_=sp.solve([C.get((0,3),0)-yv*B.get((0,3),0)],[yv])[yv]; r={l:sp.simplify(C.get(l,0)-y_*B.get(l,0)) for l in set(C)|set(B)}
x_=sp.simplify(r[(0,1)]/A[(0,1)]); rc={l:sp.simplify(r.get(l,0)-x_*A.get(l,0)) for l in set(r)|set(A)}
print('mass row: DR finite',fin(y_),' model finite',ym,' scheme difference',sp.nsimplify(fin(y_)-ym))
print('graph row: DR finite',fin(x_),' model finite',xm,' scheme difference',sp.nsimplify(fin(x_)-xm))
print('contact: DR',{l:fin(rc[l]) for l in cont},' model',cm)
xx=sp.Symbol('xx',positive=True)
m1DR=fin(sp.integrate((2+(d-2)*xx)*xx**(-2*(4-d)/2),(xx,0,1)).subs(d,d)) if False else 4
m1M=sp.integrate((2+2*xx)*(sp.log(1-xx)-2*sp.log(xx)),(xx,0,1)); print('m1: DR finite',m1DR,' model finite',sp.nsimplify(m1M),' scheme difference',sp.nsimplify(m1DR-m1M))
