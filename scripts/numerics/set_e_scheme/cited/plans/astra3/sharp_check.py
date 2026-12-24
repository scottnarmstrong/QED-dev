"""d=4 identity for the printed K at SETE-MARGINS-SHARP 76-87.
IBP on the electron fraction x in [0,1]. No project imports or data.
"""
import sympy as sp

def moments(a,i0,i1,S):
    # I_n = integral x^(n+1)/(1-x) E dx. IBP of x^n(1-x) E for n=0,1,2,3.
    im1 = 1+i0-a*(2*i0-i1)
    i2 = 2*i1-(im1-3*i0+2*i1)/a
    i3 = 2*i2-(2*i0-5*i1+3*i2)/a
    i4 = 2*i3-(3*i1-7*i2+4*i3)/a
    I = [i0,i1,i2,i3,i4]
    H = [(I[n]-I[n+1]-S/sp.Integer(n+2))/a for n in range(2)]
    V = 192*(i1-i2)
    kappa = 4*i0-4*i1-2*i2-2*H[0]
    return (a,I,H,V,kappa)

def once(L,R):
    a,I,H,_,_ = L
    b,J,W,_,_ = R
    return -8*I[1]*J[1]-4*I[2]*J[2]-19*I[3]*J[3]-16*H[0]*W[0]-27*H[1]*W[1]

def oriented(L,R):
    a,I,H,_,_ = L
    b,J,W,_,_ = R
    return (4*I[1]*J[0]-8*a*I[2]*J[1]-18*I[2]*J[1]-4*a*I[3]*J[1]
            -2*I[3]*J[0]+20*I[3]*J[1]+4*b*I[3]*J[2]+4*a*I[4]*J[1]
            +11*I[3]*J[2]+2*b*I[3]*J[3]-2*a*I[4]*J[3]
            -4*H[0]*J[0]+10*H[0]*J[1]+8*b*H[0]*J[2]+22*H[0]*J[2]
            +4*b*H[0]*J[3]-23*H[0]*J[3]-4*b*H[0]*J[4]
            +6*H[1]*J[0]-12*H[1]*J[1]-12*b*H[1]*J[2]-33*H[1]*J[2]
            -6*b*H[1]*J[3]+33*H[1]*J[3]+6*b*H[1]*J[4]+21*H[1]*W[0])

L = moments(*sp.symbols('a i0 i1 S'))
R = moments(*sp.symbols('b j0 j1 T'))
K = once(L,R)+oriented(L,R)+oriented(R,L)
err = sp.cancel(768*K+4*(L[4]*R[3]+R[4]*L[3]))
print('768 K + 4*(kappa_1 V_2 + kappa_2 V_1) =', err)
assert err==0
