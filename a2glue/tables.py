import dens; from polys_b import *
s=lambda c:str(c.as_expr().factor())
with open('a2_tables.txt','w') as F:
    F.write('Polynomials of PROOF-A2.md; common factor 1/N(d), N=8(d-1)(d-2), NOT divided out.\n\nP_nm(r,y) (f2b): coefficient of w^n x^m; c_nm coefficient of <D3> = (d/2) r + 2y - y^2\n')
    for k in sorted(dens._P): F.write(f'\nP_{k[0]}{k[1]}:  c = {s(dens._cD[k])}\n'+''.join(f'  r^{a} y^{b}: {s(c)}\n' for (a,b),c in sorted(dens._P[k].items())))
    F.write('\nIns(r,y):\n'+''.join(f'  r^{a} y^{b}: {s(c)}\n' for (a,b),c in sorted(dens._I.items())))
    F.write('\nG (f2a): r00^i r01^j r11^k y0^l y1^m : coefficient\n'+''.join(f'  {k}: {s(c)}\n' for k,c in sorted(dens._G.items())))
