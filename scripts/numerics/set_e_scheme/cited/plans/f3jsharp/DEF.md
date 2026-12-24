# jSharp: the density of f3j with sharp damping

Packet `f3jsharp`, 2026-12-24. Status: definition and offline checks. **Not yet confirmed by the independent reader.** No proof has been started.
Sources: ruling D-70 (`docs/campaign/DECISIONS.md`); ROUTE = `plans/scheme/ROUTE.md` 6a, items (D1) to (D6); ASSEMBLY = `plans/scheme/ASSEMBLY.md` 1 and 4 (F0).

## 1. Variables (those of `jSub`)

Photons a0 (outer), a1, a2 (inner); merged electron lines a3, a4, a5; powers nu = (1,1,1,3,3,2). For s, t in {0,1}:

    V = a2+a5,  x = a5/V;    b4 = a4 + s a2 x,  W = a1+b4,  y = b4/W;    b3 = a3 + t a1 y,  T = a0+b3,  z = b3/T;    u,v,w = 1/V, 1/W, 1/T.

Blocks A = {2,5}, P = {1,2,4,5}. s = 0 contracts A, t = 0 contracts P. (s,t) = (1,1) is the full graph: V W T = `jU`.
Every term is  sign * a3^2 a4^2 a5 (V W T)^(-d/2) * numerator * exponential.
N(d;u,v,w,x,y,z) is the full f3j numerator, `jMean`. In units of a_3 the density is divided by 192.
**Units in Lean.** `jpN`, `jpD` and the table of Delta leave out the common factor: N = -(d-1)(d-2) `jpN`, Delta = -(d-1)(d-2) `jsDel`, and likewise N_D.
All operations below are linear in (n, Del), so the factor stands in front of the whole density, as in `jSub`. (Corrected 2026-12-24: the first version
said N = `jpN` and gave the table of Delta with the factor. The formulas and the checks are unchanged, they always used the full numerators.)

## 2. The reduced mass insertion Delta

**Delta(d;v,w,y,z)** is the numerator of the two-loop graph f2b on the lines 0,1,3,4 with the unit matrix inserted on its inner electron line 4,
all three positions of the external vertex and the same projector as N, lifted to the powers (1,1,3,3) of the parent. It is a polynomial with integer
coefficients: 126 monomials v^j w^k y^b z^c. `delta_table.txt` lists Delta / (-(d-1)(d-2)), the units of `jpN`; the division is exact. It does not contain u, x.

It is **the true insertion**:  Delta = Ins = M/2 + c G,  c = (d-2)^2/(4(d-1)), with M, G as in (D1). This is an identity of polynomials in d, v, w, y, z.

## 3. Operations on numerators

- u-row of a numerator n: n1 = coefficient of u^1 (it is c0 + c1 x).  f_d = 2 + (d^2-4)x/2,  rho_d = x(2-x)(2+(d-2)x).
- **P** (D3; D-70.1, .2): part of degree 3 in (u,v). For a reduced numerator (Delta), which has lost u^1: the part of degree 2 in v. Evaluated at t = 0.
- **C** (D6): C(n) = (1/2)(2z - z^2 + d w/2) * [coefficient of z^1 w^0 in n]. Evaluated at t = 0. Undamped.
- **D** (D6): N_D = `jpD` = 16 h * 4 E[D3 D4], at (s,t) = (0,1). Undamped.
- **A** (D2, D4; D-70.2) of a numerator n with insertion Del, at s = 0:

      A(n,Del) = Del (u f_d + rho_d) e^(-V x^2)  +  u (n1 - Del f_d) e^(-a2).

  This is (D2): with n1 = (M/2) f_d + N_s s_d and Del = M/2 + c G one has n1 - Del f_d = N_s s_d - c G f_d.
  Written this way, neither G, M nor a denominator (d-1)(d+2) appears.

## 4. The twelve terms

E_A = e^(-V x^2), E_W = e^(-W y^2), E_T = e^(-T z^2); all V..z at the (s,t) of the row. h_A = u f_d + rho_d.

| S | sign | (s,t) | numerator times exponential | source |
|---|---|---|---|---|
| 1 | + | (1,1) | N E_A E_W E_T = N exp(-F/U) | `jBare` |
| A | - | (0,1) | [Delta h_A E_A + u(N1 - Delta f_d) e^(-a2)] E_W E_T | D2, D-70.2 |
| P | - | (1,0) | P(N) e^(-a1-a2) E_T | D3, D-70.1: sharp mass |
| PA | + | (0,0) | [P(Delta) h_A E_A + u(P(N)1 - P(Delta) f_d) e^(-a2)] e^(-a1) E_T | D4: P first, then A |
| C | - | (1,0) | C(N) E_A E_W E_T | D6 |
| AC | + | (0,0) | [C(Delta) h_A E_A + u(C(N)1 - C(Delta) f_d) e^(-a2)] E_W E_T | D2, D6 |
| PC | + | (1,0) | P(C(N)) e^(-a1-a2) E_T | D3, D6 |
| PAC | - | (0,0) | u P(C(N))1 e^(-a2) e^(-a1) E_T, since P(C(Delta)) = 0 | D4 |
| D | - | (0,1) | N_D E_A E_W E_T | D6 |
| AD | + | (0,1) | u N_D1 e^(-a2) E_W E_T, since the insertion of N_D is 0 | D2; ROUTE 6b |
| CD | + | (0,0) | C(N_D) E_A E_W E_T | F0, D-70.4: C applied to the exact D term |
| ACD | - | (0,0) | u C(N_D)1 e^(-a2) E_W E_T | D2, F0 |

No term contains P and D: the double-soft term has no part of degree 3 in (u,v), P(N_D) = 0, and ROUTE 6b has the forests (1-A)(1-P-D)(1-C).
**The insertion of N_D is 0** by (D1), M/2 + c T_D G: M(N_D) = 0 exactly, and T_D G = 0 because every monomial of the lifted G has double-soft weight
b+c+2j+2k >= 3 while the critical weight is 2. Delta itself also starts at weight 3, which gives the same result directly.

## 5. Derivation of the insertion, its lift and its weight

*One-loop block.* With q the momentum on line 4 and x = a5/V, the native density of the self-energy (powers 1,1) has the numerator
gamma^m((1-x) qslash + 1)gamma_m = d - (d-2)(1-x) qslash = [2+(d-2)x] - (d-2)(1-x)(qslash - 1). Inserted between two propagators S = 1/(qslash-1),
the first bracket gives the graph with a unit matrix on line 4 (Delta), the second gives S, that is f2b itself (G). So the coefficient of the mass term is
Delta, not M/2, and its factor is 1.

*Lift of line 5 from power 1 to 2.* Integrate by parts: int da5 F = int da5 a5 (-d/da5) F. On V^(-d/2) n(x) e^(-V x^2) with n = 2+(d-2)x,

    -d/da5 = u[ (d/2) n - (1-x) n' ] + x(2-x) n  =  u f_d + rho_d.

On the leading part of the second bracket, n = 1-x gives u (d+2)/2 (1-x). So the leading row of f3j along A is

    N1 = f_d Delta - ((d^2-4)/2)(1-x) G + s_d Q,     s_d = (d+2)x - 4,                                      (*)

with a polynomial Q free of u and x. The last term is a contact term of the lift: int_0^oo a5 V^(-d/2-1) s_d e^(-a2) da5 = 0 for every a2 > 0 and Re d > 2,
since B(3,d/2-1)/B(2,d/2-1) = 4/(d+2). With sharp damping it contributes nothing at fixed photon parameters.
*The factor c.* Write 1-x = alpha f_d + beta s_d. Then alpha = (d-2)/(2(d-1)(d+2)), and (*) gives M/2 = Delta - ((d^2-4)/2) alpha G = Delta - c G, which is (D1).

*Lift of line 4.* In f3j line 4 has power 3. As a graph of its own, f2b has power at most 2 there. The f3j numerator is a sum over labels times D4^(3-t4), so the
reduced numerator that multiplies the one-loop block is the lift to power 3: E[D4 * native] = -d/da4 of the native density.
*Weight.* 1/(Gamma(3)Gamma(3)Gamma(2)) = 1/4 for f3j and 1/(Gamma(3)Gamma(3)) = 1/4 for the reduced graph in the parent lift. **The weight is 1.** The label signs (-1)^(sum t)
factorise too: sum t = 2 for the one-loop block. In the native form (1,1,3,2) the prefactor is 1/2, and int a4 F = (1/2) int a4^2 (-dF/da4), so the weight there is 2.
The "weight 2" in `SHARP-PRICE.md` belongs to the native form with a4^1; it is not a factor in this definition.

*Exact confirmation* (`ins.py`, `e2.py`; d symbolic). Delta and G come from an own trace of the two-loop graph (`plans/f3jcoef/trace2b.py`), N from the campaign table:
- M/2 = Delta - c G as polynomials: **true with factor +1**; false with -1. A wrong weight or lift would break it.
- G in the parent lift = -d/da4 of the native one; the native one = the table used in `e_f3j.py`.
- N1 - f_d Delta + ((d^2-4)/2)(1-x) G is divisible by s_d, as (*) says. I have not identified Q with an insertion; my one guess for it was wrong. The definition does not use Q.
- The mass row commutes with C: M(C(N))/2 = C(Delta) - c C(G).

## 6. Numerical checks

The campaign numerators are lifted, those of `plans/scheme/work/fin` are natural, so the densities agree only after integration over the electron
parameters. All comparisons are at fixed photon parameters (a0,a1,a2), units a_3.

**d = 4, against `T_j.txt`** (`cmp4.py`, 60^3 points; explicit gamma matrices, no campaign data on that side):

| (a0,a1,a2) | jSharp | scheme |
|---|---|---|
| (0.7, 1.3, 0.4) | -1.5442993116 | -1.5442993115 |
| (2.0, 0.5, 1.1) | -0.1248348947 | -0.1248348947 |
| (0.3, 0.9, 2.5) | -0.0486302800 | -0.0486302800 |

Separately equal to all 8 digits printed: bare, D+AD, CD+ACD.

**d = 3.7 and d = 4.2371** (`cmpd.py`, `cmpd.out`; FIN has tables only at d = 4). Right side: natural products of the letters of ROUTE 6a, built from own traces of the one-loop
and two-loop graphs and of the two-loop self-energy. At two photon points A, P, PA, C, AC, D, CD agree term by term, differences at most 2e-8. PC, PAC, AD, ACD are 0 within 1e-12
at fixed photons; there the comparison is with 0. The bare term was not recomputed at these d: it rests on `jLiftNum_eq_jMean` (Lean).

**int(jSharp - jSub), d = 4** (expected E_f3j = -176.941638590):
- product form, own code with Delta (`prod.py`): -176.941638589 (120 nodes per direction). It gives 3/2 and 4/3 for the one-loop constants, 8/3 = c g, n = 62.106315023, b = 90.133218559. The product
  form is that of `e_f3j.py`; the numerators N and D are shared, the insertion is not.
- direct sum of all 24 terms, no factorisation, random shifts (`integ.py`): -174.4 +- 1.5, -174.0 +- 2.6, -173.3 +- 2.7, -171.0 +- 7.2. Consistent, but a weak test.

## 7. For the reader

Points where a choice was made: (i) P before A, with P(Delta) as insertion (D-70.2, D4); (ii) the Ins piece keeps e^(-V x^2) while a1 is damped by e^(-a1) in PA (table in D4);
(iii) CD = C(N_D) (F0); (iv) insertion 0 for N_D; (v) Delta as a table, with its equality to M/2 + c G checked offline and not in Lean.
Not in this definition: the identity of Delta with a diagram in Lean (face packet, F4).
