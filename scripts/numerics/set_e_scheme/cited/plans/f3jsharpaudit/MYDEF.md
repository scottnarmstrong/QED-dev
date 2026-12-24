# f3j density with sharp damping: independent definition

Written 2026-12-24 06:39:33 CST, before opening plans/f3jsharp (no DEF.md there yet; I saw file names only), SHARP-PRICE.md, e_f3j.py or any script of plans/scheme.
**Leak, stated:** a text search in plans/scheme/ROUTE.md showed me two lines on (D2): "true insertion", block factor with e^{−Vx²}, and "c = (d−2)²/(4(d−1))". I use neither; the weight below comes from my own traces.

Offline exact computer algebra (Q[d], and modulo a prime for the traces), not a Lean proof.

## Notation
Common factor of every term: α3²α4²α5 (parent powers ν = (1,1,1,3,3,2)), trace normalisation of `f3jTarget` (= 48 × trace); ∏Γ(ν) = 4 is **not** divided out, so the seCov normalisation is 1/(48·4) = 1/192 times this. U^{−d/2} with U = VWT.
V = α2+α5, x = α5/V; W = α1+α4+s·α2α5/V, y = B/W with B = W−α1; T = α0+α3+t·α1B/W, z = (T−α0)/T; u,v,w = 1/V,1/W,1/T.
s = 0 if A or D ∈ S. t = 0 if P or C ∈ S. Sign (−1)^{|S|}.
N(u,v,w,x,y,z) = E[numerator of f3jTarget]; I(v,w,y,z) = E[numerator of the insertion graph], at s = 0.
C[·] = (coefficient of z¹w⁰) · E[D3]/2, E[D3] = 2z − z² + dw/2. [·]_n = part of degree n in (u,v).

## The true mass insertion (weight and lift)
- Graph: f2b on lines 0,1,3,4 with the unit matrix inserted on the inner line 4, in every position relative to the external vertex and the transfer derivative. Own d-dimensional traces, d = 4..10, polynomial in d of degree 4 (two or more spare dimensions).
- **Lift of the outer lines: none.** Over D0 D1 D3³ D4³ the insertion numerator is a polynomial (degree 4), so it has the same parent powers as f3j.
- **Block factor:** γ_μ(1−k̸)γ^μ = −d−(d−2)k̸, with mean k̸ = (1−x)q̸ and q̸ = −1 on shell, gives −(2+(d−2)x). The block has power α5⁰ and the parent has α5¹, so the lift is α5(−∂_{α5}):
  −∂_{α5}[(2+(d−2)x)V^{−d/2}e^{−Vx²}] = V^{−d/2}e^{−Vx²}(f/V + ρ), f = 2+(d²−4)x/2, ρ = x(2−x)(2+(d−2)x).
- **Weight −1**: the on-shell mass row is −(f/V+ρ)·e^{−Vx²}·I.
- **Proof of the weight** (exact in Q[d][v,w,x,y,z], zero residual terms): the leading row of f3j along A is
  R_A = −f·I − g_W·G − (g_W−g_V)·G_n, g_W = (d²−4)(1−x)/2, g_V = (d−2)²/2,
  G = f2b graph, G_n = the same with each term weighted by its number of insertions on line 4 (Ward structure). Weight 2, weight +1 or the shape g_V instead of f leave 252 terms.
- Outside checks: G = f2bV0pTarget and I + (insertion on line 3) = −f2bV1pTarget, label by label, up to labels in declared zero sectors.

## Terms (without sign and common factor)
Φ_W = Wy², Φ_T = Tz² with the s,t of the term. R[·] = coefficient part of degree 1 in u.

| S | coefficient and exponential |
|---|---|
| 1 | N e^{−Vx²−Φ_W−Φ_T} |
| P | [N]_3 e^{−α1−α2−Φ_T} |
| C | C[N] e^{−Vx²−Φ_W−Φ_T} |
| PC | C[[N]_3] e^{−α1−α2−Φ_T} |
| D | N_D e^{−Vx²−Φ_W−Φ_T}, N_D = −(d−1)(d−2)·16h·4E[D3D4] |
| CD | C[N_D] e^{−Vx²−Φ_W−Φ_T} (t = 0) |
| A | (uR_A + (f/V) I) e^{−α2−Φ_W−Φ_T} − (f/V+ρ) I e^{−Vx²−Φ_W−Φ_T} |
| PA | the same with [R_A]_2, [I]_2, and α1 in place of Φ_W |
| AC, PAC | C applied to both coefficients of A, PA (I → C[I], C[[I]_2]) |
| AD | (u-part of N_D) e^{−α2−Φ_W−Φ_T} |
| ACD | C applied to AD (t = 0) |

h = u(d−2)(4−(d+2)x) + (2d−4)x³ − 8x; 4E[D3D4] = (1−y)²(4E[D3²]−4E[D3]) + (2+dv)·2E[D3].

Points decided:
- D-70.2 "the subtracted leading part carries the same sharp factor": the subtracted mass row −(f/V)I carries e^{−α2}; only the on-shell row carries e^{−Vx²}.
- PA := T_A(T_P N): the outer line of P keeps e^{−α1}. The on-shell row stays, with e^{−Vx²}.
- AD, ACD have no insertion: I has order 3 on D, the D term order 2 (exact). C[[I]_2] is 0 (PAC has no insertion row).
- No constant "g-sharp = 8" enters this density.

## Checks (scripts here: trace.py, fit2.py, interp.py, two.py, rowA.py, mydef.py, scal.py)
- Own trace = f3jTarget at one random momentum point each for d = 4, 5, 6.
- Leading parts: order 1 on C and order 2 on D of N agree with C[N], N_D.
- d = 4 scaling exponents of the sum: negative (convergent) in A, P, {1,4}, A≪P, C, D, C≪D, D≪C, (A,C), (P,C), (A,D), one point each. A wrong insertion weight in PA alone shows in {1,4} (exponent 0). A common wrong weight in all terms does **not** show; only the identity above fixes it.

## Reused, not re-derived now
From my audit of the pilot (`plans/f3jaudit`): the closed form N (jpN = labels, checked mod p), the exact D term, E[D3]. I have no record of an earlier audit of E_f3j itself, nor of g-sharp = 8.
