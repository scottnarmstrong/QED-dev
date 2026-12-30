# Hand calculations from the definitions

[All definitions](README.md) · [Convergence](08-convergence.md)

These checks test the signs, multiplicities, normalization and simple integrals connecting the definitions. They use the mostly-plus metric here and $h=-g$ for PS, with $\alpha=e^2/(4\pi)$.

## Diagram counts

For three ordinary vertices, label them in order along the electron path. If the external photon attaches to either end, an electron edge is a bridge. Attachment at the middle, with photon pair $(1,3)$, forms a triangle. Its $3!$ labellings cancel the $1/3!$ of D62. The permutation with the external label is a four-cycle, so D41 gives $(-1)^3(-1)=1$. This is the one-loop vertex.

For five vertices on the open path, choose an external photon position and pair the other four photons. The admissible matchings cross every cut between neighbouring electron vertices. At position 2 the pairs are $(1,4),(3,5)$ or $(1,5),(3,4)$. At position 3 they are $(1,4),(2,5)$ or $(1,5),(2,4)$. At position 4 they are $(1,3),(2,5)$ or $(1,5),(2,3)$. A two-vertex closed loop with the three remaining vertices on the open path gives one further diagram, with a minus sign. A three-vertex closed loop with two on the open path has two orientations; they cancel by charge conjugation (PS p. 318). The result is 7 surviving diagrams out of 9 before cancellation, agreeing with LL p. 522 before (118.3).

Enumeration of the labelled pairings by their electron path, closed cycles and photon connections gives these counts after dividing by bare vertex relabellings:

| Vertex order | Before odd-cycle cancellation | With every closed cycle even |
| --- | ---: | ---: |
| $e^3$ | 1 | 1 |
| $e^5$ | 9 | 7 |
| $e^7$ | 100 | 72 |
| $e^9$ | 1323 | 891 |

For ordinary vertices an automorphism preserving labelled externals, directed fermion edges and photon slots fixes all vertices by connectivity starting at an external attachment. Thus each bare orbit has $N!$ labelled representatives. A photon counterterm has two slot assignments which cancel its ordered factor of $1/2$ in D25. For an odd-cycle cancellation, reversing all closed cycles together would leave 905 of the order-nine bare diagrams. Reversing just one odd cycle also cancels the 14 diagrams with two odd cycles. The theorem [`familyVertex_hasOddCycle_eq_zero`](../../QED/FourLoop/Roster/CycleRevValue.lean#L127) proves the latter cancellation at every order for the graded proper vertex.

## One-loop vertex and the Schwinger coefficient

The signed triangle integrand of D55–57 contains three vertex factors and three $1/i$ line factors. Divide the vertex by the tree $ie$ to compare PS (6.38), p. 189. With the mostly-minus fermion factors, $\gamma^\rho\gamma^\mu\gamma_\rho=-2\gamma^\mu$ and $\gamma^\rho\gamma^\alpha\gamma^\mu\gamma^\beta\gamma_\rho=-2\gamma^\beta\gamma^\mu\gamma^\alpha$. For internal fermion momenta $k,k'=k+q$, the reduced numerator after extracting $-2$ is

$$
X_h(k)\gamma^\mu X_h(k')+m^2\gamma^\mu-2m(k+k')^\mu 1_4.
$$

For photon mass $M$, with Feynman parameters $x,y,z$ on $x+y+z=1$ ($x$ is the photon parameter), the Wick-rotated denominator is $(R+\Delta_M)^3$, where $R$ is squared Euclidean radius and $\Delta_M=(1-x)^2m^2+xM^2+yzQ^2$. The on-shell Gordon identity D72 gives $2m^2x(1-x)$ as the Pauli coefficient in this reduced numerator. The parameter factor 2, contour and trace factors give the coefficient with radial measure $R\,dR/(16\pi^2)$ and primitive integral $\int_0^\infty R\,dR/(R+\Delta)^3=1/(2\Delta)$.

At zero transfer, with $0<a=m_\gamma<b=\Lambda$, the resulting Pauli contribution is

$$
\begin{aligned}
F_2(0)=\frac{e^2}{4\pi^2}\int_0^1 m^2 x(1-x)^2
\left[\frac1{(1-x)^2m^2+xa^2}
-\frac1{(1-x)^2m^2+xb^2}\right]dx.
\end{aligned}
$$

The integrand without the prefactor lies between 0 and $x$, and tends to $x$ as $a\downarrow0,b\to\infty$. Hence $F_2(0)=e^2/(8\pi^2)=\alpha/(2\pi)$ in the limit, as in PS (6.58), p. 196. This checks the normalization in D75 and S1. At nonzero spacelike transfer, S (63.21), p. 382 has a sign slip: substitution in (63.20) gives denominator $1+y(1-y)Q^2/m^2$. PS (6.57), p. 196 uses the minus sign with the opposite metric. Both give the same forward value.

## A polarization insertion

In the one-loop polarization calculation (PS (7.73), p. 245 and (7.79), p. 248), put $w=u(1-u)$, $\Delta_f=M_f^2+wQ^2$, $0\le u\le1$. With D13's weights, integrate the part proportional to the metric using the primitive

$$
\int\frac{R(R/2+\Delta_f)}{(R+\Delta_f)^2}\,dR
=\frac{R^2}{2(R+\Delta_f)}.
$$

The weighted boundary value vanishes: at infinity $R^2/(R+\Delta_f)=R-\Delta_f+O(R^{-1})$ and both moments cancel, and at zero every term vanishes. The surviving transverse scalar has the form

$$
\Pi(Q^2)=\frac{e^2}{2\pi^2}\int_0^1 du\,w\sum_f c_f\log(M_f^2+wQ^2).
$$

D68 fixes the photon counterterm $e^2 d_3=\Pi(0)$ by using a nonzero lightlike momentum. Let $\Pi_R=\Pi-\Pi(0)$. For its insertion into the vertex, set $U=m^2(1-x)^2/x$ and $D_E(U)=1/(U+a^2)-1/(U+b^2)$. The longitudinal term cancels the adjoining electron propagators between on-shell spinors in the boundary value, giving a Dirac term. The Pauli part replaces the photon scalar by $U D_E(U)^2\Pi_R(U)$, giving

$$
F_{2,\mathrm{polar}}(0)=\frac{e^2}{4\pi^2}\int_0^1 x[UD_E(U)]^2\Pi_R(U)\,dx.
$$

The rational mass decomposition or its derivatives for repeated poles justifies applying the massive one-photon integral to this insertion. At fixed $U$, the reduced subtracted logarithm with $A=M_1^2<B=M_2^2$, $f(s)=\log(1+wU/s)$, has regulator terms

$$
-f(A)+(A-m^2)\frac{f(B)-f(A)}{B-A}.
$$

Their magnitude is at most $f(A)+wU/(A+wU)$ by convexity, tending uniformly to zero for $B>A$ as $A\to\infty$. The full weighted sum lies between zero and $f(m^2)$, an integrable bound with the factor $x$. This checks that nearly equal regulator masses pose no problem for this reduced integral. Removing the regulators and dividing by $(\alpha/\pi)^2$ yields

$$
2\int_0^1 dx\,x\int_0^1 du\,u(1-u)\log\left(1+u(1-u)\frac{(1-x)^2}{x}\right).
$$

Its value is $0.01568742185910\ldots=119/36-\pi^2/3$ from LL (118.9), p. 523. It checks the polarization part of D77. For a heavy physical mass $M$ replace the logarithm's last fraction by $y^2(1-x)^2/x$ with $y=m/M$. Dividing by $y^2$ and using $\log(1+t)\le t$ gives the limit $2(1/3)(1/30)=1/45$ as $y\downarrow0$, checking the small-ratio leading term of D79.

The calculations compare one-loop integrands and values, the polarization subset of two loops, and diagram counts through four loops. The higher-order sums, the contour estimates and the transverse form of the polarization are covered by the cited Lean theorems.
