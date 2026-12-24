<!-- Written 2026-12-24. The key lemma was read by the orchestrator. The he6 session found the same conclusion and the same error in the first sketch separately. Read by the he6 session (AUDIT-UNIQUE.md on he6-scheme-notes): the theorem holds. For the link to the Lean value, K = d/2 must move together with s; that continuation is Lemma 4 of ASSEMBLY-GAP-v6.md. Programs: set-e-study-scripts, folder unique. -->
# The value defined by the facet relations equals the regional value DR[.]

2026-12-24. Task: refute, then prove, the sketch in issue 1 of the repository. Not refereed.
Marks: [H] proved by hand, [C] computed exactly in integers, [N] numerical. Programs: folder `unique` of set-e-study-scripts.

## 0. Verdict

**The claim holds, for all bare one-, two- and three-loop integrals of set (e).** One step of the sketch is false, but it is not needed.

| step of the sketch | verdict |
|---|---|
| 1. "The polar cone is pointed" | **false**. For f2a both (2,0,1,0,0) and (-2,0,-1,0,0) are polar. The set of polar directions is not even convex |
| 1. A common domain exists | **holds**, one monomial at a time, with an explicit point (Lemma 2) |
| 2. Continuation, poles only at L_r = -k | holds (Proposition 3) |
| 3. No pole at s0 | holds. If h(r) = 0 then r >= 0, so L_r(s0) >= 1 for every monomial (Lemma 1) |
| 4. Every I_Q is regular at s0 | **holds, also for the rays that the cut adds** |
| 5. The facet relations give the same value | holds; they reach the convergent domain in finitely many steps (Theorem 5) |

The cut rays need no cancellation between regions. This is stronger than DR1-v2 section 3, and it also replaces finding 1 of REVIEW-LOWER for the bare integrals.

## 1. Setting

- n lines of the parent: L photon parameters a_i, and electron parameters x_e, one for each distinct electron momentum. Mass and p^2 are 1.
- U is the first Symanzik polynomial, of degree L, with all coefficients 1. F = b^T adj(M) b has degree L+1 and positive coefficients [C, all twelve graphs]. Phi = F/U.
- **Lift.** Every label is written on the parent: line e gets its largest power nu_e >= 1, and the missing powers and the irreducible numerator are polynomials in the denominators. The Gaussian mean of a polynomial numerator is a finite sum of terms c(d) alpha^m U^{-k}, with integers m_i >= 0, k >= 0. So a bare integral is a finite sum

      sum_j c_j(d) Z(s_j, d/2 + k_j),     Z(s, K) = int over alpha > 0 of prod alpha_i^{s_i - 1} U^{-K} e^{-F/U},

  and **every s_j = nu + m has integer entries >= 1**. No negative electron exponent is left.
- For an integer vector r put alpha_i = t^{r_i}, t -> 0. Let h(r), f(r) be the minimal orders of U and F, and

      L_r(s, K) = s.r - K h(r).

  r is **polar** if f(r) >= h(r), i.e. if Phi stays bounded.
- **Fan S**: common refinement of the normal fans of Newt(U) and Newt(U+F). **Cut fan S'**: S refined by the hyperplanes r_i = 0 for the photons i, i.e. a_i = 1. U and F have no common monomial (their degrees differ), so each maximal cone is entirely polar or entirely not.

## 2. Lemma 1: signs [H]

**Lemma 1.** Let r be a ray of S or S' that is polar. Then r >= 0 or r <= 0. If h(r) = 0, then r >= 0.

*Proof.* Phi = sum x_e - R, where R is the effective resistance between the ends of the electron line, with the alpha as resistances. For a unit current the current i_l in each line satisfies |i_l| <= 1, and dR/dalpha_l = i_l^2.
1. *r >= 0 is always polar:* 0 <= Phi <= sum x_e, which is bounded.
2. *If r is polar, so is r- = min(r, 0).* Raise the parameters with r_i > 0 to 1. An electron step changes Phi by at most +1, since dPhi/dx = 1 - i^2 lies in [0,1]. A photon step does not increase Phi. So Phi stays bounded.
3. *One monomial of U is minimal for r, r+ = max(r, 0) and r-.* The monomials of U are the bases of a matroid (complements of spanning trees). Order the lines by r. The greedy algorithm with this order is also correct for r+ and r-, which are monotone in r. Hence h(r) = h(r+) + h(r-).
4. Call this monomial B. By 1, 2 and polarity it is also minimal in U+F for r, r+, r-. So the three vectors lie in one closed cone: the normal cones of B in both polytopes, intersected with the closed orthant of the photon signs of r. This cone belongs to S'. If r+ and r- are both nonzero, they are not proportional, so r = r+ + r- is not an extreme ray of it, and hence not a ray of S'. For S drop the orthant.
5. *If r <= 0, r != 0, then h(r) < 0,* because every line lies in some monomial of U (the graph is 1PI). So h(r) = 0 excludes r <= 0. []

**Consequence.** For a polar ray with h(r) = 0 and any s0 with integer entries >= 1: L_r(s0) = s0.r >= 1. This holds for **every monomial separately**, so splitting the numerator creates no pole with h = 0.

**Lemma 1'.** If r is polar and all its photon entries are 0, then r >= 0 and h(r) = 0. [H]
*Proof.* R is the minimum of sum alpha_i i_i^2 over unit flows between the ends of the electron line. Let l be a photon and S_l the sum of the electron parameters under l. Send the current 1/2 through l and 1/2 through the electron lines under l, and 1 through all other electron lines. This gives R <= sum x_e - S_l + (S_l + a_l)/4, so

    Phi >= (3 S_l - a_l)/4      for every photon l.

If some x_e tends to infinity at fixed photon parameters, take a photon l that spans e (it exists, the graph is 1PI). Then S_l and Phi tend to infinity, and r is not polar. So r >= 0. The monomial prod a_l of U has order 0, so h(r) = 0. []

## 3. (a) The domain [H + C]

**Lemma 2.** Let K > 0, let b be the mean of the exponent vectors of U, and s* = K b + eps(1,...,1) with small eps > 0. Then Z(s, K) converges absolutely for Re s near s*. The same holds for the integral over each region R_Q.

*Proof.*
- b.r >= h(r), with equality only if r is constant on the exponents of U. These span dimension n-1 (the matroid is connected; exact rank check for all twelve graphs [C]), so equality means r = c(1,...,1).
- For the finitely many rays r of S', L_r(s*) = K(b.r - h(r)) + eps sum r_i. It is positive for small eps if r is not constant. For r = (1,...,1) it is eps n > 0. The ray -(1,...,1) is not polar.
- By Proposition 3 below, positivity on the polar rays gives absolute convergence. []

*Points that need care.*
- **The domain depends on K and is not a cone.** In the direction v = (2,0,1,0,0) of f2a it is a bounded strip, since v and -v are both polar. Monomials with different (s0, K) need not have a common regulator. Continue each one by itself and add at the end.
- **Different powers of U.** U . U^{-K-1} = U^{-K} gives Z(s, K) = sum_B Z(s + e_B, K+1). Both sides converge on the domain of the left side, because alpha^B/U <= 1. So the value does not depend on how the numerator is put over a common power.
- **D powers and negative indices.** Put J(s) = Z(s)/prod Gamma(s_i). Multiplying by the denominator D_i is -d/dalpha_i on the Gaussian, and integration by parts lowers s_i by 1 in J. This is an identity in the domain, because |alpha_i dPhi/dalpha_i| <= C(1 + Phi), so it is an identity of meromorphic functions. Hence a label with an index <= 0 may be used directly **only as J**, where 1/Gamma cancels the pole of Z on that line. With Z alone it is wrong. The lifted form avoids the question.
- **Other denominators** (block polynomials U_gamma, as in some lifted letters): Lemma 2 and Proposition 3 extend, with b replaced by the sum of the weighted means. Lemma 1 is **not** proved for the finer fan. For the bare integrals this case does not occur: put the numerator over a power of U.

## 4. (b) Continuation of the regional pieces [H]

**Proposition 3.** Let K be fixed. For each Q the integral Z_Q(s, K) over R_Q = {a_i < 1 on Q, a_i >= 1 off Q} extends to a meromorphic function of s in C^n. Its poles lie on L_r(s, K) = -k, k = 0, 1, 2, ..., for polar rays r of S' that belong to R_Q. The same holds for Z with the polar rays of S.

*Proof.*
1. In log alpha the region R_Q is a union of cones of S'. **Cut first, then triangulate** the cones without new rays. The order matters: a cut through an already triangulated fan can create further rays, to which Lemma 1 does not apply.
2. On a simplicial cone with primitive rays r_1..r_n put alpha = prod t_j^{r_j}, 0 < t_j <= 1. The measure is |det(r_j)| prod t_j^{s.r_j - 1} dt.
3. U = prod t_j^{h(r_j)} V(t), where V is a polynomial with V >= 1, since one monomial is minimal on the whole cone.
4. *Polar cone.* Phi = P(t)/V(t) with a polynomial P, because each exponent m.r_j - h(r_j) is a nonnegative integer. So G = V^{-K} e^{-Phi} is smooth on [0,1]^n.
5. *Non-polar cone.* One monomial of F is minimal, and Phi = prod t_j^{-q_j} W(t)/V(t) with q_j = h(r_j) - f(r_j) >= 0, W > 0. So e^{-Phi} and all its derivatives vanish faster than any power as t_j -> 0 if q_j > 0. It is smooth up to the boundary and flat there. Rays with q_j = 0 are polar. Rays with q_j > 0 give no pole.
6. So Z_Q is a finite sum of integrals of prod t_j^{L_j(s) - 1} G(t), with G smooth on the closed cube. They converge absolutely if Re L_j > 0 on the polar rays. Integration by parts in each t_j continues them, with poles only at L_j = -k. []

**Corollary.** sum_Q Z_Q = Z as meromorphic functions, since both sides converge absolutely on the domain of Lemma 2.

## 5. (c), (e) The physical point

**Theorem 4.** Let s0 have integer entries >= 1 and K = d/2 + k with an integer k >= 0. Then Z and **every** Z_Q are holomorphic at s0, if d is real and irrational, or if 0 < |d - 4| < 2/h_max, where h_max = max |h(r)| over the polar rays of S'.

*Proof.* L_r(s0) = N - (d/2) h(r) with an integer N. If h(r) = 0, then L_r(s0) >= 1 by Lemma 1. If h(r) != 0: for irrational d it is irrational, so it is not -k. For the second case write it as N' - (d-4)h(r)/2 with N' an integer; the second term is nonzero and smaller than 1 in absolute value. []

So irrational d suffices, and it is not even needed close to 4: h_max = 4 at two loops and 6 at three loops [C], which gives the radii **1/2 and 1/3**. This confirms DR1.

**Rays with h(r) = 0** [C]: in S and in S', for all twelve graphs, they are unit vectors. The lists are in section 9. No polar ray of any cut fan has mixed signs.

## 6. (d) Regulators on photons only

The gap note takes alpha^{s0 - 1} prod a_i^{delta_i}, with Re delta_i = +s on Q and -s off Q, s large, and electrons integrated first. Call its continuation I_Q(delta).

**Theorem 5, part 1.** I_Q(delta) = Z_Q(s0 + (delta, 0)), and DR = sum_Q I_Q(0) = Z(s0).

*Proof.*
1. *Domain.* A polar ray r of S' in R_Q has r_i >= 0 on Q and r_i <= 0 off Q. So L_r increases by s sum |r_i| over the photons. If some photon entry is nonzero, L_r > 0 for large s. If all are zero, L_r(s0) >= 1 by Lemmas 1 and 1'. So Z_Q converges absolutely at s0 + (delta, 0), for all monomials at once, and by Fubini the electrons may be integrated first. There the two functions agree.
2. *Restriction.* The subspace {electron regulators = 0} lies in no polar hyperplane: this would need a ray with all photon entries 0 and L_r(s0) = -k. So Z_Q restricts to a meromorphic function of delta, which is I_Q.
3. *Value.* Z_Q is holomorphic at s0 by Theorem 4. So I_Q is holomorphic at delta = 0 with value Z_Q(s0), from every direction. The regions need no common domain in delta.
4. Add over Q and use the Corollary. []

If one prefers not to use Lemma 1 for the added rays: sum_Q Z_Q = Z needs only the uncut fan S, and the sum is regular in any case.

## 7. The facet relations

he6 uses Newt(U+F). Put G(s, K) = int alpha^{s-1} (U+F)^{-K}. In the domain

    Z(s, K) = Gamma(K) / Gamma((L+1)K - |s|) . G(s, K),        |s| = sum s_i.                       (1)

*Proof of (1).* Write alpha = lambda beta with beta on a slice. Both sides become the integral of U^{-K}(F/U)^{LK-|s|} over the slice, times Gamma(|s|-LK) for Z, and times Gamma(|s|-LK) Gamma((L+1)K-|s|)/Gamma(K) for G. []

Let g(r) = min(h(r), f(r)) and l_r(s, K) = s.r - K g(r). For a facet with inner normal r, and U+F = sum c_m alpha^m, integration by parts along r gives

    l_r(s, K) G(s, K) = K sum_m c_m (m.r - g(r)) G(s + m, K + 1).                                  (2)

**Theorem 5, part 2.** Let s0, d be as in Theorem 4. Apply (2) repeatedly, each time with a facet that has l_r <= 0, or below any chosen margin. The process stops after finitely many steps, no divisor is 0, and the result, with the factor in (1), is Z(s0, K) for every order of the steps.

*Proof.*
- On the right side of (2) only terms with m.r > g(r) occur. So l_r grows by at least 1. For any other facet r', l_{r'}(s+m, K+1) = l_{r'}(s, K) + (m.r' - g(r')) does not decrease. There are finitely many facets, so all l_r become positive.
- G converges absolutely exactly if l_r > 0 for all facets, because the polytope has full dimension n [C].
- For polar facets, l_r = L_r. The only non-polar facet normal is -(1,...,1), for all twelve graphs [C], with g = -(L+1) and l = (L+1)K - |s|. All values met are of the form N - (d/2)g(r). For g != 0 Theorem 4 applies, since |g| <= h_max. For g = 0 they stay >= 1. So no divisor is 0, and the Gamma functions in (1) are finite and nonzero.
- (2) holds in a non-empty domain: the point s* of Lemma 2 also has l > 0 for -(1,...,1), as |s*| = KL + eps n < (L+1)K. Hence (2) is an identity of meromorphic functions, and it may be used at s0. So the recursion computes the continuation, which is unique. []

**Conclusion.** Facet value = Z(s0) = DR[.] for each monomial, and by linearity for each bare family with its coefficients c_j(d).

*For the Lean definition:* the relations must have free exponents for **all** parameters, electrons included, and K must be free too, since K rises by 1 in each step. The factor in (1) must be kept, with |s| and K of the monomial in question.

## 8. Tests

- [N, `facet.py`, `ibplab.py`] f2b labels at two loops: recursion (2) down to convergent integrals, against my own reduction to master integrals:

| d | label | facet relations | reduction |
|---|---|---|---|
| 3.9 | J(2,2) | 54.5632294750 | 54.5632294749 |
| 3.9 | J(3,1) | -70.6772861123 | -70.6772861117 |
| 4.1 | J(2,2) | 49.5513344765 | 49.5513344769 |
| 4.1 | J(3,1) | -34.8375651992 | -34.8375651998 |

  Two different stopping margins, i.e. different paths, agree to 8 digits or more.
- [N, `region1.py`] One loop, label J(1,3), photon regulator only, regions a < 1 and a > 1 continued separately, d = 4 -+ sqrt(2)/10: -0.4520614854 and -0.5661315117. The closed form of Z(s0) gives the same ten digits.
- [C, `ineq.py`] The bounds on Phi in Lemmas 1 and 1': 3600 random points in exact fractions, no violation.
- [C, `lemma.py`] Steps 1, 2, 3, 5 of Lemma 1 and strictness in Lemma 2: 6000 random integer weights for each graph, 652 to 1774 of them polar with mixed signs, no failure.

## 9. Ray lists [C]

Order of the entries: photons first, then the distinct electron momenta along the line. h is in brackets. Unit vectors have h = 0 and are listed by position. The ray -(1,...,1) is non-polar in every fan and is omitted.

| graph | word | lines | polar rays, S / S' | max abs(h) |
|---|---|---|---|---|
| f2a | 0101 | 5 | 12 / 12 | 4 |
| f2b | 0110 | 4 | 9 / 11 | 4 |
| f3a | 010212 | 8 | 25 / 25 | 6 |
| f3b | 010221 | 7 | 20 / 24 | 6 |
| f3c | 012012 | 8 | 26 / 28 | 6 |
| f3d | 012021 | 8 | 26 / 28 | 6 |
| f3e | 011202 | 7 | 20 / 24 | 6 |
| f3f | 012102 | 8 | 26 / 28 | 6 |
| f3g | 012201 | 7 | 19 / 23 | 6 |
| f3h | 011220 | 6 | 16 / 23 | 6 |
| f3i | 012120 | 7 | 24 / 27 | 6 |
| f3j | 012210 | 6 | 16 / 22 | 6 |

**f2a.** Unit vectors, S: positions 1 2 3 4 5; added by the cut: none.
- S, h != 0: (1,1,1,1,1)[2] (1,1,1,0,1)[1] (1,0,1,1,0)[1] (0,1,0,1,1)[1] (0,-2,0,0,-1)[-2] (-2,0,-1,0,0)[-2] (-2,-2,-1,-1,-1)[-4]
- added by the cut, h != 0: none

**f2b.** Unit vectors, S: positions 1 2 3; added by the cut: 4.
- S, h != 0: (1,1,1,1)[2] (1,1,1,0)[1] (0,1,0,1)[1] (0,-1,0,0)[-1] (-2,0,-1,0)[-2] (-2,-2,-1,-1)[-4]
- added by the cut, h != 0: (1,0,1,1)[1]

**f3a.** Unit vectors, S: positions 1 2 3 4 5 6 7 8; added by the cut: none.
- S, h != 0: (1,1,1,1,1,1,1,1)[3] (1,1,1,1,1,1,0,1)[2] (1,1,1,1,0,1,1,1)[2] (1,1,1,1,0,1,0,1)[1] (1,1,0,1,1,1,1,0)[2] (1,1,0,1,0,1,1,0)[1] (1,0,0,1,1,0,0,0)[1] (0,1,1,0,1,1,1,1)[2] (0,1,1,0,1,1,0,1)[1] (0,1,0,0,1,1,1,0)[1] (0,0,1,0,0,0,1,1)[1] (0,0,-2,0,0,0,0,-1)[-2] (0,-2,0,0,0,-1,0,0)[-2] (0,-2,-2,0,0,-1,-1,-1)[-4] (-2,0,0,-1,0,0,0,0)[-2] (-2,-2,0,-1,-1,-1,0,0)[-4] (-2,-2,-2,-1,-1,-1,-1,-1)[-6]
- added by the cut, h != 0: none

**f3b.** Unit vectors, S: positions 1 2 3 4 5 6; added by the cut: 7.
- S, h != 0: (1,1,1,1,1,1,1)[3] (1,1,1,1,1,1,0)[2] (1,1,1,1,0,1,1)[2] (1,1,1,1,0,1,0)[1] (1,0,0,1,1,0,0)[1] (0,1,1,0,1,1,1)[2] (0,1,1,0,1,1,0)[1] (0,0,1,0,0,0,1)[1] (0,0,-1,0,0,0,0)[-1] (0,-2,0,0,0,-1,0)[-2] (0,-2,-2,0,0,-1,-1)[-4] (-2,0,0,-1,0,0,0)[-2] (-2,-2,0,-1,-1,-1,0)[-4] (-2,-2,-2,-1,-1,-1,-1)[-6]
- added by the cut, h != 0: (1,1,0,1,1,1,1)[2] (1,1,0,1,0,1,1)[1] (0,1,0,0,1,1,1)[1]

**f3c.** Unit vectors, S: positions 1 2 3 4 5 6 7 8; added by the cut: none.
- S, h != 0: (1,1,1,1,1,1,1,1)[3] (1,1,1,1,1,1,0,1)[2] (1,1,1,1,1,0,1,1)[2] (1,1,1,1,0,1,1,1)[2] (1,1,1,1,0,1,0,1)[1] (1,1,0,1,1,1,1,0)[2] (1,1,0,1,0,0,1,0)[1] (1,0,0,1,1,1,0,0)[1] (0,1,1,0,1,1,1,1)[2] (0,1,1,0,1,0,0,1)[1] (0,1,0,0,1,1,1,0)[1] (0,0,1,0,0,1,1,1)[1] (0,0,-2,0,0,0,0,-1)[-2] (0,-1,0,0,0,0,0,0)[-1] (0,-2,-2,0,0,0,-1,-1)[-4] (-2,0,0,-1,0,0,0,0)[-2] (-2,-2,0,-1,-1,0,0,0)[-4] (-2,-2,-2,-1,-1,-1,-1,-1)[-6]
- added by the cut, h != 0: (1,0,1,1,1,1,1,1)[2] (1,0,1,1,1,0,1,1)[1]

**f3d.** Unit vectors, S: positions 1 2 3 4 5 6 7 8; added by the cut: none.
- S, h != 0: (1,1,1,1,1,1,1,1)[3] (1,1,1,1,1,1,0,1)[2] (1,1,1,1,1,0,1,1)[2] (1,1,1,1,0,1,1,1)[2] (1,1,1,1,0,1,0,1)[1] (1,1,0,1,0,0,1,1)[1] (1,0,1,1,1,1,1,0)[2] (1,0,1,1,1,0,1,0)[1] (1,0,0,1,1,1,0,0)[1] (0,1,1,0,1,1,1,1)[2] (0,1,1,0,1,0,0,1)[1] (0,0,1,0,0,1,1,0)[1] (0,0,-1,0,0,0,0,0)[-1] (0,-2,0,0,0,0,0,-1)[-2] (0,-2,-2,0,0,0,-1,-1)[-4] (-2,0,0,-1,0,0,0,0)[-2] (-2,-2,0,-1,-1,0,0,-1)[-4] (-2,-2,-2,-1,-1,-1,-1,-1)[-6]
- added by the cut, h != 0: (1,1,0,1,1,1,1,1)[2] (0,1,0,0,1,1,1,1)[1]

**f3e.** Unit vectors, S: positions 1 2 3 4 6 7; added by the cut: 5.
- S, h != 0: (1,1,1,1,1,1,1)[3] (1,1,1,1,1,0,1)[2] (1,1,1,1,0,1,1)[2] (1,1,1,1,0,0,1)[1] (1,1,0,1,1,1,0)[2] (1,1,0,1,0,1,0)[1] (0,1,0,0,1,0,0)[1] (0,0,1,0,0,1,1)[1] (0,0,-2,0,0,0,-1)[-2] (0,-1,0,0,0,0,0)[-1] (-2,0,0,-1,0,0,0)[-2] (-2,0,-2,-1,0,-1,-1)[-4] (-2,-2,0,-1,-1,0,0)[-4] (-2,-2,-2,-1,-1,-1,-1)[-6]
- added by the cut, h != 0: (1,0,1,1,1,1,1)[2] (1,0,1,1,1,0,1)[1] (1,0,0,1,1,1,0)[1]

**f3f.** Unit vectors, S: positions 1 2 3 4 5 6 7 8; added by the cut: none.
- S, h != 0: (1,1,1,1,1,1,1,1)[3] (1,1,1,1,1,1,0,1)[2] (1,1,1,1,1,0,1,1)[2] (1,1,1,1,0,1,1,1)[2] (1,1,1,1,0,1,0,1)[1] (1,1,0,1,1,1,1,0)[2] (1,1,0,1,0,0,1,0)[1] (1,0,1,1,1,0,0,1)[1] (0,1,1,0,1,1,1,1)[2] (0,1,1,0,1,0,1,1)[1] (0,1,0,0,1,1,0,0)[1] (0,0,1,0,0,1,1,1)[1] (0,0,-2,0,0,0,0,-1)[-2] (0,-1,0,0,0,0,0,0)[-1] (-2,0,0,-1,0,0,0,0)[-2] (-2,0,-2,-1,0,0,-1,-1)[-4] (-2,-2,0,-1,-1,0,0,0)[-4] (-2,-2,-2,-1,-1,-1,-1,-1)[-6]
- added by the cut, h != 0: (1,0,1,1,1,1,1,1)[2] (1,0,0,1,1,1,1,0)[1]

**f3g.** Unit vectors, S: positions 1 2 3 4 5 7; added by the cut: 6.
- S, h != 0: (1,1,1,1,1,1,1)[3] (1,1,1,1,1,0,1)[2] (1,1,0,1,0,0,1)[1] (1,0,1,1,1,1,0)[2] (1,0,1,1,1,0,0)[1] (0,1,1,0,1,1,1)[2] (0,1,1,0,1,0,1)[1] (0,0,1,0,0,1,0)[1] (0,0,-1,0,0,0,0)[-1] (0,-2,0,0,0,0,-1)[-2] (-2,0,0,-1,0,0,0)[-2] (-2,-2,0,-1,-1,0,-1)[-4] (-2,-2,-2,-1,-1,-1,-1)[-6]
- added by the cut, h != 0: (1,1,0,1,1,1,1)[2] (1,0,0,1,1,1,0)[1] (0,1,0,0,1,1,1)[1]

**f3h.** Unit vectors, S: positions 1 2 3 4; added by the cut: 5 6.
- S, h != 0: (1,1,1,1,1,1)[3] (1,1,1,1,1,0)[2] (1,1,1,1,0,1)[2] (1,1,1,1,0,0)[1] (0,1,0,0,1,0)[1] (0,0,1,0,0,1)[1] (0,0,-1,0,0,0)[-1] (0,-1,0,0,0,0)[-1] (-2,0,0,-1,0,0)[-2] (-2,0,-2,-1,0,-1)[-4] (-2,-2,0,-1,-1,0)[-4] (-2,-2,-2,-1,-1,-1)[-6]
- added by the cut, h != 0: (1,1,0,1,1,1)[2] (1,1,0,1,0,1)[1] (1,0,1,1,1,1)[2] (1,0,1,1,1,0)[1] (1,0,0,1,1,1)[1]

**f3i.** Unit vectors, S: positions 1 2 3 4 5 6 7; added by the cut: none.
- S, h != 0: (1,1,1,1,1,1,1)[3] (1,1,1,1,1,1,0)[2] (1,1,1,1,1,0,1)[2] (1,1,1,1,0,1,1)[2] (1,1,1,1,0,1,0)[1] (1,1,0,1,0,0,1)[1] (1,0,1,1,1,0,0)[1] (0,1,1,0,1,1,1)[2] (0,1,1,0,1,0,1)[1] (0,1,0,0,1,1,0)[1] (0,0,1,0,0,1,1)[1] (0,0,-1,0,0,0,0)[-1] (0,-1,0,0,0,0,0)[-1] (-2,0,0,-1,0,0,0)[-2] (-2,0,-2,-1,0,0,-1)[-4] (-2,-2,0,-1,-1,0,0)[-4] (-2,-2,-2,-1,-1,-1,-1)[-6]
- added by the cut, h != 0: (1,1,0,1,1,1,1)[2] (1,0,1,1,1,1,1)[2] (1,0,0,1,1,1,1)[1]

**f3j.** Unit vectors, S: positions 1 2 3 4 5; added by the cut: 6.
- S, h != 0: (1,1,1,1,1,1)[3] (1,1,1,1,1,0)[2] (1,1,0,1,0,0)[1] (0,1,1,0,1,1)[2] (0,1,1,0,1,0)[1] (0,0,1,0,0,1)[1] (0,0,-1,0,0,0)[-1] (0,-1,0,0,0,0)[-1] (-2,0,0,-1,0,0)[-2] (-2,-2,0,-1,-1,0)[-4] (-2,-2,-2,-1,-1,-1)[-6]
- added by the cut, h != 0: (1,1,0,1,1,1)[2] (1,0,1,1,1,1)[2] (1,0,1,1,1,0)[1] (1,0,0,1,1,1)[1] (0,1,0,0,1,1)[1]

**Completeness.** The lists come from the exact refinement program of round 4 (`m3/rays/ref`, double description in integers), which I did not write anew. Every listed vector passes my own exact rank test. The polar counts of S equal those of DR1-v2 (projective count plus one) for all ten families, and my two-loop enumeration over all subsets of normals. For the cut fans at three loops there is no second program. **The proof does not depend on the lists**, except for h_max (not needed for irrational d) and for the statement that -(1,...,1) is the only non-polar facet normal of Newt(U+F). If another one with g = 0 existed, only the divisors in (2) would be affected, not the value.

## 10. Not covered, not checked

- **Letters.** The UV and soft letters contain sharp factors e^{-a} and block denominators. They are not of the form Z, and their DR values are not claimed here. The gap note computes them as products of lower functions.
- The lift of the three-loop labels to the parent was not recomputed. Used: the numerator is a polynomial in the denominators, so that s0 >= 1.
- That the IBP value in `hasm` is this value: relations with free exponents hold for Z in the same way (note v4, B.6), but I did not check he6's reduction tables.
- No Lean. The numerical test of the facet relations is at two loops, not at three.
- d complex: Theorem 4 holds for 0 < |d-4| < 2/h_max as well; the base point needs Re K > 0. Not needed with l real.
