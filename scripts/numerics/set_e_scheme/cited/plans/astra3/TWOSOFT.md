# Audit of PROOF-TWOSOFT.snapshot.md

**The distinction that changes the answer** is between a double leading coefficient and a full subtraction term in the ordered region. The difference is measurable already at d=4. All arguments below are derived exactly unless marked numerical or assumed. The companion CHAIN.md gives an independent derivation and a field-point recomputation of the formal claims.

## 1. Counterexample to 156 and 197

Write x=D₁, y=D₂, z=D₁₂ in the chain convention. Omit both photon factors. Sum the two soft assignments in 153, with the mass rows (4), in units 16 before dividing by two. Call the exact-propagator sum B. Define B(a₁,a₂) by the corresponding fixed-photon Gaussian integration with the same symbol. The following identity is ordinary algebra.

    B − 1/(x²y²)
      = −(z−x−y)(x²y + 2x²z + xy² + xyz + 2y²z)/(x³ y³ z²).

For the homogeneous coefficients z = x+y. For the actual denominators z−x−y = 2 k₁·k₂. With both photons soft the right hand side is suppressed by one power. At fixed k₂ and k₁ soft, the h part alone gives

    2/(x³z) − 2/(x³y)
       = −2/(x²y²) − 4 k₁·k₂/(x³y²) + terms of positive C₁ degree.

The second term has degree **(0,1)** in (C₁,D). Thus 147 correctly omits it from the double cut but 197 cannot omit it from the edge of the full D letter. No other term of B−1/(x²y²) has C₁ degree zero. The transverse average maps k₁·k₂ to (p·k₁)(p·k₂), with p·k₁ = −x/2 to this order. The extra term is +2 p·k₂/(x² y²). It is symmetric under exchanging the two assignments only after also accounting for the other edge. It does not cancel there by antisymmetry.

Here is a direct test **after electron integration**, where a danger of a vanishing tensor coefficient could otherwise remain. Put h=d/2, V=a+β and

    J(a) = ∫₀^∞ β V^(−h) exp(−β²/V) dβ,
    U(a) = ∫₀^∞ β² V^(−h−1) exp(−β²/V) dβ.

J is the Wick-rotated D⁻² density. U is the same with numerator p·k in the chain metric. Indeed p_M·k_M = −p_E·k_E and the Euclidean Gaussian mean is (β/V)p_E with p_E²=−1. As a check independent of tensor averaging, the Gaussian integration of the inner line at fixed k₁ gives exp(−δ D₁,E) with δ=a₂ β/(a₂+β). Differentiating at zero gives −δ. Since δ=β(1−β/V), this is exactly the coefficient −J(a₂)+U(a₂) per h gap. The uniform fixed-a₂ Taylor bound is proved in ANALYSIS.md.

At d=4, J(a) ∼ 1/(2a). With J_i=J(a_i), U_i=U(a_i), one therefore has

    lim_(a₁→∞) a₁ [ B(a₁,a₂) − J₁J₂ ] = U₂ > 0.

This is a counterexample with a₂ in any compact subinterval of (0,∞), including [1,2]. It gives a logarithm even on the IR sector alone. If the comparison in 156 is with **pure homogeneous densities** instead of the product of the two full single labels, the limit becomes (J₂+2U₂−1/(2a₂))/2. It is again nonzero. Rescaling β=√a t gives

    J(a) = 1/(2a) − √π/(8a^(3/2)) + O(a⁻²),
    U(a) = √π/(4a^(3/2)) + O(a⁻²).

Thus the latter coefficient is 3√π/(16a₂^(3/2)) + O(a₂⁻²) at large fixed a₂. A pure homogeneous label extended down to a=0 also has a separate ultraviolet problem.

**Effect on the claimed scheme.** At the physical multiplicities the normalized joint term is 8B. If the nested term is literally the product 16J₁J₂ from 147, then S₂ defined by the proof is 8B and differs from ½S₁² by 8(B−J₁J₂). At fixed positive cutoff the difference has a nonzero one-soft tail. The same issue affects h on the Pauli side times F at generic hard b. If the one-soft subtraction cancels the original density's one-soft coefficient correctly, the leftover from −D + DC has that tail with a minus sign. For the normalized charge side it is −8U₂/a₁, with the stated symmetrization. Hence the full product-overlap prescription does not furnish the claimed integrable remainder. This refutes the step used for FAM or LOW, not the matching of the two sides of E under **common** operations.

**No accidental cancellation of the integrated logarithm.** By the estimates in §2, the integral of 8(B−J₁J₂) against the product regulator at d=4 is

    32 (∫ R J)(∫ R U) + O(1)

as λ goes to zero for fixed Λ>0. Here R on one slot is exp(−λ²a)−exp(−Λ²a). J gives −½ log λ²+O_Λ(1). The U integral tends to a strictly positive constant. In fact substituting V=a+β, u=β/V gives ∫ U da = Γ(3−d/2)/(d−3) near four, equal to 1 at d=4. With the usual division by Γ(3−d/2) it is 1/(1−2ε) for d=4−2ε. This verifies the missing moment in ASSEMBLY.md 185 independently.

**Numerical check.** edge_check.py evaluates the individual joint scalar Gaussian integrals directly, with the three electron parameters scaled in the ordered sector. The 78- and 106-node rules agree to the 11 decimals printed in edge.out for this sample. The one-dimensional edge integrals use 35-decimal arithmetic. Here a₂=1 and the common factor 8 has been removed.

| a₁ | a₁(B−J₁J₂) | a₁(B−1/(4a₁a₂)) | a₁(B−J₁J₂−2J₁U₂−2U₁J₂) |
|---|---:|---:|---:|
| 10² | 0.15722003 | 0.05445248 | −0.01019647 |
| 10⁴ | 0.15034767 | 0.05371077 | −0.00134850 |
| 10⁶ | 0.14972758 | 0.05370500 | −0.00013842 |
| 10⁸ | 0.14966637 | 0.05370523 | −0.00001388 |
| limiting coefficients, from the formulas | 0.14965958 | 0.05370527 | 0 |

## 2. A repair for full labels and its relation to the campaign

Keep the complete D terms. Define each ordered overlap as the complete **one-soft extension of the edge of that D term**, C_i(D_full). This is different from extending just the (0,0) coefficient in D(C_i) by a product. For C₁ first, the two h gaps have normalized coefficient −2J₁(J₂−U₂) in units 16. The b,e,j terms remain +J₁J₂ each. The normalized sum with the C photon in role 1 is now 16J₁(J₂+2U₂), still multiplied by F on the other side. With the multiplicities from CHAIN.md §6 the result is

    N = 16J₁J₂ + 16(J₁U₂ + U₁J₂),
    S₂ = S₁² + 8B − N = 8B − 16(J₁U₂ + U₁J₂).

The extra terms must be kept in **both** sums. The new N is not S₁² as a full label. The new S₂ differs from ½S₁² by the integrable expression in the last column above times 8. The common overlap correction cancels in the comparison X_{F₂} = X_{F₁} F/8 since it multiplies exactly the same F. Nothing requires exponentiation of the full S₂. An alternative consistent convention can use homogeneous operators with suitable extensions, but these must be defined and verified.

**Direct check of the h prescription in D-68.** The factor in wt/verify/docs/campaign/SETE-RESIDUAL.md 264 and 274 is (1−u)² − δ mhat with u=β/V, δ=aβ/V and mhat=2/V+2u−u² at d=4. The plain-label lift has weight βY dβ, Y=V^(−h) exp(−β²/V), with mhat=h/V+2u−u² in general. Since Y′=−mhat Y,

    ∫ βY [(1−u)² − δ mhat] dβ
       = ∫ Y [β(1−u)² − (βδ)′] dβ
       = −∫ β(1−u)Y dβ = −J + U.

Both endpoints vanish for a>0. The same actual factor occurs in plans/f3hrep/mk2.py 79–80. Thus there is a **specific repair already suggested by the campaign**. The h edge in these formulas is not the product used to count the (0,0) structures in lines 146–148. The latter count alone cannot certify this lift. In f3j the pilot even writes jpC4 jpD in SetEF3jDomPoly.lean 184–187. This is the safe order for the overlap. Here the exponent of D₁ is only two and the extra term does not arise. This calculation confirms the displayed h overlap factor, not every hard coefficient, damping or sharp-row commutation in the family packets.

**Fixed-b remainder for the repair.** Divide a density by W=(a₁a₂)^(−1+(4−d)/2). In the ordered square of §4 below let R be the resulting difference of the original density and its full joint extension. Require the same initial joint coefficient at every fixed ratio, and C² extension of each scaled expression. The corrected h pair meets the smoothness condition since (1/z−1/y)/x³ = −(x+2k₁·k₂)/(x³zy) cancels the apparent negative power of θ. All other displayed scalar terms are already smooth after the prefactor is removed. R(θ,0)=0. Write L(s)=J(s⁻²)/[(1/2)s^(d−2)], so L(0)=1 and L is smooth. In the sector with 1 softer, the combination R−C₁ R is

    R(θ,τ) − L(θτ) R(0,τ) = O(θτ),

by the mixed derivative estimate and L(θτ)−1=O(θτ). The opposite C₂ R has form L(τ) R_opposite(0,θτ) = O(θτ). This proves the IR bound for the corrected prescription. If the notation T_D T_C in the paper is **defined** to include precisely this extension, the author should state that definition, replace the full equalities at 147 and 155 by coefficient equalities, and show the edge agreement as above. Vanishing only at the joint boundary, as offered at 197, is insufficient.

**Integrability of the corrected scalar difference, including UV.** The following check concerns B−J₁J₂−2J₁U₂−2U₁J₂ alone. It does not assert FAM. The two-large region was handled just above. The factored identity in §1 expresses B−J₁J₂ as terms linear in k₁·k₂ divided by x^i y^j z^k with i,j,k≥1 and i+j+k=5.

* For a₁,a₂≤1 let the electron parameters be r,s,t, set A=a₁+r, C=a₂+s. The determinant is AC+t(A+C). The mixed Gaussian moment costs at most const·(1+Φ)/√(AC), by Cauchy–Schwarz on the covariance and the Gaussian mean. Large electron parameters have the exponential bound of ANALYSIS.md. At zero, after integrating a₁,a₂ over their available ranges, the powers in logarithmic differentials of A,C,t are i+1/2, j+1/2, k before the determinant. The determinant is comparable to the product of the two largest variables. Sorting the three, the smallest exponent is positive, the sum on the two smallest is at least 5/2 > Re d/2, and all three sum to 6 > Re d. These conditions prove integrability by three successive integrations. The separate J,U factors have integrable UV ends by their displayed formulas.
* For a₁≥1, a₂≤1 rescale k₁ by ε=a₁^(−1/2) and r by 1/ε. Complete the second square first, with H=a₂+s+t. The conditional mean of k₂ is ((s+t)p_E−εtκ₁)/H. Both ratios are bounded by one. Only the first moment is needed. The scaled first quadratic coefficient is 1+ε r_scaled+ε² t(1−t/H), at least one. Thus the Gaussian and its first required ε derivatives, after powers are stripped, are bounded by H^(−Re d/2) times a polynomial with the uniform exponential tail. Near H=0 the measure in a₂,s,t contributes H^(j+k) dH, and j+k≥2. The explicit ε power is d−i+1, including the numerator, with worst i=3. The worst coefficient was exactly the edge subtracted above. The remainder is therefore bounded in a₂-integrated absolute value by const·ε^(Re d−1), integrable in a₁. Exchange 1,2 for the reverse case.

These estimates are uniform with a small complex-d disk of radius less than 1/2. The comparison here is with the square of **full** J. No claim of global UV integrability is made for a pure homogeneous density continued to a=0.

## 3. Other claims in the hand proofs

**P and (1), 22–37.** The two equations in (1) are correct. Read the introductory incoming-side shorthand with the matrix order of the actual equation. Take the derivative contraction to be +Π^{ab} as in CHAIN.md §1, equivalently a minus with the positive spatial sum in mostly-minus signature. A literal minus in front of Π would not kill γ. For pμ the trace omitted at 34 is T=8, Y=8(d−1). Each transverse a contributes tr([slash(p),γ_a](γ^a H−Hγ^a)/2)=8 in the orthonormal convention. Hence Praw[pμ]=−8(d−1)(d−2), precisely 30. The other two traces and scalar claim are derived in CHAIN.md. A coefficient of a covariant scalar amplitude has zero first variation in the symmetric frame when differentiable, which here follows at fixed positive parameters. The stronger cancellation of the scalar derivative holds already before angular integration. Thus the hand proof is sound with the missing trace supplied.

**M and (2), 41–66.** The contact sign, relative factor and separate cancellation for both placements are correct. At 50 the replacement k → (p·k)p+Bq is inside the covariant average. Expand the coefficient of the denominator once as well. Its linear contribution has the form ⟨kμ k·q⟩ proportional to qμ as checked in CHAIN.md §3. At 56–60 take D at q=0 in the resulting pμ coefficient. The q derivative of a scalar multiplying that covariant structure has zero first variation after the average. The leading order of 4/D³ is +1 since the photon power has been canceled. At 66 the two-insertion conclusion is correct. A repeated squaring alone would instead describe four propagators, so use the actual S³ identity and the three distributions as in CHAIN.md.

**Normalization of the optional check at 64–65.** In the asymmetric convention with p incoming, at fixed k invariants and after transverse averaging, the coefficient multiplying qμ **in the vertex of line 32** is half the quoted expression. For the sum of the two placements the numerator linear in k gives 8r_k qμ/D³ from the average k → r_k p. The denominator derivative gives −48(k²−r_k²)qμ/[(d−1)D⁴]. The contact qμ terms cancel. With r_k=(k²−D)/2 and the photon restored this is

    −48 D⁻⁴/(d−1) − 4(d−4)/( (d−1) k² D² )

through order zero. The quoted values are correct in the earlier audit's **sandwiched** basis qμ H, defined in softaudit/tree_face.py 3–5 and calibrated in tree_run.py 12–24. Indeed H qμ H=2qμ H. This convention issue has no Pauli effect. The quoted F₁ power coefficient 16 sums both placements.

**One-loop F′, 68–74.** The formula is correct at d=4 in the stated units. At fixed a>0, subtract the derivative of 2B²(a+B)⁻² exp(−B²/(a+B)) in B. This gives the positive alternative

    g(a)=2 ∫₀^∞ (B/(a+B))⁴ exp(−B²/(a+B)) dB.

It tends to 2 at a=0 by dominated convergence, using B²/(a+B) ≥ B/2 for B≥a. The rescaling B=√a t gives lim a^(3/2)g=2∫₀^∞ t⁴ exp(−t²)dt=3√π/4. Its integral is exactly 2 by the V,x substitution of LIMITS.md §2. The original signed integrand at zero mass has an absolute logarithmic divergence since its leading profile at B=√a t has both signs with nonzero absolute integral. Integrating the overall scale first at fixed electron fraction consequently fails. The words “only the order” should refer to the two orders compared for that particular integrand. The implication at 73 to the full d-dependent definition of admissibility needs the extra argument in LIMITS.md §2.

**Skeleton lemma and (3), 78–105.** Count the 2n gaps in the irreducible **deleted word** as candidates. They are not all actual soft lines of the full graph. For example in 012120 take hard 1 and put μ between the first 1 and the first 2. The skeleton 0 μ 2 2 0 is irreducible, yet the gap from μ to 2 in the full graph has hard 1 open. A connected hard interval containing m≥1 skeleton vertices hides exactly m−1 gaps. An interval with m=0 splits a gap into two, increasing the pole count by one before the self-energy row. Distinct hard components are separated by an electron segment. A cut in the deleted word is either inside a component containing both adjacent skeleton vertices or contains a cut of the full graph. This proves (b),(c) and repairs (a). With the mass row the extra pole of m=0 disappears by CHAIN.md §2, except for the two-loop scalar residual explicitly treated at 116. The count at 86–87 must also restrict “all numerators” to zero extra soft degree **after** extracting the residue, including derivative coefficients of self-energies. A transverse q derivative of soft denominators is of degree zero. It drops here by projection, not by cost in k.

At 95–101 write p_in or p_out on the appropriate side. For several hard loops the Ward value is for a **sum of insertion sites** with matched subtractions. It need not hold for an individual vertex. In the stated nonzero Pauli cases one needs only the one-loop Ward identity. A two-loop end multiplies a tree and requires just the sandwich property, established in CHAIN.md §2. The broader suggestion at 118 is unproved without full forest compatibility, Ward sums and true mass assumptions at those orders. It is outside the theorem stated.

**Theorem 2, 106–130.** Interpret F₂ hard with all its indicated UV letters and the symmetric assignments. The generating functions at 112–115 can use distinct commuting label variables with each square zero. The coefficient of the square-free product counts disjoint allocations and ordered sequences on each line. At the orders in question the argument is even simpler. A nonzero Pauli term uses at least one hard photon about μ. With n=1 at most one hard photon remains, producing the four signed placements in CHAIN.md §4, or both hard photons are inside the hard vertex. With n=2 there is no extra hard photon once one surrounds μ. If μ is bare, at n=1 the sharp two-loop residual is covered by M, and all remaining leading terms are trees. Thus no higher-loop generating-function assertion is needed. The n=2 entries in 125–127, the complementary zeros and the seven nonzero keys agree with the independent enumeration in CHAIN.md §§5–7. Read 108 and 121 first without the rows of **soft** photons as done in §3 of the new proof. Including them requires (4) on both sides.

**Rows and Corollary 3, 134–149.** At 135 “starts at −1” is a bound before the Pauli projection. A single unit over the Pauli tree cannot supply this term. The two outside placements of the unit with a hard current supply 2·2·4 times the soft pole. Multiplication by −2/D₂ gives −32 as in (4). CHAIN.md §5 deals explicitly with a unit inside a hard span, a hard end, and an extra hard self-energy, including the product row. Keep all rows for the hard photon in both runs. “Without rows” here means omitting only the **soft** rows. For a product with the row present its joint contributions all have an ordered partner on the other photon.

At 143–144 the expansions commute **in the ratio and common scale**, with explicit Laurent powers removed. They need not commute as independent unrestricted limits of k₁ and k₂. For the bare soft-row-free check the θ power −1 is present and the scaled function need not itself be smooth without that Laurent extraction. For the joint power assertion group the hard rows first. The binomial formula in CHAIN.md §6 supplies the missing precise argument without using the exact-letter claim of F2. The coefficients 128,256 in raw charge units and the ordered count 2+1−2 are correct. The ordering convention gives the factor 1/2 for D and no extra factor for the sum with C fixed to role 1. The independent computation checks both conventions, but it does not test the missing positive-joint-order term in §1 above.

**Partial fractions and E, 151–159.** The equality at 153 follows by setting z=x+y in §1. It also survives a homogeneous Gaussian interpretation by first giving the two linear denominators positive real shifts and the mixed one their sum. The Schwinger Gaussians after momentum integration have exponential or Gaussian tails in the positive parameters, so the shifts can be removed. Thus the coefficient relation at 155 is correct for the strictly homogeneous calculation. For full labels see §§1–2. Sharp factors on a soft photon are flat at that photon boundary. In D4 one must split off the on-shell piece with the other sharp exponent. It leaves a tree or one unit under the last soft photon, so M or T suffices. The algebra for E at 158 follows with either common matched prescription. The statement in 17 needs an additional hypothesis identifying the full forest letters, the symmetrization convention and the total identity for the chosen scheme. H4 can be removed for the direct chain calculation.

## 4. Lemma F2 (163–200)

**False as written, repair for homogeneous letters.** The displayed bound at 168 is an upper bound, but the claim that this bound is integrable for every r<1/2 is false. For r>0 the inner integral in 194 is (a₁^r−1)/r. The outer tail is proportional to a₁^(−3/2+2r), logarithmically divergent at r=1/4. The proof gives the sharper bound

    C(b) a₁^(−3/2+r/2) a₂^(−1+r/2)

on a₁≥a₂≥1. This is integrable for r<1/2, including r=0 by the logarithmic inner integral. The improved bound is the one to state and use.

* Steps 1–2. The soft part of the matrix and source at 175 is correct, using sums of the scaled electron parameters for t₁,t₂,t₁₂. The full matrix also contains the hard incidence terms. It dominates diag(1,1,b) as claimed. The three trial subspaces give the estimate at 180. See ANALYSIS.md §3. The smooth function is the Gaussian expression **after** extracting explicit powers. One must factor a_i^((4−d)/2) also from the mass row in 187. Its leading dependence is a_i^((1−d)/2). The signs and complex dependence pose no absolute value problem after this factorization.
* Sharp terms are separate products with the massless, zero-external-momentum prescription. They do not obey the positive-mass variational bound on their internal parameters. Integrate sharp blocks separately as in Proposition I(b). At a soft parameter that is sharp, exp(−a_i) absorbs polynomial scale growth and all finite derivatives, so the extension is flat on that face. For derivatives of a Gaussian in the photon parameter, split off half of its Gaussian and bound the extra fixed number of momentum powers against that half. Only inverse powers of that parameter are lost. At fixed parameters the real-d absolute bounds extend to a compact complex-d disk for these finite polynomials. For example, on det A≥1 interpolate the polynomial in d after removing (det A)^(−d/2), using enough real nodes to the **left** of the disk, within (3,5), so the real-node powers dominate. On det A<1 use nodes to the right. This handles the sharp factors given the real fixed-parameter bounds. Uniformity to all hard boundaries does not follow.
* Step 3. Derivative insertions must be counted after combining the transverse numerator and its extra soft pole. Without that simplification take a common finite negative monomial first. On either open edge use the corrected one-soft count and the joint count for every fixed ratio or remaining scale. This kills negative coefficients, with the mass rows grouped. Continuity kills them at the corner. Dividing the smooth function by the corresponding coordinate powers via Taylor with integral remainder then gives the G at 188. The argument needs the lower-order cancellation within each family with its actual rows. An equality of the total alone would not suffice.
* Step 4. For the homogeneous operators the formula at 191 is exact. In the reverse sector the coefficient for C₂ is G_reverse(0,a₁^(−1/2)) with the common powers factored, so the opposite-edge difference is O(a₁^(−1/2)) in those units. This proves the improved estimate. The extension to full labels at 197 fails unless the overlap is made consistent as in §2. The general n remark is at most an argument about mixed Taylor differences on a single sector. It cannot control the opposite boundaries without their letters. The numerical example at 199 uses [2,1,1] and never tests the problematic [3,0,1] pair. Its quoted range is rounded, with actual sampled extrema 0.087940 and 0.108444.

**Formal-proof scope (16–18, 202–208).** There are 150 choices before ordering the remaining pair, 300 after ordering, and more if the forests are enumerated. These counts are consistent. The fallback “21 rational functions” checks only the surviving coefficients. A proof by finite identities must also establish the zeros, absence of other structures, the mass rows, the projector and all mappings to the lifted data. Neither polynomial degree bounds nor a certificate for these are supplied. No computation is required for the formal chain comparisons given the proofs in CHAIN.md, but this leaves analytic and scheme-identification obligations.
