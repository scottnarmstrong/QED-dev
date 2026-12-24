# Limits and the power terms in §8

Line numbers are those of PROOF-SOFT.snapshot.md. Derivations use the open-line normalization of scheme/ROUTE.md, mass 1 and x_loop = α_em/(4π) unless stated. Even a proof of the chain identities has to be connected to the fixed model and DR totals.

## 1. What follows logically (265–285, 305–312)

* Assume a common, correctly symmetrized full density and the same regulator product on both sides. An identically zero difference can then be integrated as zero. This gives DEF with e* = 0 in **that** scheme if it represents the actual J₃−ΣI_f on both paths. The usual equality with a sum of separate integrals requires convergence or an agreed linear, factorizing regulator prescription. Sharp replacements for the pilot operators require a new bound or admissible differences. With E_f = I_f(sharp)−I_f(pilot), add ΣE_f to the sharp defect if the pilots are retained.
* For the diagram-only route put rm_f = a_diag,f−I_f/64. Set rd_f = dr_f−I_f(d,0,∞)/64 with the specified normalization, adjusting by a factor tending to 1 if prescribed. With the total identities the model expression is

      64(Σ rm_f + ctCoeff) = a₃ − Σ I_f = E − j₁ a₂ − j₂ F + y₂ F′.

  The older full-family route includes ctCoeff already inside the sum. The two formulations of hresM are in wt/verify/QED/ChainProof/SetECtTotalMain.lean 162–180 and SetEAssemblyLimit.lean 79–92. PLAN2.md 17–20 reports ctTotalLink proved and the former file uses it. The matching to the analytic chain functions, the fixed diagram links, mass scaling and normalization are distinct tasks. There is no inference that the physical counterterms assigned to each original family agree with the row allocation.
* Provided FAM, LOW, TOT-M, TOT-D, the defect identification and the series identity hold, dominated convergence gives c of line 269, with any additional e* divided by 64. The joint model filter requires control independent of how Λ grows relative to 1/λ. A fixed-λ bound depending on λ is insufficient. At a₂* = −5.506662199… the product 24.7799799… is arithmetically consistent. The value of a₂* here is a cited input.
* Independently, hDR implies Σ(dr_f−rd_f) tends to Σfin_f. Under the filter and normalization hypotheses, hasm and hM imply Σdr_f tends to a1SixSetE. Subtract to get hresD with c = a1SixSetE−Σfin_f. The equality to the formula at 269 requires the hypotheses connecting the two formulas and a nontrivial filter. In the physical-master variant the remaining value input is called h1. Neither limit is a proof of the other from E alone.
* In particular the massless DR functional must agree with the integral on admissible combinations. Holomorphy of the latter follows from a complex-d majorant and pointwise holomorphy. Identification by continuation still needs equality on a domain of definition or a common auxiliary regularization. Bare massless UV/IR terms need not have a common domain in d. Even taking λ down to zero in the subtracted expression at fixed d does not by itself identify the massless certificates. See scheme/ROUTE.md 170–183 and schemeB/ROUTE.md 219–223. The identities of fixed-regulator series with the forest densities also need (N), (I′) where invoked, and matching of lifts and all extensions.
* The original proof supplies no joint family majorants at the hard boundaries and no LOW bounds for J₂, j₂, y₂. It overstates LOW slightly since schemeB/ROUTE.md 182–187 asks only for matching limits of F and F′. The next section gives actual densities for these two and j₁. There is no value for j₂* or proof of HE₆ in this audit.

## 2. A one-density repair for F′, F and j₁ (279–280)

Let a be the photon parameter, α the sum of the two electron parameters, V=a+α, x=α/V, z=1−x, h=d/2. Omit the common photon factor R_u(a) and the analytic per-loop normalization tending to one. At fixed a the one-loop Pauli coefficient with internal mass M has integrand in dα

    α V^(−h) exp(−Vx²−α(M²−1)) P(M,x),
    P(M,x) = 2[(2−d)z² + dMz − (d−4)M − (6−d)z].

For a derivation take p± as in CHAIN.md, average the two electron parameters at fixed sum, and write Pslash for slash(p). Their split is linear at first order in q, so the mean shifted numerators are z Pslash + M ± slash(q)/2, with common covariance −g/(2V). The covariance gives a tree. In the product around γμ the even part is (M²−z²)γμ + 2z²pμ Pslash + 2Mz pμ. The two q-linear parts are −M[γμ,slash(q)]/2 and z(slash(q) γμ Pslash − Pslash γμ slash(q))/2. The latter is a pure three-blade. The outer photon sandwich on grade r multiplies by (−1)^r(d−2r). Use pμ ≃ γμ + [γμ,slash(q)]/4 between on-shell states and the overall Wick minus. This gives the polynomial above. At d=4 it is twice the numerator in line 289.

At M=1, P=4x−2(d−2)x². The differentiated bracket is

    8−2dx−8αx+4(d−2)αx².

Subtract ∂_α[4α² V^(−h) exp(−Vx²)] at **fixed a**. Both boundaries vanish for a>0. This leaves the identity

    F′(a) = ∫₀^∞ 4(d−3) α² x² V^(−h) exp(−Vx²) dα.

It avoids taking the pointwise λ=0 limit of the already scale-integrated derivative. Indeed that naive derivative can vanish pointwise at d=4 while its integral tends to 4. Here dα da = V dV dx. The F′ absolute bound after the scale integral behaves as const·x^(Re d−4) at zero. For F the same bound follows from P=O(x). Take both endpoint powers V^(−Re h) to dominate on a small complex neighborhood. At d=4 the unregulated values are F=∫₀¹4(1−x) dx=2 and F′=∫₀¹4 dx=4. More generally before the per-loop normalization F′ = 4Γ(4−d/2) there. For the derivative before the IBP one may start at λ>0, or in the strip 4<Re d<6 at λ=0 for the combined Pauli formula, and continue. Identifying any independently defined DR target still uses the appropriate normalization and continuation.

The same charge measurement gives the bracket −4+4x+(d−2)x²+(d−2)²/(2V) at M=1. The sharp vertex at zero external momenta has just the last term with exp(−a). Subtract also the −4 soft bracket. Thus j₁ has density in dV dx

    x V^(2−h) [(4x+(d−2)x²) exp(−Vx²)
              + (d−2)²/(2V) (exp(−Vx²)−exp(−V(1−x)))].

At small V the bracket is bounded, using the difference of exponentials. At large V the x-integrated absolute bounds before V^(2−h) are O(V^(−3/2)) and O(V^(−2)). These yield an integrable majorant on the same kind of complex disk. At d=4 the two integrals give 5 and 2∫₀¹ x log((1−x)/x²) dx = −1/2. Hence j₁*=9/2.

## 3. Power terms and the missing rainbow rows (286–312)

**V12.** Work first in the units of p10d with the one-loop factor e²/(8π²) removed. In 289–292 put t=1−z and include the simplex length t. The two leading integrals are correct. After t=λu/m, use ∫₀^∞u⁴/(1+u²)³ du=3π/16 and ∫₀^∞u²/(1+u²)² du=π/4. For t≤1/2 the exact denominator is comparable to m²t²+λ². Extra powers of t and the second derivative of the denominator give at worst logarithms, and t≥1/2 is regular. Thus the coefficient is −π/(2mλ) for the dimensionful Taylor derivative at M=m with photon mass λ. For the dimensionless coefficient multiply by m². A finite heavy Pauli–Villars subtraction does not affect this leading term.

**Location of the power.** Write m_i for the positive one-loop on-shell mass and V_i for the Pauli vertex at hard photon i, now in x_loop units. Suppress the common soft photon and D⁻³. The one-soft Pauli coefficients of h at order −1 are

| h piece | coefficient |
|---|---|
| bare | −8m₁m₂ + 8(m₁V₂ + m₂V₁) |
| subtract first scalar | +8m₁m₂ − 8m₁V₂ |
| subtract second scalar | +8m₁m₂ − 8m₂V₁ |
| scalar product | −8m₁m₂ |

This follows from CHAIN.md §§2–4. For a bare current the two mass residues give the two-unit result. One regularized residue and one mass give no power since the leading term is a tree. For a hard current the other mass produces the extra factor 2/D multiplying 4V_i. Kinetic terms do not change this table. The coefficients sum to zero. This is a pointwise cancellation after the hard integration with the rows combined, not a majorant of the original electron variables.

The single h rows are precisely the two outside insertion sites on the two-loop rainbow. The inside site comes from j and has no one-soft power. The three analogous sites on the crossed skeleton come from b,e,g. There a sole uncovered gap can be tripled by a bare current and a mass, but the leading Pauli projection is zero. In particular 298–299 misses the crucial single h rows and assigns the mechanism to the wrong configurations. The product AB belongs to h. The h allocation of the outside sites uses the analytic forest bookkeeping, which need not coincide with the physical allocation used by famCt. In the series, the first-order bare mass in K is obtained from y₁ **together with** the sharp factors, h₁=y₁+W♯₁−Q♯₁. The y₁ derivatives alone in line 306 cannot be equated individually with the physical μ terms.

**The row-M assertion at 303–304 is false for the row actually defined.** See scheme/ROUTE.md 249, 357–361, 380–388, 407. The coefficient multiplying the full mass shape is M/2, not M. With the contact part sharp, replacing that choice by the true insertion changes the row by exactly

    c G { [u f_d + ρ_d] exp(−Vx²) − u f_d exp(−a_A) }.

Its integrated reduced factor is a **graph**. On a line it changes a kinetic coefficient, since S(slash(P)−1)S=S. It does not change the coefficient of the scalar unit insertion. Therefore this difference can affect a logarithm or the defect without leaving an uncanceled mass pole. The additional pilot damping differences need their own analysis. A literal insertion with twice the mass would leave a residual scalar, but that is a different operator. Even a wrong mass in a single place need not imply a Pauli power, as fact (ii) shows.

**Numerics.** The independent script power_check.py uses 40-decimal working precision and the actual heavy subtraction. In power.out the first six lines of data have λ = 10^(−j) for j=1,2,3,4,6,8. At Λ=1000 the values of λV12 start −1.60697513, −1.61376153, −1.57962064, −1.57213848. At 10^(−8) the result is −1.57079665. The script cited at 294 omits the finite heavy subtraction. At λ=0.001 the subtracted V10 is 0.99688438 and V11 is 1.99531425. The limiting −μ at Λ=1000 is 21.4732921 from ∫₀¹(1+x) log(1+(1−x)Λ²/x²) dx. The asymptotic approximation gives 21.4732658. Both round to 21.4733, correcting 295 in the zero-photon-mass limit.

## 4. Extra check on V21 at fixed finite Λ

This is a derivation for the analytic two-loop chain with the common mass differentiated on **all** internal electron lines. It does not assume that a particular certificate or model implementation already equals that chain.

At a fixed hard photon parameter b the rainbow derivative has one-soft Pauli coefficient

    16 (V_b − m_b) D⁻³.

Indeed the self-energy scalar gives twice the two-insertion calculation. There are two orderings of the marked mass relative to the effective scalar on the electron line, including the middle-current distribution. Each of the two placements next to the hard current gives +8V_b. A derivative in the inner electron with current outside gives a single effective self-energy and hence no power. No other soft choice gives a power. Wick signs on D⁻³ and the photon give a plus. With the π normalization of ANALYSIS.md,

    lim_{λ→0} λ J_E(1,3) = lim (λ/2) ∫₀¹ t²/[t²+(1−t)λ²]² dt = π/8.

Define F_L and m_L as the one-loop Pauli coefficient and positive mass in **p10d units**, λ=mγ/m, L=Λ/m fixed. Thus V and m in the preceding chain formula integrate to 2F_L and 2m_L as λ→0. Converting the derivative at two loops divides by four. The prediction is

    lim λ V21(rainbow) = π(F_L−m_L),       lim λ V21(crossed) = 0.

Here V21 differentiates with respect to the internal mass ratio. Both the Pauli-vertex and mass terms in this expression are needed.

**Justification of the fixed-L limit in this chain.** Use unlifted propagators with one unit insertion, hence five electron factors. Work at d=4. The two Pauli–Villars factors are bounded by min(1,L²a_i) exp(−λ²a_i). Split by the larger photon parameter a ≥ b.

* For b in a compact positive interval use the one-soft estimate and the table of coefficients. Integrating the remainder O(1/a) against λ exp(−λ²a) gives o(1).
* For a ≥ b ≥ B ≥ 1 use θ,τ of ANALYSIS.md §3. The naive joint degree is −1. Its initial coefficient is zero since the eikonal current is a tree, including the extra unit. At most four electron factors see only the softer photon. If there are four then both insertions (the current and the unit) are on outer gaps of a rainbow. The nominal degree −2 is again a tree after integrating the single hard self-energy. Thus the worst degrees are 0 jointly and −1 in θ. These cancellations hold on the whole respective axes. In particular the self-energy at the θ=0 edge is scalar between on-shell numerators for every τ>0. Smoothness gives the simultaneous improvement by the two vanishing factors. Including the Jacobian the bound is C θ⁻² τ⁻¹ dθ dτ. Since λ∫₀¹ θ⁻² exp(−λ²/(θ²τ²)) dθ ≤ Cτ, this sector contributes O(B^(−1/2)) after multiplication by λ, uniformly.
* For a≥1 and 0<b≤1 let r≥1 count hard electrons, Y their total parameter and T=b+Y. In the small T region the hard Gaussian costs T⁻², with at most T^(−1/2) for each hard numerator. This bound persists for the required soft-scale derivatives. To see this, complete the hard square first. Its mean is a linear combination of the shifted external and scaled soft momenta with coefficients α_e/T ≤ 1. Its covariance is proportional to 1/T, independent of the soft scale. The remaining quadratic coefficients from the hard lines are bounded by a constant times T with their differentiated coefficients. The soft Gaussian has scaled variance bounded by one and the tail bound of ANALYSIS.md §2. Derivatives in the transfer do not increase the singular bound. Thus the previous one-soft Taylor bounds have a majorant C T^(−2−r/2) in the hard parameters before their weights. Integrating Y^(r−1) dY times b db and setting Y/T as the other variable gives T^(r/2−1) dT, integrable. The region Y≥1 has the uniform exponential tail. The λ factor absorbs at worst the a^(−1/2) term. Consequently the b→0 end can be made uniformly small.
* For both photon parameters ≤1 ordinary integrability suffices. Let U,A,Φ be as in ANALYSIS.md §1. For each electron, v_eᵀ A⁻¹ v_e ≤ 1/α_e. Gaussian moments of a line numerator cost at most C(1+α_e^(−1/2))(1+√Φ), by Cauchy–Schwarz for its mean. An exponent derivative in q costs an extra α_e times such a moment, bounded at zero. Large electron parameters have the uniform exponential tail. Choose two linearly independent electron incidences i,j, available in both words. Then U ≥ ab and U ≥ α_i α_j by the determinant expansion. Interpolating gives U⁻² ≤ (ab)^(−2+δ)(α_i α_j)^(−δ) for 0<δ<1/2. The two photon weights supply ab, so every small-parameter exponent is greater than −1.

These bounds prove the stated leading limit at fixed L. They do not control Λ→∞ jointly. For the parameters in p10d/PLAN2.md 9–10, power.out gives F_L = 0.95210019 and m_L = 4.54715937. With the factor m e (e²/(8π²))² used to compare mγ times m⁸ twoPv/i the predicted limit is −0.00139070, of the sign and size of the reported coarse finite-mass values. This last comparison is numerical, not an independent quadrature of the two-loop model or a proof of its normalization.
