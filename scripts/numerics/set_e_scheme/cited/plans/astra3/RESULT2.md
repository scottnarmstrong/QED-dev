**Verdict. PROVED WITH REPAIR for the conditional, symmetrized chain sum and fixed-hard estimates. The earlier logarithm is fixed. Individual lifted letters still require a stronger identification hypothesis.**

| Claim | V2 lines | Verdict | Reason |
|---|---|---|---|
| Lemma V for the listed terms | 169–181 | **PROVED WITH REPAIR** [D,X] | The b,e crossed terms vanish. The h addition is its own C overlap. The lower charge cases pass too. Specify the lifts, common dimensional power and support of their extensions. |
| V before any projection for every lift | 173–175 | **GAP** [A] | Homogeneity alone gives no smoothness in the electron ratios. Identification after integration alone gives no identity before projection. |
| Compatibility of the two UV orders | 53–57, 178–180 | **PROVED** [D] for the combined subtraction in these cases. **FALSE** for equality of individual terms | At inner b=1 the extra h row coefficient is −0.02550793565649 [N]. It is canceled exactly by the overlap. |
| Theorem 2 and nested equality (4) | 145–165, 185–189 | **PROVED WITH REPAIR** [D] | Use canonical labels after deleting equal D,DC additions. V establishes their cancellation in X. Separate identities for a different choice of individual letters need separate matching. |
| Lemma F2 | 218–233 | **PROVED WITH REPAIR** [D,N] | Correct rate and overlap for the projected grouped expression. Normalize both C operators consistently. A D letter with A applied afterwards, divided by W, need not be smooth until the canceling pair is removed. |
| S₂ and the constant | 193–203 | **PROVED** [D,X,N] | Exactly the earlier density and the ASSEMBLY §3.2 multiplicities. Direct integration gives 8−2π² for the finite difference. |
| Theorem S | 11–25, 191, 281–283 | **PROVED WITH REPAIR** [D], packet identification **GAP** [A] | H3 needs the meaning of 282 extended to all the soft representatives or the verified combined operation. The shorter wording at 25 alone is insufficient. |
| hresM, hresD, HE₆ | 13, 279–284 | **GAP**, explicitly open [A] | Global domination and total identification remain open. ASSEMBLY 95,103 uses a₂ directly. Its matching step remains open at 110,245. |

The frozen [v2 input](PROOF-SOFT-v2.snapshot.md) has SHA-256 `0b8e1ddd410c46fe15a658d287ee1971399c97c5eae58f7b4b6f75b4469ad413`. [D] means derived exactly, [X] exact computation at the specified scope, [N] numerical evidence with digits stated, [A] assumption or open. This replaces the interim 06:17 CST note. All four proof and correction hashes matched, and the nine original outputs across both audits reproduced byte for byte. The follow-up adds a separate symbolic check of the charge cases and clarifies the LOW inputs of ASSEMBLY.

## 2. Lemmas V and F2

**V [D,X].** The UV-first argument can be made rigorous for the specified polynomial lifts. Strip the common a_s^((4−d)/2) in 174. Regularity at the origin follows from the one-loop inverse determinant proportional to 1/(1+Σt_e) and the finite Gaussian moments. Keep the positive block degree. A surviving D term on such a product necessarily has negative degree on the other photon and hence is unchanged by that C. The detailed cases and the two orders are in [V2CHECKS](V2CHECKS.md) §1 and [SHARP](SHARP.md) §13.

* In b,e the completed target and mirror agree on 909 labels. Three potential mixed coefficients have no contributing monomials at nonpositive degree. With both the hard UV block and the nested cut present, 14 candidates sum to the zero polynomial in d and the scalar products [X, [support.out](support.out)]. The true insertion contributions vanish by the separate count in SHARP. On the charge side the six crossed cases have raw prefactor degree +1. In the lower rainbow the sharp coefficient has block degree ≥2 and the on-shell contribution is unchanged by C on the other photon [X, [charge-uv.out](charge-uv.out)].
* For h let X be the outer electron denominator in the parent of power four. Applying A after D as in `hs.py` makes the entire A subtraction proportional to X and leaves no exponent shift on the outer line. Hence C_outer reproduces it and C_inner kills it. This applies separately to both exponentials and also to the reflected pair. With h=d/2, x=β/(b+β) and Y=(b+β)^(−h)exp(−β²/(b+β)), the difference of the post-A row from the canonical mass label, stripping the common hard factor and X, is

      Δ(b) = (h−1)∫ xY dβ − exp(−b)b^(1−h)/h.

  Its d=4 leading term at large b is 1/(2b²). [uv-order.out](uv-order.out) verifies the two support identities symbolically and gives the numerical comparison at four b values with 48-decimal working precision. The extra coefficient multiplies a label of outer order −1, so the extra D alone divided by W grows as √a at d=4. This is why the unqualified application of 225–226 to the scan's individual D is false. Remove the entire extra pair before using those lines.

**F2 [D,N].** For the canonical D and after the hard rows, set R=(g−D)/W, Ĉ_i R = C_i(WR)/W. The scaled G's are C² after the negative Laurent powers cancel on both axes. Use the hard trial and both soft-coordinate trials, including mixed electrons on coordinate 2. Treat massless sharp blocks separately. R(θ,0)=0. With the full h edge in (1),

    R − Ĉ₁R = R(θ,τ)−R(0,τ) + (1−L(θτ)) R(0,τ) = O(θτ),
    Ĉ₂R = L(τ) R_reverse(0,θτ) = O(θτ).

Multiplication by W **once** gives line 220, integrable for r<1/2. The two uses of R in 228 and 230 mix normalized and unnormalized quantities. The proof with consistent units is in [V2CHECKS](V2CHECKS.md) §2.

I computed an actual charge rainbow including the inner self-energy and kinetic and mass rows by differentiating its Schwinger self-energy, independently of the scan engine. At d=4, a=10⁶, b=1, the magnitude of the subtracted difference divided by W is 0.002091 with rule 4, versus 2.391402 with the U contribution omitted [N, six decimals]. The other ordering and joint scaling also pass at the tested points, including d=3.65+0.15i and 4.32−0.12i. See [rainbow.out](rainbow.out) and [V2CHECKS](V2CHECKS.md) §3 for formulas and quadrature. These samples are checks of the estimate.

## 3. S₂, including the constant

**[D]** Lines 195–201 agree with [TWOSOFT](TWOSOFT.md) §2. With the symmetric slot convention L=8B. In [ASSEMBLY](ASSEMBLY.md) 149–154, B′=−J₁₂+∫U and 48J₁₂²+32J₁₂B′ is exactly the integral of N. With one factor 1/Γ(1+ε) per loop,

    S₂ = 2/ε² + 8 − 2π² + O(ε).

I evaluated the **convergent difference** at d=4 without the DR masters, see [S2.md](S2.md). Use the two total electron parameters R,S and their shared segment t, integrate by parts before changing the order of integration, and split at R=S. Each sector gives 3/2−π²/8 with the factor 8 stripped. There are two further subtractions of one from the integration by parts. Thus 8[2(3/2−π²/8)−2] = 8−2π². [s2.out](s2.out) gives −11.73920880217871723767 [N, 20 decimals shown here] and exact intermediate checks. The comparison in 202 to an additive D₁₂ assumes **recomputing the nested operator with that replacement too**. This result verifies the S₂ constant. It is not a verification of the asserted j₂* or c.

## 1. Every prior FALSE or GAP

S refers to [PROOF-SOFT](PROOF-SOFT.snapshot.md), T to [PROOF-TWOSOFT](PROOF-TWOSOFT.snapshot.md) and C to the [eleven corrections](CORRECTIONS-SOFT.snapshot.md). Each source of a FALSE or GAP in [RESULT](RESULT.md) is listed below. “Restricted” includes abandoned claims and obsolete proof strategies.

| Original item | V2 lines | Disposition | Reason |
|---|---|---|---|
| S9–10, probability of a false identity | 6,269 | Restricted [D] | The unsupported probability is withdrawn. Finite-field evidence is marked as such. |
| S25–26,34–35, soft-only damping | 23,52–59 | Repaired [D] | Undamped soft letters and a common rule exclude the cutoff counterexample. |
| S31–35, equality of densities under a regulator | 11–20,46–50 | Restricted [D] | Symmetric representatives after electron integration, with the DR convergence caveat. Read products as joint integrals unless the regulator factorizes. |
| S34–50, closed list of campaign inputs | 25,282 | Open [A] | (N),(I′) and the lifted match are explicit. Align these two formulations of H3 as below. |
| S59–63, existence of transforms at zero | 263–267 | Repaired within scope [D] | For a finite on-shell Gaussian reduction, sufficiently negative d controls the UV endpoint, provided contractions are retained. |
| S67–77, wrong d-dependent cutoff and remainder | 44,213–216 | Repaired [D] | The four-dimensional integer degree is used with the correct dimensional power. Earlier coefficients are subtracted in order. |
| S80–94, erroneous global Gaussian estimate | 209–215,223 | Repaired with qualification [D] | Separate trial directions give the bounds for the actual covers. The hard-only variation bound needs the scope in §4 below. |
| S96, absolute momentum divergence as blanket claim | 209–215,263–267 | Restricted [D] | The Gaussian definition is used and no blanket momentum-space convergence claim remains. |
| S97–100, missing two-soft proof | 218–232 | Repaired [D] | Interior of the positive hard set only. Use the normalized operators above. |
| S104–119, joint absolute convergence and arbitrary routing | 209–215,265 | Restricted [D] | Photon basis and positive incidence vectors, with the Gaussian already evaluated. Exclude zero incidence on a propagated electron as in the actual irreducible chains. |
| S110,120–124, photon raising and pinched sectors | 263–269 | Repaired [D] | b/a and the endpoint term are explicit. Higher cancellations require the further boundary derivatives of [ANALYSIS](ANALYSIS.md) §1. |
| S132–139, counts with no open soft lines | 120–126,137,141 | Repaired [D] | Candidate gaps and hidden gaps give the required upper bound. |
| S133–134,194–195, two-loop sharp residual | 105,109–114,126,136 | Repaired [D] | Separate the scalar and apply M to it. Mention the exception already in 122(b). |
| S134–135,163, derivative sign and order | 41–44,82,111–114 | Repaired for the cases used [D] | Correct signs, and the denominator derivative costs zero order. Its vanishing is specific to the projected terms. |
| S136, pairing all power faces with 1/λ | 116,248–258 | Restricted [D] | The displayed −1 Pauli term is distinguished from the more singular unprojected tree. |
| S167–190, unaligned h,b,e sum | 50,132–141 | Repaired [D] | Line 135 explicitly gives the antisymmetric difference and the correct cancellation. |
| S191–201, raw checks and hard sharp damping | 88–103,135,273–276 | Repaired in scope [D,X] | The sharp piece stays in κ. [sharp.out](sharp.out) gives the all-positive-parameter d=4 check. Other d comparisons are sampled. |
| S205–213,246, sharp inside soft | 53–57,169–181 | Repaired for X [D,X] | Use V with its case checks. The two orders can differ for individual D,DC terms. |
| S242–251, full lifted UV identification | 25,53,105,136,282 | Open [A] | D4 and the scalar residual are addressed in the chain. The packet interface must include the soft match. |
| S265–273, limit inference | 13,279–283 | Restricted [A] | Both limits remain open. The sufficient assumptions for the two paths are separate. |
| S275–285, missing LOW and other inputs | 235–244,281–283 | Partly open [A] | F,F′,j₁ addressed. ASSEMBLY 95,103 explicitly replaces the older J₂ requirement by the limit of a₂. Matching to the two-loop units is still open, as are j₂ and y₂. |
| S294–296, finite heavy subtraction and rounding | 257–258 | Restricted [D] | Old finite-mass numbers omitted. State units and use asymptotic equivalence in 257. |
| S297–302, missing h rows and sites | 248–258 | Repaired [D] | Both single h rows, the product, and the crossed and inner-site zeros are included. |
| S303–304, alleged failure with row M | 259 | Repaired [D] | Right scalar coefficient. The finite change −1 holds with other choices fixed. |
| S305–312, physical allocation versus subtraction rows | 258,283 | Restricted [A] | Only the total comparison is used. No individual physical allocation follows. |
| T10–18, proof dependencies | 11–25,52–59,282 | Partly open [A] | The fixed-hard and density levels are separated. H3 needs the longer reading below. |
| T68–74, F′ admissibility beyond d=4 | 237–244 | Repaired [D] | The single density and the complex-d bound are correct with the x integration understood for j₁. |
| T81–88, all skeleton gaps counted as actual lines | 120–126 | Repaired [D] | Empty hard blocks split a gap and nonempty ones hide gaps. |
| T106–119, higher-order generating-function claim | 132–141,145–165 | Restricted [D] | Only the required one- and two-soft configurations are used. |
| T146–156, product overlap and exact-D change | 57–67,193–202 | Repaired [D] | The missed term p·k₂ is restored. [S2.md](S2.md) gives the exact integral. |
| T158–159, identifying the full lift | 25,169–191,282 | Open [A] | V supplies only the relevant cancellations. The actual representative must still be matched. |
| T170,194, nonintegrable printed majorant | 218–222 | Repaired [D] | r/2 appears in both exponents. |
| T197(b), exact D automatically harmless | 61–65,225–230 | Repaired for canonical D [D] | Remove any equal extra D and DC terms before bounding separate letters. |
| T197(c), unproved opposite sectors at higher n | 218–233 | Restricted [D] | Only two sectors for two soft photons are claimed. |
| T204–208, 21-coefficient fallback | 6,165,269 | Restricted [D] | The proposed certificate is dropped. The exact samples are evidence. |
| C8, insufficient Laplace remedy | 263–269 | Repaired within scope [D] | Does not rely on one b factor sufficing. The direct soft calculation does not require this reduction. |
| C9, blanket hand-proof upgrade | 27–37,169–232,279–283 | Partly repaired [D,A] | The original false remainder and overlap claims are fixed. Qualify the rows of the status table as in this audit. |

## 4. Remaining overstatements and precise repairs

**H1, H3 [D,A].** The bare and UV-integrated match at 25 alone does not suffice. A concrete test with the exact denominators is

    0 = [3,0,1]−[3,1,0]+[2,1,1]+2 k₁·k₂ [3,1,1].

Rule 2 at 55 drops only the last term on this presentation. Applied to the simplified zero it gives zero. The discrepancy after the C overlaps is D₀−J₁U₂ with D₀ the first three terms. It is −0.0192799084 at a₁=a₂=1 [N, ten decimals]. Its integral is **−π²/8 per orientation** [D], so ordinary symmetrization cannot fix it. See [V2CHECKS](V2CHECKS.md) §4. This tests the sufficiency of the hypothesis. It does not change the matching calculation using the same words on both sides.

A sufficient formulation of H3 requires that the integrated packet letters, including their UV factors, signs and exponentials, equal the prescribed **full** chain representatives from the marked words, or give the same combined subtraction after explicit cancellations. Specify the presentation before any partial fractions that change a retained label. Include the charge-side and lower functions and common normalization. Require the same operations on dummy photon assignments. Under this reading, consistent with the intention of 282, the conditional conclusion follows. Add the same qualification to the label-by-label statements in 33 and 145. H1 cannot supply this identification simply by naming a common rule.

**H2 [D].** Correct for the one-loop chain with the sign in 88 and the D4 order in 53. At 94 say “at most one pole, with the indicated residue” unless nonvanishing of the residue has been established. No nonvanishing is needed. Restrict 122(b) to the on-shell-subtracted part, with the exception of 105. In 128 use incoming or outgoing p as appropriate, and the unspecified scalar for a two-loop end from 100. For a same-side photon the contraction is 4p_±², still 4 through first order. Formula (2) is used only for the leading grouped terms.

**Other qualifications [D].**

* At 19 distinguish integration against a single symmetric joint weight from multiplication of independently regulated lower integrals. The latter needs a factorizing prescription. Take d near four away from the poles of the stated operations.
* At 82 the scalar argument handles the leading scalar times a covariant block. It cannot remove a denominator derivative against every numerator. For example averaging (k·q)[γμ,slash(k)] gives (k²−(p·k)²)[γμ,slash(q)]/(d−1), in general nonzero. The specific one-unit exception is correctly computed in 112.
* At 210–211 the bound O(|Δp|)Y is for shifted hard factors only. With Y=0 even one purely soft line can have an external-momentum-dependent exponent. Use all affected electron parameters for a general fixed-parameter variation. At 215 the Γ(n/2)/Γ(n) formula requires n≥1 and Euclidean normalization. Handle polynomial labels separately.
* At 232 flatness is only on that sharp photon's face. It does not remove a singularity on the other axis. At 243 the large-V rates for j₁ are bounds **after x integration** or for its x-integrated absolute value. Pointwise near x=1 the sharp exponential part can be of order V⁻¹.
* At 257 read V12 ∼ −π/(2λ) in p10d units at mass one. At 264 separate the massless sharp constants before continuing the finite on-shell Gaussian reduction to negative d. Bare massless sharp subintegrals need not converge there.
* At 283 the reference to ASSEMBLY matters. ROUTE-B 182–187 used a separate J₂ input. In ASSEMBLY 95 the residual contains −j₁a₂, and 103 explicitly takes the limit of a₂ directly. There is no separate J₂ obligation on this route. For a complete list of remaining steps include the identification of the renormalized a₂ with its two-loop units (110,245) alongside j₂,y₂ and the total identities. The value of S₂ alone does not establish the finite charge remainder.

## Reproduction

All work here is local. In the environment specified in BRIEF.md with a single thread, use the first audit's commands for [support_check.py](support_check.py), [sharp_check.py](sharp_check.py), [check_pairs.py](check_pairs.py) and [edge_check.py](edge_check.py). The additional checks use

    export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
    PY=QED-he6/venv/bin/python
    nice -n 10 "$PY" -B charge_uv_check.py
    nice -n 10 "$PY" -B uv_order_check.py
    nice -n 10 "$PY" -B rainbow_check.py
    nice -n 10 "$PY" -B s2_check.py

The new calculations use local audit code and no project reduction engine. The exact support calculation reads the campaign label tables. No Lean work was performed.
