# Independent audit of the soft sum

**The proofs as written are wrong. The eleven corrections are insufficient.** The principal failure is a surviving one-soft logarithm when the full two-soft propagators are combined with the product overlap. The corrected, symmetrized chain calculation gives **E = 0** with matched letters. The identification with all campaign densities and the two limits remain conditional.

| Frozen input | Verdict | Decisive lines |
|---|---|---|
| [PROOF-TWOSOFT](PROOF-TWOSOFT.snapshot.md) | **PROVED WITH REPAIR** for P-d1, formal P-d3, projector and mass argument. **FALSE** for the full-label remainder and the stated integrability test. | 41–62, 106–149 pass at coefficient level. 156, 170, 194, 197 fail. |
| [CORRECTIONS-SOFT](CORRECTIONS-SOFT.snapshot.md), 11 items | **GAP** overall. **FALSE** as a blanket upgrade in item 9. | 7–16 mostly right, 20–23 partly close the gaps, 27 overclaims, 28–29 right within scope. |
| [PROOF-SOFT](PROOF-SOFT.snapshot.md) | **FALSE** for S under the allowed damping. **PROVED WITH REPAIR** for O and the matched chain sum. **GAP** for the campaign application. | 25–35, 73–94, 109–110, 132–139, 167–201, 205–238, 265–312. |

**Follow-up, 06:29 CST.** The later [v2 audit](RESULT2.md) is separate. Rule 4 in that version fixes the logarithm, and [direct integration](S2.md) gives the finite difference 8−2π². The verdict table above remains specific to the three original snapshots.

**[D]** means derived exactly. **[X]** means exact computation, with its scope specified. **[N]** means numerical, with precision or displayed digits. **[A]** means an assumption, an external input still needed, or an open argument. Lines S, T, C below refer respectively to these three snapshots in the order PROOF-SOFT, PROOF-TWOSOFT, CORRECTIONS-SOFT. References to ROUTE-A are to `plans/scheme/ROUTE.md`, ROUTE-B to `plans/schemeB/ROUTE.md`.

## The failure and its repair [D]

S205–206 first takes C and then D. T147 keeps their double cut correctly. T156 and T197 silently use that cut as the entire overlap for full denominators. Put x=D₁, y=D₂, z=D₁₂ and remove both photons and the common factor 16. The two h placements with rows give, at k₁ soft,

    2/(x³z) − 2/(x³y) = −2/(x²y²) − 4 k₁·k₂/(x³y²) + higher one-soft orders.

The last displayed term has ordered degrees (0,1). It projects to +2 p·k₂/(x²y²). At d=4 let B be the full sum in T153 including both assignments and the two row subtractions, and write J for the full positive label (1,2). After electron integration,

    lim_(a₁→∞) a₁ (B − J₁J₂) = U(a₂),
    U(a) = ∫₀^∞ β²(a+β)⁻³ exp(−β²/(a+β)) dβ > 0.

This already contradicts integrability on 1 ≤ a₂ ≤ 2. Also ∫U da = 1. The integrated difference 8(B−J₁J₂) grows as 32(∫R J)(∫R U)+O(1) at fixed Λ. Direct quadrature gives U(1) = 0.14965958 [N, eight decimals]. See [the algebra, sector bounds and UV check](TWOSOFT.md) and [numerical check](edge.out).

**Use the one-soft face of the full D letter, including its exponentials, for each ordered overlap.** With physical multiplicities on the normalized charge side this gives

    D = 8B,     N = 16J₁J₂ + 16(J₁U₂ + U₁J₂),
    S₂ = S₁² + D − N = 8B − 16(J₁U₂ + U₁J₂).

Keep the identical operation times F on the Pauli side. This is the order now specified by [ASSEMBLY.md, F0](ASSEMBLY.md) 180–187. It also agrees with the h overlap factor of `SETE-RESIDUAL.md` 264, 274 after one electron IBP. The corrected scalar difference from ½S₁² is integrable. An independent extension may work if its edges agree. The product overlap with full D fails the remainder estimate even though it can cancel in the comparison **between** the two sides. This is why the counterexample by itself does not refute a consistently defined E.

T194 also contains a separate arithmetic error. The printed double integral diverges for r ≥ 1/4. Use a₁^(−3/2+r/2) a₂^(−1+r/2) on a₁ ≥ a₂ ≥ 1. This works for every r < 1/2.

## PROOF-TWOSOFT, by line

| T lines | Verdict | Reason and repair |
|---|---|---|
| 10–18 | **GAP** [A] | The list omits the common full extensions, assignment symmetry and identification with nested UV operations. H4 is dispensable for the hand proof. |
| 22–37, Lemma P | **PROVED WITH REPAIR** [D] | Use the sign of the spatial contraction in the code. Supply the pμ trace, T=8 and Y=8(d−1). Praw=8(d−1)(d−2)F₂. |
| 41–62, Lemma M | **PROVED** [D] | Separate cancellation on **each** side, including the contact. A transverse derivative on the linear numerator's denominator gives a longitudinal term. |
| 64–66 | **PROVED WITH REPAIR** [D] | The quoted F₃ is in the qμH basis. Halve it in the vertex basis of 32. Two units need the S³ identity and the mixed distribution. The first Pauli power is −8/D³. |
| 68–74, F′ | **PROVED** at d=4 [D], **GAP** for full admissibility as inferred there | The density is equivalent to 2∫(B/s)⁴ exp(−B²/s)dB, integral 2, tail coefficient 3√π/4. [Complex-d extension](LIMITS.md) §2. |
| 78–88, Lemma S | **PROVED WITH REPAIR** [D] | The 2n gaps are candidates in the deleted skeleton. Literally (a) is false of the full graph, e.g. 012120, hard 1, μ in gap 2. (b),(c) hold. Count the extra gap of an empty hard self-energy and its row. |
| 90–105, (3) | **PROVED WITH REPAIR** [D] | Use incoming or outgoing p as appropriate. Sum all insertion sites for a Ward derivative. For a two-loop end only its on-shell sandwich is needed. Allow the scalar exception in 116. |
| 106–119, Theorem 2 | **PROVED WITH REPAIR** [D] in the stated cases | Use the finite placement argument in [CHAIN](CHAIN.md) §§4–5, true one-loop rows, 116 and symmetric assignments. The generating-function extrapolation to other orders is **GAP** [A]. |
| 121–130, P-d1 | **PROVED** [D,X] | Before soft rows the six marked gaps give the displayed table, seven nonzero keys after exchange. Hard rows are necessary. |
| 134–140, (4) | **PROVED WITH REPAIR** [D,X] | Include the product with the hard subtraction and distinguish the unprojected −1 bound from Lemma M. The two h corrections total −32F/(D₁³D₂) per outer assignment. |
| 142–149, Corollary 3, P-d3 | **PROVED WITH REPAIR** [D,X] for the ordered cuts | Factor Laurent powers first. The order (0,0) has multipliers b,e,g,h,j = 1,1,0,−2,1. Keep the order (−1,0) as well before soft rows. Equality for exact nested operations follows by applying a common C to matched full D terms. |
| 151–155, homogeneous S₂ | **PROVED** [D] | Partial fractions with z=x+y and joint weight ½, nested weight one. |
| 156, exact D | **FALSE** [D,N] | Surviving U above with the product overlap. |
| 158–159, E | **PROVED WITH REPAIR** [D] for matched chain letters, **GAP** [A] for the full lift | The D4 on-shell piece leaves the tree or one unit. Specify the order of damping and extraction. |
| 163–193, Lemma F2 | **PROVED WITH REPAIR** [D] for the homogeneous fixed-b estimate | Separate sharp blocks, extract powers including the mass-row dimension, divide out negative monomials only after family cancellations on both axes. Control the opposite edge too. |
| 170, 194 | **FALSE** [D] | The claimed integrability of the printed bound fails. The stronger estimate above proves the intended integrated statement. |
| 196–200 | **FALSE** at 197(b) [D], **GAP** at 197(c) [A] | The exact-label extension needs the edge repair. The higher-n argument lacks the other sectors. 199 tests a different label and rounds the range. 200 correctly excludes hard boundaries. |
| 204–208 | **GAP** [A] as a certificate | 150 placements before role ordering is correct. Checking only 21 survivor coefficients cannot certify the zeros, missing structures, rows or lifted inputs. |

The detailed refutation and proofs for this table are in [TWOSOFT.md](TWOSOFT.md).

## CORRECTIONS-SOFT, all eleven items

| Item, C lines | Verdict | What it fixes and what remains |
|---|---|---|
| 1, 7–9 | **PROVED WITH REPAIR** [D] | The retraction is correct. M/2 = Ins−cG keeps the scalar mass. The graph part can change logs and the finite defect. A wrong scalar can leave a power in h, but a lone scalar over the tree need not. |
| 2, 10–11 | **PROVED** [D] | Apply R to the part vanishing on shell, M to the remaining constant. The three-pole charge term survives in general. Fact (ii) is also needed in class β. |
| 3, 12–13 | **PROVED** [D] for the majorant | The trial subspaces repair S89. They require the actual positive incidences. They do not justify the displayed global error in S88. |
| 4, 14 | **PROVED WITH REPAIR** [D] | The four-dimensional cutoff and dimensional factor are right. Use Re d for absolute bounds. Earlier full structures feed later coefficients, so S77 still needs a triangular expansion. |
| 5, 15 | **PROVED** [X] | Seven nonzero keys in the bare basis. The 25 zero keys still test cancellations. My independent representation has nine nonzero keys with soft rows. |
| 6, 16 | **PROVED WITH REPAIR** [D] | The two missing single h rows are essential. The list of possible sites is broader than the sources of a power. Only the outer rainbow sites give a nonzero one-soft Pauli power. The crossed sites and inner rainbow site give zero. |
| 7, 20–21 | **PROVED WITH REPAIR** [D,X] | The mismatch of test conventions is real. Both bare reruns are present. The hand proof closes the **formal** comparison with rows and for their difference. It does not determine the full overlap. |
| 8, 22–23 | **GAP** [A], diagnosis correct [D] | Continuity on b>0 suffices after uniqueness. A single factor b need not suffice at zero. Justify the transformed identities with all pinches first. [ANALYSIS](ANALYSIS.md) §1 gives one method for finite reductions. |
| 9, 27 | **FALSE** [D] | Fact (ii) and H3 hold for the chain. P-d1 and formal P-d3 hold after the qualifications above. F2 still has a false integrability claim and an incorrect extension to full D. |
| 10, 28 | **PROVED** [D] | Correct for the one-loop derivative at d=4 with the electron integral first. The limits are 2 in α/(2π) units and 4 in α/(4π) units. |
| 11, 29 | **PROVED** [D] | D′ = D−2q·k for the asymmetric routing. Also reverse S163 to +2k_a s/D′ in that notation. The zero after transverse averaging is unchanged. |

**Check of the finite shift in item 1 [D].** At d=4 the integrated scalar mass minus its sharp value is obtained by subtracting the two equal-weight exponentials in V,x variables. It is ∫₀¹ 2(1+x) log((1−x)/x²) dx = 3/2. The subtraction under the scale integral is justified since the sign is fixed in V at each x and the absolute logarithms are integrable. The graph difference in [LIMITS](LIMITS.md) §3 then changes the two-loop defect by −c·(3/2)·F* = −(1/3)(3/2)·2 = −1, holding the other conventions fixed. This verifies the limiting shift quoted from the numerical table of ROUTE-B 120–130. It does not apply to a simultaneous change of all damping factors.

## PROOF-SOFT, by line

| S lines | Verdict | Reason or repair |
|---|---|---|
| 9–10, accuracy | **GAP** [A] | Finite-field arithmetic is exact at the samples. No degree bound after clearing denominators, nonzero reduction check or sampling analysis certifies the stated probability. |
| 15–35, Theorem S | **FALSE** [D] as quantified, **PROVED WITH REPAIR** [D] for matched chain letters, **GAP** [A] for the campaign | H1 permits a counterexample below. Specify all extensions, signs, assignments, normalizations and common integration. |
| 37–50, inputs | **GAP** [A] as a closed list | The one-loop Ward equality is derived at fixed b. The general lifted identification in Proposition I(c) remains conditional on its inputs. |
| 54–57, Lemma L | **PROVED** [D] | Equality a.e. by polynomial moments of a finite measure. |
| 59–63, application | **GAP** [A] | S61's bound at zero is false. Fixed positive parameters do not control the UV endpoint. |
| 67–94, Lemma F | **FALSE** [D] | At d=9/2 the n=2 label is discarded but contributes ½a^(−5/4). The n=1 label at d=7/2 gives another counterexample. Use C3–4, triangular matching and the differentiated Gaussian proof. |
| 96–100, overlap | **GAP** [A] | The two-soft proof stops explicitly at 97–98. Absolute momentum divergence depends on numerators and differs from Gaussian convergence. Formal faces alone do not fix an extension. |
| 104–119, Lemma H(i),(ii) | **PROVED WITH REPAIR** [D] | Absolute convergence of the outer integral of the evaluated Gaussian, for the actual positive-definite photon form and oriented incidences. Joint absolute convergence is **FALSE** already for n=2 at d=4. |
| 110, 120–124, H(iii) | **FALSE** [D] | Raising power j gives b/j in Euclidean notation. A pinch can produce a contact at zero. Rational mass coefficients are not fixed-b scalars. |
| 132–139, Lemma C | **FALSE** [D] as stated | Split zero singletons off. A sharp two-loop mass leaves three poles. A transverse denominator derivative has zero extra order. The −2 charge term alone would scale as λ⁻². The Pauli conclusion needs the cancellations below. |
| 141–142, Lemma E | **PROVED** [D] | Clifford anticommutator and on-shell equation. |
| 144–150, Lemma R | **PROVED** [D] for its hypotheses | Factor Σ−T = (slash(P)−1)Z before multiplying successive insertions. R does not apply to the entire sharp two-loop block. |
| 152–159, Lemma W | **PROVED** [D] with the chain sign | Differentiate along every relevant electron line at fixed photon parameters. The one-loop derivative removes a possible commutator in the vertex decomposition. |
| 161–165, Lemma T, (i),(iii) | **PROVED WITH REPAIR** [D] | C11 corrects the derivative sign. A general end, including a two-loop end, needs only its sandwich between the two on-shell projectors. |
| 167–190, Theorem O | **PROVED WITH REPAIR** [D] | [All gaps and placements](CHAIN.md) §4, matched hard parameters, complete row products, class β and the lower charge count. The unsymmetrized same-slot version is **FALSE**. |
| 191–201, checks and sharp C₂ | **GAP** [A] as written | S194–195 miss the residual scalar. S200 cannot drop hard UV damping. The printed sharp h formula agrees symbolically at d=4 after electron integration [X]. |
| 205–213, Lemma N | **PROVED WITH REPAIR** [D] for formal cuts | Sharp factors decay in the relevant soft variable if applied before extraction. The first triple is (1,0,1). The on-shell row has an ordered partner with the other photon softer. Post-extraction damping needs a separate check. |
| 215–236, P-d0, P-d1, P-d2, P-d2′, P-d3 | **PROVED WITH REPAIR** [D,X] | P-d0 gives 32σ raw. The lower Pauli cuts vanish per gap after the indicated grouping. Joint and ordered sums are derived in [CHAIN](CHAIN.md) §§5–7. Separate equalities suffice for X, which needs only their combination. |
| 238, consequence | **PROVED** [D] conditional algebra | With consistent X, S₁K₂,₂ + (S₂−S₁²)F = S₁J₂+S₂F. |
| 242–251, nested UV | **PROVED WITH REPAIR** [D] on the integrated chain, **GAP** [A] for every lifted packet | Restore D4's two exponentials and use M for the full scalar residual. A hard coefficient factors only after the required lift identity. |
| 257–261, no-face facts | **PROVED** [D] | (i),(iii) by the tree and end sandwiches. (ii) by the separate contact cancellation. The longitudinal normalization depends on the basis. |
| 265–285, limits | **GAP** [A] for a deduction from E alone | The conditional implication to DEF is valid. The list of missing inputs needs the additions below. |
| 286–296, V12 | **PROVED** [D] for the leading term, **PROVED WITH REPAIR** [N] for the numbers | Include the simplex length, normalization, finite heavy subtraction and corrected rounding. |
| 297–304, mechanism | **FALSE** [D] | Missing single h rows. The actual row M retains the scalar mass. Inspect the four-row table in [LIMITS](LIMITS.md) §3. |
| 305–312, assembly | **PROVED WITH REPAIR** [D] for conditional bookkeeping | Combine the physical counterterm **total** with the diagram remainder. The y₁ derivatives alone are not the physical μ terms. Neither a per-family physical allocation nor its limit follows. |
| 316–318, provenance | **PROVED WITH REPAIR** [X] for the original cited computations | The inspected core imports agree. The later sharp comparison scripts use a separate scan engine. My checks have no project imports. |

## Hypotheses, counterexamples and the repaired theorem

**H1, S25–26 [D].** Dependence only on soft variables is insufficient. Fix S₁ as required by S21. Multiply each single C extension by 1−ηψ(a), where 0<η<1 and 0≤ψ≤1 is smooth, nonzero and supported in (1,2) of the soft photon. This preserves every leading face. The joint cut of the change vanishes. The automatically matched D and overlap parts still agree between the two sides. The C group changes by −ηψ(a) S₁(a) K₂,₂(b,c), while S₁J₂ on the right is unchanged. This is nonzero. For instance take b large and c outside the support with F(c)≠0. The ordinary lower rainbow one-soft coefficient of K₂,₂ is 4σ(b)F(c) before Wick rotation, by the same two-pole calculation. Thus averaging the slots cannot restore equality when only a is in the support. This tests the derivation from the coefficient inputs. If S171 is itself imposed as an additional equality of full letters, it already excludes this example and is strictly stronger than H1. H1 would need the same change also in the definition of the lower soft factor. D-68, `DECISIONS.md` 3374–3378, in fact specifies undamped plain labels and the two-order h prescription. `schemeB/SOFT.md` 25–33 explicitly requires symmetry and a common functional. Those qualifications should be restored.

**H2, S27–28 [D,A].** At fixed photon parameter use w_chain = −W♯ of ROUTE-A. The vertex subtraction is −w_chain γ. Changing only one sign spoils the h,b,e cancellation. [CHAIN](CHAIN.md) §2 derives the fixed-b Ward equality, the integrated D1 coefficient c and the on-shell lift. H2 fits the sharp one-loop choice **after** the lift is undone with the proper contacts. D-68 specifies the on-shell subtraction, but does not establish D1–D6 for a particular parent lift, sharp damping for each packet, or equivalence to the two pilots. A complete rule also needs D3's sharp two-loop mass and D4's order with both exponentials. The chain equality cannot be applied to an unevaluated electron-polynomial row without the lift argument.

**H3, S29–30 [D,A].** The trace identity is exact for the stated operation, including qμ and a scalar derivative. This proves the projector input on covariant vertices. Equality to the d-dependent completed campaign labels, including sectors that vanish only after integration, is a separate input (N). A fixed-d test on h,b,e cannot supply it.

**H4, S31–32 [D].** A value at one b can be changed without affecting a Laplace integral. Gaussian continuity removes that ambiguity, assuming an actual transform identity. Neither existence at b=0 nor preservation of all endpoint sectors follows from H4. A sharp vertex already has b^(1−d/2) at small b. For P=1 with one electron squared, taking absolute values **before** momentum integration gives ∫₀^∞ α(b+α)⁻²dα=∞ at d=4. [ANALYSIS](ANALYSIS.md) §1 proves Gaussian IBP on the actual hard sectors for complex d, treats boundary terms, and explains how to justify a genuine finite rational reduction by first going to sufficiently negative d. The direct hand proof omits H4.

**Additional conditions [D,A].** Compare electron-integrated densities with a common assignment of roles, or symmetrize dummy photon slots, including which one is hard. Count D once per unordered pair and each allowed C inside it once. Apply a common linear extension to the same soft labels on the two sides, including the UV rows, signs, Wick rotation, per-loop factors and the raw charge tree 8. In particular use the same entire overlap rule, including the positive-joint-order edge displayed above. Prove the lifted identities with the actual forests. For integrated products use an identical regulator or a common linear, factorizing DR prescription on the domain in question. ROUTE-A 414–426 assumes (I′) and (N) and states a restricted regulator domain. It supplies no automatic equality of separately divergent integrals for arbitrary u.

**Repaired theorem [D].** Under these conditions the one-soft sum is S₁K₂,₂. The joint minus nested sum is X_charge F/8. Defining S₂ = S₁²+X_charge/8 gives E=0 pointwise for the symmetric representatives. This argument uses the formal matching plus the specified operations. It does not use a remainder estimate. F and F2 are needed when identifying leading terms or claiming an integrable subtraction.

## One-soft and power checks

* **[D]** [CHAIN](CHAIN.md) §§1–4 lists all 10 words, 30 photon choices and the five μ gaps. With 4σ removed the h,b,e sum in the original mass roles is (r₁V₂+r₂V₁)−r₁V₂−r₁V₂. The antisymmetric difference is generally nonzero. For example at d=4 the charge residue r has a nonzero a⁻¹ tail while V is positive and O(a^(−3/2)). Align or average the roles. The two central hard vertices of i,j give the two full lower topologies, each with all three internal current positions. A two-loop end gives a sandwich proportional to pνH. No two-loop Ward equality for an individual placement is needed.
* **[D]** In class β write the hard self-energy as its on-shell scalar plus the vanishing part. A single unit on either line gives the spin coefficient 2p·k/D³+1/D² = k²/D³, beyond logarithmic order. The second summand is the contact and is essential. Two units give a leading Pauli term −8/D³, with the nominal −2 face pure charge. The true scalar rows and their product cancel the −1 terms family by family after hard integration. These conclusions concern the projected, grouped density.
* **[D,N]** [LIMITS](LIMITS.md) §§3–4 derives V12 ∼ −π/(2mλ) in the dimensionful convention and, with L=Λ/m fixed and λ now the mass ratio, λV21 → π(F_L−m_L) on the rainbow and 0 on the crossed chain in p10d units. This is a chain result at fixed heavy mass. The predicted converted value −0.00139070 is numerical and depends on the stated model normalization. [power.out](power.out) uses 40-decimal working precision. At Λ=1000 the limiting −μ is 21.4732921, with large-Λ approximation 21.4732658. Neither the fixed-heavy-mass argument nor separate powers gives joint domination.

## hresM and hresD

**[D]** In the diagram-only formulation, provided the fixed-regulator identities hold,

    64(Σ rm_f + ctCoeff) = E − j₁a₂ − j₂F + y₂F′.

Zero E then gives just DEF with e*=0 for the matched scheme. The conditional limit is (−j₁*a₂*−j₂*F*+y₂*F′*+e*)/64. The older full-family expression already includes the counterterm. In the other direction hDR and the normalized total from hasm, hM, hN, hN0 with the filter hypotheses give hresD with c=a1SixSetE−Σfin_f by subtraction. This step uses no soft identity. Equality to the model constant still needs a link. See [LIMITS](LIMITS.md) §§1–2 for the precise distinctions and independent bounds giving F*=2, F′*=4 and j₁*=9/2 in the sharp α/(4π) convention.

**[A]** The three submitted files still need the following inputs for their proposed route.

1. All lifted identities and normalizations on the chosen path, including the applicable (N), (I′), UV and soft forest compatibility. A proof at fixed positive photon parameters after electron integration does not bound a family integrand in all its variables.
2. FAM with a joint majorant, including small and large hard parameters, mixed corners, d-continuity and measurability. Use identical sharp packets or prove each pilot difference admissible and account for it with sign I_sharp−I_pilot.
3. LOW for J₂, j₂ and y₂, or the permitted equivalent limit inputs, and identification of the lower densities on both paths. The one-loop calculations here address only their indicated part. No audit of a later numerical j₂* or c is claimed.
4. TOT-M for the diagrams plus the total counterterm with mass scaling, signs and factor 64, and the analytic series identity. The existing `ctTotalLink` does not prove the missing diagram and chain links.
5. For the two-path argument, TOT-D or an equivalent value identification, the normalized master limit and compatibility of the massless DR functional. A common domain for the bare massless UV and IR pieces cannot simply be presumed.

Thus neither hresM nor the common value of the two residuals has been established here.

## Supplemental checks and reproducibility

I kept [the later author addendum, items 12–15](CORRECTIONS-SOFT.0600-addendum.md) separate from the eleven requested corrections. [SHARP.md](SHARP.md) gives the checks. In particular the h coefficient of `SETE-MARGINS-SHARP.md` 71–88 is correct for all positive photon parameters at d=4 after integrating the electrons [D,X]. The exceptional UV terms of item 13 need an argument beyond Lemma N. The displayed h terms cancel against their C cuts, and the crossed b,e contributions vanish on the completed data [D,X]. The lower charge cases pass the separate power and support check [D]. These results narrow the packet identification problem. They do not prove all of (N) or all-d lift identities.

**[X] Independent computation.** [check_pairs.py](check_pairs.py) and [its method](CHAIN.md) §7 use no project data or code. Seeds [812743](pairs.out) and [20261224](pairs2.out) test a hard photon and total hard electron parameter at random d modulo 2⁶¹−1. All 300 ordered placements, 462 variants including rows, both lower topologies, both row conventions and the three failure controls pass. The P-d1 computation is independent of P-d3. The P-d3 recomputation uses the proved ordered expansion on those joint coefficients. The sharp kinetic and vertex zeros are handled by hand. [edge_check.py](edge_check.py) independently tests the full-label edge [N], [power_check.py](power_check.py) the power formulas [N], [sharp_check.py](sharp_check.py) the printed d=4 coefficient [X] and [support_check.py](support_check.py) the mixed UV terms [X]. Only the last reads project label data.

The original scripts `hbe_test.py`, `ij_full.py`, `ss_test.py`, `nest_test.py` use the face modules, lower, core and the indicated reductions. The inspected trace and label readers use `trace2b.py`, `dcompB/common.py` and `loader.py`. No dependency on the scan engine was found in that path. In particular `hbe_test.py` symmetrizes mass slots and its per-family power print is **after** soft reduction. This is different from my hand proof before that reduction. Later `nested_uv_be.py` imports `sharp/scan.py`, which does use `run2` and the forest machinery. S316 is dated to the original tests.

From this directory, with one thread per process, the reproduction commands are

    export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
    PY=QED-he6/venv/bin/python
    nice -n 10 "$PY" -B check_pairs.py
    nice -n 10 "$PY" -B check_pairs.py 20261224
    nice -n 10 "$PY" -B edge_check.py
    nice -n 10 "$PY" -B power_check.py
    nice -n 10 "$PY" -B sharp_check.py
    nice -n 10 "$PY" -B support_check.py

**Frozen sources, 2026-12-24 CST.** This verdict supersedes the early 05:42, 05:47 and 05:58 interim notes. The independent counts and counterexample they reported are preserved above. SHA-256 values follow in the order of the two new inputs and the original.

    6e79e35ff94d7fb5b34beb383071eea6a91371dfa61a6ede92c54f00be761448  PROOF-TWOSOFT.snapshot.md
    b47385a94a41b8b1818c4fd11259cbe59206a48fccf5e94f90c0436b6a776adf  CORRECTIONS-SOFT.snapshot.md
    55e795d486d1657e9921a980822a8016740f49ab05bc959dcb42f50bd36cb9a8  PROOF-SOFT.snapshot.md
