# Audit of ASSEMBLY-GAP-v4 §5a, with B.3–B.6, rows M1–M3, D1, X, against the Lean `hcross`

Reader of `plans/iprime`, 2026-12-24. Refute first. No Lean build, no commit. Scripts: `audit5a/`.
Lean read: `wt/verify` 55c15b5, `SetECrossFinal.lean`, `SetECtTotalMain.lean`, `SetECtTotalLink.lean`, `SetEInterior.lean`, link files.
Marks: [P] by hand here; [CA] exact algebra; [N] numerical; [L] read in Lean.

## 0. Result

**The deduction does not follow from the listed inputs alone. It does after the repairs below, and none of them changes a value.** No wrong constant and no illegal exchange of limits was found. hcross stays open: the D side rests on inputs that are not all listed.

| # | finding | weight |
|---|---|---|
| A1 | **Z₁ = Z₂ at (d, 0, ∞) through two loops** is used in TOT-D and in CT_DR and is in no row. Proof supplied, §2 | missing input, closed here |
| A2 | **DR-split for the lower functions** (a₂, j₂, y₂, one loop). Row M3 says "DR value = d = 4 integral (B.3)", but B.3 is about J_f. It needs (DR1), B.4 and the letter identities for the two-loop functions F₁, F₂, Σ at complex d | missing input; a₂ written by the laptop, j₂ and y₂ not |
| A3 | M1 uses more than its row: M3, PROOF-SOFT §10, V♯ = W♯ with the cut-off, sharp letters in all ten families | list incomplete |
| A4 | B.3: the limit δ → 0 is taken in a different cone for each region Q, but the sum over Q needs one common δ. Proof supplied, §3 | gap, closed here |
| A5 | "J_f" has two normalizations (factor 8(d−1)(d−2)) and hides 1/∏Γ(ν_e) | convention, §4 |
| A6 | The Lean theorem forces dr₄ = dr₁, dr₅ = dr₃. "All of CT_DR in one family" is not allowed for b, d, e, f | convention, §4 |
| A7 | **hdiag is not an input of hcross**, and neither is the meaning of F_{2,3} | list too long |
| A8 | Statuses are out of date: (I′) [A], TOT-M input (i), M3, hdiag, (FAM), §1 "paper" | §6 |

## 1. §5a step by step

| step | verdict |
|---|---|
| (I′) items 1, 2 as a statement | holds; **[P], not [A]**: Prop. A of LAPTOP-TOTM-INPUTS with R1, R2, R6 of `AUDIT.md` |
| at η > 0 all terms converge, w_η a product | holds (Lemma R_η) |
| "all identities between products hold with cutoff functions" | holds with repair R1: the ring identity also uses V♯ = W♯, which is not a product identity |
| displayed identity, units of a₃ | **holds** [CA] |
| left side has a limit | holds, given (I′) 1, 2 and (FAM) at fixed (λ, Λ) |
| "nothing is assumed about S₁, S₂ or a sharp constant" | true for the existence of the limit, not for its evaluation (next line) |
| G_M is the polynomial in F, F′, j₁, a₂, j₂, y₂ | holds given M3. So M3 is an input of M1 as X uses it, and must be in the row |

**Algebra [CA]** (`ring.py`, all F's, V♯, W♯, Q♯, S₁, S₂ formal, truncated at x³):
- a₃ − F_{2,3} − ct = 0 with ct the exact argument list of Lean's `ctTotalValue`: twoPv![δ, δm−δ], onePv![0, 0, (δm−δ)²], onePv![δ′, δm′−δ′, 0], where onePv(0,0,1) ↔ ½∂_h²F.
- (F_{2,3} − J₃) + ct = −j₁a₂ − j₂F + y₂F′, with j₂ = K_{1,2} − S₁j₁ − S₂ and y₂ = h₂ + h₁Q♯₁ + Q♯₂ − W♯₂ − y₁W♯₁.
- **F_{2,3} cancels.** So hcross needs only the letter identities for the bare integral, not that Σ_f bare_f is the three-loop F₂.
- The algebra does not use V♯ = W♯. That enters only where the forest sum is identified with R₂ (ROUTE Lemma 3).

**R1 [P].** At fixed photon parameters replace every photon function by e^{−a_ik_i²}. Route p along the electron line. Then ∂S = −S(∂k̸)S on each line gives, before any integration over a, Γ♯^μ(0,0; a) = ∂^μΣ♯(0; a) up to the common sign, summed over the position of the vertex on a skeleton. Prop. I(b) allows the differentiation. So V♯_n(a) = W♯_n(a) as densities, and equality holds for every weight that is a product over photons: w_η, R_u, and the DR functional.

**A shorter route.** If Prop. C (`AUDIT.md` §4, now with schemeB for refutation) holds, every letter converges absolutely against R_u. Then no cut-off is needed: integrate the pointwise identity with R_u itself. (I′), Lemma R_η and (FAM) drop out of M1. The laptop's a₂ proof works like this. Until C is settled, §5a stays.

*Domain.* 0 < λ < Λ and λ < 2 hold eventually along `𝓝[>] 0 ×ˢ atTop`, with λ = m_γ/m, m > 0 fixed. `ctSplitTotal` is 0 if no split exists. It does exist for every m_γ, Λ > 0 (`exists_renormalized`, `existsUnique_isInnerSplit`; take M₁ ≠ M₂) [L]. The row should say this.

## 2. D1, TOT-D: Z₁ = Z₂ in DR

TOT-D sets a = F̂₂/(1 + F̂₁) equal to (1+δ₂)F̂₂. This needs (1+δ₂)(1+F̂₁) = 1, where δ₂ comes from Σ′. CTDR-v2 says openly (§1, "Organizing identity", and its list of assumptions) that Z₁ = Z₂ is an input; ROUTE-B §6 lists "δ₁ = δ₂ in DR" as open. ASSEMBLY-GAP-v4 lists it nowhere. On the model side it is `total_ward` [L]; on the D side there is no Lean theorem.

**R2 [P].** Let Π_n(p; a) be the n-loop self-energy (sum over skeletons) at fixed photon parameters a_i > 0, internal mass 1+h.
1. Route p along the electron line. By Step 0 of PROOF-SOFT §8 every electron integral converges near the shell, for every complex d, and may be differentiated in p.
2. The sum over the positions of the external vertex at zero transfer is ∓∂^μΠ_n(p; a), as densities in a. No loop momentum is translated.
3. Between on-shell spinors, ∂^μ[A(p²)p̸ + B(p²)] gives the slope of A(z²)z + B(z²) at the shell, times γ^μ. So F_{1,n}(a; h) = −Π′_n(a; h) pointwise in a, for each skeleton.
4. A linear functional of densities in a keeps this, in particular DR[·] of §4 and w_η. With both functions of h equal, the power series give δ₁ = δ₂ through every order. ∎

[N] One loop, d = 3.7, 4, 4.3, a = 0.05, 1, 20: the two densities agree to 10⁻¹² (`ward1.out`). Two loops not tested.

*Other points of D1.*
- *(N) at complex d.* §4 and H3-v4 (O1) say the three-loop traces are compared at d = 4 only. ROUTE §3a says they were computed "at every d", with d symbolic in a second computation. One of the two needs correcting. ROUTE also says that (N) for F₁ and Σ of f2a, f2b at d ≠ 4 is an assumption; row D1 does not mention it, and a₂, j₂, y₂ need it.
- *Factor.* setEConst·8(d−1)(d−2) = (4π)^{3(2−d/2)}/64 [L definition]. Correct, and → 1/64.
- *Loop factor.* ROUTE removes Γ(1+ε) per loop, CTDR and §4 do not. G is homogeneous of degree 3 in the loops (1+2, 2+1, 2+1), so this changes G by a factor → 1, harmless because the lower functions have finite limits. State it.

## 3. B.1–B.6

- **B.1: holds with a wording repair.** "Their electron integrals are explicit products of J-functions" and "eikonal labels" are wrong for the D letters: [2,1,1], [1,1,2], [1,2,1], [2,0,2], [3,0,1] contain D₁₂ and do not factorize, and all denominators are exact. What is needed, finiteness at fixed a > 0 for every complex d, follows from Step 0.
- **B.2: holds.** The bound by powers of max(a_i, 1/a_i) is all that is used.
- **B.3: conclusion holds, proof incomplete.** For Q the convergent cone is 𝒞_Q = {Re δ_i > 0 on Q, < 0 off Q}. These cones are disjoint for different Q. (DR1) concerns the sum at one common δ, so "the limit as δ → 0" must not depend on 𝒞_Q.
  **R3 [P].** Fix d with 0 < |d−4| < 1/3 inside the (FAM) disc.
  1. I_Q[J_f] is meromorphic near δ = 0, being a finite sum of such functions. Its polar hyperplanes are real linear forms equal to constants.
  2. On 𝒞_Q it is the convergent integral, by the identity theorem from the domain of B.2, and |I_Q[J_f]| ≤ ∫_{R_Q}|J_f|.
  3. Suppose a polar hyperplane ℓ(δ) = 0 passes through 0. Take a generic iτ with τ real, ℓ(τ) = 0. It lies in the closure of 𝒞_Q. The points iτ + t·u, u ∈ 𝒞_Q real with ℓ(u) ≠ 0, t ↓ 0, lie in 𝒞_Q, and the function is unbounded along them, because its polar part cannot vanish on all imaginary points of the hyperplane. This contradicts 2.
  4. So I_Q[J_f] is holomorphic at δ = 0. By dominated convergence from 𝒞_Q its value is ∫_{R_Q}J_f. The sum over Q at a common δ gives ∫J_f. ∎
- **B.4: holds.** The factorization is an identity of meromorphic functions, region by region: Σ_Q = (Σ_{Q∩X})(Σ_{Q∩Y}). Set δ = 0 only after the sum over Q, since single regions may have poles there (cut rays). Each factor needs its own (DR1). That is item A2.
- **B.5: holds**, for the sums over Q at δ = 0.
- **B.6: not an input of hcross.** The text is right. For hasm it is also needed for the two-loop integrals inside CT_DR (D2), which §5 does not say.
- **(DR1) for the lower functions.** The mixed-face lemma (DR1 §1) uses only that the graph is a chain with photons, so it covers two loops, and integer orders give poles only at d = 4 inside |d−4| < 1/3. I did not run the two-loop fans, and nobody records them.

## 4. Conventions against Lean

| object | Lean | note | verdict |
|---|---|---|---|
| filter, order of limits | (0⁺ × ∞) × l, one product limit | M: joint in (λ, Λ); D: d → 4; each has a limit, so the difference → 0 on the product | consistent, **no exchange needed** |
| ctCoeff | 64π⁶/e⁶ · Im(ctTotalValue) | 64·ctCoeff = a₃ − F_{2,3} | consistent [CA] |
| rm_f | a_f − c_f∫R_u J_f, R_u with (m_γ/m)², (Λ/m)² | the same | consistent |
| c_f | setEConst(4)·∏1/Γ(ν): 1/3072 for a, c, d; 1/6144 for b, g, i; 1/12288 for j; 1/18432 for h | "setEConst·∫J_f" for every f | **A5**: true only if J_f contains 1/∏Γ(ν_e). The Lean densities do not |
| J_f in §4 and in §5a | – | trace normalization in §4; F₂ normalization in §5a | **A5**: J_f(§4) = 8(d−1)(d−2)·J_f(§5a), 48 at d = 4 |
| dr, rd, rm, a, fin | index 4 = index 1, index 5 = index 3 | shares of CT_DR free, "for example all in one family" | **A6**: ct_e = ct_b and ct_f = ct_d. Put CT_DR in a, c, g, h, i or j |
| letters | `cSharp`, `dSharp`, `jSharp` and the sharp definitions of a, b, g, h, i | M1 and TOT-D need sharp letters in all ten | consistent only with these. With `cSub` or `jSub` E ≠ 0, and an admissibility statement for E_f is missing |
| a₂ | not in hcross | J₂ − j₁F = F_{2,2} − m₁F′ − F_{1,1}F | consistent; the laptop's A_d is this function |
| F′, y₂ | not in hcross | F′ = +∂_hF → +4; y from 1+h = (1+y)(1+W♯)/(1+Q♯) | consistent; the study's signs are opposite |
| j₂, S₂ | – | S₂ with rule 4; changes with the lift | must be the same letters as in the families: O12, `present_check` |
| c | not a parameter | a1SixSetE − Σfin = G*/64 | [N] G*/64 = −1.897759228844, and + 2.802738498 = 0.904979269. **Not used** in the deduction |

The Lean deduction from hcross to hresM and hresD is as in §1 of the note, and it is a proved theorem now. The docstring is right that, given the other hypotheses, hcross is as strong as the conclusion.

## 5. M2, M3, X

- **M2** repeats M3: a₂, j₂, y₂ on the model side. Merge them.
- **M3.** Its first half (one majorant, uniform in (λ, Λ), complex d) is now proved on paper for a₂, j₂, y₂. The second half, that the regulated and the DR functions *are* the integrals of these densities, is a separate statement; M3.md marks it [A]. Model half for j₂, y₂: Prop. A, B, and C for S₂, or the §5a argument at two loops. DR half: A2.
- **X** follows from M1, M3, D1 (with A1, A2, A4). G_M and G_DR are the same polynomial; each entry has the same limit, the d = 4 integral. No value of a₂, j₂, y₂ or c is needed. No circularity found.

## 6. Status corrections to the text

| text | now |
|---|---|
| (I′) [A] | [P] for the bare functions |
| TOT-M input (i): "numerical, derivation not written" | written by the laptop; parts read in `AUDIT.md` §§5, 6 |
| hdiag open | all eight links proved in Lean conditional on `ContourForm`; e and f by mirror |
| (FAM) open | c, d, j proved in Lean with sharp letters; f by mirror from d; a, b, g, h, i open (e from b) |
| M3 open | three majorants on paper, under review |
| §1 "paper" | `tendsto_remainders_of_cross` is in Lean |

## 7. What is still needed for hcross

Owners are read from `plans/DEFERRED.md`, 09:38; "none" means that I found nobody assigned.

| # | item | status | owner |
|---|---|---|---|
| 1 | (FAM): integrable J_f(d), complex d near 4 (used in B.3, and in §5a at d = 4) | c, d, j Lean (f mirror); a in progress in Lean; b, g, h, i (e mirror): laptop scan on full fans, margin ≥ 1, mod p | f3a packet; Theorem R plan: m3 worker and laptop |
| 2 | (H1)–(H3), sharp letters, all ten families | forest lists and letters final (H3-v4); O2–O6 by [P] and finite computations, not Lean | schemeB; laptop reviewed |
| 3 | (N) at d = 4, three loops | checked, not Lean in general | family packets |
| 4 | (N)/O1 at complex d, three loops | contradictory status in the files; [CA] to be settled | schemeB, laptop |
| 5 | (N) for F₁, F₂, Σ of f2a, f2b at complex d | assumed; the a₂ note states its own [CA] | none |
| 6 | Prop. I with its (a), (c) | [P], audited, given (N) | scheme (finished) |
| 7 | (I′) for bare functions | [P], audited with repairs | laptop |
| 8 | V♯ = W♯ with cut-off and in DR | R1 [P], needs a reader | this file |
| 9 | E_η = 0 (Theorems 1, 2, S; Lemma R_η) | [P] given item 2 | schemeB |
| 10 | Prop. C (optional; removes the cut-off and (FAM) from M1) | [P] proposed | schemeB refutes |
| 11 | TOT-M | [P], audited; (iii) in Lean | laptop |
| 12 | Z₁ = Z₂ in DR through two loops | R2 [P], needs a reader; no Lean | this file |
| 13 | (DR1), three loops | [P + CA] | schemeB, laptop |
| 14 | (DR1) for two-loop F₁, F₂, Σ with insertions, and for the letters | lemma covers it; fans not run | none |
| 15 | B.3 with the common δ | R3 [P], needs a reader | this file |
| 16 | DR-split, three loops | [P] given 1, 2, 4, 13–15 | schemeB |
| 17 | DR-split for a₂ | [P + CA], reader at work | laptop |
| 18 | DR-split for j₂, y₂ | not written | none (natural: m3 worker) |
| 19 | j₂, y₂ regulated = ∫R_u·density | [A] in M3.md | none (follows from 7, 9, 10 at two loops) |
| 20 | majorants of j₂, y₂ | [P + CA], review running | m3 worker, laptop |
| 21 | majorant of a₂ | [P + CA], reader at work | laptop |
| 22 | F, F′, j₁ | [P] | schemeB |
| 23 | mirror-symmetric ct_f, constants ∏Γ(ν_e) | wording (A5, A6) | schemeB |
| 24 | Lean for items 2, 4–9 and 11–22 | nothing beyond `total_ward`, `ctTotalLink` found | none; needs a decision |

**Needed by the final theorem but not by hcross:** hdiag (ten contour certificates and assembly, l15test), hmodel, hDR ((FAM)), hasm (SetEBridgeHyps, SetEMasterValues, D2 in Lean, B.6 at two and three loops), h1 (I₁, packet i1link), hN, hN0.

## 8. Not checked

- PROOF-SOFT Theorems 1, 2, Prop. I, (DR1), M3 (Theorem R) and the a₂ note: read where cited, used as given.
- CT_DR = setEBridgeCt; the scans; the numerical test of Σ fin.
- No fan was computed. Z₁ = Z₂ was tested numerically at one loop only.
- No Lean build and no axiom check. Constants of b and g were read in the link theorems, not derived.
- Statuses and owners come from the coordinator's log; I did not verify that the runs are still active.
