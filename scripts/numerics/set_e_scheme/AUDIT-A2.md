# Audit of "The gluing of a₂" (LAPTOP-A2-GLUING.md)

2026-12-24. Independent reading, refute first. Offline; no Lean, no commit. Own programs in `audit/` (listed at the end); none of the author's programs was available or used.

Verdict words: **holds**, **holds with repair**, **wrong**, **not checked**. Marks: [H] by hand, [CA] exact algebra with d symbolic, [LP] linear programs in floating point, [N] numerical.

## 0. Verdict

**I could not refute the theorem. Part 1 (majorant), part 2 (model side) and part 4 (limits) hold as written, given the stated inputs. Part 3 (DR side) holds with three repairs in section 5 of the text.** None of the repairs changes the density, the exponents or a value.

| step | verdict |
|---|---|
| §2 density: printed polynomials and structural claims | holds [CA], general-d tables rebuilt (see §6 here) |
| §4.3 decomposition | holds [CA] |
| §4.3 shift lemma, (I5) | holds [H, N] |
| Lemma B | holds [H] |
| certificate, exponents 1/9, 2/45, 1/7, 3/35 | holds; reproduced by another method [LP] |
| §3 step 1, faces | holds [H, CA]; one row needs a clearer constant (R4) |
| §3 step 2, sum with signs | holds [H, N] |
| §3 step 3, Fubini without cutoff | holds [H, LP] |
| §4.1 (I1)–(I4), §4.2 (a)–(d), 212 monomials | holds [H, CA, LP] |
| §5 steps 1, 5 | holds [LP] |
| §5 step 2, identity "on each region" | **wrong as worded, holds with repair R1** |
| §5 step 3, one-loop factors "are Γ-functions" | **holds with repair R2** |
| §5 step 4, no pole at δ = 0 | **holds with repair R3** (the radius in d is not addressed) |
| §5 step 6, B.6 | applies to the two graphs (hypotheses checked); its general proof not re-proved; confirmed numerically |
| formula a₂ = F₂,₂ − m₁F′ − F₁,₁F; (F3) at two loops | not checked here (inputs) |

## 1. Section 4.3

**Decomposition: holds.** With Z at F = f+δ and at F = f as independent letters, and e^{−e²w}, e^{−a} as independent letters, X − A − D + DA equals the printed right side as a polynomial identity over Q[d] (`polyb.py`). By hand: for n = 0 use P = Q + c𝒟₃ at f+δ; for n = 1 add and subtract Z_{P_1m}(f)e^{−e²w}.
Also confirmed with d symbolic: only (n,m) = (0,0..3), (1,0), (1,1) occur; Q_nm has soft weight exactly 2 in all six cases; Ins has weight 2; P_1m, Q_1m, Ins have degree 1 in r.

**Shift lemma: holds.** Checked line by line:
- dr/dF = −r², dy/dF = r(1−y), d(Fy)/dF = y + y(1−y) = 2y − y². So the bound on |W′| is right; for complex p it uses |p+k| ≤ |p|+k and |r^p| = r^ρ.
- (I5): with z = Fy = y²σ, y^{2}(1+σ) = y² + z ≤ 1 + z. The maximum of (1+z)^{l/2}e^{−z/2} is at z = l−1, with value l^{l/2}e^{−(l−1)/2} for l ≥ 1. For l = 0, 1 it is 1.
- One half of the exponential is spent on (I5), the other half gives e^{−f²/(2S)}: d/dF(F²/(b+F)) = y(2−y) ≥ 0, and σ grows, so (1+σ)^{−l/2} decreases. Both may be frozen at F = f.
- Let u = S/(S+δ). Then ∫σ^{−q−1} = S^{−q}(1−u^q)/q ≤ S^{−q}(1−u), which needs q ≥ 1; here q ≥ 1.9. And ∫σ^{−q} = S^{1−q}(1−u^{q−1})/(q−1). For q−1 ≥ 1 this is ≤ S^{1−q}(1−u). For 0 < q−1 < 1 use u^{q−1} ≥ u, which gives S^{1−q}(1−u)/(q−1). So min(1,q−1) is right, and the factor is 1−u = δ/(S+δ) in **both** integrals.
- l = 0: the middle term has the factor l and is absent; κ_{−1} is never used.
- Test: 0 violations for every Z-monomial used, at 12,000 points with complex d [N].

## 2. Lemma B and the certificate

**Lemma B: holds.**
- *Lower bound for polynomials.* With positive coefficients, c_min e^{−τ_P} ≤ P ≤ (Σc) e^{−τ_P}. So P^κ ≤ C e^{−κτ_P} for real κ of either sign. The constant terms of 1+T and 1+S count as the monomial 0.
- *Exponentials.* A²/B ≥ c e^{τ_B−2τ_A}, so e^{−cA²/B} ≤ C min(1, e^{−n(τ_B−2τ_A)}). Sign and factor 2 are right. A factor e^{−a} is the case A = B = a.
- *Testing on lines.* m has no convexity, and none is needed. On each closed cone of the arrangement every τ is one fixed linear form, max(0, τ_B−2τ_A) is linear because the hyperplanes ⟨2β_A−β_B,x⟩ = 0 are included, and |x|₁ is linear. Since the coordinate hyperplanes are included, each cone is pointed and is the hull of its extreme rays. Each extreme ray lies on an intersection of n−1 independent hyperplanes. Both directions ±v of each line must be tested; the author's code was not available, so I cannot see that it does this, but §2 below does not depend on it.
- *Completeness.* All (n−1)-subsets of the normals therefore give a superset of the needed rays.
- *Integrability.* ∏αᵢ⁻¹min(αᵢ,1/αᵢ)^κ is integrable for κ > 0. For the four-variable terms e₅φ(e₅) = e₅/(1+e₅)² ≤ min(e₅,1/e₅).
- *Uniformity in d.* m(x) is affine in ρ at fixed x, so ρ = 19/10 and 21/10 suffice. N(d) ≠ 0 in the disc.

**Certificate: reproduced without arrangement and without rays** (`cert.py`, `cert_a.py`, `cert_b.py`). On each orthant with |x|₁ = 1 I minimize m exactly: polynomials with negative power enter by epigraph constraints, those with positive power and the B in the exponentials by branching over monomials, then one linear program per branch.

| | terms | κ, ρ = 1.9 | ρ = 2.0 | ρ = 2.1 |
|---|---|---|---|---|
| f2b and 𝒥⊗𝓕 | 168 (all) | 2/45 | 1/9 | 8/45 |
| f2a | 221 (all) | 3/35 | 1/7 | 4/25 |

- The minimizing directions and terms are those of the text. I did not sample: all terms are covered. For f2a, 0 ≤ y ≤ 1 reduces the 212 monomials to 20, and the mirror symmetry to 12, as the text says; the nine bounds (a)–(d) were run separately.
- The radius statements are right: κ = −1/18 at Re d = 3.5 and κ = 1/90 at Re d = 3.7 (f2b).
- The programs are in floating point. The exact values are recognized, not proved; the smallest margin is 0.044, far above the solver error.

**Pointwise test** of the explicit majorant with own code, 70 digits, complex d in the disc, half of the points along soft, UV and mixed directions: 12,000 points, no violation. Largest ratio 0.999999998 (f2a), 0.99999982 (f2b) [N].

## 3. Section 3

**Step 1, faces: hold** (`faces.py`, d symbolic):
- *A, B of f2a.* ∬e₄e₅t^{−p−3} = a₁^{1−p}Γ(p−1)/Γ(p+3), and C_A/N times this is 8(d−2)/d·a₁^{1−p}. With V♯ = 2(d−2)/d·a^{1−p}e^{−a} and 𝓕 = 4f r^p e^{−fy}h(y) this is V♯𝓕.
- *A of f2b, e^{−a} part.* Holds, with repair R4 on the wording.
- *A of f2b, e^{−e²w} part.* The mass lift identity holds. Ins equals the F′ numerator from Lean's one-insertion table `f1aV1pTarget`, and ∫½f²Z_Ins/N = 4 at d = 4.
- *D.* Outer and inner identities hold.
- *DA.* ∫e²T^{−p−2}/∫eT^{−p−1} = 2/(p+1), so (4 − (d+2)·2/(p+1)) = 0.
- *Boundary terms.* f³r^pe^{−fy}K, f²r^pe^{−fy}, e²w^{p+1}e^{−e²w}, e·w^pe^{−e²w}(…) vanish at both ends for a, b > 0.
- F₁,₁ = 𝒥 + V♯ + S₁ holds **pointwise** as an identity of numerators (from Lean's `f1aV0tTarget`, completed by the scaleless label), not only after integration.

**Step 2, sum: holds.** ∫R_u g^a = F₂,₂[f2a] − 2V♯F. ∫R_u g^b = F₂,₂[f2b] + V♯F − m₁F′ − S₁F. The sum minus j₁F is F₂,₂ − m₁F′ − F₁,₁F.
*Relabelling.* After steps 1 and 2 the products carry different labels: V♯(a₀)𝓕(a₁) and S₁(a₀)𝓕(a₁) remain, while 𝒥 sits on a₁. Since R_u = R(a₀)R(a₁) with the **same** R, each product integrates to the product of the regulated one-loop functions in either labelling. The claim is right on the model side. It is an identity of integrals, not of integrands.

**Step 3, Fubini: holds.** e^{−λ²a} − e^{−Λ²a} ≤ C a(1+a)⁻¹e^{−λ²a}. With this factor each monomial of X, A, D, DA, each Ins term and each one-loop factor (with e^{−e²w} and e^{−a} separately) is absolutely integrable at d = 4. My margins are 1/3 (f2a) and 1/2 (f2b and one-loop factors), the values of the text (`conv_own.py`). So the electron integrals may be done first and no cutoff η is needed. (I′) is not an input here.

**Regulated values** from the density, own lattice quadrature [N]:

| λ, Λ | ∫R_u g^a | ∫R_u g^b | j₁F | a₂ from density | a₂ from bare functions |
|---|---|---|---|---|---|
| 11/13, 40/13 | 0.176482367 | −0.780210236 | 0.483069856 | **−1.086797726** | −1.086797722 |
| 0.4, 6 | 1.054335361 | −2.376895470 | 2.123632228 | −3.446192337 | −3.446192355 |
| 0.1, 100 | 3.069879777 | −2.832882616 | 6.067472206 | −5.830475 | not formed |

- The last column is F₂,₂ − m₁F′ − F₁,₁F from un-subtracted integrals. The differences are within its lattice error.
- The TOT-M audit has −1.086797726 and −3.446192 at the first two points.

## 4. Sections 4.1 and 4.2

- **(I1)** holds. **(I2)** holds, since min(1,T) ≤ 2T/(1+T).
- **(I3)** holds. Upper bound: R ≥ R₀, because the omitted terms are ≥ 0. Lower bound: for z ∈ [0,1] and κ ∈ [0,½], |1−z−κ| ≤ 1−κ. Then R ≤ R₀ + a₁κ² + g(1−κ)², and θ ≥ 2gκ − tκ² with t = a₁+g. The two choices of κ give g²/t and g − t/4 ≥ g/2 (for g ≥ t/2); g ≤ t gives g/2 ≥ g²/(2t). 0 violations at 12,000 points.
- **(I4)** follows from (I3) and its mirror image.
- **Telescoping (a)–(d)** holds. The three identities for U−U₀, r₁₁−1/t, y₀−e₃/s are right. (a) is (I1) with x = U₀/U. (b) uses r₁₁ ≥ 1/t. (c) uses |h′| ≤ 1+|d−2| on [0,1]. (d) uses |θ−a₁| ≤ max(g,a₁) ≤ t and θ ≥ g²/(2t).
- **212 monomials: no subtraction needed.** G has 216 monomials. The four with r₁₁³ or r₀₀³ are exactly C_A r₁₁³h(y₀) and its mirror image, d symbolic. The other 212 have κ ≥ 3/35 on the whole d range.

## 5. Section 5

**What is really used.** From DR1 only the general part: §1 (mixed-face lemma; e^{−Φ} smooth in toric coordinates) and §3 (cut rays cancel in the sum over regions). The enumeration in DR1 §2 is for the ten **three-loop** families and says nothing about f2a and f2b. So the two-loop enumeration in step 4 of the text is essential. From the gap note: B.3, B.4, B.6, and also **B.5, which the text does not cite**.

**Do they apply?** Yes.
- DR1 §1 needs an open electron line, U and A with positive coefficients, and polynomial numerators; f2a and f2b satisfy this. §3 is independent of the graph.
- B.6 needs the density lifted to the parent, with order ≥ 1 on every one-line contraction. The lifts are (1,1,2,2,2) and (1,1,3,2), with the fifth index of f2b a pure numerator. The orders are 1, 1, 2, 2, 2 and 1, 1, 3 and (for e₄) no ray with τ_U = 0.

**Step 1: holds.** With min(aᵢ,1/aᵢ)⁵ all forest terms and one-loop factors converge for Re d = 3.6 and 4.4, with margins ≥ 2/5 (f2a) and 4/5 (f2b), as stated.

**R1 (step 2; wrong as worded).** "So the identity of section 3 holds on each region for these δ" is false for a single region Q with one photon in it. Step 1 of section 3 leaves V♯(a₀)𝓕(a₁) and S₁(a₀)𝓕(a₁), but 𝒥⊗𝓕 contributes them with a₀ and a₁ exchanged, and the regional factor ∏aᵢ^{δᵢ}1_{R_Q} is not symmetric.
*Repair.* On each region, before relabelling,

    ∫_{R_Q}A_d a^δ = I_Q[f2a+f2b] − I_Q[V♯(a₀)𝓕(a₁)] − I_Q[m₁(a₁)F′(a₀)] − I_Q[S₁(a₀)𝓕(a₁)] − I_Q[𝒥(a₁)𝓕(a₀)].

Continue each term to δ = 0, then sum over **all** Q. By B.5, Σ_Q I_{πQ}[πg](d,πδ) = Σ_Q I_Q[g](d,δ), so the labels may be exchanged in the sum at δ = 0. By B.4 each sum factorizes: Σ_Q = (Σ_{Q∩{0}})(Σ_{Q∩{1}}). Then 𝒥 + V♯ + S₁ = F₁,₁ gives step 5.

**R2 (step 3).** The one-loop factors on a **region** are not Γ-functions, only their sums over a < 1 and a > 1 are. What is needed is that each regional factor is regular at δ = 0.
*Repair.* The one-loop photon densities have these expansions, with n, k = 0, 1, 2, …:
- as a → 0: powers a^n and a^{1−p+n} (V♯, m₁, 𝒥) or a^n and a^{2−p+n} (S₁, 𝓕, F′);
- as a → ∞: V♯ decays exponentially; S₁ has a^{1−p−k/2}; 𝒥, 𝓕, m₁, F′ have a^{1/2−p−k/2} or smaller.

A pole of a regional factor at δ = 0 needs an exponent −1: p = 2+n, p = 3+n, p = 2−k/2 or p = 3/2−k/2. In 0 < |p−2| ≤ 1/10 there is none. Hence each regional factor is regular at δ = 0, for complex d as well.

**R3 (step 4; gap).** The text excludes only rays with τ_U = 0. A ray with τ_U ≠ 0 also gives a pole at δ = 0, namely at d − 4 = 2(o+k)/τ_U with integers o, k. To have none in 0 < |d−4| ≤ 1/5 one needs |τ_U| < 10 on all polar rays. The text does not say this.
*Repair.* I enumerated the fan of Newt(U)+Newt(F) independently (`poles.py`), normalized to τ_F = τ_U, plus the overall UV ray (1,…,1):

| | rays | max \|τ_U\| | rays with τ_U = 0 (order) | rays of order ≤ 0 (τ_U) | photon entries of both signs |
|---|---|---|---|---|---|
| f2b, (a₁,e₄,a₀,e₃) | 9 | 4 | three unit vectors: a₁ (1), a₀ (1), e₃ (3) | −(0,0,2,1) (−2); (1,1,0,0) (1) | none |
| f2a, (a₀,a₁,e₃,e₄,e₅) | 12 | 4 | five unit vectors (1,1,2,2,2) | (0,1,0,1,1), (1,0,1,1,0) (1 each) | none |

The normalized vectors are primitive, so o and k are integers. The next pole at δ = 0 is at |d−4| ≥ 2/4 = 1/2. So Σ_Q I_Q of each bare graph is regular at δ = 0 for 0 < |d−4| < 1/2, which covers 1/5. Here the order is the smallest order of a single monomial with d generic, so no cancellation is used. The author's counts 32 and 143 refer to the larger set of arrangement lines, which I did not reproduce.

**Step 6 and part 3, independent numerical test.** I took the bare graphs from the **Lean IBP reductions** (`f2aV0pMasters/Den`, `f2bV0pMasters/Den`), with masters T² and S_m00 as Γ-functions and S_mmm on shell from my own dispersion integral continued in d, and subtracted the letters in closed form (`dra.py`, `drb.py`):

| d | ∫g^a: IBP / density | ∫g^b: IBP / density | sum (IBP) | text | a₂(d) (IBP) |
|---|---|---|---|---|---|
| 3.9 | −2.6592566 / −2.6575(12) | 8.6423526 / 8.642371(13) | 5.9830959 | 5.983112 (density), 5.983096 (IBP) | −5.5010320 |
| 4.1 | 4.2250333 / 4.225058(20) | −2.0595966 / −2.05959650(3) | 2.1654367 | 2.165436, 2.165437 | −5.0144134 |

At d = 4 the density gives ∫g^b = 2.0000009(6) and ∫g^a = 1.49354(14). The f2b limit d → 4 of the IBP side is 2 as well (2.00004 at d = 3.999999, rounding). This confirms part 3, including B.6, on both sides of d = 4 for each graph separately. It also removes the text's caveat on shared labels as far as the integrals go: the scaleless labels do not enter the IBP side.

## 6. Section 2: tables and wording

**Missing file.** `a2_tables.txt` is not on `origin/set-e-study-scripts` nor in the folder. I rebuilt G, P_nm and Ins from the Lean targets, whose coefficients are polynomials in d, plus the scaleless labels. At d = 4 these labels equal `ctF2aV0Rem` and `ctF2bV0Rem`. For general d I took them from `residual/two_k.py`, `residual/dens.py` on that branch, an earlier fit of the same study. All printed general-d claims (C_A, c_nm, soft weights, degrees, faces) then hold as identities in d; a wrong completion would very likely break them. *Request:* put the tables and the programs on the branch.

**R4 (table in §3, row "A of f2b, terms with e^{−a}").** The K printed there already contains the inner constant 1/(p(p−1)). In full: after the e-integral the term is a₁^{1−p}e^{−a₁} times

    (f²/2N) r^p e^{−fy}[P₁₀ + 2P₁₁/(p+1) − 2(d−1)Ins]/(p(p−1)) = −(2(d−2)/d)𝓕 + ∂_f[f³r^pe^{−fy}K],   K = −2(d−2)r((d−2)y−2)/d.

This holds with d symbolic. Without the factor 1/(p(p−1)) on the left, K has to be replaced by −½(d−2)²r((d−2)y−2).

## 7. Not checked

- The formula a₂ = F₂,₂ − m₁F′ − F₁,₁F, and (F3) at two loops as a Lean link. The bare f2a value 1.6179976 agrees with the TOT-M audit, which used other traces.
- The two-loop traces at d ≠ 4 by an own trace. I used Lean's general-d targets, which Lean compares with traces at d = 4 only.
- The proofs of DR1 §1, §3 and B.6 beyond reading them and checking their hypotheses for f2a and f2b.
- The author's programs, their ray counts (1124, 2972, 32, 143), the control runs, the margins in the table "where each region is controlled", the regulated values below λ = 0.1.
- Exact rational certificates: mine are floating-point linear programs.
- Values of integrals at complex d (the majorant was tested there, the integrals were not).
- Sections 8–9 (Lean plan, line counts); j₂ and y₂.

## 8. Programs (`audit/`, Python of `QED-he6/venv`)

`tables.py` (tables, Gaussian average), `polyb.py` (P, Q, decomposition), `faces.py`, `faces2.py`, `cert.py`, `cert_a.py`, `cert_b.py` (certificate), `conv_own.py` (forest terms), `maj_own.py` (pointwise majorant), `poles.py` (fans), `gen.py`, `val.cpp`, `one.py` (values), `drb.py`, `dra.py` (DR side). Outputs: `cert_a.out`, `conv_own.out`, `dra_*.out`.
