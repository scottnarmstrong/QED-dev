<!-- The section on (I') was audited by the he6 session: AUDIT-IPRIME.md, 287a4b6 on he6-scheme-notes. Propositions A and B hold after six repairs written out there. -->
<!-- Written 2026-12-24. Read against the Lean statements by the orchestrator; the section on (I') has had no second reader. Programs: set-e-study-scripts, folder totm. -->
# Inputs (i), (ii) of TOT-M, and (I′) for bare functions and UV block constants

Sources: `origin/he6` 26371fc, `origin/he6-scheme-notes` 2e2cf01 (ASSEMBLY.md section 2). No Lean build was run and axioms were not checked: [L] means "statement read in the source".

Marks: [P] proved here by hand; [CA] exact computer algebra; [L] Lean theorem; [N] numerical; [O] open.

**Standing hypotheses: m > 0, e ≠ 0, 0 < m_γ < Λ, m_γ < 2m, d = 4.** Write x = e²/(16π²), λ = m_γ/m, Λ̂ = Λ/m.

## 0. Conventions

Lean's metric is mostly plus, {γ,γ} = −2g, so p̸² = −p² and p̸ = −m on shell. Set S(k) = (k̸ + m)⁻¹ = (m − k̸)/(k² + m²).

| object | factor |
|---|---|
| electron line | (1/i) S |
| `gauge`, `gaugeCt` | i e γ, i δ₁ e γ |
| `fermionCt` | −i(δ₂ k̸ + δm m) |

`Q := ctParamsLevel P Φ D n` has δᵢ = e^{2(n+1)} D.dᵢ(openLine, n) and m = Φ.mass openLine. Put μ = δm − δ₂.

**Definition (bare functions).** F_{2,n}(h), F_{1,n}(h) and Σ_n(h) are the sums over the n-photon open-line graphs without closed loop. The external electron has mass m, the internal lines have mass m(1+h), and each photon has the Pauli–Villars factor. F_{2,n} is the Pauli form factor at zero transfer and F_{1,n} the charge form factor at zero transfer. The vertex is i e(γ F₁ + …), with x^n taken out. No argument means h = 0. The study's parametric densities for these functions are a further step; they are not used here.

**Lemma 0 (insertions) [P].** One `fermionCt` on a line replaces (1/i)S by −δ₂·(1/i)S + μ·∂_h[(1/i)S], where S is taken at mass m(1+h) and h = 0 after differentiation. Two unit mass insertions (δ₂ = 0, δm = 1) on one line give ½∂_h²[(1/i)S].

*Proof.* δ₂k̸ + δm m = δ₂(k̸+m) + μm.
- First term: (1/i)S·(−iδ₂)(k̸+m)·(1/i)S = iδ₂S = −δ₂(1/i)S.
- Second term: (1/i)S·(−iμm)·(1/i)S = iμm S², and ∂_h(1/i)S = (1/i)(−m S²) = i m S².
- Twice: (1/i)³(−im)²S³ = −i m² S³, and ½∂_h²(1/i)S = ½(1/i)·2m²S³ = −i m² S³. ∎

## 1. Input (i)

**Theorem (i).** For each skeleton s (s = 0 is f2a, crossed; s = 1 is f2b, rainbow):

    m⁴ onePv(1,0,0) = i e x F_{2,1}      m⁴ onePv(0,1,0) = i e x ∂_h F_{2,1}      m⁴ onePv(0,0,1) = i e x ½∂_h² F_{2,1}
    m⁸ twoPv_s(1,0) = i e x² F_{2,2}^s   m⁸ twoPv_s(0,1) = i e x² ∂_h F_{2,2}^s

### 1.1 Lean theorems used [L]

All are in namespace `QED.ChainProof.SetECtProj`, with these hypotheses and no others:

`(P : Params) [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (hM : 0 < Φ.mass Φ.openLine) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (e : ℝ)`

In particular **D is arbitrary**: no on-shell condition is assumed. Each theorem has the form

    Tendsto (CovFamily.pauliAtCanonical (EntryLim fun ε p' p μ => ∑ graphs, valE P Φ D graph n ε p' p μ) e Q.m) (𝓝[>] 0) (𝓝 (e⁻¹ * V)).

| theorem | file:line | graphs, level n | V |
|---|---|---|---|
| `tendsto_twoG s` | QED/ChainProof/SetECtProjTwoPv.lean:459 | ∑ⱼ∑ᵥ `seTwoG s j v`, 15 graphs, n=0 | Q.m⁸ · twoPv Q s ![5δ₁, 0] |
| `tendsto_twoF s` | same:472 | ∑ⱼ∑ₗ `seTwoF s j l`, 12 graphs, n=0 | Q.m⁸ · twoPv Q s ![−4δ₂, δm−δ₂] |
| `tendsto_levelOneG` | QED/ChainProof/SetECtProjOnePv.lean:351 | ∑ᵥ `oneG v`, 3 graphs, n=1 | Q.m⁴ · onePv Q ![3δ₁, 0, 0] |
| `tendsto_levelOneF` | same:338 | ∑ₗ `oneF l`, 2 graphs, n=1 | Q.m⁴ · onePv Q ![−2δ₂, δm−δ₂, 0] |
| `tendsto_oneFF` | same:297 | ∑ᵣ `seOneFF r`, 3 graphs, n=0 | Q.m⁴ · onePv Q ![3δ₂², −3δ₂(δm−δ₂), (δm−δ₂)²] |

Here δᵢ = Q.δᵢ at level n. `valE … C n` is the graded value `clsVal` of the contraction C with all its counterterms at level n (SetECtProjSum.lean). `onePv`, `twoPv` depend only on (Q.e, Q.m, Q.mγ, Q.Λ), not on Q.δᵢ (they enter through `oneS`, `oneP`, `twoS`, `twoP`). The `e` of the projection is a free real; take e = P.e.

### 1.2 Proof

**Step 1. The δ's take any values [P].** Since P.e ≠ 0 and D is arbitrary, D.dᵢ := cᵢ/e^{2(n+1)} gives Q.δᵢ = cᵢ for any real cᵢ. This is where e ≠ 0 enters.

**Step 2. Bare values.**
- *Two loops.* Take δ₁ = 1/5, δ₂ = δm = 0 in `tendsto_twoG`; then V = m⁸twoPv_s(1,0). A graph with one `gaugeCt` in place of a `gauge` vertex is δ₁ times the graph with the `gauge` vertex, because i δ₁ e γ = δ₁·(i e γ) [P]. Lean has this too: `toGK_seTwoG`, `cv₂_toGK` (SetEFixedCt.lean), and for the integrands `seCtTwoG_eq` (SetECtNumAlg.lean:259) [L]. Each skeleton graph (s, j) has 5 vertices, so the sum is ∑ⱼ 5·(1/5)·bare(s, j), the bare sum of the skeleton.
- *One loop.* Take δ₁ = 1/3 at level 1 in `tendsto_levelOneG`. The three graphs add up to the bare one-loop vertex, and V = m⁴onePv(1,0,0). Integrand form in Lean: `seCtOneG_eq` [L].

No linearity of `onePv` or `twoPv` in the coefficients is needed.

**Step 3. Insertions.** Take δ₂ = 0, δm = 1.
- `tendsto_twoF`: V = m⁸twoPv_s(0,1). The graphs are the bare graphs with one unit insertion on each of the four lines in turn.
- `tendsto_levelOneF`: V = m⁴onePv(0,1,0), one insertion on each of the two lines.
- `tendsto_oneFF`: V = m⁴onePv(0,0,1), the three words (2,0), (1,1), (0,2).

By Lemma 0 and the product rule the integrands are ∂_h, ∂_h and ½∂_h² of the bare integrand. For the last: ½∂_h²(AB) = ½A″B + A′B′ + ½AB″ [P].

**Step 4. ∂_h under the integral [P].** By Proposition A(c) in section 3, the integrand on the shifted contour, its ∂_h, its ∂_h² and the transfer derivative used by the projector are dominated by one integrable function for |h| ≤ h₀. So the derivatives come out of the integral.

The value `V` is that contour integral: `PauliValue.contour`, `ContourValue.eq_pvL`, `integral_eq_pvL` (SetECtProjParam.lean:591), with `eq_pvL_one`, `eq_pvL_two` [L].

**Step 5. Factor [P].** The projection of a graph sum with vertex i e(γF₁ + (Pauli structure)·F₂)·xⁿ and external factor e⁻¹ has limit i xⁿ F_{2,n}. So e⁻¹V = i xⁿ F, that is V = i e xⁿ F. Independent count from Lean's `oneP`, `twoP`:

- one loop: e³/((2π)⁴m²)·(Λ²−m_γ²)/m⁴, times m⁴, times π² from the momentum measure: e³π²/(2π)⁴ = e·e²/(16π²) = e x;
- two loops: −i e⁵/((2π)⁸m⁴)·((Λ²−m_γ²)/m⁴)², times m⁸, times π⁴: e⁵π⁴/(2π)⁸ = e x². The factors (Λ²−m_γ²)/m² are the numerators of the Pauli–Villars differences. The factor `I^L` of `integral_eq_pvL` gives i at one loop and i²·(−i) = i at two. ∎

**Status of (i): proved on paper from [L] and [P].** Section 1.3 is a second, independent check. The proof does not depend on it.

### 1.3 The integrand identities are exact [CA]

Script `exact.py`, outputs `ex1.out`–`ex4.out`. Claim, as an identity of rational functions of (k₁², k₂², k₁·k₂, p·k₁, p·k₂):

    (own Pauli projection of the bare graphs with n unit insertions) = (photon factors) · (Lean target n)/48     (one loop: with a minus sign)

The one-loop sign is the metric sign of the single photon propagator (my engine is mostly minus). It is already in the prefactor of `oneP`.

*Step A: numerators.* For each set of denominator powers, my numerator N(k₁,k₂) comes from explicit 4×4 matrices.
- N is invariant under simultaneous rotations of the spatial momenta, so it is fixed by its values on the frame k₁ = (a,b,0,0), k₂ = (c,d,e,0) [P].
- On the frame, N is a polynomial of total degree ≤ D, with D the number of propagators in the word. The lattice {X ∈ ℕ⁵ : |X| ≤ D} has C(D+5,5) points and determines such a polynomial uniquely.
- A candidate in the five invariants is compared with N at **every** lattice point by integer equality. A floating-point fit only proposes the candidate; it plays no part in the proof.
- The matrix arithmetic is exact: all entries are dyadic with a common denominator, and an a-priori bound (at most 2⁴⁶ < 2⁵³) is asserted.
- Equality on the frame gives equality for all real momenta, hence for complex ones.

*Step B.* Multiply by all denominators and subtract in ℚ[k₁², k₂², k₁·k₂, p·k₁, p·k₂] (sympy). The two-loop Lean lists, including the `Rem` lists, are parsed from the Lean source. The one-loop polynomials are typed in from it.

| graph | insertions | lattice points per numerator | terms after clearing | difference |
|---|---|---|---|---|
| one loop | 0 | 6, 10 | 7 | 0 |
| one loop | 1 | 10, 15 | 5 | 0 |
| one loop | 2 | 15, 21 | 10 | 0 |
| f2a | 0 | 126, 252 | 509 | 0 |
| f2a | 1 | 252, 462 | 1441 | 0 |
| f2b | 0 | 126, 252 | 168 | 0 |
| f2b | 1 | 252, 462 | 343 | 0 |

Control: changing one coefficient makes the difference nonzero in every row.

So the earlier floating-point comparison is replaced by exact identities. **No integrand identity used for (i) stays numerical.** Lean also proves its own version, 48·(trace) = ±target: `seCtTwoU_zero`, `seCtTwoU_one`, `seCtOneU_zero`, `_one`, `_two` in QED/ThreeLoopE/SetECtNum.lean [L].

*Not covered.* For F_{1,2} and Σ₂ I compared nothing with Lean: this chain states `IsShellZero` and `IsChargeZero` on contraction values, not on an explicit integrand. (ii) needs no such integrand. Two insertions at two loops do not occur in TOT-M.

## 2. Input (ii)

**Theorem (ii).** Let D be `IsRenormalizedThrough … 2` and x an `IsInnerSplit`, with the hypotheses of `total_ward`: e ≠ 0, m < M₁, M₂, both Pauli–Villars conditions, 0 < m_γ < 2m, 0 < Λ. Let δ(x) and δm(x) be the sums of level 0 and the level-1 totals of the split, without the vacuum-polarization share. Then modulo x³, with h := (1+δm)/(1+δ) − 1:

    h = Π̂(−1; h)   (pole),     (1+δ)(1 − Π̂′(−1; h)) = 1   (residue),     (1+δ)(1 + F̂₁(x; h)) = 1   (charge).

### 2.1 Definitions [L] (QED/ChainProof/SetESplit.lean)

- `IsShellZero M G`: G ε p → A(p²)p̸ + B(p²)M, and the scalar function f(z) = A(−z²)z + B(−z²)M satisfies **f(−M) = 0 and f′(−M) = 0**.
- `IsChargeZero M V`: for on-shell p with p⁰ > 0 and spinors p̸u = −Mu, wp̸ = −Mw, the sandwich w V(ε,p,μ) u → 0 at p′ = p.
- `innerSE s` = (1/i)·(X + C1 + C2) for s = 0, and (1/i)·(R + F) for s = 1. C1, C2 carry a level-0 `gaugeCt`, F a level-0 `fermionCt`.
- `innerVtx s j` = (1/i)·(two-loop vertex graph + its level-0 graph `innerCt s j`). The table is (0,0) d1At3, (0,1) none, (0,2) d1At1, (1,0) d2Out, (1,1) d1At2, (1,2) d2In. So every one of the three `gaugeCt` and two `fermionCt` graphs occurs once.
- `IsInnerSplit`: `innerSE s − (e⁴d₂ˢp̸ + e⁴dmˢ m)` is shell-zero for each s, and `innerVtx s j + e⁵d₁ˢʲγ` is charge-zero for each (s, j).

What the renormalization hypothesis supplies [L]:
- order 1: `level_zero` (SetECtTotalWard.lean:67), e²d₁ = e²d₂ = onShellδ₂ and e²dm = onShellδm;
- order 2: the split adds up to D's level 1 minus the vacuum-polarization share, `total_eq_noLoopRemainder` (SetESplitMain.lean:154);
- existence and uniqueness of the split: `existsUnique_isInnerSplit` (SetESplitLimit.lean:272);
- δ₁ = δ₂ for the level-1 totals: `total_ward` (:83).

### 2.2 Proof

**Step 1. Sign of the self-energy [P].** Let iΠ be the amputated sum of graphs, so Π = (1/i)(graphs), which is Lean's `innerSE` normalization. The geometric series of (1/i)S·iΠ·(1/i)S = (1/i)SΠS gives the full inverse propagator p̸ + m − Π. A `fermionCt` contributes −(δ₂p̸ + δm m) to Π. In units m = 1, with p̸ replaced by z:

    Γ(z) = z + 1 − Π_loops(z) + δ₂z + δm.

`IsShellZero` of Π_loops − (δ₂z + δm) says Γ(−1) = 0 and Γ′(−1) = 1. (With the study's mostly-minus Σ: Σ = −Π.)

**Step 2. Counting [P].** With δ₁ = δ₂ = δ, a line with all its insertions is the inverse of (1+δ)k̸ + (1+δm) = (1+δ)(k̸ + 1 + h).
- n-loop self-energy: 2n vertices, 2n−1 lines, so Π_loops = (1+δ)Π̂(z; h).
- n-loop vertex: 2n+1 vertices, 2n lines, so the factor is (1+δ).

Hence Γ(z) = (1+δ)[z + 1 + h − Π̂(z; h)], and the vertex at zero transfer between on-shell spinors is (1+δ)(1+F̂₁(x;h))γ. The Pauli structure vanishes at zero transfer. Then Γ(−1) = 0 is the pole condition, Γ′(−1) = 1 the residue condition and `IsChargeZero` the charge condition.

**Step 3. The x¹ coefficient [P].** Write Π̂ = xπ₁(z;h) + x²π₂(z;h). At z = −1, h = 0 put π₁, π₁′, ∂_hπ₁ and so on; and δ = xz₁ + x²z₂, h = xh₁ + x²h₂. Then

    h₁ = π₁,     z₁ = π₁′,     z₁ = −F_{1,1}.

These are the three conditions of `level_zero`.

**Step 4. The x² coefficient [P], [CA].** By Lemma 0 the insertions in the summed classes are, at level 0 (δ₁ = δ₂ = xz₁, μ = xh₁):

- C1 + C2 = 2z₁π₁ and F = −z₁π₁ + h₁∂_hπ₁.

Adding the shell-zero conditions over s:

    (δm′ − δ′)/x² = π₂ + z₁h₁ + h₁∂_hπ₁ = h₂ + z₁h₁,        δ′/x² = π₂′ + z₁² + h₁∂_hπ₁′ = z₂,

with h₂ = π₂ + h₁∂_hπ₁. Adding the six charge conditions, where three `gaugeCt` give 3z₁F_{1,1} and two `fermionCt` give −2z₁F_{1,1} + h₁∂_hF_{1,1}:

    δ₁′/x² = −(F_{1,2} + z₁F_{1,1} + h₁∂_hF_{1,1}) = F_{1,1}² − F_{1,2} − h₁∂_hF_{1,1}.

These are the x² coefficients of the three conditions of the theorem. The first uses 1+δm = (1+δ)(1+h), so the x² part of δm − δ is h₂ + z₁h₁. Script `counting.py` solves the three conditions as power series and finds difference 0 in each case; it also gives the x³ expansion of TOT-M, with a failing control. ∎

**No circularity.** Only coefficients through x² are used. The split reads only level 0 of D. δ₁ = δ₂ is imported from Lean and not assumed.

**Status of (ii): proved on paper** given the [L] facts of 2.1. The explicit formulas for z₂ and h₂ are not Lean theorems.

## 3. (I′): the cut-off limit on the model side

w_η(a) = ∏ᵢ 1[aᵢ > η]·reg(aᵢ), reg(a) = e^{−λ²a} − e^{−Λ̂²a} ≥ 0. (I′) for a function says: its cut-off integral, electron parameters integrated first, tends to the function as η → 0.

### Proposition A (bare functions) [P]

Let 0 < λ < Λ̂ < ∞, d = 4, n ≥ 1, and let G be an n-photon one-particle-irreducible open-line graph without closed loop: vertex at zero transfer, or self-energy at p² = −1. Shift every k_i⁰ to σ + i k_i⁴ with 0 < σ < min(λ, 2/n).

(a) The integrand, with a Schwinger parameter for each electron and each photon, is absolutely integrable **jointly** in momenta and parameters.
(b) Hence Fubini holds in any order, electrons first included, and the cut-off integral tends to the full one as η → 0. This is (I′) for F_{1,n}, F_{2,n}, Σ_n.
(c) The same holds for any number of mass insertions, for derivatives in the transfer or in p, and uniformly for |h| ≤ h₀ with h₀ small.

*Proof.*

1. *Electrons.* Route p along the electron line. A line under c ≥ 1 open photons has momentum p − ℓ, ℓ the sum of these c momenta, and

       Re D = 1 − (1 − cσ)² + |ℓ|² ≥ δ₀ + |ℓ|²,   δ₀ = min_c cσ(2 − cσ) > 0,     Im D = ±2(1 − cσ)ℓ⁴,

   |ℓ| being the Euclidean norm. So |D| ≤ C·Re D. The parameter integral of the modulus is 1/Re D, the numerator is ≤ C(1+|ℓ|), and a line contributes at most C(1+|ℓ|)⁻¹ ≤ C.
2. *Photons.* Re k² = |k|² − σ², and

       ∫₀^∞ reg(a)e^{−a(|k|²−σ²)}da = 1/(|k|²+λ²−σ²) − 1/(|k|²+Λ̂²−σ²) ≤ C(1+|k|)⁻⁴.

3. *Order of integration.* Number the photons by their left end. Let e_i be the line just after the left end of photon i. These n lines are distinct, and ℓ(e_i) = k_i + (a sum of k_j with j < i). Bound all other lines by C. Integrate k_n first, then k_{n−1}, down to k₁. Each step is, by Hölder,

       sup_w ∫(1+|k|)⁻⁴(1+|k+w|)⁻¹d⁴k ≤ ‖(1+|k|)⁻⁴‖_{5/4}·‖(1+|k|)⁻¹‖₅ < ∞,

   since both norms are integrals of (1+|k|)⁻⁵ over ℝ⁴. This proves (a).
4. *(b)* 0 ≤ w_η ≤ w₀ and w_η → w₀ pointwise; dominated convergence.
5. *(c)* An insertion or a derivative replaces a line S by a product of at least two lines S with bounded matrices between them; these obey the same bounds. For mass 1+h, Re D ≥ (1+h)² − (1−cσ)² + |ℓ|² ≥ δ₀/2 + |ℓ|² for small h. ∎

*Remarks.*
- The shift is the one in Lean's `Shift`/`Gap` conditions, and `integral_eq_pvL` identifies the contour integral with the Feynman-parameter value [L] for the F₂ classes of section 1. For F₁, Σ and n = 3 that identification is the usual contour rotation, not a Lean statement.
- Merging lines of equal momentum into one parameter with weight α^{ν−1} keeps absolute integrability: the merged modulus is at most the sum of the unmerged ones. That the *merged numerator* is the study's density is (N). For F_{2,1} and F_{2,2}, the momentum-space numerators are the [CA] identities of 1.3.

### Proposition B (UV block constants) [P, given Proposition I(c) for what the constants are]

In a UV block the electrons are massless, the external momenta are 0, and each photon carries e^{−a}. It holds one loop with two electron denominators, or two loops with four, where a derivative or mass insertion counts as an extra denominator. These integrals are absolutely convergent jointly in momenta and parameters for 0 ≤ λ < Λ̂ < ∞, so (I′) holds for V♯, W♯, Q♯ at one and two loops.

*Proof.* The damped photon gives 1/(ℓ²+1+λ²) − 1/(ℓ²+1+Λ̂²) ≤ C(1+|ℓ|)⁻⁴ and an electron gives C|ℓ|⁻¹ (numerator |ℓ| over ℓ²; a mass insertion gives |ℓ|⁻¹ more).
- *One loop:* ∫(1+|ℓ|)⁻⁴|ℓ|⁻²d⁴ℓ < ∞.
- *Two loops:* the bound is ∏ᵢ(1+|ℓᵢ|)⁻⁴ ∏ⱼ|Lⱼ|^{−cⱼ} with L₁ = ℓ₁, L₂ = ℓ₂, L₃ = ℓ₁+ℓ₂, Σcⱼ = 4 and 0 ≤ cⱼ ≤ 3, because no momentum runs through all four lines of an irreducible block. The vertices of this polytope are the permutations of (3,1,0), so weighted AM–GM reduces to |L_a|⁻³|L_b|⁻¹ with a ≠ b.
  - If {a,b} = {1,2} the integral factorizes, and ∫(1+|ℓ|)⁻⁴|ℓ|^{−c} < ∞ for c = 1, 3.
  - Otherwise one of L_a, L_b is L₃ and the other is some ℓᵢ. Integrate the remaining ℓ first: sup_w ∫(1+|ℓ|)⁻⁴|ℓ+w|^{−c}d⁴ℓ < ∞ for c = 1, 3. Then ℓᵢ as in the first case. ∎

A nested constant is a product of such constants, by Proposition I(c). The on-shell mass row (D2) contains the one-loop on-shell self-energy with undamped photon, which is Proposition A with n = 1 and needs λ > 0.

### What follows, and what still needs (FAM)

| statement at d = 4, fixed 0 < λ < Λ̂ < ∞ | status |
|---|---|
| (I′) for F_{1,n}, F_{2,n}, Σ_n, their insertions and derivatives | **[P]**, Proposition A |
| (I′) for V♯, W♯, Q♯, one and two loops | **[P]** given Proposition I(c), Proposition B |
| (I′) termwise for bare terms and terms with only UV letters | [P] given Proposition I(a),(c) and (N): each is a constant of B times a function of A |
| f3a, f3c, f3d, f3f (no soft letter): ∫J_f converges absolutely at fixed (λ,Λ) and equals the cut-off limit | [P] given the same; **(FAM) not needed** |
| soft terms of f3b, e, g, h, i, j, and S₁, S₂, as η → 0 | [O]: not proved here |
| lim_η Σ_f∫w_ηJ_f exists | [P] **if** S₁ and S₂ converge as η → 0 (Lemma R_η: E_η = 0) |
| for those six families, the limit equals the absolutely convergent ∫J_f, family by family | **needs (FAM)** or a proof that each soft term converges |
| λ → 0, Λ → ∞, d near 4 (and joint limits) | **needs (FAM)** or its uniform versions; the constants above are not uniform |

For S₁ I expect convergence: by scaling its density is const/a, and ∫reg(a)da/a = ln(Λ̂²/λ²). For S₂ I have not checked the density.

## 4. Status

| item | status |
|---|---|
| (i), five identities with factor i e xⁿ | proved: [L] + [P]; second check [CA] |
| integrand identities, 0–2 insertions at one loop, 0–1 at two | exact [CA]; also [L] |
| (ii) | proved: [L] + [P], algebra [CA] |
| (iii) | [L] `total_ward` |
| (I′), bare functions | [P] |
| (I′), UV block constants | [P] given Proposition I(c) |
| (I′), soft terms | [O] |

**TOT-M therefore holds on paper with no numerical input**, for e ≠ 0, m > 0, 0 < m_γ < Λ, m_γ < 2m. TOT-M itself does not use (I′).

Limits of this file: no Lean build; axioms not checked; the statement that the study's parametric densities equal these functions, (N), is outside it. The proofs of sections 2 and 3 have had no second reader.
