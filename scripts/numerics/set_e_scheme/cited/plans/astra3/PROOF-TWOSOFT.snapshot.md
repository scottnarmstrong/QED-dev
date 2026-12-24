# Two soft photons, one mass insertion, and Lemma F for two soft photons: written proof

schemeB, 2026-12-24. Offline, no Lean, no commit. Companion of `PROOF-SOFT.md` (left unchanged; its corrections are in `CORRECTIONS-SOFT.md`).
Marks as there: **[P]** proved here, **[X]** exact computation mod p, **[N]** numerical, **[I]** proved in another file, **[A]** argued. "ROUTE-A" = `plans/scheme/ROUTE.md`.

## 0. Result

| input of `PROOF-SOFT.md` that was computation only | now |
|---|---|
| no-face fact (ii), soft photon over one mass insertion | **[P]**, Lemma M (section 2) |
| P-d1, two-soft group | **[P]**, Theorem 2 (section 3); every value of the run agrees |
| P-d3, D-nested terms | **[P]**, Corollary 3 (section 4): it is the C-expansion of P-d1 |
| Lemma F for two soft photons | **[P]** at fixed hard photon parameters, Lemma F2 (section 5) |
| projector property (H3) | **[P]**, three traces (section 1) |

No finite computation is left in these items, so no Lean certificate is needed for them; section 6 says what a formal proof would contain instead.
**E = 0 then rests on:** (H1), (H2), (H4), ROUTE-A Lemma 1 (V♯ = W♯) and Proposition I [I, the latter given its input (N)], and Theorem O of `PROOF-SOFT.md` with corrections 1 and 2.
Not covered: bounds uniform in the *hard* photon parameters, which (FAM) needs.

## 1. Conventions and the projector

Symmetric frame: p_in = p − q/2, p_out = p + q/2, p·q = 0, p² = 1, first order in q. H_in = p̸_in + 1, H_out = p̸_out + 1. S(r) = (r̸+1)/D_r, D_r = r² − 1. On a soft line r = p_in − K or p_out − K,
where K is the sum of the open soft momenta. At q = 0 I write D_K = K² − 2p·K. Always modulo H_out on the left and H_in on the right:

    γ_ν(p̸_in − K̸ + 1) next to H_in:   (p̸_in − K̸ + 1)γ_ν ≡ 2p_in,ν − K̸γ_ν,       γ^ν side:   γ^ν(p̸_out − K̸ + 1) ≡ 2p_out^ν − γ^νK̸.      (1)

**Lemma P (projector) [P].** P₂ is the projector of `trace2b.py` / `lower.py`: −(d−1)² tr(Hγ_μH V) minus the transverse q-derivative of tr(H_in[γ_μ,γ_a]H_out V)
(with the factors of the code). It depends only on H_out V H_in to first order in q. On the covariant amplitudes it gives

    P₂[γ^μ] = 0,    P₂[q^μ] = 0,    P₂[p^μ] = −8(d−1)(d−2),

and so it is a fixed multiple of F₂ on γ^μF₁ + iσ^{μν}q_νF₂/2 + q^μF₃ (Gordon: 2p^μ ≡ 2γ^μ − iσ^{μν}q_ν).
*Proof.* γ^μ: Hγ^μH = 2p^μH gives −(d−1)²·8. In the derivative of H, the spatial sum has tr([γ^μ,γ_a]γ^aγ_μ) = 4d(d−1) + 4(d−2)(d−1) = 8(d−1)², and the mirrored term gives −8(d−1)²; with the factor ½ they add up to
+8(d−1)². q^μ: the derivative puts μ = a in the commutator, [γ_a, γ^a] = 0. p^μ: the same kind of trace; symbolic in d in `soft/proj_chk.out`. ∎

**Scalars.** After the soft integration at fixed soft photon parameters, a scalar factor is a function of invariants, so it is s(0) + O(q²); a vector ∫K^α(…) is
A p^α + B q^α. So a scalar times γ^μ has no F₂. This is the only use of the soft integration, and it uses rotation covariance only, no integration by parts.

## 2. Lemma M: one mass insertion

**Lemma M [P].** The soft photon over the tree with one unit insertion on a soft line has no F₂ face at ω ≤ 0. This holds for the insertion on the incoming side and on the outgoing side separately.

*Proof.* Let r = p_in − k, D = D_r. From (r̸+1)² = 2(r̸+1) + D,

    S(r)·1·S(r) = (2/D)·S(r) + 1/D.                                                                                     (2)

Insertion on the incoming side: the graph is (2/D)·(tree integrand) + (contact term).
*(a) Tree part.* By (1) the tree numerator is
4p_in·p_out γ^μ − 2p̸_in k̸γ^μ − 2γ^μk̸p̸_out + γ^νk̸γ^μk̸γ_ν. The factor in front is 2/(k²D²D_out), two orders more singular than ω = 2 − 1. So the first term has ω = −1, the linear terms ω = 0, the last ω = 1 (drop).
The first is a scalar times γ^μ: no F₂. In the linear terms put k^α → r₁p^α + Bq^α with r₁ = p·k. Modulo the outer projectors and O(q²),

    p̸_in p̸_in γ^μ = γ^μ,     p̸_in p̸_out γ^μ ≡ 3γ^μ − 2p_in^μ,

the second because p̸_in p̸_out = 2p_in·p_out − p̸_out p̸_in, H_out p̸_out = H_out, and p̸_inγ^μ ≡ 2p_in^μ − γ^μ. As p = ½(p_in + p_out): p̸_in p̸γ^μ ≡ 2γ^μ − p_in^μ, and in the same way γ^μp̸p̸_out ≡ 2γ^μ − p_out^μ.
So the linear terms give −2r₁(4γ^μ − 2p^μ), that is **+4r₁ p^μ** plus γ^μ. For k = q: p̸_in q̸γ^μ + γ^μq̸p̸_out ≡ (2γ^μ − 2p_in^μ) + (−2γ^μ + 2p_out^μ) = 2q^μ: no F₂.
The p^μ part of (a) is therefore (2/(k²D³))·4r₁.
*(b) Contact part.* At k = 0 it is γ^νS_outγ^μγ_ν/(k²D) → 2γ^μp̸_out/(k²D²) ≡ 2(2p_out^μ − γ^μ)/(k²D²), so its p^μ part is **4/(k²D²)**, with ω = 0. (The mirrored insertion gives 2p̸_inγ^μ ≡ 2(2p_in^μ − γ^μ): the same.)
*(c) Sum.* The coefficient of p^μ is

    8 p·k/(k²D³) + 4/(k²D²) = 4(2p·k + D)/(k²D³) = 4k²/(k²D³) = 4/D³,       of order ω = 4 − 3 = 1.

So nothing is left at ω ≤ 0. ∎

*Checks.* (i) It agrees with the raw zero of `ij_full_31.out`. (ii) The same calculation in the frame (p, p+q) gives for the q^μ structure F₃ = −96/(d−1)·D⁻⁴ − 8(d−4)/(d−1)·(k²)⁻¹D⁻², and F₁ = 16(k²)⁻¹D⁻³ at ω = −1:
these are the values the auditor computed with his own code (`softaudit/AUDIT.md`, addendum 3). (iii) The interim result in `plans/astra3/RESULT.md` contains a proof by the same mechanism, found independently.
(iv) **Two** insertions: (2) applied twice leaves F₂ terms at ω = −1, as computed (3 raw coefficients). This is the μ²V12 term.

**Consequence: F′ is one integrable density.** One insertion on the one-loop vertex, integrated over the electron parameters at fixed photon parameter a (d = 4, units α/2π):

    F′ = ∫₀^∞ da R_u(a) g(a),      g(a) = ∫₀^∞ dB (4aB/s³)(1 − B²/s) e^{−B²/s},   s = a + B.

g is bounded at 0. As a → ∞ the leading coefficient is 4a⁻¹(½ − ½) = 0, and g = O(a^{−3/2}). [N, `soft/fprime_density.out`]: a^{3/2}g → 1.33, ∫g = 2.0000 at λ = 0, and 1.633714, 1.954821, 1.995316 at λ = 0.1, 0.01, 0.001,
equal to V11 of `v12_check.out`. So F′ is admissible in the sense of ROUTE section 2 **after** the electron integration. In Feynman parameters, with the overall scale integrated first, the λ = 0 integrand is identically 0 while the limit is 2
(ROUTE-A section 6 notes the same with value 4 in units α/4π). There is no contradiction: the joint integral over (a, B) is not absolutely convergent at λ = 0, and only the order "electrons first" has an integrable density.

## 3. Theorem 2: n soft photons

**Setting.** n soft photons with k_i ~ ρ jointly, and hard photons at fixed parameters. The vertex graph is one-particle irreducible. *Blocks* are the connected unions of hard spans on the electron line. The *skeleton* is the order of the 2n soft vertices and μ after
deleting the hard photons.

**Lemma S (skeletons) [P].** (a) If the skeleton is irreducible, every segment between two of its 2n+1 vertices is a soft line, so there are 2n of them. (b) If a block contains m of the 2n+1 skeleton vertices, m ≥ 1, it hides m − 1 soft lines. (c) If the
skeleton is reducible and every block contains at most one skeleton vertex, the graph is reducible.
*Proof.* (a) A segment with no open photon would be a cut. (b) The m vertices are consecutive on the skeleton. (c) A cut segment of the skeleton has no open soft photon. No block contains the two vertices next to it, so some part of the segment lies outside all blocks and is a cut
of the graph. ∎

**Counting.** Measure and photon propagators give ρ^{4n−2n}, so ω = 2n − (soft poles) + (powers of k in numerators). After the rows, a self-energy block on a soft line joins two poles into one (Lemma R). So for an irreducible skeleton ω ≥ Σ_blocks max(m − 1, 0) ≥ 0.
For a reducible skeleton some block has m ≥ 2, and there are at most 2n − 1 soft poles: the cut segment is not soft, and it is hidden or absent. So ω ≥ 1. At ω = 0: the skeleton is irreducible, every block has m ≤ 1, all numerators and all blocks are taken at k = 0, and no
pole-free remainder of Lemma R is used.

**Values at ω = 0.** Between two consecutive nodes stands H_in or H_out. So (Lemmas E, R, W of `PROOF-SOFT.md`)

| node | value |
|---|---|
| bare soft vertex | 2p_ν |
| soft vertex inside a block X | −κ_X·2p_ν |
| self-energy block on a soft line | +κ_X (the line keeps one pole) |
| unit insertion on a soft line | 2/D (only with a row, section 4) |
| μ, bare or in a block V | H_outγ^μH_in, or H_out V^μ(p_out, p_in)H_in |

with κ_X = Σ′_os − W♯ for the self-energy block X. For a block of several loops the sum over the insertions of the soft vertex into X gives −∂_νΣ_X, by S γ_ν S = −∂_νS on each line of X; so the value is again −κ_X·2p_ν, with κ_X formed with the
sharp constant of the vertex block, V♯ = W♯ [I].
The soft denominators depend only on the skeleton. Hence, with 𝓔_w the product of the soft photon propagators and the 2n soft poles of the skeleton w,

    face at ω = 0  =  Σ_w 𝓔_w · 4ⁿ · Σ_{hard} (product of ±κ) · H_out V^μ H_in.                                       (3)

**Theorem 2 [P].** Let the hard photons carry the rows (H2). For n = 1 with at most two hard photons, and for n = 2 with one hard photon,

    Σ_f T^{(n)} f |_{F₂} = E_n ⊗ F₂^{hard},      E_n := 4ⁿ Σ_{w irreducible} 𝓔_w = (1/8) Σ T^{(n)} (graphs without hard photon) |_{F₁},

structure by structure in the soft variables, and pointwise in the hard photon parameters. F₂^{hard} is the F₂ density of the vertex graphs made of the hard photons only.

*Proof.* Take (3) for a fixed skeleton w and a fixed μ-block V. The other blocks sit on 2n soft vertices and 2n soft lines. In labelled hard photons, let κ be the generating function of the κ_X. A soft line may carry any number of self-energy blocks: factor 1/(1 − κ).
A soft vertex is bare or in one block: factor 1 − κ. The product is (1 − κ)^{2n}(1 − κ)^{−2n} = 1. So all configurations with a further block cancel (**Z₁ = Z₂ for each soft vertex and the soft line next to it**), and only the hard photons inside V remain. Summed over all V they give H_out V^μH_in of the hard
vertex graphs, whose P₂ is F₂^{hard} by Lemma P. If μ is bare, V^μ = γ^μ: no F₂. For F₁ without hard photons V^μ = γ^μ, with P₁ = 8.
Every pair (skeleton, placement) occurs exactly once among the families, because a vertex order determines it and conversely; by Lemma S no irreducible graph is missing and none is counted that the families do not contain.
*Two-loop self-energy blocks* (n = 1): their mass row is sharp (ROUTE-A D3), so a term c·S·1·S is left on the soft line, c = Σ_{2,os} − sharp value. With two hard photons in this block μ is bare, and c times one mass insertion has no F₂ face by Lemma M. ∎

*Remarks.* (1) n = 1 is Theorem O of `PROOF-SOFT.md`. (2) For general n and more hard photons the proof is the same, provided all self-energy blocks have their true mass row; otherwise several insertions can meet, and Lemma M does not suffice. I claim only the cases stated.
(3) The eikonal identity (sum over orders = product) is **not needed** for E = 0, because S₂ is defined on the F₁ side. It is used only in section 4 to evaluate S₂.

**P-d1 [P].** This is Theorem 2 for n = 2, one hard photon M, F₂^{hard} = F_{2,1}(M). Per family it says: the F₂ two-soft face of f is 16F_{2,1}(M)·𝓔_w for each way to write f as "irreducible skeleton with the hard photon around μ":

| family | skeleton | soft denominators (per labelling of the soft photons) | multiplicity |
|---|---|---|---|
| e, g, b | f2a, μ in segment 1, 2, 3 | D₁²D₁₂D₂, D₁D₁₂²D₂, D₁D₁₂D₂² | 1 each |
| h | f2b, μ outside the inner photon | D₁³D₁₂ | 2 |
| j | f2b, μ inside the inner photon | D₁²D₁₂² | 1 |

and a, c, d, f, i give 0. **All of this agrees with the run** [X]: `soft/ss_values_41.out`, `ss_values_42.out` compare every nonzero coefficient, family by family; `count_ss_41.out` gives the F₁ values 128 = 16·8 and 256.
(Of the "32 structures" of `ss_test`, 7 are nonzero; the other 25 cancel inside the engine. They are zeros, not 32 separate tests.)

## 4. Rows of soft photons, nested terms, S₂

**Rows.** If the inner photon k₂ of f2b forms a self-energy, its row is −Σ_os(k₂)·(graph with a unit insertion). Σ_os(k) has the structures (ω; k² power, n) = (1; 0, 1), (3; 1, 1), (2; 0, 0) with coefficients 2, (d−2)/2, −(d−2)/2. W♯(k₂) and all
sharp constants carry e^{−a₂} and have no face. The soft photon k₁ over one insertion starts at ω = −1. So the row contributes at total order ≤ 0 only through (order 1) ⊗ (order −1). At the leading order −1 the insertion is the scalar 2/D₁ in table (3), and the
count of Theorem 2 applies unchanged. So

    row part:  F₂ = [ −(2/(k₂²D₂)) · 2·(2·4/(k₁²D₁³)) ] ⊗ F₂^{hard},   and the same bracket (times 8) for F₁.          (4)

The relation P-d1 therefore holds for the densities **with** rows, **without** rows, and for the rows alone [P].

**Corollary 3 (P-d3) [P].** Σ_f T_DT_C f|_{F₂} = (1/8)Σ T_DT_C(f2a + f2b)|_{F₁} ⊗ F_{2,1}, with rows, without rows, and for the rows alone.
*Proof.* In the double expansion, first k₁ ≪ k₂ and then both soft, T_DT_C f is the sum of the terms with ω_C ≤ 0 and ω_D ≤ 0. The two expansions are expansions in independent scalings, so their coefficients commute (in the variables of section 5: Taylor coefficients of one
smooth function in ε₁ and ε₂). Since ω_D ≥ 0 for each graph, T_DT_C f is the C-expansion of the joint face. This acts on the soft structures only. Apply it to both sides of P-d1 and of (4). ∎

*Explicit.* With σ_i = 1/(k_i²D_i²), D₁₂ = D₂ + D₁ + 2k₁·k₂, k₁ the C photon, in units 16: f2a gives σ₁σ₂ for each of its two labellings (from D₁²D₁₂D₂); f2b with k₁ inner gives nothing; f2b with k₁ outer gives +σ₁σ₂ from D₁²D₁₂² and
2/(D₁³D₁₂) → 2/(D₁³D₂) − 2σ₁σ₂ (the term with k₁·k₂ has ω_D = 1). The row (4) cancels 2/(D₁³D₂). Total: 2 + 1 − 2 = 1, so **Σ T_DT_C|_{F₁}/8 = 16σ₁σ₂ = S₁ ⊗ S₁**, and the bare sum has the extra structure (−1,0) with coefficient 256 = 16·8·2.
[X]: `nest_test_bare_51.out` shows 128 at (0,0) and 256 at (−1,0) and 0 mismatches; `nest_test_51.out`, `nest_test_52.out` (with rows) show the structure (0,0) only.
*Independent:* `plans/astra3/RESULT.md` (interim, 05:47) reports P-d1 and P-d3 confirmed with own code over all 300 placements, and by hand the same split of the nested terms: h −2, b, e, j +1 each, g 0, in units 16σ₁σ₂F_{2,1}.

**Value of S₂ [P, for the homogeneous letters].** In the leading joint coefficient D_i → δ_i = −2p·k_i and D₁₂ → δ₁ + δ₂. Partial fractions give for the sum over f2a, f2b and both labellings

    2[1/(δ₁²s δ₂) + 1/(δ₁s²δ₂) + 1/(δ₁sδ₂²)] + 2/(δ₁³s) + 2/(δ₂³s) + 1/(δ₁²s²) + 1/(δ₂²s²)  =  1/(δ₁²δ₂²) + 2/(δ₁³δ₂) + 2/(δ₁δ₂³),     s = δ₁ + δ₂,

and the rows (4) remove the last two terms. Each unlabelled graph counts once, that is ½ of this, while the nested terms count both choices of C. So the joint part is S₁²/2, the nested part S₁², X_{F₁}/8 = −S₁²/2, and **S₂ = S₁²/2**: the soft factor is
S = 1 + S₁x + ½S₁²x² + …, the exponential, as it should be. If the letters keep D exact, S₂ changes by an integrable density, the same on the F₁ and the F₂ side.

**E = 0.** With X_{F₂} = (S₂ − S₁²)F_{2,1} from P-d1 and P-d3, and Theorem O: soft terms = S₁K_{2,2} + (S₂ − S₁²)F = S₁J₂ + S₂F. UV letters inside the two-soft terms: a block with the hard photon alone is in Lemmas R, W and the μ-block (its letter is a constant times γ^μ, no F₂). A two-loop
block with one soft photon carries e^{−a} of it and has no face, except the on-shell mass piece of ROUTE-A (D4). That piece is Σ_os(k₂) ⊗ constant ⊗ (k₁ over the tree or one insertion), with no hard photon left, so it has no F₂ at order ≤ 0 (Lemma M).

## 5. Lemma F for two soft photons

Fix hard photon parameters b > 0. Let g(a₁, a₂) be the density of a family, with its hard rows and the rows of soft self-energies, after the integration over all electron parameters, for a₁, a₂ ≥ 1. The letters are leading coefficients: T_{C_i} g = coefficient of a_i^{−1} as a_i → ∞ at fixed
other parameter; T_D g = the part homogeneous of degree −2 under joint scaling; both times the common factor (a₁a₂)^{(4−d)/2} if d ≠ 4.

**Lemma F2 [P, at fixed b].** Let |d − 4| ≤ r < ½. Then in the sector a₁ ≥ a₂ ≥ 1

    | g − T_{C₁}g − T_{C₂}g − T_Dg + T_DT_{C₁}g + T_DT_{C₂}g | ≤ C(b) a₁^{−3/2+r} a₂^{−1+r},

and symmetrically for a₂ ≥ a₁. The bound is integrable over a₁, a₂ ≥ 1.

*Proof.* *Step 1 (scaling).* Put ε₂ = a₂^{−1/2}, ε₁ = (a₂/a₁)^{1/2}, so (ε₁, ε₂) ∈ (0,1]² and a₁^{−1/2} = ε₁ε₂. Scale k₁ = κ₁/√a₁, k₂ = κ₂/√a₂; the parameters β of the soft lines with K = k₁ by √a₁, those with K = k₂ or k₁ + k₂ by √a₂:
β = √a₁t₁, √a₂t₂, √a₂t₁₂ (each t a vector if there are several lines). Hard parameters α and hard momenta are not scaled. The exponent is −κᵀAκ + 2(B·κ)(p·) with, in the soft variables,

    A = [ 1 + ε₁ε₂t₁ + ε₁²ε₂t₁₂ ,  ε₁ε₂t₁₂ ;  ε₁ε₂t₁₂ ,  1 + ε₂(t₂ + t₁₂) ],     B = ( t₁ + ε₁t₁₂ ,  t₂ + t₁₂ ),

and the hard lines see k₁ = ε₁ε₂κ₁, k₂ = ε₂κ₂. So A, B and the numerator are **polynomials in (ε₁, ε₂)**, and A ≥ diag(1, 1, b) because the rest is positive semidefinite.
*Step 2 (majorant).* Φ is the supremum over real ℓ of 2Σα_e v_e·ℓ − Σa_iℓ_i² − Σα_e(v_e·ℓ)² (ROUTE-A, proof of Proposition I(b)). Use three trial points: only the hard ℓ nonzero, only ℓ₁, only ℓ₂. Each electron covered contributes u(2 − u) ≥ u for u ≤ 1, the others 0. This gives

    3Φ ≥ min( (Σα)²/(4Σb), Σα/(2n) ) + ¼min(|t₁|², |t₁|) + ¼min(|t₂ + t₁₂|², |t₂ + t₁₂|),       uniformly in (ε₁, ε₂) ∈ [0,1]².

Derivatives of Φ = BᵀA⁻¹B, of det A^{−d/2} and of the numerator in (ε₁, ε₂) are bounded by polynomials in (t, α). So the electron-integrated function is C^∞ on the **closed** square [0,1]², with bounds that are polynomial in b and 1/b.
*Step 3 (powers).* The powers of a₁, a₂ in front combine to

    g = (a₁a₂)^{−1+(4−d)/2} · ε₁^{ω_C} ε₂^{ω_D} Ĝ(ε₁, ε₂),      ω_C = 2 − n₁,  ω_D = 4 − n₁ − n₂,

n₁ the number of soft lines with K = k₁, n₂ the number of the others. A row Σ_os(a₂)·(…) is of the same form (its factor is a₂^{−3/2} times a smooth function of ε₂). Sum the graphs of the family, with rows. The Taylor coefficients of negative total order in ε₁ vanish identically in ε₂
(Lemma C and Lemma M: no power face in C, with k₂ and h hard), and those of negative order in ε₂ vanish identically in ε₁ (section 3). By Taylor's formula with integral remainder g = (a₁a₂)^{−1+(4−d)/2}G with G ∈ C²([0,1]²).
*Step 4 (letters).* T_{C₁}g ↔ G(0, ε₂), T_Dg ↔ G(ε₁, 0), T_DT_{C₁}g ↔ G(0, 0). So

    G(ε₁,ε₂) − G(0,ε₂) − G(ε₁,0) + G(0,0) = ∫₀^{ε₁}∫₀^{ε₂} ∂₁∂₂G = O(ε₁ε₂) = O(a₁^{−1/2}).

The two remaining letters are T_{C₂}g − T_DT_{C₂}g = a₂^{−1}(h(a₁) − h_∞a₁^{−1}) (times the common factor), where h is the one-variable density left when k₂ is removed. By the same argument with ε₂ alone, h(a₁) − h_∞/a₁ = O(a₁^{−3/2}).
Together this is the claimed bound, and ∫₁^∞da₁ a₁^{−3/2+r}∫₁^{a₁}da₂ a₂^{−1+r} < ∞ for r < ½. (|(a₁a₂)^{(4−d)/2}| ≤ (a₁a₂)^{r/2} also for complex d.) ∎

*Remarks.* (a) One soft photon is the case of ε₂ alone. The majorant in the proof of Lemma F in `PROOF-SOFT.md` was wrong; the trial points of step 2 repair it (`CORRECTIONS-SOFT.md`, item 3).
(b) Letters that keep D exact differ from the homogeneous ones by terms that vanish at ε = 0 in the same product form, so the bound stays true. (c) For n soft photons use ε_j = (a_{j+1}/a_j)^{1/2} in the sector a₁ ≥ … ≥ a_n; the inclusion–exclusion over chains then gives O(Πε_j) for the letters of the sector. I did not write out
the letters of the other sectors for n > 2.
(d) [N] `soft/mixed_rem.out`: for 1/(k₁²k₂²D₁²D₁₂D₂) at d = 4 the mixed remainder divided by ε₁ε₂ stays between 0.088 and 0.108 for ε from 0.2 down to 0.02.
(e) **Not covered:** uniformity in b. C(b) is only shown to be polynomial in b and 1/b. (FAM) needs an integrable majorant in all photon parameters, and at least the regions where the hard parameters also go to 0 or ∞ need their own argument.

## 6. What remains, and the size of a formal proof

Nothing in sections 1 to 4 is left to a finite computation. A Lean version would need no polynomial certificate, but these ingredients:
- gamma-matrix identities (1), (2), Lemma M, the traces of Lemma P: identities with at most 8 gamma matrices and coefficients polynomial in d;
- Lemma S and "each placement occurs once": finite combinatorics. If done by enumeration instead of by proof: 10 families, 5 positions of μ, 3 choices of the hard photon, so **150 configurations** for n = 2 (and the same 150 for n = 1), each a check on a list of 6 labels;
- the smooth-function argument of section 5 (one two-variable Taylor formula and one Gaussian majorant).
The fallback, if a hand proof should be rejected, is the finite identity of `ss_test`: 7 nonzero structures × 3 masters = 21 rational functions of (d, M²) to be shown equal. I have not measured the degree of these functions or the size of the trace expansions behind them, so I give no line count.
