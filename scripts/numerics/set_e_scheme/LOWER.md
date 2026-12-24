# The lower functions F, F′, j₁, j₂, y₂: inputs 6, 13, 19, 20 of `ASSEMBLY-GAP-v5.md`

Packet scheme, 2026-12-24. Offline: no Lean, no commit, not refereed. Section numbers of v5 are written "v5 §".
Scripts and outputs: `plans/scheme/work/lower/`.

Marks: **[P]** proved here. **[CA]** computed exactly, d symbolic or integer arithmetic on a complete list. **[X]** exact modulo 2⁶¹−1 at random points. **[N]** numerical. **[A]** taken from another file, named.

## 0. Result

| v5 input | statement | status |
|---|---|---|
| 6 | (N) for F₁, F₂, Σ of f1, f2a, f2b, with mass insertions, every d | **[CA]** |
| 10 | Lemma W1 | holds; one line added for complex d (§1) [P]; [N] at two loops |
| 11 | Lemma W2 | holds; same line [P]; [N] at two loops, d = 3.7 and 4.2371 |
| 13 | (D1) for one- and two-loop functions, insertions, letters | **[CA]** fans, given the lemma of `DR1-v2.md` §1 [A] |
| 14 | (D4) | holds [P] |
| 19 | (L2) for F, F′, j₁, j₂, y₂ | **[P + CA]** |
| 20 | (L3) for F, F′, j₁, j₂, y₂ | **[P + CA]**, given the same lemma [A] |
| 5 | (N), three loops, generic d | confirmed by a third program **[X]** (§6) |

(L1) is not treated here: `m3/M3.md` for j₂, y₂; PROOF-SOFT §10 for F, F′, j₁.
No counterexample was found, and no statement of v5 changes. One reference in v5 needs a correction (§6).

## 1. Second reading of W1, W2, (D4)

### W1 and W2

**What the short proofs leave open.** They differentiate momentum integrals. For complex d there are none. The identity must hold for the Gaussian functional with symbolic d.

**Supplement [P].** Put N = q̸+M, D = M²−q², q = p + (loop momenta). Clifford algebra gives N γ_μ N = 2q_μN + Dγ_μ. Hence

    ∂_μ(N e^{−αD}) = αN γ_μ N e^{−αD} + ∂_α(αγ_μ e^{−αD}).        (1)

- The first term is the line with the vertex inserted: ∫₀^α dα′ N e^{−α′D}γ_μ N e^{−(α−α′)D}.
- The second term is a total derivative in the electron parameter. Its boundary values vanish at fixed photon parameters: at α = 0 by the factor α; at α → ∞ by the massive exponential for W2, and like α^{1−Re d/2} for W1.
- (1) uses only the Clifford relations and linearity. The Gaussian functional with symbolic d commutes with ∂_μ. So the identity holds for every complex d, after the electron integration, at fixed a.
- For 1PI graphs p runs through every electron line, so the sum over lines is the sum over the vertex positions.

*W1, the derivative at p = 0.* In parameter form the massless Σ♯ is ∫U^{−d/2}e^{−|p|²Y}(p̸A₀ + O(p³)) with Y ≥ 0. The coefficient of p̸ is ∫U^{−d/2}A₀ by dominated convergence, given Prop. I(b), 3 < Re d < 5 [A].
*W2.* For ū…u at zero transfer, ∂^μ[Ap̸+B] = Aγ^μ + 2p^μ(A′p̸+B′), and p^μ → γ^μ (mass 1). This is the slope A + 2(A′+B′) of A(z²)z+B(z²) at z = 1. It holds for every internal mass 1+h near 1, so also for the coefficients of h. (D1) for Σ₂′ is not a separate input, because Σ₂′ = −F_{1,2} as densities.

**Test [N]** (`wick.py`, own Wick code, unlifted numerators; `wick.out`). d = 3.7, 4.2371, 4 and (a₀,a₁) = (1,1), (0.05,2), (8,0.6); **each skeleton by itself**:

| | largest relative difference | example, d = 3.7, a = (1,1), f2a |
|---|---|---|
| F_{1,2}(a) against the slope of Σ₂(a) | 5·10⁻⁹ (a value of size 0.003), otherwise ≤ 8·10⁻¹⁰ | 0.5476534357, 0.5476534357 |
| V♯₂(a) against W♯₂(a) | ≤ 1·10⁻¹⁰ | 0.6727722126, 0.6727722126 |

Not tested: h ≠ 0.

### (D4)

I checked these points. All hold.

| attack | outcome |
|---|---|
| The leading polar coefficient vanishes at every imaginary point of ℓ = 0 | Impossible: iℝⁿ ∩ {ℓ = 0} is a set of uniqueness for functions on the complex hyperplane, since ℓ is real |
| Other polar hyperplanes near iτ | Finitely many near 0. Those through 0 are avoided by generic τ, the others by small τ |
| A direction u with ℓ(u) ≠ 0 may not exist | 𝒞_Q is open |
| Continuation from large s to 𝒞_Q | 𝒞_Q is convex and contains that domain; the integral converges absolutely on it |
| Poles of single regions of single terms | Allowed. Only I_Q[g] of the integrable combination is used |

The hyperplanes have the form ℓ(δ) = c(d) with ℓ real and c(d) complex. The proof needs only that ℓ is real.

## 2. Input 6: (N) at two loops, d symbolic [CA]

`num2l.py` computes the traces by Clifford algebra with d a variable: no matrices, no integer dimensions, no project code.
The five variables are the denominators, and the F₂ projector is the raw one, Y − (d−1)²T₁.
`n_two.py` compares with the Lean certificate targets `SetECertF1a*`, `F2a*`, `F2b*`:

    own numerator − target = labels in the zero sectors of the family,      exactly in ℚ[d, denominators].

| graph | F₁, F₂ | Σ | mass insertions |
|---|---|---|---|
| f1 | ✓ | ✓ | F₁, F₂: 1 and 2; Σ: 1 |
| f2a | ✓ | ✓ | F₁, F₂: 1 |
| f2b | ✓ | ✓ | F₁, F₂: 1 |

- **Factors.** The factor is ±1 for F₁, F₂ and ±½ for Σ. One insertion changes the sign, because ∂_mS = S² and the factor −1 of each propagator is dropped.
- **Densities.** `n_dens.py`: the bare terms "1" of the four densities in `m3/densities.txt` **are** the Gaussian means of these numerators, as rational functions of (α, d) [CA]. Terms compared: 1017, 286, 36, 182. The means come from parameter derivatives of U^{−d/2}e^{−E}; M3 used another method.

So the bare terms integrate to 8F_{1,2} (j₂) and −4Σ₂ (y₂), in the sign convention h₂ = −Σ₂ + m₁∂_hΣ₁.

## 3. The letters at fixed photon parameters

**Theorem L [CA; the P row as stated].** Integrate the electron parameters of each letter of `m3/densities.txt` at fixed (a₀,a₁). After symmetrization in a₀ ↔ a₁ the result is, for every d:

| 8·j₂, letters | value | | 4·y₂, letters | value |
|---|---|---|---|---|
| f2a: A+B | −16 V♯₁⊗F_{1,1} | | f2a: A+B | 8 V♯₁⊗m₁ |
| f2b: AS | 8 V♯₁⊗F_{1,1} | | f2b: AS | −4 V♯₁⊗m₁ |
| f2b: AF | −8 m₁⊗F′_{1,1} | | f2b: AF | 4 m₁⊗∂_hΣ₁ |
| PA+PB; PAS | 16; −8 V♯₁⊗V♯₁ | | PAF | −4 m₁⊗Q♯₁ |
| f2a: C+E; CA+EB | −16 S₁⊗F_{1,1}; 16 S₁⊗V♯₁ | | PA+PB+PAS | 4(W♯₁−Q♯₁)⊗W♯₁ |
| f2b: C+CAF; CAS | 8 S₁⊗F_{1,1}; −8 S₁⊗V♯₁ | | P (both graphs) | 4(Q♯₂ − W♯₂) |
| f2a: DC+DE | 8·32 J₁₂⊗J₁₂ | | | |
| f2b: DC+DAC | 8·(16 J₁₂⊗J₁₂ + 32 J₁₂⊗B′) | | | |
| f2b: DA | 8·32 J₁₃⊗J₁₁ | | | |
| D (both graphs) | −8·[16(J₂₂+J₁₂₁+J₁₁₂+J₂₁₁) + 32J₃₁] | | | |
| P (both graphs) | −8 V♯₂ | | | |

Densities of one photon parameter a, with f the electron parameter, V = a+f, E = f²/V:
J_{1n} = ∫fⁿ⁻¹/(n−1)!·V^{−d/2}e^{−E}df; S₁ = −4J₁₂; B′ = −∫(af/V)V^{−d/2}e^{−E}df; V♯₁ = W♯₁ = ½(d−2)²a^{1−d/2}e^{−a}/(½d(½d−1)); Q♯₁ the same with d² for (d−2)².

*Proof of the product rows* (`faces.py`, 17 identities, all exact).
1. The letters depend on the electron parameters of a block only through their sum f. The split gives a Beta factor.
2. The factors with e^{−E} reduce by h_j = ∫V^{−d/2−j}e^{−E}df and the total derivative

       a²h_{j+2} = h_j + (d/2+j)h_{j+1} − a^{−d/2−j}

   to h₀, h₁ and a^{−d/2}, over ℚ[d, a^{±1}]. Factors with e^{−a} are Beta integrals.
3. Both sides have the same normal form. The boundary terms are kept: they are the a^{−d/2} terms. ∎

*Row D* holds by construction: its numerators are the printed labels [A, M3 §1; O12 of `H3-v4.md` says that they are the letters of the families].
*Row P.*
- P is exactly the part of the bare numerator of highest degree in r [CA]. All line numerators are then internal and p, m are dropped, which is the definition of the block constant [P].
- Its lifted form equals the unlifted one after the electron integration: checked for each graph at d = 3.7, 4.2371 and two points a, to ≤ 3·10⁻⁹ [N, `pconst.py`]. The general statement is Prop. I(a), (c) [A].

**Corollary [P].** As densities in (a₀,a₁), symmetrized, for every d with 3 < Re d < 5:

    j₂ = F_{1,2} − m₁F′_{1,1} − V♯₂ − V♯₁F_{1,1} + V♯₁² − S₁F_{1,1} + S₁V♯₁ − L + T_CL,
    y₂ = h₂ − m₁Q♯₁ + Q♯₂ − W♯₂ + m₁W♯₁ − Q♯₁W♯₁ + W♯₁²,

with L = 16(J₂₂+J₁₂₁+J₁₁₂+J₂₁₁) + 32(J₃₁ − J₁₃J₁₁) and T_CL = 48J₁₂² + 32J₁₂B′.
- With S₂ = L + S₁² − T_CL and j₁ = F_{1,1}−V♯₁−S₁, the first line is K_{1,2} − S₁j₁ − S₂. The two S₁² cancel.
- With h₁ = −m₁, y₁ = h₁+Q♯₁−W♯₁, the second line is h₂ + h₁Q♯₁ + Q♯₂ − W♯₂ − y₁W♯₁.

These are the definitions of v5 §2. No integration over a was used.

**F, F′, j₁ [CA]** (`one.py`). The three densities of PROOF-SOFT §10 equal, at fixed a and symbolic d, those of F_{2,1}, ∂_hF_{2,1} and F_{1,1} − V♯₁ − S₁ from the numerators of §2.

## 4. Input 19: (L2), q(4, λ, Λ) = ∫R q₄

**Lemma C [CA].** At d = 4 and fixed 0 < λ < Λ < ∞, every single term of the j₂ and y₂ densities is absolutely integrable against R, jointly in all parameters.
*Proof.*
1. R ≤ C∏ a_i(1+a_i)⁻¹e^{−λ²a_i}.
2. Apply the box certificate (Lemma B of `a2glue/LAPTOP-A2-GLUING.md` §4.4) to each monomial. The lines tested are **all** intersections of the hyperplane arrangement (`conv.py`).
3. For the P terms, single r-monomials are only log-convergent when one massless electron parameter goes to ∞ (margin 0 for three of the four). Combine the numerator over U^k first. It is then a polynomial in α, and each of its monomials passes (`convP.py`). ∎

| | j₂ f2a | j₂ f2b | y₂ f2a | y₂ f2b |
|---|---|---|---|---|
| directions tested | 184,646 | 856 | 184,646 | 856 |
| smallest margin, all terms except P | 1/3 | 1/2 | 1/3 | 1/2 |
| smallest margin, P combined (630 or 54 directions) | 1/3 | 1/2 | 1/3 | 1/2 |
| control without R, smallest margin | 0 | −1/3 | 0 | 0 |

**Proof of (L2) for j₂, y₂ [P].** By Lemma C, ∫R q₄ is the sum of its terms, and Fubini allows the electrons first. R is symmetric and a product, so the Corollary integrates to the same polynomial in the regulated functions. ∎
No cut-off, no (I′), no (FAM). Lemma C covers the lifted densities directly, so Proposition C is not needed here; the two agree.

**F, F′, j₁ [P].** One photon: the same argument with §3, last line. The one-loop terms converge absolutely by Propositions A, B, C [A].

## 5. Inputs 13 and 20: the DR side

### (D1) [CA, given `DR1-v2.md` §§1, 3]

For a term with electrons integrated, a polar ray v gives hyperplanes o + v·δ − (d−4)h/2 = −k, k ≥ 0. Here h = ord_v U, and o is the integer order at symbolic d.
`fan2.py` computes the **complete non-projective** fan of U, F, U+F: all (n−1)-subsets of normals in integers, then an exact ray test. Orders are exact, with d symbolic.

| object | rays | polar | mixed photon signs | smallest order on rays with h = 0 | largest \|h\| |
|---|---|---|---|---|---|
| f2a: F₁, F₂, Σ, with 0 and 1 insertion | 13 | 12 | 0 | 1 | 4 |
| f2b: the same | 10 | 9 | 0 | 1 | 4 |
| f1: F₁, F₂, Σ, with 0, 1, 2 insertions | 4 | 3 | 0 | 1 | 2 |
| labels J₁₁, J₁₂, J₁₃; B′ | 4 | 3 | 0 | 1; 2 | 2 |
| labels J₂₁₁, J₁₂₁, J₁₁₂ | 13 | 12 | 0 | 1 | 4 |
| labels J₂₂, J₃₁ | 10 | 9 | 0 | 1 | 4 |
| V♯₂; Q♯₂−W♯₂ (weight e^{−a₀−a₁}), f2a; f2b | 17; 12 | 12; 8 | none possible (v_a ≥ 0) | 1 | 2 (`pfan.py`) |

- No ray of order ≤ 0 has h = 0. So a polar hyperplane meets δ = 0 only at d = 4 or at |d−4| = 2|o+k|/|h| ≥ 1/2. Each function is holomorphic at δ = 0 for 0 < |d−4| < 1/2.
- V♯₁, W♯₁, Q♯₁ are multiples of Γ(2−d/2+δ): the same.

### (L3) for j₂, y₂ [P + CA]

Fix d ≠ 4 near 4.
1. *Common domain.* With the weights min(a_i, 1/a_i)⁵, every term is absolutely integrable for |Re d−4| ≤ 1/3 [CA: smallest margins 5/12, and 5/9 for the combined P terms]. So all terms converge on each R_Q at δ_i = ±5.
2. *Identity.* The Corollary of §3 holds there pointwise in (a₀,a₁), with the electrons first. Continue in δ.
3. *Products.* (D2) factorizes each product row region by region. (D1) for each factor is in the table.
4. *Symmetrization.* (D3).
5. *The density.* q_d is integrable by (L1), so (D4) gives DR[q_d] = ∫q_d.
6. Hence ∫q_d = the polynomial of the Corollary in the DR values = q(d, 0, ∞). ∎

**F, F′, j₁ [P].** One photon: q_d is integrable by (L1), its terms satisfy (D1) by the table, and (D4) with §3, last line, gives q(d, 0, ∞) = ∫q_d. ∎

### Independent check of the values [N]

Left: the density file, long double, trapezoid rule (`dint.py`, step 0.8, box 24; only `densities.txt` is read). Right: IBP reduction, own master integrals, and the closed forms of V♯₂, Q♯₂ from ROUTE §2 (`ibp_d.py`).

| d | j₂, density | j₂, IBP | y₂, density | y₂, IBP |
|---|---|---|---|---|
| 3.9 | 53.22399 | 53.22385 | −15.16565 | −15.16530 |
| 4.1 | 40.59783 | 40.59792 | −13.39331 | −13.39338 |

- The bare functions are of size 10⁴ there. The grid error is about 10⁻⁴ to 10⁻³ (steps 0.8 and 1.0, boxes 24 and 28).
- This also tests regional = ordinary DR (B.6) for these functions.

## 6. Item 4: symbolic d at three loops

**Settled: compared for general d, not only at d = 4.** No contradiction with v5, input 5. Records:
- `wt/contourcov/docs/campaign/SETE-MARGINS-D.md`, lines 16–17: "a separate computation with d symbolic gives the same labels and coefficients for all ten families".
- `wt/verify/scripts/numerics/set_e_completions/README.md`, line 19 and "Method": traces in the integer dimensions 4 to 13; fit through 4 to 10; 11, 12, 13 are spare.
- `plans/scheme/ROUTE.md`, lines 121–122: the same.
- `plans/schemeB/H3-v4.md`, line 104 ("at d = 4 only"), is out of date. In **Lean** the trace identities are at d = 4 only: `SetETraceCompletionABC.lean`, header, "Not proved in Lean".

**Third program [X]** (`tr3.cpp`, `tr3.py`, `tr3.out`): pure Clifford algebra with d a random element of the field with 2⁶¹−1 elements, random momenta. The completions are read from the Lean tables, which equal the json data.
Trace − (target + completion) = **0** at 4 random points for each of the ten families. Control without the completion: nonzero for the nine families that have one.

**Wording in v5, input 5.** "Explicit matrices at d = 11, 12, 13" is not what the README says. In 11, 12, 13 the traces were exact, modulo a prime. The explicit γ-matrices were used at d = 4 to 8.

## 7. What this file does not show

- (L1). The majorants are in M3, with their own review.
- The mixed-face lemma and the sector argument of `DR1-v2.md` §§1, 3 are used, not re-proved. The same holds for Prop. I and Propositions A, B, C where cited.
- W2 at h ≠ 0 was not tested numerically.
- `faces.py`, `n_dens.py`, `conv.py` read `m3/densities.txt`. If that file changes, they must be rerun.
- One author for all programs here. No Lean.
