# The DR side of the cross statement: the simplest form for Lean

schemeB, 2026-12-24, second version, after `auditE/AUDIT-E.md`. Paper and offline checks only; no Lean, no commit, and no statement below has been type-checked.
**Read by a second person:** Theorem E′ and Lemma M (they are the auditor's; read here). **Not read:** §1.3 to §1.6, the table of §2, the estimates.
Marks: [P] argued here on paper; [CA] exact offline computation; [N] numerical; [L] in Lean (statement read); [E] estimate by reading, not measured; [O] open.
GAP = `ASSEMBLY-GAP-v6.md`; HP, G0, ST = `PLAN.md`, `GATE0.md`, `STEP1.md` of the hasm packet; AE = `auditE/AUDIT-E.md`; LOWER, ROUTE = the scheme packet; PS = `PROOF-SOFT-v6.md`. Scripts: `drside/`, `formE/`.

## 0. Recommendation

1. **The short route holds: yes.** Every step of GAP §4 that involves a letter is an identity at every fixed a > 0, after the electron integration (§2). So the new lemma is applied **once, to bare terms only**. No letter needs a facet list.
2. **One list of rows serves both forms.** The rows of the hasm packet for P = U + F also drive the recursion for the Schwinger density U^{−K}e^{−F/U}, with the same slacks (§1.4). No separate facets, no polar rays and no condition on non-polar rays are needed.
3. **Filter:** real irrational d with **d > 4**. This is finer than the filter of the hasm packet, so its theorems apply unchanged. It makes one Gamma integral converge (§1.5); otherwise it is not needed.
4. dr as before, choice D: dr_f = setEConst·(V_f + ct_f), with V_f in `jetVal`.

Cost [E]: **2,400–4,600 lines by hand** (before: 2,600–6,100) and 100–300 generated (before: 500–2,000), without the trace data (§5).

## 1. The lemma in the form for Lean

### 1.1 Dilations and val

X = (0,∞)^ι with Lebesgue measure, ι finite. For μ ∈ ℤ^ι and t > 0 let

    (T_{μ,t}g)(x) = t^{|μ|}·g(t^{μ_i}x_i),   |μ| = Σμ_i.

T_{μ,t} preserves L¹ and the integral, and all T commute.
- **Reg(ι):** measurable g for which there is a finite list of (μ_j, t_j, c_j), t_j > 0, c_j ∈ ℂ, **c_j ≠ 1**, with ∏_j(T_{μ_j,t_j} − c_j)g ∈ L¹.
- **val g** := ∫∏_j(T_{μ_j,t_j} − c_j)g / ∏_j(1 − c_j).

**Theorem E′ (AE §4) [P].**
1. val does not depend on the list. Reg is a vector space and val is linear. On L¹ it is the integral.
2. val(g∘π) = val(g) for a bijection π of the variables; val(g₁⊗g₂) = val(g₁)val(g₂).
3. *Projection.* Let ι = photons ⊔ electrons, g ∈ Reg(ι), and ∫|g|dx < ∞ for almost every a. Then ρ_g(a) := ∫g(a,x)dx is in Reg(photons), and val(ρ_g) = val(g).

*Proof.* 1: (T − c) maps L¹ to L¹ with ∫(T − c)h = (1 − c)∫h. For two lists A, A′: ∏(1−c′)∫Ag = ∫A′Ag = ∫AA′g = ∏(1−c)∫A′g. For a sum use AA′. 2: conjugate the list by π; use A₁⊗A₂. 3: substitution in x gives ρ_{T_{(p,q),t}g} = T_{p,t}ρ_g, so Aρ_g is the electron integral of Ag. If p = 0 the factor is the number 1 − c ≠ 0. ∎

**Lemma E is part 1:** if Σ_kρ_k ∈ L¹, then Σ_kval(ρ_k) = ∫Σ_kρ_k. Line values, derivatives and averaging are gone.

### 1.2 Lemma M (one step)

Let σ ≠ 0 be real, g continuous, and suppose that for every x the function u ↦ u^{−σ}(T_{μ,u}g)(x) has the derivative u^{−σ−1}(T_{μ,u}g′)(x), g′ continuous. If g′ ∈ Reg, then g ∈ Reg and **val(g) = −val(g′)/σ**.
*Proof.* With t = 2: (T_{μ,2} − 2^σ)g = 𝒦g′, 𝒦h := ∫₁²(2/u)^σT_{μ,u}h du/u. 𝒦 maps L¹ to L¹, commutes with every T, and ∫𝒦h = ((2^σ − 1)/σ)∫h. Apply the list of g′. ∎

### 1.3 Theorem C: val is the fixed word of the hasm packet

Let F be a `FacetFamily` (ST §2.1), G its polynomial, d > 0 real and irrational, n ≥ 1 integer labels, and g_{n,d}(x) := ∏x_i^{n_i−1}G(x)^{−d/2}. Let L be a word in the rows with slack_u(n,d) + (number of u in L) > 0 for every row u. Then

    g_{n,d} ∈ Reg   and   val g_{n,d} = F.cont L n d.

*Proof.* Induction on L.
- *L empty:* all slacks are > 0, so (F3) gives convergence, and both sides are `lpIntegral`.
- *L = u :: L′, u = (μ, −m), σ = slack_u(n,d) = ⟨μ,n⟩ − md/2.* σ ≠ 0 by `NonRes`. Explicitly

      u^{−σ}T_{μ,u}g_{n,d} = ∏x_i^{n_i−1}·(Σ_αc_αu^{⟨μ,α⟩−m}x^α)^{−d/2}.

  Its derivative has the form of Lemma M with g′ = −(d/2)Σ_α(⟨μ,α⟩ − m)c_αg_{n+α,d+2}. So val g = (d/2)/σ·Σ_α(⟨μ,α⟩ − m)c_α·val g_{n+α,d+2}. **This is the definition of `cont`.** Terms with ⟨μ,α⟩ = m drop out; the others gain at least 1 on u and lose nothing on another row. ∎

With L = word(Kof): val g_{n,d} = Jline n d 0, hence for n ≥ 1

    F.val n d = Γ(d/2)/(Γ(L_pd/2 − |n|)∏Γ(n_i))·val g_{n,d}.

No line, no meromorphic function and no identity theorem occurs on the side of val.

### 1.4 The Schwinger density: the same rows

g^S_{n,K} := ∏x_i^{n_i−1}U^{−K}e^{−F/U}, K = d/2 + k, n ≥ 1. For **every** row u = (μ, −m) of P = U + F, the row −(1,…,1) included, with σ = ⟨μ,n⟩ − mK:

    σ·val g^S_{n,K} = K Σ_β(⟨μ,β⟩−m)u_β·val g^S_{n+β,K+1} + Σ_α(⟨μ,α⟩−m)f_α·val g^S_{n+α,K+1}
                      − Σ_{α,β}(⟨μ,β⟩−m)f_αu_β·val g^S_{n+α+β,K+2}.                                  (1)

*Proof.* u^{−σ}T_{μ,u}g^S = ∏x_i^{n_i−1}·(U_u)^{−K}e^{−F_u/U_u} with U_u = Σu_βu^{⟨μ,β⟩−m}x^β, and F_u likewise. Differentiate and use Lemma M. ∎
- All monomials of U and of F are monomials of P, so every ⟨μ,·⟩ − m is ≥ 0. Each term gains the integer in front of it on the row u and loses nothing on another row.
- This settles the objection of AE §2 to (E-ii): the loss on non-polar rays appears only if one uses the minima of U and F separately. With the row of P there is none.

**Membership.** g^S_{n,K} ∈ Reg for all n ≥ 1 and irrational d: the induction of §1.3 with (1).
*Base:* all slacks > 0, among them L_pK − |n|. Then x^{n−1}P^{−K} ∈ L¹ by (F3), and by Tonelli for positive functions

    ∫x^{n−1}P^{−K} = Γ(L_pK−|n|)/Γ(K)·∫g^S_{n,K},

so g^S_{n,K} ∈ L¹.

**Hypotheses on the bare densities: all of them.** For the eight families a, b, c, d, g, h, i, j (e, f by renaming) and the lower graphs f1, f2a, f2b:
1. the `FacetFamily` data of P = U + F: needed for hasm anyway for the eight; new for f1, f2a, f2b;
2. Σ_β, Σ_α as lists: U has the terms of degree L, F those of degree L + 1, coefficients ≥ 1;
3. convergence at fixed a, from the finite check

       c(F + (Σ_ia_i)U) − (Σ_ex_e)U has no negative coefficient, c = 1 to 4,        [CA, `formE/data.out`, all 13 graphs]

   that is F/U ≥ Σx_e/c − Σa_i. Together with U ≥ ∏a_i it gives ∫|g|dx < ∞ at every a > 0, for every monomial and every d;
4. (N): b_f = labels + completion, d real.

### 1.5 From the Schwinger form to Lee–Pomeransky, for whole labels

Let n be a label with n_b ≤ 0 off the parent lines, ν ≥ 1 with ν_i ≥ n_i, K = d/2, and

    L_n := ∏x_i^{ν_i−1}/Γ(ν_i)·∏_i(−∂_i)^{ν_i−n_i}∏_b(−∂_b)^{−n_b}[U^{−K}e^{−F/U}] at x_b = 0;   Λ_n: the same with P^{−K}.

b_f is a sum of c_n(d)L_n, with ν the powers of the parent lines (photons: ν = 1).

**Lemma S.** If s := L_pK − Σn > 0, then val(Λ_n) = Γ(s)/Γ(K)·val(L_n).
*Proof.* L_n has one scaling behaviour, so with T_u := T_{(1,…,1),u}

    Λ_n = Γ(K)⁻¹∫₀^∞u^{s−1}e^{−u}T_uL_n du,

pointwise convergent: the integrand behaves like u^{K−1} at 0. The operator maps L¹ to L¹ because s > 0, commutes with every T, and multiplies integrals by Γ(s)/Γ(K). L_n ∈ Reg by §1.4, since it is a finite sum of g^S with n ≥ 1. ∎
- *s > 0 means d > 4.* The largest Σn is 8 for all ten families, completion included, 6 for the two-loop and 4 for the one-loop functions that occur in CT [CA, `formE/data.out`]. L_pK is 2d, 3d/2, d.
- For d < 4 one extra factor (T_{(1,…,1),2} − 2^{−s}) would do. With d > 4 it is not needed.

### 1.6 Labels with powers ≤ 0: the unit rows

**Lemma J.** For d > 4 irrational and s > 0 as above: **val(L_n) = `jetVal` n d.** Entries ≤ 0 on photons and electrons and off the parent lines are allowed.
*Proof.* By Lemma S and the prefactor in `jetVal` it is enough that val(Λ_n) = Γ(s)/Γ(K)·jetVal n d. Λ_n is a finite sum of g_{m,d+2j} with m ≥ 1, so Theorem C applies to each term.
1. *The unit row e_i in Theorem C* says val(−∂_i(x_ih)) = 0 for each such monomial h. So one derivative and one power of x_i/ν_i can be removed together:

       val(x_i^m/m!·(−∂_i)h) = val(x_i^{m−1}/(m−1)!·h),   m ≥ 1.

   This brings ν_i down to max(n_i, 1).
2. *An entry n_i ≤ 0.* What is left is x_i⁰(−∂_i)(−∂_i)^{|n_i|}(…). Expand (−∂_i)^{|n_i|}(…) in monomials. Those with a factor x_i vanish by 1; in `jetVal` they carry poch(0, α_i) = 0. For a monomial without x_i the remaining −∂_i gives the **raised sum**, and that is F.val at the label with entry 0:

       F.val m d = Σ_γc_γγ_i·(ratio of the normalizations)·F.val(m+γ, d+2).

   In Lean: `val_eq_raised_sum` (`DimReg/ThreeLoopFace8Direction.lean:106`), private at present. Its proof uses only the facts 1–5 of ST, so it holds for facet families.
3. *Off the parent lines* both sides take the same derivatives at x_b = 0 on the polynomial. The constants agree by GAP, Lemma 4, step 6. ∎

**The same on densities (unit-ray lemma) [P].** Not needed for the route above; it answers point 1 of AE §7 directly. Let H(a_i, a′) be continuous on a_i ≥ 0, absolutely continuous in a_i, with H → 0 as a_i → ∞, for almost every a′. If −∂_iH ∈ Reg, then H(0,·) ∈ Reg in one variable less, and val(−∂_iH) = val(H(0,·)).
*Proof.* T_{μ,t}(−∂_iH) = −∂_i(T′H), where T′ dilates all variables but has the factor t^{|μ|−μ_i}. So A(−∂_iH) = −∂_i(A′H), and its integral over a_i is (A′H)(0,·) = A″(H(0,·)), with A″ the list A without the entry μ_i. Integrate over a′. The numbers c_j are the same. ∎

**Tests.** `formE/closed.out`: (1) for 124 valid rows at random s, K, 60 digits; Lemma J on a two-loop family with a numerator, 144 labels at each of two d, 50 digits. `formE/oneloop_neg.out` [N]: val computed from finite dilations for photon powers 1, 0, −1, −2, d = 3.8 and 4.2: agrees with the closed form of `jetVal` to 4–6 digits.

## 2. GAP §4 step by step: is it an identity at fixed a?

Fix d real, irrational, near 4, and a ∈ (0,∞)³. "Fixed a" means: after the electron integration, before any functional in a. Sym is the average over the names of the photons. Symmetrized densities of products in separate photon variables form a commutative ring, graded by the number of photons.

| step | at fixed a? | source, remark |
|---|---|---|
| b_f = J_f + Σletters | **yes**, before the x-integration | definition. The x-integrals of whole letters converge: Prop. I(b), PS §8 Step 0 |
| UV letters = block constants ⊗ reduced graph | **yes** | Prop. I(c) is stated at fixed a |
| W1, V♯ = W♯ | **yes**, for each skeleton | LOWER §1, identity (1): the extra term is ∂_α of an electron parameter |
| forest sum = R₂ | **yes, with Sym** | algebra in the ring; ROUTE, Lemma 3 |
| on-shell mass row, ∂_h | **yes** | F′ comes from the mass derivative by a total α-derivative at fixed a, PS §10 |
| Theorem S, with S₂ and the nested terms | **yes, with Sym** | PS §0, level 1: "at every fixed positive value of all photon parameters". The proof uses no integration by parts in a (PS §12) |
| lower functions: letters of f2a, f2b; j₂, y₂ | **yes, with Sym** | LOWER, Theorem L and Corollary: "no integration over a was used" |
| a₂ | **yes** | gluing note §3, step 1: all faces at fixed photon parameters |
| products, 1/S, K at truncated y, h = h(x) | **yes** | ring operations |
| W2, Z₂(1 + F̂₁) = 1 | **yes**, for each skeleton | LOWER §1: total α-derivative; ∂_μ at fixed a; the slope at the shell is algebra. Mass 1 + h: as a power series in h. [N] at h = 0 only |
| ring identity (R) | **yes** | formal |
| (N), b_f = labels + completion | **yes** | identity of integrands |
| renaming | no | val(ρ∘π) = val(ρ) |
| sum over the ten families | **yes** | finite sum; f3e, f3f by MIRROR |
| V_f = Σc_n·val(L_n) | no | Lemma J, for bare terms only |

**Result: confirmed.** No step uses an integration in a. So for every a > 0

    Sym Σ_fρ_{b_f} + P(d)·Sym ρ_CT = Sym Σ_f∫J_f dx + P(d)·Sym ρ_G,                                   (2)

ρ_CT the density of a₃ − F_{2,3} = [F̂₂/(1+F̂₁)]_{x³} − F_{2,3}, ρ_G that of −j₁a₂ − j₂F + y₂F′ (q_d for each factor).

**Deduction of (D).**
1. The right side of (2) is in L¹: (FAM), and (L1) for the factors of ρ_G.
2. The left side has only bare terms, all in Reg by §1.4 and the projection. Theorem E′ gives Σ_fval(ρ_{b_f}) + P·val(ρ_CT) = Σ_f∫J_f + P·G(d), with G(d) := −∫j₁·∫a₂ − ∫j₂·∫F + ∫y₂·∫F′.
3. val(ρ_{b_f}) = V_f and P·val(ρ_CT) = CT_DR, by Lemma J, products, and vanishing of the scaleless completion labels (`jetVal_eq_zero`).
4. Multiply by setEConst. ∎

(L3) of GAP §5 is no longer a step: G(d) is a polynomial in the ∫q_d, and (L1) gives its limit. Lemmas 2, 3 and 4 of GAP are not used in this route.

**What (2) needs in Lean** is the same set of identities as the model side: Prop. I, W1, Theorem S, Theorem L, a₂. Only W2 is extra.

## 3. The laptop session's proof of B.6

*(First version; superseded for GAP v6 by `SETE-VALUE-UNIQUE.md` and `AUDIT-UNIQUE.md`. Kept as a record.)*

*Claim:* line value = regional value, because the continuation in free exponents s of all parameters is unique. **Holds [P], with one repair and two additions.**

| attack | result |
|---|---|
| step 1, "the cone is pointed, so the domain is non-empty" | **the reason is wrong.** The rays (1,0), (0,1) and (−2,−1) of one photon and one electron have a positive combination equal to 0. The domain is non-empty because of d: the conditions are ν_a, ν_x > 0, ν_a + ν_x > d/2, 2ν_a + ν_x < d. *Repair:* for real d > 0 every interior point of (d/2 + m)·Newt(U + F) lies in the domain (G0 (F3)) |
| rays that the cut a_i = 1 adds, h = 0 | no pole. For x_l = t^{v_l}, t → 0, the mixed-face lemma (`DR1-v2.md` §1) also holds in the cut fan: v⁺ and v⁻ lie in the same cone as v, so no ray has mixed signs. If v ≤ 0 and h = 0, then v = 0. If v ≥ 0 and h = 0, the slack is at least Σν_lv_l ≥ 1 for every numerator monomial |
| the same, by enumeration [CA], `cutrays_*.out` | eight families (e, f are mirrors), ray entries ≤ 2 (f3h, f3j also ≤ 3): the cut adds 7 to 11 rays, none with mixed signs. The only new ray with h = 0 has 1 on every electron and 0 on every photon. (This is the fan of Newt(U) + Newt(F), which is finer than the fan of Newt(U+F) in `SETE-VALUE-UNIQUE.md`; so the lists differ. Both have slack ≥ 1 there.) |
| labels with ν_b ≤ 0 on parent lines | Γ(ν_b)^{-1} times the integral is regular there: its pole on the ray e_b is simple, and all other hyperplanes have h ≠ 0. The lift by parts, Γ(s_b)^{-1}∫x_b^{s_b−1}f = −Γ(s_b+1)^{-1}∫x_b^{s_b}∂_bf, is an identity of meromorphic functions. **Must be added to the proof** |
| the irreducible numerator | `jetVal` takes −∂ at x₉ = 0, which acts on the polynomial before any integral. The same Schwinger monomials result. **Must be added** |
| 1/∏Γ(ν_e) constant in one value, ν + λw in the other | both are regular at the point, so only the value at λ = 0 matters |
| several rays through the physical point | none pass through it for ν ≥ 1. For ν_b ≤ 0 only the e_b do, each cancelled by its own Γ. So the function is holomorphic there in all variables and every line gives the same value |
| photon regulators only, as the regional value uses | a polar hyperplane that contains all of δ-space has a ray with photon entries 0; its slack is ≥ 1 at the point |

**(D4) for this value, a second proof of Lemma E [P].**
- *Common point.* If all terms converge at one common exponent shift s₁, then ∫|J||x^{zs₁}| is finite for 0 ≤ Re z ≤ 1, because |x^{zs₁}| ≤ 1 + |x^{Re s₁}|. It is analytic inside and continuous at 0, so ∫J = Σval. That 0 lies in the closure of the domain is exactly what is used.
- *But for the letter identities no common point exists:* they need photon exponents only, and that domain is empty (§2).
- *By regions it works.* On R_Q take the weight ∏a_i^{±z}, + on Q, − off Q. All terms converge for large z (laptop repair 1), the weight is ≤ 1, and one real variable z per region is enough.
- In Lean this needs continuation of integrals over cut regions, with boundary terms at a_i = 1. Lemma E needs neither.

## 4. Checks, and what is open

- Tests of §1: end of §1.6. Constants and rows: `formE/data.out`.
- The scans of single letters (`words_dlt4_*.out`, `w2_*.out`, `line.out`, `grp_uv_*.out`) stay valid, but **nothing depends on them now**.
- AE §3.3 found one monomial of the f3b letter P whose electron integral diverges for d < 4 at fixed a. With (2) only the whole letter matters, and it converges.

Open:
1. A second reader for §1.3–§1.6 and for the table of §2.
2. W2 at h ≠ 0: proved as a power series, not tested numerically.
3. Facet certificates for f1, f2a, f2b (3, 13 and 10 facets, floating-point hull) are not made.
4. (2) itself rests on the inputs of GAP §6: (H1)–(H3) are exact modulo a prime in part; (FAM) is open for b, g, h, i.

## 5. The options compared

| option | what must be proved | in Lean now | where the difficulty goes | lines [E] |
|---|---|---|---|---|
| (a) dr_f := setEConst·∫J_f + a share of κ(d)G | Σ∫J_f + G-terms = N·masters, inside `hasm` | certificates, bridges | the same lemma, moved from `hcross` to `hasm`, which would then depend on the letters | as (b″) |
| (b) IBP on J_f for every seed | subtraction and majorant for thousands of labels | – | not feasible | – |
| (b′) first version: Lemma E for every letter | facets, slacks and convergence of all letters | – | data of the letters | 2,600–6,100 + 500–2,000 generated |
| **(b″) bare terms only, finite dilations** | §1 and (2) | `lpIntegral_annihilator`, `jetVal`, `val_relation`; ST once written | the identities (2), shared with the model side | **2,400–4,600 + 100–300 generated** |
| (c) one line for bare terms and letters | a majorant along the line for each family | two-loop model `LadderBridge*` | eight new majorants | 8,000–20,000 |
| regional functional (GAP v6) | Lemmas 2–4 there | nothing | continuation on cut regions | not estimated |

**Cost of (b″) [E].**

| part | first version | by hand now | generated |
|---|---|---|---|
| T, Reg, val, Theorem E′ with products and projection; Lemma M | 600–1,300 | 550–1,000 | – |
| Theorem C (150–250); (1) and membership (300–500); Lemma S (200–350); Lemma J (300–600) | 500–1,300 | 950–1,700 | – |
| UV words, soft labels as terms with facets | 700–1,800 | **0** | 0 (before 500–2,000) |
| f1, f2a, f2b: certificates, insertions, CT as a polynomial in values | in the row above | 300–600 | 100–300 |
| b_f = labels + completion as densities, eight families; check 3 of §1.4 | 300–700 | 200–500 | not estimated |
| W2 at fixed a; the ring with Sym; assembly of (D) | 500–1,000 | 400–800 | – |
| **sum** | **2,600–6,100** | **2,400–4,600** | **100–300** plus the trace data |

- The upper end falls by a quarter, the lower end hardly. The real gain is that no hypothesis on letters is left, and that the only new certificates are three small ones.
- Largest uncertainty: Lemma J (jets with several derivatives) and the trace data with d symbolic.
- Not included: ST and the rest of G0 and HP, (FAM), and the identities at fixed a that the model side needs too.
- **Dependence:** Theorem C and Lemma J need ST §2 finished, and the edits of ST §5 (or `LineCore`), because `jetVal` and `val_eq_raised_sum` are stated for tree families today. §1.1, §1.2, (1) and Lemma S need only (F3).

## 6. Strictness

- dr mentions no master, no J_f and no letter. V_f is defined by integrals only.
- hDR holds for every dr (HP §1), so it checks nothing about dr. The real content is ∫J_f(d) → ∫J_f(4), and hcross.
- The filter l does not occur in the conclusion of `isFormFactorPair_vertexSetE_pauli_limit_of_cross` [L, read]. Restricting d weakens nothing.
- No circularity: §§1–2 use neither (HE₆) nor a master value.

## 7. Effect on the inputs of GAP §6

These changes concern the Lean route only. GAP v6 stays as it is.

| input | change |
|---|---|
| 12, 13, 14, 24 | replaced by §1 |
| 20 (L3) | not needed |
| 22 | only: whole letters converge at fixed a |
| 5, 6 (N) | real d > 4 |
| 7, 9, 10, 11, 21, 23 | unchanged, used at fixed a in (2) |
| 15 (FAM), 16–18 (L1) | unchanged |
| filter | real irrational d > 4, the same in hDR, hcross, hasm |

## 8. Next steps, with stop rules

1. **Second reader** for §1.3–§1.6 and §2. Stop if (1) or Lemma J fails for a label.
2. **Lean, only after approval, and independent of ST:** §1.1 and §1.2. Cap 1,000 lines.
3. After ST: Theorem C and (1) for f3h. Stop at 600 lines without membership of the bare density.
4. Lemma J for f3h before any other family.
