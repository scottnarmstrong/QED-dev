# The DR side of the cross statement: the simplest form for Lean

schemeB, 2026-12-24. Paper and offline checks only; no Lean, no commit. **Lemma E (§1) has had no second reader. The laptop session's proof of B.6 (`LAPTOP-LOWER-REVIEW.md`) is checked in §3.**
Marks: [P] argued here on paper; [CA] exact offline computation; [N] numerical; [L] in Lean (statement read); [E] estimate by reading, not measured; [O] open.
GAP = `ASSEMBLY-GAP-v5.md`; HP, G0 = `plans/hasm/PLAN.md`, `GATE0.md`. Scripts and outputs: `plans/schemeB/drside/`.

## 0. Recommendation

1. **dr as in HP, choice D:** dr_f = setEConst·(V_f + ct_f), with V_f the line-continued value, built from the facets of the Newton polytope (G0 §4).
2. **Real irrational d near 4**, with the filter of G0 §5. No condition on the sign of d − 4 is needed.
3. **On paper: B.6 holds,** by the laptop session's uniqueness argument. I tried to refute it and could not; one reason in it is wrong and is repaired in §3. So GAP §4 stands with the regional value, and choice D is legitimate now.
4. **In Lean: drop the regional functional** and prove GAP §4 for the line value itself. The facet relations, applied to the subtracted density, do this. It is **Lemma E** (§1): if a finite sum of terms is integrable, the sum of their line values is its integral. (D1) and the comparison B.6 then disappear, and no continuation in several variables occurs.

Cost of this step [E]: 2,600–6,100 lines by hand, 500–2,000 generated, besides G0 and the parts shared with the model side.

Weakest points: the facet lists of the letters, and convergence for terms with an exponential (§4).

## 1. Lemma E

**Terms.** A term is g(a, x) = c·(monomial)·∏_i P_i^{−s_i}·e^{−Φ} in photon parameters a ∈ (0,∞)³ and electron parameters x. The P_i have positive coefficients, Φ = 0 or a sum of quotients F/U and photon parameters. All bare densities, UV letters, exact soft labels and their products should be finite sums of terms; the on-shell rows have still to be compared with this form [O, finite].
Two terms may have different polynomials and different electron variables. Only the photon variables are common.

- For a ray μ = (p, q), p the photon part, let E_μ be the dilation field and |μ| the sum of its entries.
- The *slack* σ_μ(g) is the exponent of g on that ray, measure included.
- ρ_g(a) = ∫g dx. It is assumed to converge absolutely at each a > 0.
- val(g) is the line value.

**Hypotheses on each term.**
- (E-i) *Facets:* a finite list of rays such that all slacks > 0 implies absolute convergence.
- (E-ii) *Euler:* (E_μ + |μ|)g = σ_μ g + r. Here r is a finite sum of terms whose slack on μ is larger by at least 1, and no other slack is smaller. (This is (F1), (F2) of G0.)
- (E-iii) No slack on a ray with p ≠ 0 is 0 or a negative integer. For irrational d this means: a ray with d-coefficient 0 has slack > 0.

**Lemma E [P].** Let g_1, …, g_n be terms with R := Σ_k ρ_{g_k} ∈ L¹(da). Then Σ_k val(g_k) = ∫R da.

*Proof.*
1. *Operators on photon densities.* Integration by parts in x gives (E_p + |p|)ρ_g = ∫(E_{(p,q)} + |p| + |q|)g dx for every q. So a dilation of the photons can be computed on each term with any electron part.
2. Let Λ be the finite multiset of pairs (p, s): p the photon part of a listed ray of some term, s a nonpositive value that the slack takes there, or takes after steps of (E-ii). Take one copy for each listed ray, since two rays of one term can have the same p. By (E-iii) every s ≠ 0. Put A := ∏_{(p,s) ∈ Λ}(s − E_p − |p|). The factors commute.
3. *Each Aρ_{g_k} is in L¹.* On a ray μ of g_k use the factors with its p, with the electron part of μ. The factor with s = σ_μ removes the leading part, the next ones remove what is left, until the slack is positive. All other factors never lower a slack, by (E-ii). Then use (E-i).
4. *Line values.* val satisfies the relation ∫(E_μ + |μ|)g = 0 in the form val((E_μ + |μ|)g) = 0. So ∫Aρ_{g_k} = val(Ag_k) = (∏s)·val(g_k).
5. *The sum.* R is only in L¹, so it cannot be differentiated. Take a smooth ψ with compact support on the group of photon dilations and put R_ψ = ∫ψ(t)·(∏t_i)R(t·a)d^×t. Then R_ψ ∈ L¹, ∫(E_p + |p|)R_ψ = 0, and ∫AR_ψ = (∏s)·∫ψ·∫R.
6. Termwise ∫(Aρ_{g_k})_ψ = ∫ψ·∫Aρ_{g_k}, by Tonelli and step 3. Sum over k, use step 4, and divide by ∏s·∫ψ ≠ 0. ∎

**Remarks.**
- No bound on derivatives of J_f is needed, only J_f ∈ L¹.
- Nested soft pairs, UV subdivergences and the order −1 of f3h need no separate treatment. They only add pairs to Λ.
- The lemma works for UV and soft divergences together. A single photon cut-off does not: its UV and soft powers cancel in products unless d < 4.

**Exact example.** g = x(a+x)^{−d/2}e^{−x²/(a+x)}. One step on the ray (2, 1) gives (d−4)^{−1} times a convergent Beta integral, and that is the known value Γ(3−d/2)Γ(d−4)/Γ(d−3).
**[N]** `e_one.out`: ρ_1 − Mρ_M, two terms with different masses. Neither converges, the difference does. Integral and line values agree to 7 digits at d = 3.7, 3.9, 4.1, 4.3 and M = 2, 3.

## 2. GAP §4 with the line value

Read DR[·] := val(·). The steps become:

| GAP §4 | now |
|---|---|
| (D1) regularity | (E-iii), a finite check on rays |
| (D2) products | the steps can be done in each factor separately, and the convergent integrals factorize |
| (D3) renaming | relabelling of variables |
| (D4) integrable densities | Lemma E |
| step 1: V_f = ∫J_f + Σval(letters of f) | Lemma E for the terms of b_f − Σletters, with R = ∫J_f dx |
| step 2: Σletters = P(d)(F_{2,3} − J₃) | Prop. I(c), W1 and Theorem S are identities at fixed photon parameters. Lemma E with R = 0 turns them into identities of values |
| step 3: Lemma W2 | the same, R = 0 |
| (L3) of GAP §5 | Lemma E for the terms of q_d |

So additivity, products, renaming and (D4) all hold, and **no common direction is needed**, because the value does not depend on the line.

**Why a common line would not do it.**
- The letter identities hold after the electron integration. A weight on the electrons destroys them for λ ≠ 0.
- A weight on the photons alone has no convergent point: with d = d₀ + 2hλ and photon weight w, one-loop UV needs w > h and one-soft needs h > w. `dir.out` confirms this for all eight polynomials.
- Lemma E avoids the problem, because it uses the identities at λ = 0 only.

**What B.6 still contains.** b_f is written in Schwinger form on the parent lines; V_f is the sum over certificate labels. Needed: val of the Schwinger terms = Lee–Pomeransky value, and labels + completion = trace at real d (input 5 of GAP). Both are algebra plus the relation for the unit rays; the completion labels are scaleless, so their value is 0.

## 3. The laptop session's proof of B.6

*Claim:* line value = regional value, because the continuation in free exponents s of all parameters is unique. **Holds [P], with one repair and two additions.**

| attack | result |
|---|---|
| step 1, "the cone is pointed, so the domain is non-empty" | **the reason is wrong.** The rays (1,0), (0,1) and (−2,−1) of one photon and one electron have a positive combination equal to 0. The domain is non-empty because of d: the conditions are ν_a, ν_x > 0, ν_a + ν_x > d/2, 2ν_a + ν_x < d. *Repair:* for real d > 0 every interior point of (d/2 + m)·Newt(U + F) lies in the domain (G0 (F3)) |
| rays that the cut a_i = 1 adds, h = 0 | no pole. For x_l = t^{v_l}, t → 0, the mixed-face lemma (`DR1-v2.md` §1) also holds in the cut fan: v⁺ and v⁻ lie in the same cone as v, so no ray has mixed signs. If v ≤ 0 and h = 0, then v = 0. If v ≥ 0 and h = 0, the slack is at least Σν_lv_l ≥ 1 for every numerator monomial |
| the same, by enumeration [CA], `cutrays_*.out` | eight families (e, f are mirrors), ray entries ≤ 2 (f3h, f3j also ≤ 3): the cut adds 7 to 11 rays, none with mixed signs. The only new ray with h = 0 has 1 on every electron and 0 on every photon |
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

- **(E-iii), bare densities [CA]** (`line.out`, from `dr1/`): every ray with d-coefficient 0 is a unit vector with slack ≥ 1, all ten families.
- **(E-iii), UV words, each alone [CA mod p, d = 4, ray entries ≤ 2]** (`words_dlt4_*.out`): on every ray where the slack at d = 4 is ≤ 0, it is 0 there with nonzero d-coefficient. Done: all words of a, c, d; 1, P, B of b; 1, P, Q of g; 1, P, A, B of i; 1, P, A, PA of j. Added later the same day (`w2_*.out`, `collect.out`): the remaining UV words of b, g, i; all 16 words of h; all soft words of b, g, i, j. 0 failures. The least slack at d = 4 is 0, for h −1 (ray (−2,0,0,−1,0,0), d-coefficient not 0). So every word of the eight families is done; e and f follow by reflection. In a, c, d no word has a soft ray of slack ≤ 0.
- **Facet lists [CA]** (`facets.out`): 17 to 27 facets for the bare families; the m = 0 facets are unit vectors. The integer double description closes on the monomials of G. G0 has the same counts from its own run.
- **[N, d = 4]** (`grp_uv_*.out`): soft terms summed over their compatible UV letters have UV margin ≥ 1, for b, g, h, i. Not needed for Lemma E. f3j was not run.

Open:
1. (E-i) for terms with an exponential and several polynomials. The bare case can be reduced to Lee–Pomeransky form by the overall scale. A letter is a product of a block, a reduced graph and labels, each with 2 to 5 variables; the reduction has to be done for each kind.
2. (E-ii) with the exponential: E_μe^{−Φ} brings down E_μΦ, which is bounded by a constant times Φ. On rays with Φ → ∞ the exponential must absorb it. Sketched only.
3. (E-iii) for the soft words and two-soft labels; and for monomials of a density one by one, whose slacks can be lower than that of the sum.
4. Convergence of ρ_g for single monomials of the massless blocks.

## 5. The options compared

| option | what must be proved | in Lean now | where the difficulty goes | lines [E] |
|---|---|---|---|---|
| (a) dr_f := setEConst·∫J_f + a share of κ(d)G | Σ∫J_f + G-terms = N·masters, inside `hasm` | certificates, bridges | the same Lemma E, moved from `hcross` to `hasm`. Honest, but `hasm` would then depend on the letters | as (b′) |
| (b) IBP on J_f for every seed | subtraction and majorant for up to 7,348 labels per family | – | not feasible | – |
| **(b′) only the facet relations on J_f: Lemma E** | §1 | `lpIntegral_annihilator`, `jetVal`, `SetEInterior` | facet data of the letters | **2,600–6,100 + 500–2,000 generated** |
| (c) one line for bare terms and letters | common strip, a majorant of the subtracted density along the line, each letter evaluated | two-loop model `LadderBridge*`, 3,572 lines for one graph | eight new majorants | 8,000–20,000 |
| regional functional (GAP v5) | (D1)–(D4), and B.6 by §3 | nothing | continuation on cut regions, uniqueness in all exponents | not estimated |

**Cost of (b′) [E].**

| part | by hand | generated |
|---|---|---|
| Lemma E, generic (dilations, averaging, induction on slacks) | 600–1,300 | – |
| (E-i), (E-ii) for terms with exponentials; Schwinger = Lee–Pomeransky value | 500–1,300 | – |
| UV words, soft labels, lower functions as terms; their facets | 700–1,800 | 500–2,000 |
| b_f = labels + completion as terms, eight families | 300–700 | not estimated |
| Lemma W2 and assembly of (D) | 500–1,000 | – |
| **sum** | **2,600–6,100** | **500–2,000** plus the trace data |

Not included: G0 §4 (1,200–2,500 lines), the rest of HP, (FAM), and Prop. I, W1, Theorem S, which the model side needs too.

## 6. Strictness

- dr mentions no master, no J_f and no letter. V_f is defined by integrals only.
- hDR holds for every dr (HP §1), so it checks nothing about dr. The real content is ∫J_f(d) → ∫J_f(4), and hcross.
- The filter l does not occur in the conclusion of `isFormFactorPair_vertexSetE_pauli_limit_of_cross` [L, read]. Restricting d weakens nothing.
- No circularity: §§1–2 use neither (HE₆) nor a master value.

## 7. Effect on the inputs of GAP §6

| input | change |
|---|---|
| 12, 13 (D1) | replaced by (E-iii); on paper they stay valid |
| 14 (D4) | replaced by Lemma E |
| 15 (FAM) | real d near 4 is enough |
| 5, 6 (N) | real d |
| 7, 9, 10, 11 | unchanged; used at fixed photon parameters and real d |
| 20 (L3) | follows from Lemma E and 16–18 |
| B.6 | paper: §3. Lean: Lemma E and the end of §2. Under choice D it is an input of hcross |

## 8. Next steps, with stop rules

1. **Second reader for Lemma E,** steps 3 to 6, tried on f3b (nested pair) and f3h (order −1). Stop if some Aρ_{g_k} is not in L¹; the fallback for that family is (c).
2. **Offline, f3h complete:** list all terms, their facets, slacks and the set Λ; check (E-i) to (E-iii). Stop if a slack is an integer ≤ 0.
3. **Lean, only after approval:** G0's pilot (F1)–(F4) first, then generic Lemma E in the Lee–Pomeransky case. Cap 1,000 lines.
