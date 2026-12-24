# The soft-sum identity E = 0: proof, version 6

schemeB, 2026-12-24. Offline, no Lean, no commit.
**Version 6** = version 5 with the changes of §18 (laptop session's review: version 5 holds, no result changes): the general form of Lemma P1, renaming with regulator powers, two more faces in the f3j remark, the list in step 4 (i) of Lemma P0′, and a pointer to Proposition C. Version 5 stays as it is.

**Version 5** = version 4 with the changes of §17: the definition of T_D (marked-word label, k₁·k₂ at its true order), the laptop session's items T1, T5, T6, a new proof of Lemma P1 for the cases that occur, the range of step 2 of Lemma P0′, the photon-2 remark for f3j, and the renaming of photons needed when f3e is replaced by f3b. No theorem and no constant changes. Version 4 stays as it is.

**Version 4** = version 3 plus the repair of the laptop session's point 8 (`REVIEW-GAP-laptop.md`): the sharp factor of a UV letter contains the **photon** parameters of the block only (D-70.1, DECISIONS.md D-70 item 1), not all its lines. Rule 1 is corrected, Lemma P0′ is re-proved with Proposition I(b), and every later use of the factor is checked (§16). Version 3 stays as it is. Sections 0–15 are those of version 3 except where §16 says otherwise.

Version 3 (section 15) included the repairs from **both** audits of v2. `PROOF-SOFT-v2.md` stays as it is for the record. Section 15 lists those changes.
- **Astra:** `plans/astra3/RESULT2.md`, V2CHECKS, S2.
- **The laptop session:** `SETE-SOFT-AUDIT.md`, verdict SOUND WITH GAPS, summary in `LAPTOP-AUDIT.md`.

Companion files in this folder:
- `H3-v4.md`: the definition of the letters, the forest lists and the obligations of each packet;
- `ASSEMBLY-GAP-v3.md`: the point (d, 0, ∞), the cross statement that replaces hresM and hresD, and the counterterm share of dr_f; `DR1.md`, `DR1-v2.md`; `CTDR.md`.

This file cites no other proof file: not PROOF-SOFT, not PROOF-TWOSOFT, not CORRECTIONS-SOFT, and no hypothesis (H4).

**Marks.**
- [P] proved here.
- [CA] exact computer algebra in Q[d] or Q(d), with d a variable.
- [X] exact at points of a finite field, at d = 4 and d = 823746551237 unless stated.
- [N] numerical.
- [I] proved in the file named.
- [A] argued, not proved.
- [H] hypothesis.

## 0. What is claimed, and at which level

**Levels.**
1. *Labels.* Identities between soft labels (products of exact soft propagators). Their coefficients are densities in the hard photon parameters, taken after the electron integration. **E = 0 is of this kind.** It holds at every fixed positive value of all photon parameters.
2. *Fixed hard parameters.* Lemmas F1 and F2 (section 8) hold for hard photon parameters in a compact set of (0, ∞), and for complex d near 4. The constants depend on that compact set.
3. *Regulated integrals.* On the model path, E = 0 is used exactly at each (4, λ, Λ). Section 9 proves this through a symmetric cutoff a_i > η (Lemma R_η). It needs no uniformity in λ. By Proposition C of `IPRIME-SOFT.md` no cutoff is needed: every term converges absolutely at fixed (4, λ, Λ).
   At (d, 0, ∞) there is no common domain of convergence. One linear functional for all terms is needed; `ASSEMBLY-GAP-v3.md` §4 gives "product DR" with (DR1) proved in `DR1.md`.
4. *Not claimed.*
   - (FAM): a majorant in all parameters together, including hard parameters near 0 or ∞, and the mixed UV–soft region of Lemma F2 (e).
   - The majorants of j₂ and y₂ beyond Lemma F2 (c), (d).
   - (HE₆), hresM.
   - hresM and hresD are to be replaced by one cross statement (`ASSEMBLY-GAP-v3.md` §1); dropping hresD alone would leave the masters unused.

**Theorem S [P, under (H1)–(H3)].** For the letters of section 1,

    Σ_{f ∈ b,e,g,h,i,j} (soft terms of f)  =  S₁J₂ + S₂F,       F = F_{2,1},   J₂ = K_{2,2} − S₁F,        that is E(u) = 0,

as an identity of densities at fixed photon parameters, symmetrized over the names of the photons.
- With the names of section 5 (the soft photon named first, the hard photons by first opening) the one-soft part needs no symmetrization. **The family integrands of the packets do not have these names, and f3e is often replaced by f3b.** Section 5 ("Renaming") says how the identity is then to be read.
- On the model path the identity integrates exactly against any weight that is symmetric in the photon names and makes every term absolutely integrable. Lemma R_η supplies such a weight.
- Integrating against one symmetric joint weight is not the same as multiplying lower integrals that are regulated separately. The second needs a prescription that factorizes. The weight of Lemma R_η is a product over photons, so it factorizes.

**Hypotheses.**
- **(H1) Letters.**
  - The letters are those of section 1, in the order given there.
  - T_D is the marked-word letter c_D·Λ_D of rule 2; p·k is written as (K − D)/2 (rule H3-0).
  - Soft letters are undamped, and they act only on compatible UV terms (rule 5).
  - The **same rules** hold on both sides, that is also in S₁, S₂ and K. (Astra's counterexample: a cutoff in T_C alone changes S₁K_{2,2} but not S₁J₂.)
- **(H2) Rows.**
  - One-loop self-energy: the true on-shell mass row with Ins = M/2 + cG, and the sharp kinetic row.
  - One-loop vertex: sharp.
  - Two-loop self-energy: sharp mass.
- **(H3) Identification**, in the long reading of both audits. Each packet's integrated letters, with their UV factors, signs and exponentials, must equal the full chain representatives of the marked words, with the marked-word labels of section 6. Alternatively, they may give the same combined subtraction after explicit cancellations, listed one by one.
  - This includes the charge-side and lower functions, the common normalization, and the same operations on dummy photon names.
  - A common rule alone does not supply this.
  - `H3-v4.md` §3 turns it into the obligations O1–O12 and gives the status of each.

| statement | section | status |
|---|---|---|
| projector | 2 | [P] |
| rows: one pole with residue ∏κ; Z₁ = Z₂ at fixed photon parameter | 3 | [P] |
| one unit insertion has no F₂ face (p·k = (K − D)/2; after the electron integration) | 4 | [P] |
| one-soft sum = S₁K_{2,2} (on F₂, for the configurations of Lemma S) | 5 | [P] |
| two-soft sum F₂ = F ⊗ F₁/8, label by label, in marked-word labels | 6 | [P] |
| UV terms with a soft photon inside a block with sharp subtraction in that photon need no letter | 7 | [P] (Lemmas P0′, P1) |
| on-shell row part of a one-loop self-energy with a soft photon (f3h A, B; f2b A) | 6, 7.3 | [P]: it is the soft row of Theorem 2, treated by the label table |
| their letters vanish: f3j | 7 | [P + CA] (Lemma W) |
| their letters vanish: f3i, f3g | 7 | [X], finite list of rays; not needed, by P0′ |
| Lemma V, the listed cases only | 7 | [P + X] |
| nested terms, S₂, E = 0 | 7 | [P] |
| integrability for one or two soft photons, F₂ and F₁ densities, fixed hard parameters | 8 | [P] |
| integrability in the mixed UV–soft region | 8 (e) | [A]; part of (FAM) |
| finite regulator a_i > η, E_η = 0 | 9 | [P], given Step 0 |
| F, F′, j₁ as single densities for complex d | 10 | [P] |

## 1. Conventions and letters

**Chain.**
- Electron mass 1, p² = 1, S(P) = (P̸+1)/(P²−1).
- Symmetric frame p_± = p ± q/2, p·q = 0, first order in q. Incoming momentum p_−, outgoing p_+. H = p̸+1, H_± = p̸_±+1.
- A soft line with open soft momentum K has D_K = K² − 2p·K and D_{K,±} = D_K ∓ q·K.
- For two soft photons, D₁, D₂, D₁₂ belong to K = k₁, k₂, k₁+k₂, and **D₁₂ = D₁ + D₂ + 2k₁·k₂**.
- Photon factors 1/k_i² are often left out. [i,j,k] := D₁^{−i}D₂^{−j}D₁₂^{−k}.

**Orders.** k ~ ρ, D ~ ρ. Orders are counted at d = 4: for n soft photons, ω = 4n − 2n − (soft poles) + (powers of k).
- d is kept in all coefficients and in the common factor ∏a_i^{(4−d)/2}, which is restored after the extraction.
- ω_i is the order in k_i alone, with everything else fixed.

**Density.** A photon has e^{−a k²} (Euclidean) with parameter a. "Density" means: integrated over all momenta and electron parameters, at fixed photon parameters.
σ_i := 1/(k_i²D_i²). A Wick rotation gives σ = −(Euclidean label (1,2)), so S₁ := 4σ ↔ −4J(1,2).

**Rule H3-0 (`H3-v4.md` §1): p·k only.** Before orders are counted, p·k_i is replaced by (K_i − D_i)/2. Here p·k_i and D_i have order 1 and K_i has order 2, so neither term has lower order than p·k_i.
- **k₁·k₂ stays as it is and counts at its true order 2.** It is not replaced by (D₁₂ − D₁ − D₂)/2 for a truncation: the three monomials have order 1, and only their sum has order 2. Truncating them one by one would add, per unit coefficient of 2k₁·k₂[3,1,1], the finite amount π²/8 (`H3-v4.md` §1; `k12/k12_unit.out`).
- Orders: ω = 4 + (powers of k in the numerator) − (soft poles) for two soft photons, ω_i = 2 + (powers of k_i) − (D_i poles) for one. K counts as two powers. **The photon factors 1/K are not counted**: they are the −2 per photon inside the constants. Check: [2,1,1]/(K₁K₂) has ω = 0, σ has ω_i = 0.
- For T_C: first expand in k_i (k₁·k₂ has order 1 in k_i), then average over the directions of k_i transverse to p, then substitute p·k_i, then truncate. This is a Taylor expansion with D_i exact; no cancellation between orders occurs.
- The two audit examples:
  - *Lemma M:* 8p·k/D³ + 4/D² = 4K/D³, with ω = +1. Only p·k occurs.
  - *Astra's Z:* Z = [3,0,1] − [3,1,0] + [2,1,1] + 2k₁·k₂[3,1,1] ≡ 0 as a function, so its leading coefficient and its letter are 0.

**Letters, in this order.** For a family density N:
1. **UV letters first.** T_γN = e^{−Σ_{photons of γ}a} · (leading UV coefficient): the exact block power and **the photon parameters of the block only** (D-70.1). The electron parameters of the block are not damped.
   - For a one-loop self-energy (D2): T_A = Ins·[u f_d + ρ_d]e^{−Vx²} + u[N s_d − cG f_d]e^{−a_A}.
   - Two-loop self-energy, P: sharp mass (D3).
   - Nested blocks: (D4). The order is that of the D-70 rulings: inner block first, **except that D-70.2 (P before A) rules in f3j**, the only family where the order matters (T1). Each photon is damped once.
   - The exponential stands outside, as a factor. A soft letter that follows acts on the undamped coefficient. Soft letters have no damping of their own.
2. **D, two soft photons.** T_DN := c_D·Λ_D. Λ_D is the marked-word label of the family (table of section 6, with the soft row where present), with each D₁, D₂, D₁₂ and each K exact at q = 0. c_D := lead_D(N)/lead_D(Λ_D) is the coefficient at the true leading order, ω = 0. It depends only on the function N. By section 5 it is free of the soft variables.
   For a sum of several marked words (chain level, section 6) this is Σ_w c_w ⊗ (label w).
3. **C, one soft photon.** T_{C_i}N is the sum of the terms with ω_i ≤ 0 of the expansion described under rule H3-0. D_i is kept exact, and nothing but k_i is expanded.
   [Added by packet scheme, 2026-12-24:] in the parameters the packets write this letter as c_C·Λ_C. After the electron integration the two agree by Lemma B (§8), and not before it.
4. **Nested: T_{DC_i}N := T_{C_i}(T_DN)**, with T_DN as it stands: exact denominators, exponentials outside. It is not the product of leading coefficients.
5. **Compatibility.** A soft letter T_X (X = {i} or a pair) acts on a UV term T_SN only if no block of S contains a photon of X, **with one exception**: the on-shell row part Ins·[u f_d + ρ_d]e^{−Vx²} of a one-loop self-energy block whose photon is in X. That part is not damped in the soft photon (e^{−Vx²} → 1 as a → ∞ at fixed α), it is the soft row of Theorem 2 and (3), and the soft letters act on it. A block that contains one soft and one hard photon overlaps X and is in no forest with it.
   This is what the packets' forest lists do (in f3h the forests {D,A}, {D,C,A}, {E,B}, {E,C,B} carry the row part, and since T_C fixes it, they cancel pairwise; f2b likewise). Lemma P0′ shows that the sharp terms left out need no letter; Lemma V shows that, where packets do include sharp parts of such forests, it makes no difference.

**Soft terms of N:**

    Σ_i T_{C_i}N_c + Σ_D (T_DN_c − Σ_i T_{DC_i}N_c),

where N_c is the sum of N and of the UV terms compatible with the letter in question.

*Where rule 4 matters (laptop finding 8b; `H3-v4.md` §1).*
- In f3b, f3e and f3j, the exact T_C(T_D) is again one product label [2,2,0], so a packet that lifts the product is correct there.
- In f3h and f2b it is not, and rule 4 is needed. T_{C₁} of the h pair is found from 1/D₁₂ = 1/D₂ − (D₁ + 2k₁·k₂)/D₂² + …; the transverse average replaces k₁·k₂ by (p·k₁)(p·k₂); and p·k₁ = (K₁ − D₁)/2. This gives

      T_{C₁}([3,0,1] − [3,1,0]) = −(1 − p·k₂)[2,2,0]                     [CA, `soft/tc_labels.out`, symbolic d]          (1)

- The product coefficient alone (−[2,2,0]) leaves p·k₂[2,2,0]. That term has ω₁ = 0, so it is a one-soft edge. With the product rule it stays and gives ∫da₁/a₁. [N] (laptop): at a₁ = 1000 it is −1.05·10⁻⁴ against −8.2·10⁻⁷, a tail 1/a₁.

**S₂.** Let X_{F₁} := Σ(T_D − T_{DC₁} − T_{DC₂}) over the two-loop charge graphs f2a, f2b with the same rules, and P₁(γ^μ) = 8. Then **S₂ := S₁² + X_{F₁}/8** (section 7, (5)).

## 2. Projector

**Lemma P [P].** Let T = tr(Hγ_μHV^μ), Y = Π^{ab}tr([γ_μ,γ_a]∂_{q^b}(H_+V^μH_−)) with Π = g − pp, and P₂ = Y − (d−1)²T. Then

| V^μ | T | Y | P₂ |
|---|---|---|---|
| γ^μ | 8 | 8(d−1)² | 0 |
| p^μ | 8 | 8(d−1) | −8(d−1)(d−2) |
| q^μ | 0 | 0 | 0 |

So P₂ is a fixed multiple of F₂ on covariant vertices.
*Proof.*
- Hγ^μH = 2p^μH gives T.
- The derivative acts on H_±. For each transverse a, the trace for γ^μ is 8 for μ along p and for each transverse μ ≠ a, which gives (d−1)·8(d−1).
- For p^μ each a gives 8.
- For q^μ the derivative sets μ = a in the commutator. ∎

The raw P₂, with its factor 8(d−1)(d−2), is what every table must carry (`H3-v4.md` §2). The 1/(8(d−1)(d−2)) is in setEConst.

**Scalars (restricted, Astra).** After the soft integration at fixed photon parameters:
- a scalar is s(0) + O(q²);
- a vector ∫k^α(…) is Ap^α + Bq^α.

So P₂[s·γ^μ] = 0 for the **leading scalar times a covariant block**. This does not remove a denominator derivative against every numerator: the average of (k·q)[γ^μ, k̸] is (k² − (p·k)²)[γ^μ, q̸]/(d−1), which is in general not zero. The one case used, the unit exception of Lemma M (b), is computed there directly.

**Eikonal identity.** Hγ_νH = 2p_νH, and the same with ±.

## 3. Rows

Let Σ(P) = A(P²)P̸ + B(P²) be a one-loop self-energy at fixed photon parameter b, analytic near P² = 1 (section 8, Step 0). Let m = A(1) + B(1), and let w be its sharp kinetic coefficient in chain sign (w = −W♯ of ROUTE-A). Put L = P̸ − 1, N = P̸ + 1, D = P² − 1.

**Lemma R [P].** Σ − m − wL = L·Z(P), with Z(P) = A − w + N·C(D) and C(D) = (A+B−m)/D. At D = 0, ZN = κN with

    κ = A(1) + 2A′(1) + 2B′(1) − w = Σ′_os − w.

All matrices on one line commute. So several rowed self-energies on one line give (∏Z)·S: **at most one pole, with residue ∏κ.** No statement that the residue is nonzero is made or needed. ∎ (NL = D.)

**Lemma W [P].** The sharp vertex constant is −wγ_ν at the same b. A one-loop end block X_ν (soft vertex inside, zero soft momentum, sharp part removed) satisfies HX_νH = −κ·2p_νH.
*Proof.*
- Sγ_νS = −∂_νS on each electron line, so the vertex is −∂_νΣ and the sharp vertex is −∂_ν(wP̸).
- ∂_νΣ = Aγ_ν + 2p_ν(A′p̸ + B′), Hγ_νH = 2p_νH and Hp̸H = 2H.
- Hence H(−∂_νΣ + wγ_ν)H = −[2A + 4(A′+B′) − 2w]p_νH = −2κp_νH. ∎

*Two-loop ends.* Any X_ν built from γ_ν, p_ν, p̸ satisfies HX_νH = s·p_νH with some scalar s (the commutator [γ_ν, p̸] drops out). The value of s is not needed: such an end occurs only with μ bare, and then there is no F₂ (section 5).

**Sharp values and the insertion (Astra) [P].** With h = d/2:
- W♯ = 2(d−2)b^{1−h}/d, Q♯ = 2d b^{1−h}/(d−2), L₀ = 2(d−1)b^{1−h}/(h(h−1)), stripping e^{−b};
- ∫s_d = 0, Q♯ − W♯ = L₀, W♯/L₀ = (d−2)²/(4(d−1)) = c.

This is (D1): M/2 = Ins − cG after the electron integration [CA, `soft/v2_checks.out` item 2].

**Two-loop self-energy blocks.** Their mass row is sharp, so Lemma R does not apply. Write the block minus its letters as m_res plus a function that vanishes on shell; the latter is handled as in Lemma R. **What is left is m_res times the soft photon over one unit insertion**, which is Lemma M.

## 4. One unit insertion

**Lemma M [P].** With p·k written as (K − D)/2, and after the electron integration, the soft photon over the tree with one unit insertion on a soft line has no F₂ term at ω ≤ 0, for each side separately.
*Proof.* S·1·S = 2S/D + 1/D, since N² = 2N + D.
- (a) *First term:* 2/D times the tree. Modulo H_+ on the left and H_− on the right, the tree numerator is 4p_+·p_−γ^μ − 2p̸_−k̸γ^μ − 2γ^μk̸p̸_+ + O(k²).
  - The first term has no F₂.
  - In the linear terms the average is k → r p + Bq, with r = p·k. Using p̸_−p̸γ^μ ≡ 2γ^μ − p_−^μ and γ^μp̸p̸_+ ≡ 2γ^μ − p_+^μ, they give 4r p^μ plus γ^μ, and the Bq part gives only q^μ.
  - A q-derivative of the denominators times the linear term is ∝ ⟨k^μ k·q⟩, so only q^μ.
  - So the p^μ coefficient is 8r/D³.
- (b) *Contact term* at k = 0: 2γ^μp̸_+/D² ≡ 2(2p_+^μ − γ^μ)/D², so 4/D². The other side gives 2p̸_−γ^μ, the same.
- (c) *Sum:* r = (K − D)/2, so 8r/D³ + 4/D² = 4K/D³ − 4/D² + 4/D² = 4K/D³, with ω = +1. Hence T_C of the unit insertion is zero, and nothing is left over. ∎

(c) is a statement about the letter only because of H3-0, here for p·k; k₁·k₂ does not occur, since there is one soft momentum. With naive counting both terms of (a) and (b) have ω = 0. They would be kept, and 4K/D³ does not integrate to zero (laptop finding 3).

**"No letter" is a statement after the electron integration (T5).** The insertion coefficient (m_res, a sharp mass) and the identity (c) are for densities in the photon parameters. In the electron parameters the terms with an insertion are not zero on the soft face. So a packet must not drop them there: **PC, PAC, PBC of f3i are not zero pointwise, and they stay in the list** (`H3-v4.md` §3b).

**Two insertions.** S³ = 4N/D³ + (N+2)/D². Summed over the three distributions around μ, the F₂ coefficient at ω = −1 is −8/D³, not zero. This is the V12 term of section 11. [N] laptop: −8/D³ confirmed.

## 5. Counting, and the one-soft sum

Delete the hard photons. The 2n soft vertices and μ form the *skeleton* word, with 2n gaps. *Hard intervals* are the connected unions of hard spans.

**Lemma S [P].**
- (a) A hard interval with m ≥ 1 skeleton vertices hides m − 1 gaps.
- (b) A hard interval with m = 0, that is a self-energy on a soft line, splits a gap and adds one pole. **Its on-shell-subtracted part** is removed by its row (Lemma R). The exception is the sharp-mass two-loop self-energy of section 3, which leaves m_res.
- (c) Suppose the skeleton has a gap with no open soft photon (*reducible*) and the graph is irreducible. Then some hard interval has m ≥ 2.

*Proof.* (a) and (b) are clear. (c): if no interval contains both ends of that gap, some point of the gap lies outside all intervals, and the graph can be cut there. ∎

So after the rows, ω ≥ Σ_{m≥1}(m−1) ≥ 0, and ω ≥ 1 for a reducible skeleton (at most 2n − 1 soft poles). At ω = 0:
- the skeleton is irreducible and all m ≤ 1;
- no k is left in a numerator (p·k counts as (K − D)/2 by rule H3-0, and k₁·k₂ has order 2, so a term with it has ω ≥ 1 unless it carries an additional pole; the poles are counted in Lemma S);
- each hard interval is taken at zero soft momentum.

The only exception is m_res.

**Values at ω = 0 [P], for the leading grouped terms.**
- Between two consecutive nodes stands H_±, with p_+ after μ and p_− before it.
- A bare soft vertex gives 2p_±·(·), an end block −κ·2p_±·(·), a one-loop self-energy +κ. A two-loop end gives its scalar s from section 3.
- μ gives H_+V^μH_−, with V^μ = γ^μ or the hard vertex block.
- Each soft photon joins two vertices. The contraction is 4p_+·p_− = 4 + O(q²) for a photon across μ, and 4p_±² = 4 for a photon on one side.

Hence, for the leading grouped terms,

    face at ω = 0  =  4ⁿ · Σ_{irreducible skeletons w} (label w) · (product of the scalars) · H_+V^μH_−.            (2)

**Naming (laptop finding 8a).** Name the soft photon first, and the hard photons by the order in which they open along the electron line. With these names the one-soft configurations below cancel family by family in the sum b + e + h, without symmetrization.

**Renaming, and f3e replaced by f3b (needed for the packets).** Each packet has its own names of the three photons, so the sum over the families is not a pointwise identity of the packet integrands g_f(a₀, a₁, a₂). Two facts make it usable:
1. *Reflection.* The word of f3e is 0 1 1 2 0 2, that of f3b is 0 1 0 2 2 1. Read backwards, with the names 2, 0, 1 of f3e called 0, 1, 2, the first is the second. So after the electron integration g_e(a₀, a₁, a₂) = g_b(a₂, a₀, a₁), term by term (blocks A, B, P, D, E of f3b go to B, A, P, D, E of f3e).
2. *Family integrals.* For a weight w that is symmetric in the photons, and a permutation π, ∫w·g = ∫w·(g∘π) for every absolutely integrable g. So photons may be renamed in each family integral separately, and ∫w·g_e = ∫w·g_b.
3. *At (d, 0, ∞) with regulator powers.* The weight ∏a_i^{δ_i} is not symmetric when the δ_i differ. Then the exponents must be permuted together with the photons: with (π·)_{π(i)} := (·)_i on regions, exponents and arguments, I_{πQ}[πg](d, πδ) = I_Q[g](d, δ). For f3e and f3b, by fact 1, the exponents (δ₀, δ₁, δ₂) of f3e become (δ₂, δ₀, δ₁) for f3b. At δ = 0, after the sum over Q, this makes no difference.

Therefore, with Sym g := (1/6)Σ_π g∘π:
- Sym g_e = Sym g_b, so 2·Sym g_b may stand for Sym g_b + Sym g_e;
- **without symmetrization or renaming, 2g_b + g_h does not cancel**: with the names above, b = −κ₁V₂ and h = κ₁V₂ + κ₂V₁, so 2b + h = κ₂V₁ − κ₁V₂. This is antisymmetric in the two hard photons, not zero, and its symmetrized value and its integral against a symmetric weight are 0.

A statement that uses ∫g_e = ∫g_b (as the merged Lean theorem does) must therefore **either** rename the photons in the family integrals first, **or** state E(u) = 0 for the symmetrized integrand. In either case each term that is moved must be absolutely integrable by itself: with w = w_η of section 9 this holds for all terms; at η = 0 only for whole subtracted families.

**Theorem 1 [P].**
- On the F₂ side: Σ_f T_Cf|_{F₂} = S₁ ⊗ K_{2,2}.
- On the charge side at two loops: Σ T_Cf|_{F₁} = 8S₁ ⊗ K_{1,1}, without the letter of the whole graph.

*Proof.* For n = 1 the only irreducible skeleton is s μ s, with label σ. For F₂ with two hard photons:
- *Both hard photons in the μ-block.* The κ-product is 1. V runs over the crossed and the nested two-loop vertices, with all positions of μ. The UV letters are compatible (rule 5): they act on hard variables only. The sum is 4σ ⊗ K_{2,2} (families i, j).
- *One hard photon v around μ, the other, o, elsewhere.* o is a self-energy on the left or right soft line (h, twice), or an end block on the left or right (b, e).
  - The values are κ_o(1 + 1 − 1 − 1) = 0, all with the same F₂(V_v). **This is Z₁ = Z₂.**
  - With the naming above: b = −κ₁V₂, e = −κ₂V₁, h = κ₁V₂ + κ₂V₁, so the sum is 0 [laptop C].
  - With an arbitrary fixed naming, or with f3b in the place of f3e, the sum is a difference that vanishes after symmetrization ("Renaming" above).
- *μ bare.* All ends and self-energies are scalars, so (2) gives a scalar times γ^μ: no F₂.
  - A two-loop self-energy leaves in addition m_res times one insertion: no F₂, by Lemma M (after the electron integration).
  - The compatible two-loop UV letters P, PA, PB contract a whole interval. They leave a tree or one insertion: the same conclusion.
- *Everything else* has ω ≥ 1.
- *All three photons soft* (no hard photon): μ is bare in every skeleton, so at ω = 0 (2) gives a scalar times γ^μ, no F₂; a soft row adds order ≥ 1 by (3) and leaves a scalar 2/D at ω = −1. Every letter is a soft label times a hard factor whose own F₂ has no order ≤ 0 on that face. So bare and letters have order ≥ 1 there, and no letter is needed [laptop N: order 1 in b, e, g, i, j; h scan passes]. (`H3-v4.md` §3a.)

Charge side, one hard photon: outside the μ-block the four values cancel as before, and inside it gives K_{1,1}. All self-energies there are one-loop, so there is no m_res. ∎

The families a, c, d, f have no soft face. g has no one-soft face: T_C[1,1,2] = 0 [CA]. (Table of singleton gaps: `plans/astra3/CHAIN.md` §4.)

## 6. The two-soft sum

**Theorem 2 [P].** Σ_f T_Df|_{F₂} = F ⊗ (1/8)ΣT_D(f2a + f2b)|_{F₁}. It holds label by label, in the marked-word labels with exact denominators, at fixed hard photon parameter, and with all rows. It also holds if the rows of the *soft* photons are left out on both sides.
- Equal additions to D and DC (the h extra pair of section 7) are deleted first.
- A different choice of individual letters needs its own matching, `H3-v4.md` §6.
- With f3b in the place of f3e, [2,1,1] becomes [1,2,1], the same label with k₁ and k₂ exchanged. So Theorem 2 then holds after symmetrization in the soft photons, or after renaming the photons in the family integral (section 5, "Renaming").

*Proof, without soft rows.* n = 2, one hard photon h with its rows. By (2) and Lemma S:
- *h around μ.* The value is 16·(label w)·F for each irreducible two-photon word w with μ in one of its three gaps. Each pair (word, gap) occurs exactly once among the families.
- *h elsewhere.* μ is bare, so there is no F₂.

On the charge side, (2) gives 16·8·(label w) for the same pairs. On the F₂ side at two loops μ is bare, so the sharp vertex constant of h contributes nothing. The labels, with chord 1 opened first:

| word | μ gap | family | label |
|---|---|---|---|
| 1212 | 1, 2, 3 | e, g, b | [2,1,1], [1,1,2], [1,2,1] |
| 1221 | 1, 2, 3 | h, j, h | [3,0,1], [2,0,2], [3,0,1] |

*Soft rows.* If a soft photon s forms a one-loop self-energy, its on-shell row is −Σ_os(k_s) times the graph with a unit insertion, and

    Σ_os(k) = 2/D + (d−2)K/(2D) − (d−2)/2,        of orders 1, 3, 2, the photon factor included.          (3)

- The other soft photon over one insertion has ω ≥ −1. So only the first term contributes, at ω = −1.
- At that order the insertion is the scalar 2/D₁ in (2), and the argument above applies again. With h around μ the contribution is −(2/D₂)·2·[…]: **each label [3,0,1] becomes [3,0,1] − [3,1,0]**, with the same factor 16F or 16·8.
- With μ bare there is no F₂: a scalar times the tree, and at order 0 Lemma M.
- If h is a self-energy beside the insertion, its own row belongs to it (product row).
- Two soft rows together have order ≥ 2.
- The sharp parts are in Lemma V. ∎

**Computations that agree.** [X] `ss_values_41/42.out` (all 9 nonzero family coefficients), `ss_test_41/42.out`, `nest_test_*.out`; Astra's independent `pairs.out` (300 placements).
[N] The laptop's own code reproduces every family as 16F × the table, to about 10⁻⁶, at d = 4, 5, 4.37, with and without soft rows.

## 7. UV terms among the soft lines, nested terms, S₂ and E = 0

### 7.1 A soft photon inside a UV block

**Lemma P0′ (no letter needed) [P].** Let S be a UV forest with a block γ ∈ S that contains a photon s of the soft set X (a single photon or a pair), **and suppose the subtraction of γ is sharp in s**: a vertex block, a two-loop self-energy with sharp mass (P, Q), or the sharp part u[N s_d − cG f_d]e^{−a_A} of a one-loop self-energy. (The on-shell row part of a one-loop self-energy is excluded: its e^{−Vx²} tends to 1 when the photon becomes soft; see rule 5 and the paragraph "The on-shell row part" below.) Then the term T_SN carries the factor e^{−a_s} and needs no soft letter T_X:
- it is absolutely integrable near the face X;
- in the remainder estimates of section 8 it can be bounded on its own.

*Proof.*
1. By rule 1, T_SN = e^{−Σ_{photons of γ}a}·c_γ ⊗ R, with c_γ the leading coefficient of the block and R the density of the reduced graph. It contains e^{−a_s}. The electrons of γ are **not** damped.
2. *Electrons first (Proposition I, ROUTE §3a).* At fixed photon parameters, (a) T_SN is a product B_γ(α_γ, a_γ)·C(α_out, a_out); (b) ∫|T_SN|∏dα_e < ∞, and on {a_i ≥ η} it is bounded by a polynomial in the a_i. For the block factor this is the Tonelli bound of I(b): ∫|B_γ|∏_{e∈γ}dα_e ≤ ∫|F_γ(ℓ)|e^{−Σ_{i∈γ}a_iℓ_i²}dℓ, a homogeneous function of the photon parameters of γ (massless block, zero external momentum), finite for 3 < Re d < 5. (c) The electron integral is the block constant (with photon functions e^{−a_iℓ_i²}) times the reduced graph at fixed photon parameters. The faces of §8 are statements about densities in the photon parameters after this electron integration, so no electron of γ needs a damping factor.
3. Hence the electron-integrated density of T_SN is e^{−Σ_{photons of γ}a}·K_γ(a_γ)·R̄(a_out), with |K_γ| at most polynomial in a_s for a_s ≥ η, η > 0, at fixed other photon parameters (this is the range of the bound: **it is uniform for a_s ≥ η only**, not as a_s → 0, which is a UV region and not part of this lemma), and R̄ the reduced-graph density, which obeys Step 0. So it is absolutely integrable at the face of X in the photon parameters and decays faster than any power of a_s.
4. If X = {s, s′} with s′ ∉ γ, the face of s′ alone must also be integrable for R̄.
   - (i) *If the family has a one-soft letter for s′ that is compatible with S*, it acts on T_SN, and only on R̄. By Lemma F1 for R̄, uniformly for a_s in compact sets and with the factor e^{−a_s}K_γ for a_s large, the remainder is e^{−Σa_γ}K_γ(a_γ)·(R̄ − T_{C_{s′}}R̄) = O(e^{−a_s}·poly(a_s)·a_{s′}^{−(Re d−1)/2}). The cases:
     - f3i, f3j: C on photon 0, forests PC, PAC;
     - f3b: the letter E (photon 1) with the block B ∋ 0, forests BE, ABE;
     - f3e: the mirror image, the letter E with the block A;
     - f3h: the letter C (photon 0) with the sharp parts of A and B, forests CA, CB, CAB. Here a single term has more labels than the one of σ. Group the C sum over 1, A, B, AB by equal exponentials: (on-shell, on-shell), (sharp A, on-shell), (on-shell, sharp B), (sharp A, sharp B). Lemma F1 and Lemma B are applied to each class, not to each term; in each class only the label of σ is left [CA, `f3h_forest.out`].
   - (ii) *If it has none* (the two-loop blocks P, Q of f3b, f3e, f3g, and of f3a, f3c, f3d, f3f, which have no soft letter at all), then R̄ itself has positive F₂ order on the one-soft face of s′ (Lemma P1 below), so R̄ = O(a_{s′}^{−(Re d−1)/2}) and T_SN is integrable there without a letter.
   All of step 4 is about densities after the electron integration; in the electron parameters nothing is claimed.
5. A soft letter applied to T_SN would only change the subtraction by an integrable amount. Theorems 1 and 2 count exactly the compatible terms (rule 5). ∎

*What changed against version 3.* Steps 1–3 of version 3 used e^{−α_e} on the electrons of γ. That factor does not exist under D-70. Step 2 now uses Proposition I(b) instead (the laptop session's suggestion), which needs only the photon factor and gives the same conclusion at the level of photon densities. Version 3's step 2 ("every electron that carries s lies in γ") is still true but no longer used.

*f3j, term PA: photon 2 is not damped.* In f3j, A = {2,5} lies in P = {1,2,4,5}, and P is taken before A (D-70.2). The on-shell row of A in PA carries e^{−a₁} for photon 1, but e^{−Vx²} and not e^{−a₂} for photon 2. This does no harm. The faces to look at:
- *X = {1}, {0,1}, {1,2}, {0,1,2}:* the lemma applies with s = 1, in which PA is sharp.
- *X = {2}:* the row is the on-shell mass density of photon 2. As a₂ → ∞ it has order 1, so it is O(a₂^{−(Re d−1)/2}), and integrable without a letter.
- *X = {0,2}:* the row depends on (a₂, α₅) only and factorizes from photon 0. So the face is the product of the face {2} and the face {0}. The second has the letter C, in PAC, with the remainder of step 4 (i). The product is integrable.

 In f3b and f3g the insertion in PA (and QA) is zero, so those terms are entirely sharp.

**Lemma P1 (one photon outside a two-loop block) [P; CA + N for f3b; laptop X, N].** Let γ be a two-loop UV block (P or Q) of any family, with sharp subtraction, with or without a nested one-loop letter. Let s′ be the photon outside γ, with parameter a. After the electron integration the F₂ part of T_SN is K_γ(a_γ)·e^{−Σa_γ}·R̄(a), and

    R̄(a) = O(a^{−(Re d−1)/2})   as a → ∞:   order ≥ 1, integrable for Re d > 3, no letter needed.

*Proof.* The block is taken with massless electrons and zero external momenta, so its constant is a constant Dirac structure. Three cases have a leading UV coefficient:
1. *γ contains μ and no end of s′.* The constant is K_γγ^μ. The reduced graph is the one-loop vertex, photon s′ around μ.
2. *γ contains one end of s′, and μ is outside.* The constant has one free index ν, that of s′, no vector and an odd number of γ matrices, so it is K_γγ_ν. A mass insertion lowers the degree and does not contribute. The reduced graph is again the one-loop vertex, with γ_ν at both ends of s′.
3. *γ is a self-energy on a line under s′.* The constant is W k̸ + Q (sharp values).
   - Write it as W(k̸ − 1) + (W + Q). The first term cancels one propagator and leaves a multiple of the one-loop vertex, of order 1 on F₂.
   - The second is one unit insertion in the one-loop vertex. By Lemma M its F₂ part has order ≥ 1.

If γ contains both μ and one end of s′, the degree is −1 and there is no letter.

In cases 1 and 2 the F₂ density of the reduced graph is F of section 10, up to the constant:

    R̄(a) = ∫dα α V^{−h}[4x − 2(d−2)x²]e^{−Vx²},      V = a + α, x = α/V.

*Rate.* The bracket is 4x + O(x²). For large a the exponent Vx² = α²/V gives α ~ a^{1/2} and x ~ a^{−1/2}. So the integral is ~ a^{1/2}·a^{1/2}·a^{−h}·a^{−1/2} = a^{−(d−1)/2}. In case 3 the rate is Lemma F1 with nothing to subtract. ∎

*Where it is used.* f3b (word 0 1 0 2 2 1), f3e (0 1 1 2 0 2) and f3g (0 1 2 2 0 1) are case 2: γ holds four of the five electron segments, and μ is on the remaining one, at an end of the chain. The same lemma covers the outer photon of P and Q in f3a, f3c, f3d, f3f.
[CA + N] `p1/p1_f3b.py/.out`, from the exact numerators of `plans/f3bdef/dens.py`: in P and PA the outer photon factorizes, only the monomials x and x² occur, and after the integral over the three block electrons the ratio of their coefficients is −(d−2)/2, to 30 digits, at d = 3.7, 4, 4.3 and two choices of (a₁, a₂).
[N, laptop] Ten cases at d = 4.37 confirm the general form.
[X, laptop] Ray test: f3b P, PA; f3e P, PB; f3g P, Q, PA, QA; lowest order 1 on every one-soft face, at d = 4 and one random d. Own rays: `soft/h3_pfor_g_*` (photon 0 against P, photon 1 against Q: order 1).

**The on-shell row part (f3h {D,A}, {D,C,A}, {E,B}, {E,C,B}; f2b A).** It is not covered by P0′ or by Lemma V, which treat sharp parts only. It is the on-shell row of the soft self-energy: by (3) its D letter is the soft-row label −[3,1,0] (and −[1,3,0]) with the same factor 16F, and by §7.3 T_{C₁}[3,1,0] = [3,1,0] and T_{C₂}[3,1,0] = 0. So it enters D − DC exactly through the h pair of the label table, (1) and (5), and cancels there as computed. [X] `h3_hs` (row part, f3h) and `f1_uvsoft` (f2b).

*Consequence (T6: the two kinds of forests must be kept apart).*
- *Blocks that are sharp in the soft photon.* The lists omit {D,P}, {C_s,P} with s inside P in f3i and f3j, {D,P}, {D,Q} in f3g, and {D,P}, {E,P} in f3b and f3e. By Lemmas P0′ and P1 they are correct as they stand (O3 of `H3-v4.md`, first part).
- *One-loop vertex blocks among the soft lines*, f3b {B,D}, {B,D,E} and f3e {A,D}, {A,D,E} (also with the self-energy letter): sharp, and zero one by one, by **Lemma V**. A packet may omit them.
- *One-loop self-energies among the soft lines*, f3h {D,A}, {D,C,A}, {E,B}, {E,C,B}, also with the other block: **Lemma V alone does not cover them.** It covers their sharp part. Their on-shell row part is the soft row −[3,1,0] of Theorem 2, by the preceding paragraph. T_{C₁} fixes [3,1,0], so with the {D,A} term defined as this row label, {D,A} and {D,C,A} cancel pairwise and 16 terms suffice. The full D letter keeps its [3,1,0] part, and T_C acts on it (`H3-v4.md` §3b).

**Lemma W (f3j: the omitted letters even vanish) [P + CA, exactly in d].** In f3j,

    T_D(T_PN) = T_D(T_PT_AN) = T_C T_D(T_PN) = T_C T_D(T_PT_AN) = 0     (forests PD, PAD, PDC, PADC),

in either order of UV and soft letters.
*Setting.* Use the block variables of the f3j parent lift, u = 1/V, v = 1/W, w = 1/T, and x, y, z, with exponents (d, u, v, w, x, y, z, t) as in `plans/f3jdom/P.pkl`.
- Define the D-weight of a monomial as wt_D = deg_y + deg_z + 2deg_v + 2deg_w.
- The D face of f3j is the ray along which the term (numerator) × (common Gaussian factor) has order wt_D − 2.
- So T_D of a numerator is its part of D-weight ≤ 2, the *critical weight*: `lead` in `plans/f3jdom/pieces.py`.

*Proof.*
1. *UV first.* The P operation takes the part [N]_3 of degree 3 in (u,v). Every monomial of [N]_3 has wt_D ≥ 5 [CA]. So T_D(T_PN) = 0, and T_C of it is 0.
2. *With A.* A acts on (u,x) only, through the coefficient of u¹, multiplication by u, f_d, ρ_d and the sharp exponentials. All of its coefficients are free of (v, w, y, z), so it does not change D-weights. The reduced insertion enters through P(Δ), the part of Δ of degree 2 in v, and every monomial of P(Δ) has wt_D ≥ 6 [CA]. So the PA term has wt_D ≥ 5 > 2, and T_D and T_C T_D vanish.
3. *Soft first.* N_D = `jpD` = 16h·4E[D₃D₄] has degree ≤ 2 in (u,v) [CA]. C(N_D) multiplies by a polynomial in (z, w) and keeps that degree. P needs degree 3, so P(N_D) = P(C N_D) = 0, and A after it gives 0 as well.
4. *Control.* lead_D(N) = lead_D(N_D) ≠ 0 [CA].

The computations are in Q[d] with d a variable, so the statement holds for every d. ∎

[CA] Own script `soft/pd_weight_j.py` → `pd_weight_j.out`. It reads `plans/f3jdom/P.pkl` with `pieces.py` and `plans/f3jsharpaudit/delta_table.snapshot.txt`, read only:
- [N]_3: 737 monomials, minimum weight 5;
- P(Δ): 4 monomials, minimum weight 6;
- N_D: (u,v)-degree ≤ 2;
- N: minimum weight 2.

This reproduces the independent reader's §5 (`plans/f3jsharpaudit/AUDIT.md`). For step 2 I use the A-invariance argument instead of a separate computation.

**f3i and f3g: the omitted letters, evidence [X].** Lemma W needs the family's own block numerator. That exists for f3j only (`plans/f3jdom`), so for i and g there is evidence only.
- On all soft rays with a photon of the block soft, the terms with P (i: P, PA, PB; g: P, Q, PA, QA) have order ≥ 2, or no term up to the cut. This holds at d = 4 and at d = 823746551237.
  - i: 59 rays. j: 33. g: 79, including u_D.
  - `soft/h3_pfor_{g,i,j}_{4,823746551237}.out`.
- On rays where the soft photon lies outside the block (g: photon 0 against P, photon 1 against Q), the order is 1. This is not a P0 case.

**Lemma W for i and g is not needed**, by P0′. It would follow by the same weight count once their block numerators are written in block variables: a small CA task, listed in section 14.
Why there is no general momentum-space proof: the massless UV coefficient of a self-energy block at zero external momentum has its own IR behaviour as a_s → ∞. Its order depends on the representation (lift) and is not fixed by power counting alone. P0′ avoids the question.

### 7.2 One-loop UV blocks among the soft lines (Lemma V, the listed cases)

**Lemma V [P + X], restricted to these cases:**
- f3b, B = (0,3,4) with D, E;
- f3e, A = (2,5,6) with D, E;
- f3h, A = (1,4) with D, C, and B = (2,5) with E, C (reflection);
- charge side: f2a, f2b with their one-loop blocks.

Let γ be the block, s its soft photon, and s′ the other soft photon (C = C_{s′}). For the sharp part of T_γ, in the UV-first order:

    T_{DC_{s′}}(T_γN) = T_D(T_γN),      T_{DC_s}(T_γN) = 0.

*Proof.*
1. Write T_γN = e^{−a_s}Σ_jc_j ⊗ R_j. Here c_j is a function of the block parameters only, and R_j is a density of the contracted graph. Strip the common factor a_s^{(4−d)/2}; it is restored at the end.
2. Put t_e = α_e/a_s. The coefficient is c_j da_s∏dα_e = (da_s/a_s)·φ(t)∏t_e^{ν_e−1}dt_e.
3. φ is regular at t = 0: for a polynomial lift it is a finite Gaussian moment times a power of the inverse one-loop determinant, and that determinant is ∝ 1/(1 + Σt_e).
4. In the soft scaling a_s ~ ρ^{−2}, α_e ~ ρ^{−1}, one has t_e ~ ρ. So every term of c_j has order ≥ Σν_e ≥ 1, the positive block degree, both in the joint scaling and in k_s alone.
5. Hence T_D keeps only terms in which R_j has order ω_{s′} ≤ −1. These are one-soft terms of s′ with exact D_{s′}, and they have negative degree in s′. T_{C_{s′}} leaves them unchanged, and T_{C_s} finds only orders ≥ 1.
6. The factor e^{−a_s} stays in front throughout. ∎

*The cases in detail.*
- In f3b and f3e each term is zero by itself. B and A are vertex blocks with two electron lines, so the block order is ≥ 2, and the contracted graph has at most three soft poles, order ≥ −1. [X] BD, ABD, BDE, ABDE (b); AD, ABD, ADE, ABDE (e).
- In f3h the terms are not zero, only their difference. [X] `nested_uv_be.out`, `dn_pair.out`; the A-after-D order in `h3_hs.out`. Charge side `f1_uvsoft.out` (d = 4, 7): in f2a every {D,γ}, {D,C,γ} vanishes; in f2b the difference vanishes.

*Two orders, and the extra pair (Astra).*
- If A is applied after D (`hs.py`), the A subtraction is proportional to the outer electron denominator X of power four. C_outer reproduces it and C_inner removes it.
- So the two orders differ in D and in DC by **the same** extra pair.
- Its row coefficient, with h = d/2, x = β/(b+β), Y = (b+β)^{−h}e^{−β²/(b+β)}, is Δ(b) = (h−1)∫xY dβ − e^{−b}b^{1−h}/h. At b = 1 this is −0.02550793565649 [N, Astra].
- It multiplies a label of outer order −1. So the extra D divided by W grows like √a at d = 4.
- **The whole pair {D,A}, {D,C,A} (or {D,B}, {D,C,B}) is removed before any single letter is bounded or divided by W.** Lemma V gives D − DC, never D or DC separately.

*Convention.* Taking the soft expansion of the damped function would give zero for each term. Both conventions give the same integrand, S₂ and E. The packets use the convention of rule 1.

*Whole-graph block* (two loops, charge side). Its coefficient has all electron parameters in t, so its T_D is zero.

### 7.3 Nested sums, S₂, E = 0

**The on-shell part of a soft self-energy row** is (3), and it is in Theorem 2. In T_{C₁} the label [3,1,0] is unchanged (ω₁ = −1), and T_{C₂}[3,1,0] = 0 (ω₂ = 1).

**Nested sums.** T_{C_i} acts on the soft labels only and is linear. Applied to both sides of Theorem 2 (marked-word labels, extra pairs deleted):

    Σ_f T_{DC_i}f|_{F₂} = F ⊗ (1/8)ΣT_{DC_i}(f2a+f2b)|_{F₁},      hence      X_{F₂} = F ⊗ X_{F₁}/8 = (S₂ − S₁²) ⊗ F.   (4)

**Theorem S, proof.** Soft terms = ΣT_Cf + X_{F₂} = S₁K_{2,2} + (S₂ − S₁²)F = S₁(K_{2,2} − S₁F) + S₂F = S₁J₂ + S₂F. ∎

**S₂ explicitly.** Apply T_{C₁} to the labels of section 6, in both assignments of the chords (`tc_labels.out`):
- [2,1,1] → [2,2,0], once from e and once from b with the chords exchanged;
- [2,0,2] → [2,2,0];
- the h pair → −2(1 − p·k₂)[2,2,0];
- all others → 0.

The sum is (1 + 2p·k₂)[2,2,0]. Let

    B = 2([2,1,1] + [1,1,2] + [1,2,1]) + 2([3,0,1] − [3,1,0]) + 2([0,3,1] − [1,3,0]) + [2,0,2] + [0,2,2].

Each unordered pair of photons counts once. Let J be the density of the Euclidean label (1,2), J(a) = ∫₀^∞β(a+β)^{−h}e^{−β²/(a+β)}dβ, and U the density of p·k[2], U(a) = ∫₀^∞β²(a+β)^{−h−1}e^{−β²/(a+β)}dβ. Then

    S₁² = 16J₁J₂,     nested sum N = 16J₁J₂ + 16(J₁U₂ + U₁J₂),     **S₂ = S₁² + 8B − N = 8B − 16(J₁U₂ + U₁J₂).**      (5)

This agrees with Astra (S2: PROVED) and with `ASSEMBLY.md` §3.2, where T_CL = 48J₁₂² + 32J₁₂B′ with B′ = −J₁₂ + U.

*Relation to ½S₁².*
- If D₁₂ is replaced by D₁ + D₂ **and the nested operator is recomputed with that replacement**, then B = [2,2,0] by partial fractions, and S₂ = ½S₁².
- With exact denominators, **S₂ ≠ ½S₁²**. The difference 8(B − J₁J₂ − 2J₁U₂ − 2U₁J₂) is integrable at both ends.
- Its value is 8 − 2π² = −11.7392: Astra computed the convergent difference directly at d = 4, without masters [N, 20 digits]. My quadrature gives −10.791, −11.537, −11.685 at cutoffs e^{±10}, e^{±14}, e^{±18} [N].
- The difference is the same on both sides of E, so E = 0 does not depend on it. j₂ and the family integrals do.

## 8. Integrability at fixed hard parameters

In this section the hard photon parameters b lie in a compact set of (0, ∞), and |d − 4| ≤ r with d complex.

**Step 0: Gaussian bounds.**
- Loop basis = photon momenta. Electron e carries the photons v_e ∈ {0,1}^n.
- A = diag(a,b) + Σα_ev_ev_eᵀ, U = det A, h⃗ = Σα_ev_e, Φ = h⃗ᵀA⁻¹h⃗.
- Every density is a finite sum of polynomials times U^{−d/2−m}e^{−Φ}.
- Φ = sup_ℓ(2h⃗·ℓ − ℓᵀAℓ). Trial points in the hard directions only give Φ ≥ min(Y²/(4Σb), Y/(2n)), where Y is the sum of the parameters of the electrons covered by a hard photon.
- A trial point in one soft direction gives T²/(a+T), where T is the sum of the parameters covered by that photon only.
- The maximum of several such bounds is at least their average.

For fixed b > 0 this gives convergence, smoothness in b, and holomorphy in d. Analyticity in the external momenta:
- **For shifted hard factors** the change of the exponent is O(|Δp|)·Y.
- For a general variation at fixed parameters, use all affected electron parameters. Even one purely soft line can have an exponent that depends on the external momentum.

The chains used have positive incidence vectors, and no propagated electron has zero incidence.

**Lemma F1 (one soft photon) [P].** For the density g(a) with its rows, as a → ∞,

    g − T_Cg = O(a^{−(Re d−1)/2}),

locally uniformly in b and d. This is integrable for Re d > 3.
*Proof.*
1. Put τ = a^{−1/2}, k = τκ, and β = t/τ for the soft electron parameters.
2. The scaled matrix, source and numerators are polynomials in τ. Every τ-derivative has the majorant (polynomial)·e^{−cY − c·min(T²,T)}, uniformly in τ ∈ [0,1]. So g = a^{1−d/2}τ^{ω_min}·(smooth in τ).
3. The τ-expansion at fixed (t, α) is the soft expansion in momentum space, counted at true orders: an α_e pulled down raises a hard power, and the exact D keeps its t-dependence.
4. The orders ω ≤ 0 are removed, and the next order gives the bound. Coefficients are matched order by order, starting from the lowest, because a structure of negative order also feeds the later coefficients.
5. The structure K^jD^{−n} with n ≥ 1 has the Euclidean leading constant ((d−n)/2)_jΓ(n/2)/(2Γ(n)). Polynomial labels (n = 0) are treated separately; they do not occur at ω ≤ 0 after the rows. ∎

**Lemma B (the parametric letter is the momentum letter) [P].** *Added on 2026-12-24 by packet scheme, not by the author of this file. Asked for by the laptop session (`docs/campaign/SETE-OBLIGATIONS-REVIEW.md` §3), whose idea it is. Second reader on 2026-12-24 (`auditE/AUDIT-LEMMAB.md`): the lemma holds, every use needs only the integrated statement; the repairs of that reading are in the text below.*

One soft photon: momentum k, parameter a, and the soft electron line D = k² − 2p·k. The hard photon parameters b are fixed; ℓ are the hard momenta, α the hard electron parameters, β the soft one. Let I(k,ℓ) be the scalar integrand after the F₂ projection (or the F₁ projection), and ρ its lifted density: numerators D_e^{ν_e−l_e}, weight ∏α_e^{ν_e−1}/Γ(ν_e). Suppose
- (K1) at the lowest order lead(ρ) = c_C·lead(Λ_C), with c_C free of (a, β), Λ_C = the lifted density of the label 1/(K D²), of order ω = 0;
- in momentum space the terms of order ω ≤ 0 (rule H3-0) are T_CI = h(ℓ)/(K D²), with this one label.

For bare terms d is complex as in this section. **With UV terms d is real, 3 < d < 5**, the range of Prop. I; all uses have real d. Then, for all b,

    ∫c_C (over the hard electron parameters)  =  photon density of h at b.

So c_CΛ_C and T_CI have the same density in the photon parameters. This is an identity, not an estimate. It covers the C letters of f3i and f3j and the E letter of f3b with their UV terms, and the one-soft letters of f3h **for the sum over the UV terms 1, A, B, AB** (a single term of f3h has more labels, `H3-v4.md` §1). There it may be applied to each class of equal exponentials of the sum separately: in each of the four classes only D² remains [CA, `obl-programs`, `f3h_forest.out`].

*Proof.* ⟨P⟩ denotes the Gaussian integral of P over all momenta with weight e^{−Σa_xK_x − Σα_eD_e}, all parameters fixed. It converges absolutely, since Re D_e ≥ 0 for real Euclidean momenta (p² = 1 is imaginary there).
1. *The lift does not matter.* Since ∂_{α_e}⟨P⟩ = −⟨D_eP⟩, integration by parts gives

        ∫α^ν/Γ(ν+1)·⟨D_eP⟩dα = ∫α^{ν−1}/Γ(ν)·⟨P⟩dα       (ν ≥ 1).

   The boundary terms vanish: at 0 by the factor α^ν, at ∞ by Step 0. For ν = 0, a line that is contracted in the label, the boundary term at 0 is not zero: ∫⟨D_eP⟩dα = ⟨P⟩ at α_e = 0. This is the contracted line, the same for every lift. The photon power is 1 in every lift: a numerator K_x stays under e^{−a_xK_x}, and there is no integration by parts in a_x, which is fixed. So after the electron integration the density depends on the function I only, not on the electron powers ν nor on the way I is written in labels. (No exchange of the k- and α-integrals is used.)
   *UV terms.* A sharp block has massless electrons, so Step 0 does not apply to it, and single monomials of it can diverge. By Prop. I (a) a UV term is a finite sum Σ_jB_j(block)·C_j(reduced graph); take the C_j linearly independent. Then each B_j is a finite combination of values of the whole term at fixed outer parameters, so it is integrable by Prop. I (b). Steps 1 to 5 are applied to the C_j only. For the B_j the lift is undone in momentum space by Prop. I (c), not by the boundary argument. The on-shell row part e^{−Vx²} is massive and obeys Step 0.
2. *One function of k.* Integrate ℓ first, then α, at fixed b and real k. The result is a function G(k). *Bound for G.* For real Euclidean k the real part of the exponent after the ℓ-Gaussian is at most −Φ, Φ the function of Step 0 for the hard lines: its k-part is −min_ℓ[Σb_xℓ_x² + Σα_e(v_e·ℓ + c_ek)²] ≤ 0, minus the minimum of a positive quadratic form. A k-derivative brings down a polynomial in k and α, with coefficients bounded because A ≥ diag(b). So before the α-integration the integrand and its k-derivatives are bounded by polynomials in |k| and α times U^{−d/2}e^{−Φ}, and Step 0 gives convergence of the α-integral, smoothness of G, and derivatives of at most polynomial growth in |k|. (Step 0 alone does not give the growth in k.) G is a scalar, so it depends on K and p·k only; in dimension d the k-integral is one over the component along p and the length of the transverse part. The electron-integrated density is

        g(a,b) = ∫β^{n₀−1}/Γ(n₀) ∫e^{−aK−βD}G(k) dk dβ,        n₀ = power of the soft line,

   where G also contains the lifted numerator powers of D. **The β-integral is taken last.** At fixed β all other integrals (α, ℓ, k) converge absolutely by the bound for G and may be exchanged. Jointly in (β, k) the integral does not converge absolutely: |e^{−βD}| = e^{−βK}, so β first leaves K^{−n₀}, which is not integrable at k = 0 for 2n₀ ≥ Re d. For a UV term G is the one of its reduced graphs C_j, with the constants B_j in front.
3. *Momentum side.* Differentiation of G in k is the lifted form of differentiation of the hard factors of I: a derivative of e^{−α_eD_e} brings down −α_e∂D_e, and α_e^{ν_e}/Γ(ν_e) = ν_e·α_e^{ν_e}/Γ(ν_e+1) is the weight of the power ν_e + 1. So the Taylor coefficients of G at k = 0 are the hard photon densities of the Taylor coefficients of I at fixed D. The transverse average changes nothing under the integral, and p·k = (K − D)/2 is an identity. Hence the Taylor polynomial of G gives a finite sum Σ(photon density of h_{jm})(b)·λ_{jm}(a) over labels K^{j−1}D^{−m}, where λ_{jm}(a) is the density of the label, again with β last. (Powers of D in the Taylor polynomial are removed by parts in β after the k-integral; the boundary terms are 0, or polynomial labels at β = 0.) With a = a′/τ², each λ_{jm} is O(τ^{Re d−2+ω}), and the label 1/(K D²) has λ = τ^{d−2}(½ + O(τ))·const with const ≠ 0 (Lemma F1, item 5). Nothing more about the constants is used; some vanish, for example the one of K/D⁴ at d = 4, so a test at d = 4 alone does not see that label. By the second hypothesis the part with ω ≤ 0 is (density of h)·λ, λ := density of 1/(K D²).
   *Remainder:* by step 2 the Taylor remainder of order M is bounded by C|k|^M(1+|k|)^{M′}. For M > 2n₀ − Re d it is absolutely integrable in (β, k) jointly, so here, and only here, β may be integrated first. With Re D = K its contribution is at most a constant times ∫e^{−aK}|k|^{M−2n₀}dk, which is O(τ^{Re d+M−2n₀}). This count is worse than the true one by n₀ powers, so take M large. The Taylor terms added in this way are labels with ω ≥ 1. Therefore g(a′/τ², b) = (density of h)(b)·λ(a′/τ²) + O(τ^{Re d−1}), while λ ~ const·τ^{d−2}.
4. *Parameter side.* Put also β = t/τ. By Lemma F1, items 1 and 2, the integrand has a majorant uniform in τ ∈ [0,1], so the leading coefficient may be taken under the integral. *Order:* here all momenta are integrated first, at fixed (t, α); this is the g of step 2, by the exchange at fixed β. The majorant e^{−cY−c·min(t²,t)} is integrable jointly in (t, α), so dominated convergence applies to the t-integral, which is the β-integral and still comes after k; no exchange of t and k is used. By (K1) it is (∫c_C)·∫lead(Λ_C), and ∫lead(Λ_C) is the leading coefficient of λ.
5. Both are the leading coefficient of the same function g, and that of λ is not zero. So ∫c_C = density of h. ∎

**Label by label the identity is false; it holds only after the electron integration.** c_C is not the lifted numerator of h. For f3j the laptop session compares h with the two-loop F₂ table label by label and finds the ratios 4, 4(d+1)/d, 8(d+2)/(3d), … [laptop, CA]; the numerators in the parameters differ as well (`OBLIGATIONS-EXACT.md`). Steps 1 and 4 use the integral over the hard electron parameters. So the value of a C letter in Theorem 1, −4F₂[f2a] for f3i and −4F₂[f2b] for f3j, may be used only for densities in the photon parameters.

**Lemma F2 (two soft photons) [P].** Let r < ½, and let g be a family density with all rows and the marked-word D, with equal extra D, DC pairs removed (Lemma V). Let

    Rem := g − T_{C₁}g − T_{C₂}g − T_Dg + T_{DC₁}g + T_{DC₂}g.

- (a) *F₂ densities, a₁ ≥ a₂ ≥ 1:* |Rem| ≤ C(b)·a₁^{−3/2+r/2}a₂^{−1+r/2}, and symmetrically for a₂ ≥ a₁ ≥ 1.
- (b) This is integrable: the inner integral gives at most a₁^{r/2}·const (a logarithm at r = 0), and −3/2 + r < −1.
- (c) *F₁ densities* (the two-loop charge graphs f2a, f2b, and hence the two-soft part of the density of j₂): the same bound, with constants that depend on no hard parameter.
- (d) *Region a₁ ≥ 1, a₂ ∈ K, with K ⊂ (0,1] compact:* |Rem| ≤ C(b,K)·a₁^{−(Re d−1)/2}. The same holds for F₁ densities.
- (e) *Mixed region a₁ → ∞, a₂ → 0:* not covered here (separate packet). This is a UV–soft region. It needs the UV letters of photon 2 in the same Taylor argument with coordinates (a₁^{−1/2}, a₂^{1/2}) [A]. It is part of (FAM), and for j₂ part of its majorant.

*Proof of (a).*
1. *Coordinates.* τ = a₂^{−1/2}, θ = (a₂/a₁)^{1/2}, both in [0,1]. k₁ = θτκ₁ and k₂ = τκ₂. The parameters of lines that carry k₁ only are t/(θτ). Those that carry k₂ or k₁ + k₂ are t/τ; mixed electrons are assigned to coordinate 2. The scaled matrix and source are polynomial in (θ, τ). Step 0 with three trial directions (hard, soft 1, soft 2, using the total source) gives one majorant for all derivatives. A different polynomial bound is allowed for each derivative order.
2. *Powers.* Divide out the powers of θ first, then those of τ.
   - On θ = 0, for every τ > 0, the negative orders vanish in F₂. This is section 5 with k₂ and h hard, rows included; for a two-loop self-energy it is Lemma M.
   - On τ = 0, for every θ, they vanish by section 6.
   - This holds family by family, since every row belongs to its own family.
   - By Taylor's formula with integral remainder, g = W·G with W = (a₁a₂)^{1−d/2} and G ∈ C²([0,1]²). The letters with exact denominators have the same form. For the h pair, [3,0,1] − [3,1,0] = −(D₁ + 2k₁·k₂)[3,1,1] (an exact identity, not a truncation), so its apparent θ^{−1} is absent.
3. *Normalized operators (Astra).* Put R := (g − T_Dg)/W and Ĉ_iR := T_{C_i}(WR)/W.
   - R(θ,0) = 0, because T_D keeps the leading joint coefficient at every ratio.
   - After the rows T_{C₁} has only the label σ₁. By rule 4 the same holds for g and for T_Dg. So Ĉ₁R(θ,τ) = L(θτ)·R(0,τ), with L(s) = 2s^{2−d}J(s^{−2}) smooth and L(0) = 1, and

         R − Ĉ₁R = [R(θ,τ) − R(0,τ)] + (1 − L(θτ))R(0,τ) = O(θτ),

     the bracket being ∫∫∂_θ∂_τR.
   - Ĉ₂R = L(τ)·R_rev(0, θτ). Here R_rev is the same object in the sector a₂ ≥ a₁, and R_rev(0,0) = 0. So Ĉ₂R = O(θτ).
4. Rem = W·(R − Ĉ₁R − Ĉ₂R). Multiply by W **once**, using |W| ≤ (a₁a₂)^{−1+r/2}. ∎

*Proof of (c).* The proof of (a) uses three projection-dependent inputs. On the charge side:
- On θ = 0 there are no negative orders after the rows. At two loops all self-energies are one-loop with on-shell rows (Lemma R), so there is no m_res and Lemma M is not needed [laptop C for f2a, f2b].
- On τ = 0, Lemma S gives ω ≥ 0.
- T_{C₁} has only σ₁ (Theorem 1, charge side).

There is no hard photon, so the constants are absolute. ∎

*Proof of (d).* Write Rem = (g − T_{C₁}g) − (T_Dg − T_{C₁}T_Dg) − T_{C₂}(g − T_Dg).
- First term: Lemma F1 with photon 2 hard (a₂ ∈ K compact) gives O(a₁^{−(Re d−1)/2}).
- Second term: T_Dg is a sum of exact labels times a hard factor (K1). F1 applies to each label density at fixed a₂ ∈ K, and gives the same rate.
- Third term: T_{C₂}(g − T_Dg) is the label density of σ₂ at a₂, which is bounded on K, times r(a₁) = W₁·R_rev(0, a₁^{−1/2}) = O(a₁^{−(Re d−1)/2}), because R_rev(0,0) = 0.

All bounds are uniform on K. ∎
With the cutoff of section 9, K = [η, 1], so (d) covers the whole region a₂ ≤ 1 at fixed η.

*Sharp factors.*
- A sharp block is a separate massless factor and does not obey the bound on Φ. It is integrated by itself (ROUTE-A Prop. I(b)).
- If its photon is soft, e^{−a_s} is flat on **that photon's** face only. It does not remove a singularity on the other axis.
- Lemma P0′ uses this flatness only on the face of the damped photon. The other photon is handled by its compatible letter.

*Numerical check of rule 4* [N] (`v2_checks.out` item 3; Astra `edge.out`; laptop):
- At a₂ = 1, a₁^{d/2−1}(B − J₁J₂) tends to 0.14966 at d = 4, so the product form leaves a logarithm.
- a₁^{d/2−1}(B − J₁J₂ − 2J₁U₂ − 2U₁J₂) is −1.0·10⁻², −1.3·10⁻³, −1.4·10⁻⁴ at a₁ = 10², 10⁴, 10⁶. The same holds at d = 3.8.
- Astra's charge rainbow at d = 4, a = 10⁶, b = 1: the remainder divided by W is 0.002091 with rule 4, against 2.391402 when the U contribution is omitted.

## 9. Finite regulators (laptop finding 6)

*Remark (version 6).* `IPRIME-SOFT.md`, Proposition C, shows that at d = 4 and fixed 0 < λ < Λ every term converges absolutely against the weight at η = 0. Then the identity can be integrated directly, and M1 (`ASSEMBLY-GAP-v5.md`) does not use the lemma below. It stays valid.

**Lemma R_η [P, given Step 0 and (H1)–(H3)].** Fix d = 4, λ > 0, Λ < ∞ and η > 0. Let reg(a) be the model photon weight of one photon (photon mass and Pauli–Villars), which contains e^{−λ²a}. Put w_η(a) := ∏_i 1[a_i > η]·reg(a_i): a product over photons, symmetric in their names.
1. Every term is absolutely integrable against w_η: the bare family densities, every UV and soft letter, and the lower-function products S₁J₂, S₂F, ….
2. ∫w_η·E = 0 exactly. Hence E_η := Σ_f ∫w_η(soft terms of f) − ∫w_η(S₁J₂ + S₂F) = 0, and the products factorize into lower integrals with the same per-photon weight.
3. As η → 0 at fixed (λ, Λ), only the limit of the **subtracted** sum is needed, (I′). In this file and in `H3-v4.md` (I′) always has this form. Neither the soft letters nor the lower functions need to converge separately as η → 0.

*Proof.*
1. On a_i ≥ η, U = det A ≥ ∏a_i ≥ η^n, because Σα_ev_ev_eᵀ ≥ 0. So U^{−d/2−m} ≤ η^{−n(d/2+m)}.
   - Numerators are polynomials in (α, a) and in the entries of A⁻¹h⃗, which are bounded by polynomials over U.
   - Step 0 gives e^{−Φ} ≤ e^{−c·min(T²,T)/(1+a)} in the electrons covered by each photon. Every internal electron of an irreducible chain is covered.
   - So every electron integral converges, and the electron-integrated density is bounded by C_η(1 + Σa)^M.
   - The **sharp parts** of UV letters carry e^{−a} on the photons of their blocks only (rule 1). Their massless block factors are not covered by Step 0 (no mass, no bound on Φ); for them use Proposition I(b): the block's electron integral is bounded by ∫|F_γ|e^{−Σa_iℓ_i²}dℓ, a homogeneous function of the block's photon parameters, so on {a ≥ η} by a polynomial.
   - The **on-shell row part** of a one-loop self-energy carries e^{−Vx²}, not e^{−a}; it tends to 1 as a → ∞. It is a massive one-loop density, so Step 0 applies to it, and its electron integral is polynomially bounded on {a ≥ η}. Integrability at large a comes from e^{−λ²a} in w_η, as for every other term.
   - Soft labels obey the Step 0 bound with exact eikonal lines.
   - Against e^{−λ²Σa} everything is integrable. Lower functions are integrals of the same kind in fewer photons.
2. E(u) = 0 holds pointwise in the photon parameters, after symmetrization, and w_η is symmetric, so the integral is 0. w_η is a product, so ∫w_η(S₁J₂) = (∫w_η S₁)(∫w_η J₂), and the same for S₂F.
3. At fixed (λ, Λ), the bare families converge absolutely at η = 0, because every loop has a Pauli–Villars photon. So Σ_f ∫w_η(bare f) → Σ_f ∫(bare f). Also

       Σ_f ∫w_η(bare f) = Σ_f ∫w_ηJ_f + (UV letters)_η + G_η.

   Here G_η is the lower-function combination, by 2. So the limit of the letter part exists exactly when that of the J part does, and (I′) states it.
4. No uniformity in λ is used: on the model path, E = 0 is needed only at each (4, λ, Λ) (laptop, "Use in ASSEMBLY"). ∎

At (d, 0, ∞) this lemma does not apply. See `ASSEMBLY-GAP-v3.md` §§2–4.

## 10. One-loop functions as single densities (Astra, LIMITS §2; re-derived) [P]

Notation: a is the photon parameter, α the total electron parameter, V = a + α, x = α/V, h = d/2. Units x_loop = α_em/4π, common factor R_u(a), and dα da = V dV dx.

    F:   α V^{−h}[4x − 2(d−2)x²] e^{−Vx²},                         ∫ = 2 at d = 4
    F′:  4(d−3) α²x² V^{−h} e^{−Vx²},                              ∫ = 4Γ(4−d/2), so 4 at d = 4
    j₁:  x V^{2−h}{[4x+(d−2)x²]e^{−Vx²} + ((d−2)²/2V)(e^{−Vx²} − e^{−V(1−x)})}  in dV dx,    ∫ = 5 − ½ = 9/2 at d = 4

- F′ is obtained from the mass derivative by subtracting ∂_α[4α²V^{−h}e^{−Vx²}] at fixed a, whose boundary terms vanish [CA, `v2_checks.out` item 1].
- After the V integral, F′ and F are bounded by const·x^{Re d−4}.
- For j₁ the rates at small and large V are O(1) and O(V^{−3/2}), O(V^{−2}) before V^{2−h}. They hold **after the x integration**, or for the x-integrated absolute value. Pointwise near x = 1 the sharp exponential part can be of order V^{−1}.
- So each of F, F′, j₁ has one integrable majorant for complex d near 4.

Lemma M is the reason F′ exists. The form of F′ before the subtraction is not absolutely integrable at λ = 0.

## 11. The powers of 1/m_γ [P]

One soft photon over f3h has F₂ terms at order −1. Let m_i be the on-shell mass and V_i the F₂ block of hard photon i. With the common factor D^{−3}:

| piece of h | coefficient |
|---|---|
| bare | −8m₁m₂ + 8(m₁V₂ + m₂V₁) |
| minus row 1, minus row 2 | +8m₁m₂ − 8m₁V₂, +8m₁m₂ − 8m₂V₁ |
| product row | −8m₁m₂ |

The sum is 0. (From section 4: two insertions give −8, one insertion next to V gives 2·4.) So the powers cancel inside h after the hard integration, with **both single rows and the product row**. [N] laptop: the f3h power −257.399 = 48(−8m₁m₂ + 8(m₁V₂ + m₂V₁)).
- *Correspondence.* The product row corresponds to two insertions on the one-loop vertex, V12 ∼ −π/(2λ) **asymptotically, in p10d units at mass one**. The single rows correspond to the two outer insertion sites of the rainbow (V21). The crossed graph and the inner site of the rainbow have no such power.
- *Astra* finds λV21 → π(F_L − m_L) for the rainbow at fixed heavy mass, and 0 for the crossed graph. This is a correspondence of mechanisms, not an equality of terms. Only totals are compared, as in (TOT-M).
- *Coefficient of Ins.* The cancellation needs it to be the on-shell mass. Row M (M/2 = Ins − cG) has this too and differs only by a multiple of the reduced graph. It changes κ, and the constant E by −c·(3/2)·F* = −1 at two loops, but not the powers.

## 12. Hard integration by parts, Laplace uniqueness

**The proof of sections 2–7 uses neither.** They matter only for reading the computations [X] that reduce to master integrals. Repair (Astra, ANALYSIS §1):
1. **Separate the massless sharp constants first.** Bare massless sharp subintegrals need not converge at negative d.
2. Then work at real d so far below 0 that the finite on-shell Gaussian expressions, and the finitely many derivatives needed, extend by zero to U = 0, with the contractions kept. Then the densities have polynomial bounds on b ∈ (0, ∞), and the Laplace transforms exist for all M² > 0.
3. Momentum IBP holds for the Gaussian at fixed parameters.
   - Photon powers act as multiplication by b/a, not by b.
   - A numerator l² + M² acts as −∂_b + M², with the boundary term at b = 0 as the contracted sector.
4. If all rational coefficients of the reduction vanish, the transforms agree. So the densities agree almost everywhere, and, being continuous in b > 0, everywhere.
5. At fixed b both sides are analytic in d, after the rational factors are cleared. Continue to d near 4.

A test at a point of a finite field is evidence for the rational identity, not a proof of it.

## 13. Agreement with the laptop's sharp-damping results and audit

- *f3h C₂.* Their inner object 768K equals −4[κ(a₁)V(a₂) + V(a₁)κ(a₂)], V = 8(d−1)(d−2)F. This holds exactly at fixed photon parameters after the electron integration, at d = 4 and at one random d [X, `c2_compare_*.out`]. The laptop's audit reproduces it at three points (10⁻⁸).
- *f3h nested.* With all sharp factors, T_D − T_DC = −16F([3,0,1] − [3,1,0] + J₁(J₂ − U₂)) [laptop N, 10⁻⁸]. This is (1) with the soft row.
- *Sign.* Their raw F₁ is −8 times the normalized one, so −1/4 and −1/8 become 2 and 1.
- *T_A* is (D2) term by term (`ta_compare.out`).
- *Astra* confirms the C₂ identity symbolically at d = 4, without project code.
- *Laptop audit, own code from the bare diagrams:* rows, one-soft F₂ for all words and gaps, two-soft F₂ with D₁₂ independent, one-soft F₁, section 10 and S₂. Everything agrees, and the controls fail as they should.
- *Provenance.* The following read data from, or use code of, the laptop's folder `sharp/` (422fb2d), so they are comparisons with it, not independent of it: `c2_compare`, `nested_uv_be`, `dn_pair`, `f1_uvsoft`, `h3_scan2`, `h3_hs`, `h3_pfor`. `pd_weight_j` reads `plans/f3jdom` and `plans/f3jsharpaudit`. All other scripts named here are my own.

## 14. What remains

1. **(FAM)**: one majorant in all parameters together for each family, including the mixed region of Lemma F2 (e). Section 8 gives none in that generality. ASSEMBLY Lemma U gives the form of a certificate.
2. **(H3)**, per family: `H3-v4.md` §3, obligations O1–O12, for all ten families (f3a, c, d, f: O3–O6 empty). O10 = (F3), the fixed-regulator link from the diagrams to the family (packet `f3link`); O11 = the point (d, 0, ∞), below. In f3h the form c_S·Λ_S applies only to the sum after the UV letters, not to single terms (`H3-v4.md` §1). Open Lean item: `jsG` = trace of f2b (checked offline twice, no Lean lemma).
   - O1, trace = table for complex d, is open for all six families.
   - O3 is closed by Lemma P0′ for the omitted forests. Lemma W additionally shows they vanish in f3j.
   - b and e are the least tested.
3. **Lower functions on the route of `ASSEMBLY.md`** (no separate J₂ input; ASSEMBLY uses a₂ directly):
   - majorants of j₂ and y₂ for complex d near 4. Lemma F2 (c), (d) give the soft part at fixed parameters; (e) is open;
   - the identification of the renormalized a₂ with its two-loop units;
   - (TOT-M), (TOT-D). S₂ in j₂ must be (5).
4. **The point (d, 0, ∞)**, with `ASSEMBLY-GAP-v3.md`:
   - the cross statement replaces hresM and hresD (§1 there); dr_f must contain the counterterm share, CT_DR = setEBridgeCt (matched offline, `CTDR.md`);
   - (DR1) is proved (`DR1.md`, `DR1-v2.md`); (DR2) is not needed (s large); the link to IBP uses regulators on all lines.
5. **Optional CA:** Lemma W for f3i and f3g, from their block numerators.
6. **A reader for the new parts of this version:** "Renaming" in §5, the new proof of Lemma P1, the f3j remark and the new "Consequence" in §7.1.

## 15. Changes against v2

| # | change | where | asked by |
|---|---|---|---|
| 1 | canonical presentation H3-0 as the definition of truncation; Lemma M (c) stated in it | §1, §4 | laptop 3, Astra (Z example) |
| 2 | compatibility rule 5; Lemma P0′ (omitted forests need no letter) | §1, §7.1 | laptop 4, coordinator |
| 3 | Lemma W: PD, PAD, PDC, PADC of f3j vanish exactly in d, both orders, with proof | §7.1 | coordinator; f3jsharpaudit §5 |
| 4 | f3i, f3g: rays only, and P0′ makes them unnecessary; f3g's {P,Q} with D added | §7.1 | laptop 4, coordinator |
| 5 | Lemma F2 (c) for F₁ densities (j₂), (d) region a₂ ≤ 1, (e) mixed region named as open | §8 | laptop 5 |
| 6 | Lemma F2 with normalized operators Ĉ_i, one multiplication by W, mixed electrons on coordinate 2, θ before τ | §8 | Astra F2 |
| 7 | Lemma R_η: cutoff a_i > η, E_η = 0 exactly, (I′) only for the sum, no uniformity in λ | §9 | laptop 6 |
| 8 | naming by first opening: b + e + h = 0 without symmetrization | §5 | laptop 8a |
| 9 | rule 4 matters only for h and f2b | §1 | laptop 8b |
| 10 | no (H4), no PROOF-TWOSOFT; hresD and hresM per ASSEMBLY-GAP | header, §0, §14 | laptop 8c, coordinator |
| 11 | H3 in the long reading, obligations in H3.md | §0 | Astra §4, laptop 1 |
| 12 | Lemma V restricted to the listed cases; regularity via 1/(1+Σt); common a_s^{(4−d)/2} stripped; negative degree on s′ | §7.2 | Astra V |
| 13 | extra pair of the two UV orders: removed before bounding single letters | §7.2, §8 | Astra §2 |
| 14 | "at most one pole, with the indicated residue" | §3 | Astra (l. 94) |
| 15 | Lemma S (b) for the on-shell-subtracted part, with the exception of m_res | §5 | Astra (l. 122) |
| 16 | p_± as appropriate; 4p_±² for a same-side photon; two-loop end scalar unspecified; (2) only for leading grouped terms | §3, §5 | Astra (l. 128) |
| 17 | joint symmetric weight versus products of separately regulated integrals | §0 | Astra (l. 19) |
| 18 | scalar remark restricted to the leading scalar times a covariant block | §2 | Astra (l. 82) |
| 19 | D₁₂ → D₁ + D₂ needs the nested operator recomputed | §7.3 | Astra (l. 202) |
| 20 | O(|Δp|)Y only for shifted hard factors; Γ(n/2)/Γ(n) for n ≥ 1, Euclidean; polynomial labels separately | §8 | Astra (l. 210–215) |
| 21 | flatness of sharp factors only on that photon's face | §8 | Astra (l. 232) |
| 22 | j₁ rates after the x integration | §10 | Astra (l. 243) |
| 23 | V12 ∼ −π/(2λ) asymptotically, in p10d units at mass one | §11 | Astra (l. 257) |
| 24 | massless sharp constants separated before continuing to negative d | §12 | Astra (l. 264) |
| 25 | LOW list: no separate J₂; add the a₂ identification, j₂, y₂ | §14 | Astra (l. 283) |
| 26 | status table qualified per row | §0 | Astra (C9) |

## 16. Changes against version 3

**The electron factor.** Version 3 put e^{−Σ over all lines of the block} in rule 1. D-70.1 has the photon parameters only, and D-70 rules. Here is every place where version 3 used the factor, and whether that use survives with the photon factor alone.

| place in v3 | use of the factor | survives? |
|---|---|---|
| §1 rule 1 | the definition | **corrected** to the photon parameters (D-70.1) |
| §7.1 Lemma P0′, steps 1–3 | e^{−α_e} on the electrons of γ makes the term integrable | **no, re-proved**: electrons first by Proposition I(b), then e^{−a_s} on photon densities (above) |
| §7.1 Lemma P0′, step 4 | remainder O(e^{−a_s}…) | yes: only e^{−a_s} is used, now on the factorized density K_γ·R̄ |
| §7.1 Lemma W, f3i/f3g evidence | exponentials "outside"; T_D acts on the undamped coefficient | yes: does not depend on which parameters are in the exponential |
| §7.2 Lemma V | "e^{−a_s} stays in front" | yes: photon only |
| §8 Step 0, Lemmas F1, F2 (a)–(e) | none (densities of massive chains) | yes, unaffected |
| §8 "Sharp factors" | e^{−a_s} flat on that photon's face; block integrated by Prop. I(b) | yes: photon only, and it already cites Prop. I(b) |
| §9 Lemma R_η, step 1 | "UV letters carry e^{−a}", bound by Step 0 | **corrected**: sharp parts carry the photon factor, block factor bounded by Prop. I(b); the on-shell row part carries e^{−Vx²} (→ 1), bounded by Step 0, integrable by e^{−λ²a} (laptop (c)) |
| §12 IBP, Laplace | massless sharp constants separated first | yes, unaffected |
| §2, §3 sharp values V♯, W♯, Q♯ | e^{−b} stripped, b the photon parameter | yes: these are the D-70 constants (the photon factor) |

**Second round (laptop review of v3 and H3-v2).**
- (a) P0′ is restricted to blocks with entirely sharp subtraction. The on-shell row part of a one-loop self-energy (f3h A, B; f2b A) is excluded: e^{−Vx²} → 1 when the photon becomes soft. Rule 5 gets the matching exception, and the row part of {D,A}, {D,C,A} in f3h is handled by the label table of §7.3 (soft row −[3,1,0]), not by Lemma V.
- (b) P0′ step 4 assumed a one-soft letter for the other photon. f3b, f3e, f3g have none. New Lemma P1 proves positive F₂ order of the reduced graph on that face (Lemma S, Lemma M, μ bare or V^μ ∝ γ^μ); the laptop ray test is the [X] check.
- (c) Lemma R_η step 1 corrected for the on-shell row part.

**Other.**
- `H3-v2.md` (published) repeats the old wording in its statement of P0′ ("and e^{−α} on every electron carrying s"). That parenthesis is wrong under D-70; the conclusion stands by the proof above. To be corrected in its next version.
- For the point (d, 0, ∞), the counterterm share of dr_f and the cross statement that replaces hresM and hresD, see `ASSEMBLY-GAP-v2.md`. §0 item 4 and §14 item 4 of version 3 ("hresD needs no separate proof", "drop hresD") are superseded by it.
- (DR1) is proved in `DR1.md`.

## 17. Changes against version 4

| # | change | where | asked by |
|---|---|---|---|
| 1 | T_D := c_D·Λ_D with the marked-word label and the true leading order; k₁·k₂ counts at order 2 and is not split; rule H3-0 for p·k only | §0 (H1), (H3), §1, §4, §5, §6 | blind readers f3b, f3g; laptop; `H3-v4.md` |
| 2 | T1: order of nested UV letters by the D-70 rulings, P before A in f3j | §1 rule 1 | laptop |
| 3 | T5: "no letter for a unit insertion" holds after the electron integration; PC, PAC, PBC of f3i stay | §4, §5 | laptop |
| 4 | T6: "Consequence" rewritten; f3h {D,A}, {D,C,A} rest on the row label as well as on Lemma V | §7.1 | laptop |
| 5 | Lemma P1: proof for the case that occurs (vertex block at one end of the outer photon, μ outside; block constant ∝ γ_ν; one-loop F₂ density), checked on f3b | §7.1, `p1/` | laptop |
| 6 | P0′: "sharp in s" instead of "entirely sharp"; the bound on K_γ is for a_s ≥ η only and after the electron integration | §7.1 | laptop |
| 7 | f3j PA: photon 2 carries e^{−Vx²}, not damped, harmless | §7.1 | laptop |
| 8 | "Renaming": f3e in terms of f3b, valid for family integrals or for the symmetrized integrand only | §0, §5, §6 | laptop, coordinator |
| 9 | (I′) for the subtracted sum only | §9 | laptop |
| 10 | references moved to H3-v4, ASSEMBLY-GAP-v3, DR1-v2, CTDR | all | |

Formula (1) and the h-pair identity in §8 contain k₁·k₂ but are not truncations of the split form: (1) is the Taylor expansion in k₁, and the identity in §8 is exact. So they are unchanged. All theorems use the marked-word rule, as the laptop session confirmed.

## 18. Changes against version 5

All from the laptop session's review of version 5 except the last. No theorem and no constant changes.

| # | change | where |
|---|---|---|
| 1 | Lemma P1 in general form again (three cases), so that the outer photon of P and Q in f3a, f3c, f3d, f3f is covered; the explicit density of version 5 is kept for cases 1 and 2 | §7.1 |
| 2 | Renaming: at (d, 0, ∞) with unequal regulator powers the exponents are permuted with the photons | §5 |
| 3 | f3j, photon 2 in PA: the faces {2} and {0,2} are treated | §7.1 |
| 4 | Lemma P0′, step 4 (i): the one-soft letter for the other photon occurs also in f3b (B), f3e (A) and f3h | §7.1 |
| 5 | pointers to Proposition C, which makes Lemma R_η unnecessary for M1 | §0, §9 |

The "Consequence" of §7.1 and the marked-word rule are unchanged, as the review asks.

## 19. Addition after version 6 (packet scheme, 2026-12-24)

| # | change | where | asked by |
|---|---|---|---|
| 1 | new Lemma B: after the electron integration c_CΛ_C is the photon density of the leading soft term in momentum space; false label by label before it | §8, after Lemma F1; pointer in §1 rule 3 | laptop session, review of `OBLIGATIONS-EXACT.md` |
| 2 | repairs of Lemma B after its second reading: UV terms by Prop. I with d real; step 1, power 0; false remark on the constants deleted; order of integration; Lemma P0′ step 4 (i): f3h by exponential class | §7.1, §8 | `auditE/AUDIT-LEMMAB.md` |
| 3 | Lemma B, step 2: bound for G at real k proved (Step 0 alone does not give it); the β-integral is last, no joint convergence in (β, k). Steps 3 and 4 say where this order is used | §8 | laptop session, `docs/campaign/SETE-LEMMAB-REVIEW.md` (R1, R2) |

Theorem 1 uses Lemma B when it is applied to the letters of the packets. Nothing else is changed.
