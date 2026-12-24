# The soft-sum identity E = 0: complete proof, version 2

schemeB, 2026-12-24. Offline, no Lean, no commit. **This file replaces `PROOF-SOFT.md`, `PROOF-TWOSOFT.md` and `CORRECTIONS-SOFT.md`**, which stay as they are for the record.
It includes the repairs of the independent reader Astra (`plans/astra3/`: RESULT of 06:12, CHAIN, ANALYSIS, LIMITS, TWOSOFT) and of `plans/scheme/ASSEMBLY.md` section 4 (rule F0). Where a formula is theirs it says so.

**Marks.** [P] proved here. [X] exact computation (a point of a finite field). [N] numerical. [I] proved in another file. [H] hypothesis.

## 0. What is claimed, and at which level

**Three levels.**
1. *Labels.* Identities between soft labels (products of exact soft propagators) with coefficients that are densities in the hard photon parameters, after the electron integration. **E = 0 is of this kind.** It holds at every fixed positive value of all photon parameters.
2. *Fixed hard parameters only.* **The integrability statements, Lemma F1 and Lemma F2 (section 8), hold for hard photon parameters in a compact set of (0,∞).** The constants depend on that set.
3. *Not claimed.* A majorant in all parameters together, (FAM). Nothing here controls hard parameters going to 0 or ∞. (HE₆), `hresM` and `hresD` are open.

**Theorem S [P, under (H1)–(H3)].** For the letters of section 1,

    Σ_{f ∈ b,e,g,h,i,j} (soft terms of f)  =  S₁J₂ + S₂F,       F = F_{2,1},   J₂ = K_{2,2} − S₁F,        that is E(u) = 0,

as an identity of symmetrized densities at fixed photon parameters. So on the model path it holds after integration with any symmetric regulator for which the terms converge. On the path (d, 0, ∞) the identity of densities is the same, but the separate terms have no common domain of convergence in d;
one has to integrate the difference, or use one common linear prescription for all terms.

**Hypotheses.**
- **(H1) Letters.** The letters and their order are those of section 1, soft letters undamped, and **the same rule on both sides**, that is also in S₁, S₂ and K. (The first version allowed any damping that depends on the soft photon. That is false: a cutoff factor in T_C alone changes S₁K_{2,2} but not S₁J₂. Astra's counterexample.)
- **(H2) Rows.** One-loop self-energy: true on-shell mass row and sharp kinetic row. One-loop vertex: sharp. Two-loop self-energy: sharp mass allowed.
- **(H3) Identification.** The lifted family densities of the packets, with their UV letters, integrate over the electron parameters to the chain densities used here (ROUTE-A Proposition I with its inputs (N), (I′)). This is an input for every packet, not a consequence of this proof. The projector is the operation of section 2.

| statement | section | status |
|---|---|---|
| projector | 2 | [P] |
| rows, Z₁ = Z₂ at fixed photon parameter | 3 | [P] |
| one mass insertion has no F₂ face | 4 | [P] |
| one-soft sum = S₁K_{2,2} | 5 | [P] |
| two-soft sum: F₂ = F ⊗ F₁/8, label by label | 6 | [P] |
| nested terms, S₂, E = 0 | 7 | [P] |
| UV factors e^{−a} of soft photons | 7 | [P] |
| one and two soft photons, integrability | 8 | [P], fixed hard parameters |
| F, F′, j₁ as one density for complex d | 9 | [P] |

## 1. Conventions and letters

**Chain.** Electron mass 1, p² = 1, S(P) = (P̸+1)/(P²−1). Symmetric frame p_± = p ± q/2, p·q = 0, first order in q, incoming p_−, outgoing p_+. H = p̸+1, H_± = p̸_±+1. A soft line with open soft momentum K has D_K = K² − 2p·K, and
D_{K,±} = D_K ∓ q·K. For two soft photons D₁, D₂, D₁₂ belong to K = k₁, k₂, k₁+k₂, and **D₁₂ = D₁ + D₂ + 2k₁·k₂**. Photon factors 1/k_i² are often left out. [i,j,k] := D₁^{−i}D₂^{−j}D₁₂^{−k}.

**Orders.** k ~ ρ, D ~ ρ. Orders are counted at d = 4: for n soft photons ω = 2n − (soft poles) + (powers of k). d is kept in all coefficients and in the common factor ∏a_i^{(4−d)/2}. ω_i is the order in k_i alone, with everything else fixed.

**Density.** A photon has e^{−a k²} (Euclidean) with parameter a. "Density" means: integrated over all momenta and electron parameters, at fixed photon parameters. σ_i := 1/(k_i²D_i²). A Wick rotation gives σ = −(Euclidean label (1,2)), so

    S₁ := 4σ  ↔  −4J(1,2).

**Symmetrization.** Graphs are words of unordered photon pairs with the external vertex μ in one of the gaps, each counted once. All identities are for densities symmetrized over the names of the photons.

**Letters, in this order.** For a family density N:
1. **UV letters first.** T_γN = e^{−Σ_{photons of γ}a} · (leading UV coefficient), and for a one-loop self-energy (D2) of ROUTE-A §6a: T_A = Ins·[u f_d + ρ_d]e^{−Vx²} + u[N s_d − cG f_d]e^{−a_A}. Nested blocks as in (D4).
   The exponential stands outside: a soft letter that follows acts on the undamped coefficient and the factor stays in front (the laptop's definition). Soft letters have no damping of their own.
2. **D, two soft photons.** T_DN = the sum of the terms of joint order ω ≤ 0, each soft denominator D₁, D₂, D₁₂ and each k² kept **exact** at q = 0. At ω = 0 this is Σ_w c_w·(label w).
3. **C, one soft photon.** T_{C_i}N = the sum of the terms with ω_i ≤ 0, with D_i exact, all other momenta not expanded in anything but k_i.
4. **Nested: T_{DC_i}N := T_{C_i}(T_DN).** T_{C_i} acts on the D letter as it stands, with its exact denominators and exponentials. It is **not** the product coefficient.

The soft terms of N are Σ_iT_{C_i}N + Σ_D(T_DN − Σ_iT_{DC_i}N), N already with its UV letters. This is what the laptop's f3h scan does (`sharp/hs.py`: `CD = TC(Dt)`).

*Why rule 4* (found by Astra and by the scheme author). T_{C₁} of [3,0,1] − [3,1,0] is found from 1/D₁₂ = 1/D₂ − (D₁ + 2k₁·k₂)/D₂² + …. The average over the directions of k₁ transverse to p replaces k₁·k₂ by (p·k₁)(p·k₂), and p·k₁ = (k₁² − D₁)/2, where the k₁² part has ω₁ = 1. So

    T_{C₁}([3,0,1] − [3,1,0]) = −(1 − p·k₂)[2,2,0].                                                                   (1)

The product coefficient has only −[2,2,0]. The term p·k₂[2,2,0] has joint order 1, but ω₁ = 0: it is a one-soft edge, and with a different nested term it stays and gives ∫da₁/a₁. [N] `soft/v2_checks.out`, item 3: the left side divided by the density of [2,0,0] tends to −0.158432, the density of −(1−p·k₂)[0,2,0] at a₂ = 1.

**S₂.** Let X_{F₁} := Σ(T_D − T_{DC₁} − T_{DC₂}) over the two-loop charge graphs f2a, f2b with the same rules, P₁(γ^μ) = 8. Then **S₂ := S₁² + X_{F₁}/8** (explicit in section 7).

## 2. Projector

**Lemma P [P].** Let T = tr(Hγ_μHV^μ), Y = Π^{ab}tr([γ_μ,γ_a]∂_{q^b}(H_+V^μH_−)), Π = g − pp, P₂ = Y − (d−1)²T. Then

| V^μ | T | Y | P₂ |
|---|---|---|---|
| γ^μ | 8 | 8(d−1)² | 0 |
| p^μ | 8 | 8(d−1) | −8(d−1)(d−2) |
| q^μ | 0 | 0 | 0 |

So P₂ is a fixed multiple of F₂ on covariant vertices, and P₂[s·γ^μ] = 0 for a scalar s with vanishing first q-derivative.
*Proof.* Hγ^μH = 2p^μH gives T. The derivative acts on H_±. For each transverse a the trace for γ^μ is 8 for μ along p and for each transverse μ ≠ a, so (d−1)·8(d−1). For p^μ each a gives 8. For q^μ the derivative sets μ = a in the commutator. ∎

**Scalars.** After the soft integration at fixed photon parameters a scalar is a function of invariants, so it is s(0) + O(q²), and a vector ∫k^α(…) is Ap^α + Bq^α. A q-derivative of a soft denominator adds one k and one pole, so it costs no order; it is removed by this remark, not by counting.

**Eikonal identity.** Hγ_νH = 2p_νH, and the same with ±.

## 3. Rows

Let Σ(P) = A(P²)P̸ + B(P²) be a one-loop self-energy at fixed photon parameter b, analytic near P² = 1 (section 8, step 0), m = A(1)+B(1), and w its sharp kinetic coefficient in chain sign (w = −W♯ of ROUTE-A). Put L = P̸−1, N = P̸+1, D = P²−1.

**Lemma R [P].** Σ − m − wL = L·Z(P), Z(P) = A − w + N·C(D), C(D) = (A+B−m)/D. At D = 0: ZN = κN with

    κ = A(1) + 2A′(1) + 2B′(1) − w = Σ′_os − w.

All matrices on one line commute, so several rowed self-energies on a line give (∏Z)·S: **one pole, exactly**, with residue ∏κ. ∎ (NL = D.)

**Lemma W [P].** The sharp vertex constant is −wγ_ν at the same b. A one-loop end block X_ν (soft vertex inside, zero soft momentum, sharp part removed) satisfies HX_νH = −κ·2p_νH.
*Proof.* Sγ_νS = −∂_νS on each electron line, so the vertex is −∂_νΣ, and the sharp vertex is −∂_ν(wP̸). With ∂_νΣ = Aγ_ν + 2p_ν(A′p̸ + B′), Hγ_νH = 2p_νH and Hp̸H = HH = 2H:
H(−∂_νΣ + wγ_ν)H = −[2A + 4(A′+B′) − 2w]p_νH = −2κp_νH. ∎

*Two-loop ends.* Any X_ν built from γ_ν, p_ν, p̸ satisfies HX_νH ∝ p_νH (the commutator [γ_ν,p̸] drops). No two-loop Ward identity is needed, because such an end occurs only with μ bare.

**Sharp values and the insertion (Astra) [P].** With h = d/2, W♯ = 2(d−2)b^{1−h}/d, Q♯ = 2d b^{1−h}/(d−2), and L₀ = ∫(weight of f_d) = 2(d−1)b^{1−h}/(h(h−1)), stripping e^{−b}: ∫s_d = 0, Q♯ − W♯ = L₀, W♯/L₀ = (d−2)²/(4(d−1)) = c.
This is (D1): M/2 = Ins − cG after the electron integration. (Symbolic: `v2_checks.out`, item 2.)

**Two-loop self-energy blocks.** Their mass row is sharp, so Lemma R does not apply. Write the block minus its letters as m_res + (function vanishing on shell, handled as in Lemma R). **The rest is m_res times the soft photon over one unit insertion**, which is Lemma M.

## 4. One unit insertion

**Lemma M [P].** The soft photon over the tree with one unit insertion on a soft line has no F₂ at ω ≤ 0, for each side separately.
*Proof.* S·1·S = 2S/D + 1/D, for N² = 2N + D.
(a) *First term:* 2/D times the tree. Modulo H_+ on the left and H_− on the right the tree numerator is 4p_+·p_−γ^μ − 2p̸_−k̸γ^μ − 2γ^μk̸p̸_+ + O(k²). The first term has no F₂. In the linear terms the average is k → r p + Bq, r = p·k. With p̸_−p̸γ^μ ≡ 2γ^μ − p_−^μ and
γ^μp̸p̸_+ ≡ 2γ^μ − p_+^μ they give 4r p^μ plus γ^μ, and the Bq part gives only q^μ. A q-derivative of the denominators times the linear term gives ∝ ⟨k^μ k·q⟩, only q^μ. So the p^μ coefficient is 8r/D³.
(b) *Contact term* at k = 0: 2γ^μp̸_+/D² ≡ 2(2p_+^μ − γ^μ)/D², so 4/D². The other side gives 2p̸_−γ^μ, the same.
(c) *Sum:* 8r/D³ + 4/D² = 4(2p·k + D)/D³ = 4k²/D³, which has order ω = +1. ∎

**Two insertions.** S³ = 4N/D³ + (N+2)/D². Summed over the three distributions around μ the F₂ coefficient at ω = −1 is −8/D³, not zero. This is the V12 term of section 10.

## 5. Counting, and the one-soft sum

Delete the hard photons: the 2n soft vertices and μ form the *skeleton* word with 2n gaps. *Hard intervals* are the connected unions of hard spans.

**Lemma S [P].** (a) A hard interval with m ≥ 1 skeleton vertices hides m − 1 gaps. (b) One with m = 0 (a self-energy on a soft line) splits a gap and adds one pole, which its row removes (Lemma R). (c) If the skeleton has a gap with no open soft photon (*reducible*) and the graph is irreducible, some hard interval has m ≥ 2.
*Proof.* (a), (b) are clear. (c) If no interval contains both ends of that gap, some point of the gap lies outside all intervals, and there the graph can be cut. ∎

So after the rows ω ≥ Σ_{m≥1}(m−1) ≥ 0, and ω ≥ 1 for a reducible skeleton (at most 2n−1 soft poles). At ω = 0 the skeleton is irreducible, all m ≤ 1, no k is left in a numerator, and each hard interval is taken at soft momentum zero.
The only exception is the unit insertion m_res of a two-loop self-energy.

**Values at ω = 0 [P].** Between two consecutive nodes stands H_±. A bare soft vertex gives 2p_ν, an end block −κ·2p_ν, a self-energy +κ, and μ gives H_+V^μH_−, with V^μ = γ^μ or the hard vertex block. Each soft photon joins two vertices: 4p_+·p_− = 4 + O(q²). Hence

    face at ω = 0  =  4ⁿ · Σ_{irreducible skeletons w} (label w) · (product of ±κ) · H_+V^μH_−.                       (2)

**Theorem 1 [P].** Σ_f T_Cf|_{F₂} = S₁ ⊗ K_{2,2}. On the charge side at two loops Σ T_Cf|_{F₁} = 8S₁ ⊗ K_{1,1} (without the letter of the whole graph).
*Proof.* n = 1: the only irreducible skeleton is s μ s, with label σ. For F₂ with two hard photons:
- *Both in the μ-block.* κ-product 1. V runs over the crossed and the nested two-loop vertices with all positions of μ, with the UV letters acting on hard variables only. Sum: 4σ⊗K_{2,2}. (Families i, j.)
- *One hard photon v around μ, the other o elsewhere.* o is a self-energy on the left or on the right soft line (h, twice), or an end block on the left or right (b, e). Values κ_o(1 + 1 − 1 − 1) = 0, all with the same F₂(V_v). **Z₁ = Z₂.** With fixed names, in the assignment of the family words, the sum is κ₂F(V₁) − κ₁F(V₂), which is not zero; it vanishes after symmetrization in the two hard photons.
- *μ bare.* All ends and self-energies are scalars, so (2) gives a scalar times γ^μ: no F₂. A two-loop self-energy leaves in addition m_res times one insertion: no F₂ by Lemma M. The two-loop UV letters P, PA, PB contract a whole interval, so they leave a tree or one insertion: the same.
- *Everything else* has ω ≥ 1.

Charge side, one hard photon h: outside the μ-block the four values cancel as before, inside it gives K_{1,1}. All self-energies there are one-loop, so there is no m_res. ∎

The families a, c, d, f have no soft face, and g has no one-soft face (table of all singleton gaps in `plans/astra3/CHAIN.md` §4).

## 6. The two-soft sum

**Theorem 2 [P].** Σ_f T_Df|_{F₂} = F ⊗ (1/8)ΣT_D(f2a + f2b)|_{F₁}, label by label, with exact denominators, at fixed hard photon parameter, with all rows, and also if the rows of the *soft* photons are left out on both sides.

*Proof, without soft rows.* n = 2, one hard photon h with its rows. By (2) and Lemma S:
- h around μ: the value is 16·(label w)·F for each irreducible two-photon word w with μ in one of its three gaps. Each pair (word, gap) occurs exactly once among the families.
- h elsewhere: μ is bare, so no F₂.

On the charge side (2) gives 16·8·(label w) for the same pairs. On the F₂ side at two loops μ is bare, so the sharp vertex constant of h contributes nothing. The labels, chord 1 opened first:

| word | μ gap | family | label |
|---|---|---|---|
| 1212 | 1, 2, 3 | e, g, b | [2,1,1], [1,1,2], [1,2,1] |
| 1221 | 1, 2, 3 | h, j, h | [3,0,1], [2,0,2], [3,0,1] |

*Soft rows.* If a soft photon s forms a one-loop self-energy, its on-shell row is −Σ_os(k_s) times the graph with a unit insertion, and

    Σ_os(k) = 2/D + (d−2)k²/(2D) − (d−2)/2,        of orders 1, 3, 2 (the photon factor included).                    (3)

The other soft photon over one insertion has ω ≥ −1. So only the first term with ω = −1 contributes. At that order the insertion is the scalar 2/D₁ in (2), and the argument above applies again: with h around μ, −(2/D₂)·2·[…]: **each label [3,0,1] becomes [3,0,1] − [3,1,0]**, with the same factor 16F or 16·8.
With μ bare there is no F₂ (a scalar times the tree; at order 0, Lemma M). If h is a self-energy beside the insertion, its own row belongs to it (product row). Two soft rows together have order ≥ 2. The sharp rows are in Lemma V. ∎

**Computations that agree [X].** `ss_values_41/42.out` (all 9 nonzero family coefficients), `ss_test_41/42.out`, `nest_test_*.out`, and Astra's independent `pairs.out` (300 placements).

## 7. Nested terms, UV factors of soft photons, S₂, and E = 0

**Lemma V (UV blocks among the soft lines) [P].** Let γ be a one-loop UV block all of whose lines are soft lines of D, with soft photon s, and s′ the other soft photon. Then for the sharp part of its letter

    T_{DC_{s′}}(T_γN) = T_D(T_γN),       T_{DC_s}(T_γN) = 0,

**so these terms drop out of T_D − T_{DC_1} − T_{DC_2}, on F₂ and on F₁, before any projection, for each lift.**
*Proof.* T_γN = e^{−a_s}Σ_jc_j ⊗ R_j, with c_j a function of the block parameters only and R_j a density of the contracted graph. As a UV coefficient of logarithmic type c_j is homogeneous: c_jda_s∏dα_e = (da_s/a_s)·φ(t)∏t_e^{ν_e−1}dt_e, t_e = α_e/a_s, φ smooth at t = 0. In the soft scaling a_s ~ ρ^{−2}, α_e ~ ρ^{−1},
so t_e ~ ρ, and every term of c_j has order ≥ Σν_e ≥ 1, in the joint scaling and in k_s alone. Hence T_D keeps only terms with R_j at order ω_{s′} ≤ −1. These are one-soft terms of s′ with exact D_{s′}, and T_{C_{s′}} leaves them unchanged. T_{C_s} finds only orders ≥ 1. The factor e^{−a_s} stays in front throughout. ∎

*The cases.* f3b {D,B,…} with C = E (soft photon 0 in B, s′ = 1); f3e {D,A,…} with C = E; f3h {D,A,…} with C, and by reflection its second two-soft letter E with B. In f3b and f3e each term is zero by itself: B, A are vertex blocks with two electron lines, so order ≥ 2, and the contracted graph has at most three soft poles, order ≥ −1.
In f3h the terms are not zero, only their difference. [X] `nested_uv_be.out`, `dn_pair.out` (d = 4 and one random d); charge side `f1_uvsoft.out` (d = 4, 7): in f2a all {D,γ}, {D,C,γ} vanish, in f2b the difference vanishes.
*Convention.* Taking the soft expansion of the damped function would give zero for each term. Both conventions give the same integrand, S₂ and E. The packets should use the definition of section 1, because it is an explicit product and needs no limit; by Lemma V they may then omit these pairs of forests.
*Order of L_γ and D.* The laptop applies A to the D letter. The result is again of the form of the proof, so the lemma holds for it too.
*Whole-graph block* (two loops, charge side): its coefficient has all electron parameters in t, so its T_D is zero. A UV block that contains one soft and one hard photon overlaps with D and is in no forest with it.

**The on-shell part of a soft self-energy row** is (3): it is in Theorem 2. In T_{C_1} the label [3,1,0] is unchanged (ω₁ = −1), and T_{C_2}[3,1,0] = 0 (ω₂ = 1).

**Nested sums.** T_{C_i} acts on the soft labels only, and is linear. Applied to both sides of Theorem 2:

    Σ_f T_{DC_i}f|_{F₂} = F ⊗ (1/8)ΣT_{DC_i}(f2a+f2b)|_{F₁},      hence      X_{F₂} = F ⊗ X_{F₁}/8 = (S₂ − S₁²) ⊗ F.   (4)

No separate computation of nested terms is needed.

**Theorem S, proof.** Soft terms = ΣT_Cf + X_{F₂} = S₁K_{2,2} + (S₂ − S₁²)F = S₁(K_{2,2} − S₁F) + S₂F = S₁J₂ + S₂F. ∎

**S₂ explicitly.** T_{C₁} of the labels of section 6, both assignments of the chords: [2,1,1] → [2,2,0] (once from e, once from b with the chords exchanged), [2,0,2] → [2,2,0], the h pair → −2(1 − p·k₂)[2,2,0], all others 0. The sum is (1 + 2p·k₂)[2,2,0]. Let

    B = 2([2,1,1] + [1,1,2] + [1,2,1]) + 2([3,0,1] − [3,1,0]) + 2([0,3,1] − [1,3,0]) + [2,0,2] + [0,2,2].

Each unordered pair of photons counts once, so with J = density of the Euclidean label (1,2), J(a) = ∫₀^∞β(a+β)^{−h}e^{−β²/(a+β)}dβ, and U = density of p·k[2], U(a) = ∫₀^∞β²(a+β)^{−h−1}e^{−β²/(a+β)}dβ:

    S₁² = 16J₁J₂,     nested sum N = 16J₁J₂ + 16(J₁U₂ + U₁J₂),     **S₂ = S₁² + 8B − N = 8B − 16(J₁U₂ + U₁J₂).**      (5)

This agrees with Astra (TWOSOFT §2) and with `ASSEMBLY.md` 3.2 (there T_CL = 48J₁₂² + 32J₁₂B′, the integrated form of N).
*Relation to ½S₁².* With D₁₂ replaced by D₁+D₂, B = [2,2,0] by partial fractions and S₂ = ½S₁². With exact denominators **S₂ ≠ ½S₁²**. The difference 8(B − J₁J₂ − 2J₁U₂ − 2U₁J₂) is integrable at both ends (Astra, TWOSOFT §2); its value in DR is 8 − 2π² = −11.7392 [X, `ASSEMBLY.md`]. Own quadrature at d = 4 with a_i cut off at e^{±10}, e^{±14}, e^{±18}: −10.791, −11.537, −11.685 [N, `s2_diff.out`], consistent with it.
It is the same on both sides of E, so E = 0 does not depend on it. j₂ and the family integrals do.

## 8. Integrability at fixed hard parameters

In this section the hard photon parameters b lie in a compact set of (0,∞), and |d−4| ≤ r with d complex.

**Step 0: Gaussian bounds.** Loop basis = photon momenta. Electron e carries the photons v_e ∈ {0,1}^n. A = diag(a,b) + Σα_ev_ev_eᵀ, U = det A, h⃗ = Σα_ev_e, Φ = h⃗ᵀA⁻¹h⃗. Every density is a finite sum of polynomials times U^{−d/2−m}e^{−Φ}.
Φ = sup_ℓ(2h⃗·ℓ − ℓᵀAℓ). Trial points in the hard directions only give Φ ≥ min(Y²/(4Σb), Y/(2n)), Y the sum of the parameters of the electrons covered by a hard photon. A trial point in one soft direction gives T²/(a+T), T the parameters covered by that photon only.
The maximum of several such bounds is at least their average. For fixed b > 0 this gives convergence, smoothness in b, holomorphy in d, and analyticity in the external momenta near the shell (the change of the exponent is O(|Δp|)·Y).

**Lemma F1 (one soft photon) [P].** For the density g(a) with its rows, as a → ∞, g − T_Cg = O(a^{−(Re d−1)/2}), locally uniformly in b and d. This is integrable for Re d > 3.
*Proof.* τ = a^{−1/2}, k = τκ, soft electron parameters β = t/τ. The scaled matrix, source and numerators are polynomials in τ, with majorant (polynomial)·e^{−cY − c·min(T²,T)} for every τ-derivative, uniformly in τ ∈ [0,1]. So g = a^{1−d/2}τ^{ω_min}(smooth in τ). The τ-expansion at fixed (t, α) is the soft expansion in momentum space:
an α_e pulled down raises a hard power, and the exact D keeps its t-dependence. The orders ω ≤ 0 are removed; the next one gives the bound. (A structure of negative order also feeds the later coefficients, so coefficients are matched order by order, starting from the lowest.) The structure (k²)^jD^{−n} has the leading constant ((d−n)/2)_jΓ(n/2)/(2Γ(n)). ∎
(The earlier remainder O(a^{−3/2}) for all 3 < d < 5 was false.)

**Lemma F2 (two soft photons) [P].** Let r < ½ and g a family density with all rows. For a₁ ≥ a₂ ≥ 1

    | g − T_{C₁}g − T_{C₂}g − T_Dg + T_{DC₁}g + T_{DC₂}g |  ≤  C(b) a₁^{−3/2+r/2} a₂^{−1+r/2},

and symmetrically. The bound is integrable: the inner integral gives at most a₁^{r/2}·const (a logarithm at r = 0), and −3/2 + r < −1.
*Proof.* Coordinates τ = a₂^{−1/2}, θ = (a₂/a₁)^{1/2} in [0,1]². k₁ = θτκ₁, k₂ = τκ₂; parameters of lines carrying k₁ only are t/(θτ), those carrying k₂ or k₁+k₂ are t/τ. The scaled matrix and source are polynomial in (θ,τ), and step 0 with three trial directions gives one majorant for all derivatives. So g is a Laurent monomial times a smooth function.
*Powers.* On θ = 0, for every τ > 0, negative orders vanish in F₂: this is section 5 with k₂ and h hard, rows included (for a two-loop self-energy, Lemma M). On τ = 0, for every θ, they vanish by section 6. This holds family by family, since every row belongs to its own family. By Taylor's formula with integral remainder
g = W·G with W = (a₁a₂)^{1−d/2} and G ∈ C²([0,1]²). The letters with exact denominators are of the same form. For the h pair, [3,0,1] − [3,1,0] = −(D₁+2k₁·k₂)[3,1,1], so its apparent θ^{−1} is absent.
*Remainder.* R := (g − T_Dg)/W satisfies R(θ,0) = 0, because T_D keeps the leading joint coefficient at every ratio. After the rows T_{C₁} has only the label σ₁, so T_{C₁} of a density W·G′ is W·L(θτ)G′(0,τ), with L(s) = 2s^{2−d}J(s^{−2}) smooth and L(0) = 1. **By rule 4 this applies to g and to T_Dg alike**, so

    (1 − T_{C₁})R = [R(θ,τ) − R(0,τ)] + (1 − L(θτ))R(0,τ) = O(θτ),

the bracket being ∫∫∂_θ∂_τR. T_{C₂}R is J₂ times a function of a₁ alone, W·L(τ)·R̃(0, a₁^{−1/2}), R̃ the same object in the sector a₂ ≥ a₁, with R̃(0,0) = 0. So it is O(a₁^{−1/2}) = O(θτ). Multiply by |W| ≤ (a₁a₂)^{−1+r/2}. ∎

*Sharp factors.* A sharp block is a separate massless factor and does not obey the bound on Φ. It is integrated by itself (ROUTE-A Proposition I(b)). If its photon is soft, e^{−a_s} is flat at that face and every estimate holds trivially.
*Numerical check of rule 4* [N] (`v2_checks.out`, item 3; Astra's `edge.out`): at a₂ = 1, a₁^{d/2−1}(B − J₁J₂) tends to 0.14966 at d = 4, so the product form leaves a logarithm. a₁^{d/2−1}(B − J₁J₂ − 2J₁U₂ − 2U₁J₂) is −1.0·10⁻², −1.3·10⁻³, −1.4·10⁻⁴ at a₁ = 10², 10⁴, 10⁶. The same at d = 3.8.

## 9. One-loop functions as single densities (Astra, LIMITS §2; re-derived) [P]

a photon, α total electron parameter, V = a+α, x = α/V, h = d/2, units x_loop = α_em/4π, common factor R_u(a), dα da = V dV dx.

    F:   α V^{−h}[4x − 2(d−2)x²] e^{−Vx²},                         ∫ = 2 at d = 4
    F′:  4(d−3) α²x² V^{−h} e^{−Vx²},                              ∫ = 4Γ(4−d/2), so 4 at d = 4
    j₁:  x V^{2−h}{[4x+(d−2)x²]e^{−Vx²} + ((d−2)²/2V)(e^{−Vx²} − e^{−V(1−x)})}  in dV dx,    ∫ = 5 − ½ = 9/2 at d = 4

F′ is obtained from the mass derivative by subtracting ∂_α[4α²V^{−h}e^{−Vx²}] at fixed a, whose boundary terms vanish (identity checked symbolically, `v2_checks.out` item 1). After the V integral F′ is bounded by const·x^{Re d−4}, F by the same; at small and large V j₁ has the bounds O(1) and O(V^{−3/2}), O(V^{−2}) before V^{2−h}.
So each has one integrable majorant for complex d near 4. Lemma M is the reason that F′ exists. The form of F′ before the subtraction is not absolutely integrable at λ = 0.

## 10. The powers of 1/m_γ [P]

One soft photon over f3h has F₂ terms at order −1. With m_i the on-shell mass and V_i the F₂ block of hard photon i, common factor D^{−3}:

| piece of h | coefficient |
|---|---|
| bare | −8m₁m₂ + 8(m₁V₂ + m₂V₁) |
| minus row 1, minus row 2 | +8m₁m₂ − 8m₁V₂, +8m₁m₂ − 8m₂V₁ |
| product row | −8m₁m₂ |

The sum is 0. (From section 4: two insertions −8, one insertion next to V: 2·4.) So the powers cancel inside h, after the hard integration, with **both single rows and the product row**.
They correspond to insertions as follows: the product row to two insertions on the one-loop vertex (V12 → −π/(2λ)), the single rows to the two outer insertion sites of the rainbow (V21). The crossed graph and the inner site of the rainbow have no such power.
Astra finds λV21 → π(F_L − m_L) for the rainbow at fixed heavy mass and 0 for the crossed graph (LIMITS §4). This is a correspondence of mechanisms, not an equality of terms: the physical counterterm of a family need not equal the rows of that family. Only totals may be compared, as in (TOT-M).
The cancellation needs the coefficient of Ins to be the on-shell mass. Row M (M/2 = Ins − cG) has this too and differs only by a multiple of the reduced graph; it changes κ and the constant E (by −c·(3/2)·F* = −1 at two loops), not the powers. (The first version of this proof said otherwise.)

## 11. Hard integration by parts, Laplace uniqueness

**The proof of sections 2–7 uses neither.** They matter only for reading the computations [X] that reduce to master integrals. The version in `PROOF-SOFT.md` §§1, 3 was not correct (bounds near b = 0; a rational factor in M² is not an operation at fixed b). Repair (Astra, ANALYSIS §1):
1. Work first at real d so far below 0 that all Gaussian expressions and the finitely many derivatives needed extend by zero to U = 0. Then the densities have polynomial bounds on b ∈ (0,∞), and the Laplace transforms exist for all M² > 0.
2. Momentum IBP holds for the Gaussian at fixed parameters. Photon powers: multiplication by b/a, not by b. A numerator l²+M² acts as −∂_b + M², with the boundary term at b = 0 as the contracted sector.
3. If all rational coefficients of the reduction vanish, the transforms agree, so the densities agree almost everywhere and, being continuous in b > 0, everywhere.
4. At fixed b both sides are analytic in d (after clearing rational factors). Continue to d near 4.

A test at a point of a finite field is evidence for the rational identity and not a proof of it.

## 12. Agreement with the laptop's sharp-damping results

- *f3h C₂.* Their inner object 768K equals −4[κ(a₁)V(a₂) + V(a₁)κ(a₂)], V = 8(d−1)(d−2)F, exactly at fixed photon parameters after the electron integration, at d = 4 and one random d [X, `c2_compare_*.out`]. This is the middle case of Theorem 1 for h.
- *Sign.* Their raw F₁ is −8 times the normalized one (`SETE-MARGINS-D.md` line 63), so −1/4, −1/8 are 2, 1.
- *T_A* is (D2) term by term (`ta_compare.out`).
- *Astra* confirms the C₂ identity symbolically at d = 4, without project code (`plans/astra3/sharp.out`).
- *Provenance.* `c2_compare`, `nested_uv_be`, `dn_pair` and `f1_uvsoft` read data or use code from the laptop's folder `sharp/` (422fb2d, repaired engine). They are comparisons with it, not independent of it. All other scripts named here are my own.

## 13. What remains

1. **(FAM):** one majorant in all parameters together for each family. Section 8 gives none; ASSEMBLY Lemma U gives the form of a certificate.
2. **(H3):** that the lifted letters of the packets integrate to the chain letters of section 1. In particular each packet with D must define T_{DC} by rule 4.
3. **(LOW)** for j₂ and y₂, **(TOT-M)**, **(TOT-D)**: `plans/scheme/ASSEMBLY.md`. S₂ in j₂ must be (5).
4. A second reader for this version. Astra read the earlier files, not this one. New here and unread: Lemma V, the written form of Lemma F2 with rule 4, and section 0.

## 14. What changed against the first version

Nested term by rule 4; S₂ ≠ ½S₁² for exact denominators; exponent r/2 in Lemma F2 (the old bound was not integrable for r ≥ ¼); remainder and orders for d ≠ 4 in Lemma F1; two-loop self-energy with sharp mass treated as a unit insertion; Lemma S for gaps, not lines; Lemma R as an exact product; F′ for complex d;
Laplace argument repaired and shown to be unnecessary; the row-M claim and the list of configurations for μV21 corrected; UV factors of soft photons (Lemma V) with proof; photon power rule b/a.
