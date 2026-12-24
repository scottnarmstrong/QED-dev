# The mirror identities f3e = f3b and f3f = f3d for the densities

Packet `scheme`, 2026-12-24. Paper and scripts, no Lean. d is a symbol throughout.
Marks: [P] proof here; [X] exact check at random points modulo 2^61 − 1 or in ℚ; [CA] exact polynomial identity; [L] in Lean.
Used in `plans/schemeB/ASSEMBLY-GAP-v5.md` §2, "Mirror families". It answers G3 of `plans/iprime/AUDIT-V5.md`.

## 1. Statement

Words along the electron line: f3b 0 1 0 2 2 1, f3e 0 1 1 2 0 2, f3d 0 1 2 0 2 1, f3f 0 1 2 1 0 2. Lines: photons 0, 1, 2; then the electron lines of the Lean tables. Put

    β_e(α) = (α2, α0, α1, α6, α5, α3, α4),          β_f(α) = (α2, α0, α1, α7, α6, α5, α4, α3).

**Proposition.** For every d and all α > 0, each of the following functions of f3e at α is that of f3b at β_e(α), and each of f3f at α is that of f3d at β_f(α):
(i) the bare density b, with its factor 1/∏Γ(ν); (ii) each UV letter, including both parts of the mass row; (iii) each soft letter; (iv) hence J, **J_e = J_b∘β_e and J_f = J_d∘β_f**.

| of the partner | photons | electrons | blocks and soft sets |
|---|---|---|---|
| f3b → f3e | 0, 1, 2 → 2, 0, 1 | 3, 4, 5, 6 → 6, 5, 3, 4 | A {2,6} → {1,4}; B {0,3,4} → {2,5,6}; P {1,2,4,5,6} → {0,1,3,4,5}; D: photons {0,1}, electrons {3,4,5} → {0,2}, {3,5,6}; E: 1, 5 → 0, 3 |
| f3d → f3f | 0, 1, 2 → 2, 0, 1 | 3, …, 7 → 7, …, 3 | A {2,5,6} → {1,4,5}; P {1,2,4,5,6,7} → {0,1,3,4,5,6}; Q {0,2,3,4,5,6} → {1,2,4,5,6,7} |

In the names of `H3-v4.md` §3b, the images of A, B, P of f3b are the B, A, P of f3e, and those of A, P, Q of f3d are the A, Q, P of f3f. The numerator lines are 7 ↔ 8 for f3b/f3e, and 8 ↔ 8 for f3d/f3f.

## 2. Bare density [P]

**Lemma T.** Let θ be the linear map on words of γ's that reverses the order and fixes each γ^μ. Then tr θ(X) = tr X for the trace with symbolic d.
*Proof.* tr(v̸₁⋯v̸₂ₙ) = 4 Σ over pairings of (−1)^{crossings} ∏(v_i·v_j). Reversal maps pairings to pairings with the same crossings. An odd word has trace 0. Contracted indices are pairs of vectors, summed with g^{μν}, and g^μ_μ = d on both sides. ∎
(For matrices in even dimension this is charge conjugation: θX = ΓCXᵀC⁻¹Γ⁻¹ with Cγ^{μT}C⁻¹ = −γ^μ and Γ anticommuting with every γ^μ. The lemma does not need C.) There is no γ₅.

**Diagram.** Let L_j^μ(w) be the electron line of the word w with the external vertex on segment j = 0, …, 4. The momentum of segment i is p minus the momenta of the photons that cover it. Reversal keeps the set of photons covering a segment. So with k₁^e = K₂, k₂^e = K₃, k₃^e = K₁ (K: loops of the partner), θ(1 + ℓ̸) = 1 + ℓ̸ gives **θL_j(e) = L_{4−j}(b)**, and the same for f and d. The denominators agree segment by segment. The signs of the momenta do not change.

**Projector.** With H = 1 + p̸, α transverse to p, and L^{(i,α)} the line with segment i replaced by S_iγ^αS_i, the raw numerator on segment j is

    −(d−1)² tr(Hγ_μH L^μ)  +  ½{tr(H[γ_μ,γ_α]γ^α L^μ) − tr(γ_α[γ_μ,γ^α]H L^μ)}  +  ½ Σ_i σ_i tr(H[γ_μ,γ_α]H L^{μ,(i,α)}),

σ_i = −1 before the vertex and +1 after it (the derivative in the momentum transfer).
- The first term is fixed by θ.
- In the second, θ(H[γ_μ,γ_α]γ^α) = −γ^α[γ_μ,γ_α]H, so its two parts change places.
- In the third, θ(H[γ_μ,γ_α]H) = −H[γ_μ,γ_α]H, and the segments before and after the vertex change places, so σ_i changes sign as well. The two signs cancel.

So position j of the mirror equals position 4 − j of the partner, for all momenta and all d. The sum over j and the Gaussian integral over the loops, a change of variables of determinant 1, give N_e = N_b∘β_e as functions of α, and U and F likewise.
**Constants.** ν_e = (1,1,1,3,2,2,2) is ν_b = (1,1,1,2,2,3,2) carried by the same map, so ∏α^{ν−1} agrees and ∏Γ(ν) = 2 in both. For f3f and f3d all electron powers are 2 and ∏Γ(ν) = 1. The projector and setEConst(d) do not depend on the family. ∎(i)

## 3. Letters [P]

A letter is defined by the function N, the set of lines on which it acts, and data that the reversal carries along. The table in §1 gives the sets.
1. **Vertex blocks (sharp).** T_γ is the leading coefficient of N, times U^{−d/2}, under scaling of the parameters of γ, times exp(−Σ of its photon parameters) and the on-shell exponential of the quotient graph. All three are functions of N, U, F and the set γ. Nested letters are taken in the carried order (P or Q before A).
2. **Mass row (f3b, f3e).** T_A = Ins·[u f_d + ρ_d]e^{−Vx²} + u[N s_d − cG f_d]e^{−a_A}.
   - x, V, u, f_d, ρ_d, s_d depend only on the photon and electron parameter of A: (α2, α6) in f3b, (α1, α4) in f3e, which correspond.
   - The leading row N comes from N as in 1.
   - Ins = M/2 + cG is the trace of the graph with the unit matrix in place of the block. It is again a line with the projector of §2, now with the factor 1 at one place, and θ(1) = 1. So §2 applies with the four remaining positions of the vertex, and so it does for G. The coefficient c depends on d only.
   - Insertions that vanish (with P and with D) vanish in both.
3. **Soft letters (f3b, f3e).** T_D N = c_D·Λ_D with c_D = lead_D(N)/lead_D(Λ_D). The label Λ_D has exact denominators with powers (1, 1, 2) on the lines (3, 4, 5) of f3b, that is, on (6, 5, 3) of f3e: [1,2,1] of f3b is [2,1,1] of f3e in its own photon names. The leading coefficient in the scaling (photons −2, electrons −1) is a function of N and of the sets. The same holds for T_E (photon 1 and line 5; photon 0 and line 3). T_DE = T_E(T_D N) is a composition of carried operations. f3d and f3f have no soft letter.

The forest lists are carried to each other with their signs: 14 terms for f3b and f3e, 6 for f3d and f3f. ∎

## 4. What the deduction uses [P]

- **Regulator.** R(a) = ∏(e^{−λ²a_i} − e^{−Λ²a_i}) is symmetric in the photons, so R∘β = R. For every integrable term g, ∫R·g∘β = ∫R·g. This gives equal a, rm and fin.
- **Dimensional side.** The regions a_i ≷ 1 are permuted. The exponents δ_i are permuted with the photons ((D3) of v5): for δ of the mirror, the partner has (δ2, δ0, δ1). At δ = 0 and after the sum over the regions, DR[J], DR[letters], and hence dr and rd, are equal.
- **Counterterm shares.** v5 puts all of CT_DR in one of a, c, g, h, i, j. So ct_b = ct_e = ct_d = ct_f = 0, and dr₄ = dr₁, dr₅ = dr₃ hold without a statement about counterterm graphs. Any other choice would need ct_e = ct_b and ct_f = ct_d.
- **Caution.** The identity holds after the renaming, not at the same α. A pointwise cancellation in the photon parameters (E = 0) must use f3e in the names of f3b, or symmetrize (PS-v6 §5).

## 5. Lean densities

- **f3b, f3e:** J_b = ½·bSharp (½ = 1/∏Γ(ν)) and J_e(α) = ½·bSharp(β_e α); family constant setEConst(d)/2, 1/6144 at d = 4. That bSharp is made of these letters is by reading (`plans/f3bdef/DEF.md`, blind reader `plans/f3bdefaudit/AUDIT.md`), not a Lean theorem.
- **f3d, f3f:** J_d = dSharp and J_f(α) = dSharp(β_f α); family constant setEConst(d), 1/3072 at d = 4 (`dFin` in `SetEF3dLimit.lean`). By reading: `plans/f3dsharpaudit/AUDIT.md`.

## 6. Checks (`plans/scheme/work/mirror/`)

| check | result |
|---|---|
| `mir3.py`: my trace program, d and all scalar products random, 3 points, each position j against 4 − j, value and denominators separately | [X] bare: 15 of 15 for each pair |
| same, leading parts of A, B, P, PA, BA (f3b/f3e) and A, P, Q, PA, QA (f3d/f3f), blocks massless and without external momentum | [X] 15 of 15 each |
| same, unit matrix in place of A (this is Ins), and its leading part along B | [X] 12 of 12 each |
| control j against j | [X] agrees only at j = 2, as it must |
| `tab4.py`, d = 4: my forest tables, made from each word by itself with explicit matrices; all letters, mass row and soft letters, with exponentials, in ℚ, one random point per position | [X] equal at all 5 positions, both pairs; unequal without the photon renaming |
| `plans/mirror/dens.py`: numerator polynomials of the Lean tables, d a variable | [CA] identical (not mine) |
| `SetETraceCompletionMirror.lean`: completion tables renamed | [L] |

**Not checked by machine:** the soft letters and the complete mass row at d ≠ 4. There §3 is the argument; its inputs N and Ins are checked at random d.
