# Audit of Lemma B (`PROOF-SOFT-v6.md` §8)

2026-12-24, refute first, on paper with own programs. No Lean, no commit. Marks: [P] checked by hand, [N] own numbers.

## Verdict

**YES. The lemma holds and its proof is sound**, for bare terms as printed and for UV terms after repairs 1 and 2. No use of it needs the false label-by-label version. Four repairs of the text, none changes a result.

## Repairs

1. **UV terms (steps 1, 2, 4).** The text uses Step 0 (exponential decay) for all electrons. A sharp block has massless electrons, no exponential, and single monomials can diverge: AE found slack d/2 − 2 in a letter P of f3b, so divergence for d ≤ 4. *Repair:* by Prop. I(a) the term is Σ_jB_j(block)·C_j(reduced graph). Choose the C_j linearly independent. Then each B_j is a finite combination of values of the whole term at fixed outer parameters, so it is integrable by Prop. I(b). Steps 1–5 are applied to the C_j only; for the B_j the lift is undone by Tonelli in momentum space (Prop. I(c)), not by the boundary argument. The massive row part e^{−Vx²} obeys Step 0 by itself.
2. **Range of d.** Prop. I is proved for real d, 3 < d < 5. So with UV terms state the lemma for real d. All uses have real d. For bare terms complex d is fine.
3. **Step 1, power 0.** The formula is stated for ν ≥ 1. A label may have power 0 or less on a line. Then the boundary term at 0 is not zero; it is the contracted line, for every lift the same. One sentence. Also say that the photon power is 1 in every lift: a numerator K_x stays under e^{−a_xK_x} and is not integrated by parts in a_x. Otherwise "depends on I only" is false at fixed a.
4. **Step 3, "for m ≥ 1 the constant is not zero" is false at d = 4.** The constant of K^jD^{−m} is ((d−m)/2)_jΓ(m/2)/(2Γ(m)), which is 0 for K/D⁴ at d = 4 (order ω = 0) [N, `step2_own.out`]. The proof does not need the sentence: only the upper bound for all labels, and the constant ½ of 1/D², are used. Delete it. Consequence: a test at d = 4 alone cannot see a K/D⁴ term. This matters for f3h only (power 4 on the soft line); there Lemma R excludes it.

## The five points

**(1) Lift and convergence: holds [P].** At fixed real k the ℓ-integral is Gaussian with real linear part r (from k) and imaginary part h (from p). Its modulus is at most polynomial·exp(rᵀA⁻¹r − Σα(c·k)²)·e^{−hᵀA⁻¹h}. The first exponent is ≤ 0, the second is the Φ of the hard graph, because every hard line has a nonzero hard incidence vector. So the α-integral converges uniformly in k, for every d, and G has derivatives of polynomial growth. *Order of integration:* k and hard α may be exchanged at fixed β. But β must be last: in (β, k) jointly the integral is not absolutely convergent at k = 0, since n₀ ≥ 3 and 2n₀ > d. The text keeps this order; say so.

**(2) Scaling and exchange: holds [P].** With a = a′/τ², β = t/τ, k_soft = τκ the matrix is diag(a′ + τt, b) + (positive semidefinite, polynomial in τ), so its inverse is bounded by 1/min(a′, b). The soft trial point gives t²/(a′ + τt) ≥ c·min(t², t), the hard one c·min(Y², Y), and Φ is at least their average. So there is one majorant for all τ ∈ [0,1].

**(3) Uniqueness: holds [P].** Both sides are expansions of the same function g(a′/τ², b) at fixed b. Only the limit τ → 0 of τ^{2−d}g is used, not equality for all τ. The error is O(τ), and the constant of 1/D² is ½. No uniformity in b is needed. *Addition:* the second hypothesis is not independent. If n₀ ≤ 3 (f3b, f3i, f3j), the only labels with ω ≤ 0 are D⁻², D⁻³. (K1) says that the order −1 is absent, so the coefficient of D⁻³ vanishes. For these families (K1), which is exact, is enough.

**(4) Uses: all need only the integrated statement.**

| place | needed |
|---|---|
| Theorem 1, Theorem S, E(u) = 0 | densities at fixed photon parameters |
| Lemmas F1, F2; P0′ step 4(i) | electron-integrated remainders. The identity holds for every b > 0, so the bounds pass from the momentum letters to the packet letters |
| nested letters T_C(T_D) | not Lemma B: `OBLIGATIONS-EXACT.md` O5 is exact before the integration |
| D letters, letters of f2a, f2b | not Lemma B: formula (1) and Theorem L |
| ASSEMBLY-GAP §3 step 3, §4 step 1; DRSIDE (2) | Theorem S against functions of a only |
| Prop. C, (FAM), definition of J_f | use c_CΛ_C as defined; the identity is not used |
| Lemma M, T5 (PC, PAC, PBC of f3i) | the case h = 0: ∫c_C = 0 with c_C ≠ 0 |

*One place to word with care:* P0′ step 4(i) lists CA, CB, CAB of f3h one by one, while the lemma covers sums only. Use the classes of equal exponentials. `f3h_forest.out` shows that each of the four classes of the C sum has the one weight of σ, so the lemma applies class by class.

**(5) Own computation [N], `lemmab.py`, `lemmab_run.py`, `lemmab_{3,4,5}.out`.** f2b (word 0 1 1 0), photon 0 soft, F₂ projector of §2, three places of the vertex. Own gamma matrices in integer dimension d = 3, 4, 5, own Wick code, exact leading coefficient in τ. No table of a packet is read. My one-loop density has the integral of F of §10 (constant factor −¼, my trace normalization).

| test, b = 7/5 | result |
|---|---|
| c free of the soft electron | yes, at d = 3, 4, 5, in lifts (soft, hard) = (4,2) and (4,3) |
| ∫c_C / 4F | 1 to 18 digits, d = 3, 4, 5, lifts (4,2) and (4,3) |
| self-energy place alone | ∫c = 0 to 10⁻³⁴, c ≠ 0 |
| finite a, d = 4: g/(4JF) at a = 10², 10⁴, 10⁶ | 0.5626, 0.95021, 0.994958; (ratio − 1)·√a → −5.04, so the error is O(τ) as claimed |
| two different lifts at finite a | equal to 3·10⁻⁶ or better (grid accuracy) |
| **control, before the electron integration** | c/(4F) at e = 1/5, 1, 5 is −3.51, 0.92, 3.33 (d = 4): **fails**, and it changes with the lift |

Not done: a three-loop test (the packet and the laptop session have them for f3i, f3j), and a numerical test with a UV letter.
