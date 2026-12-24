# Audit of LAPTOP-VALUE-UNIQUE.md

Independent reader, 2026-12-24. Refute first. Paper and offline scripts; no Lean written or built.
Marks: [X] exact computation, own code; [N] numerical; [P] proved here on paper, no second reader.
Scripts and outputs in this folder: `cutfan`, `jetcheck`, `targets`, `common`.

## Verdict

**The theorem holds: facet value = Z(s0) = regional value, for real irrational d > 0.**
**The step from there to the Lean value `jetVal` is missing.** The text keeps K = d/2 fixed, but the Lean line moves d. §1 repairs this.

| item | verdict |
|---|---|
| Lemma 1 (signs), resistances and greedy step, fan S | holds |
| the same for the fan S′ cut at a_i = 1 | holds |
| Lemma 1′ | holds |
| Lemma 2, common domain at s* = K b + ε(1,…,1) | holds for fixed K > 0 |
| Proposition 3, Theorem 4 | hold |
| Theorem 5.1 (photon regulators only) | holds |
| powers ≤ 0 on parent lines | value covered by the lift; regularity of J there only implied. **Holds with repair** (§1, step 2) |
| the numerator line | covered; one sentence in §1 of the text is wrong as written (§3) |
| Theorem 5.2, every order gives the same value | holds |
| factor Γ(K)/Γ((L+1)K − \|s\|) | holds |
| match with Lean `jetVal`, constants | **not in the text; holds with repair** (§1) |
| ray lists of S and S′ | hold [X], own program, all twelve graphs |

## 1. The missing step: K must move too [P]

**The gap.** Lean's `val n d₀` is the limit λ → 0 of the normalized integral at ν = n + λw, d = d₀ + 2hλ, with h ≥ 1. No line with h = 0 is possible: the degree row gives (L+1)h − Σw ≥ 1. The text proves uniqueness of the continuation in s at *fixed* K. That says nothing about a line on which K changes.

**Repair.** Continue in (s, K) ∈ ℂ^{n+1}. Write P = U + F for the parent, M(s,K) = ∫x^{s−1}P^{−K}, l_r = ⟨r,s⟩ − g(r)K, and

    Ω = {Re l_r(s,K) > 0 for all facets r},
    J(s,K) = Γ(K) / (Γ((L+1)K − |s|) ∏Γ(s_i)) · M(s,K).

1. *Continuation.* Ω is convex, and it is not empty: it contains (s*,K) for K > 0. M is holomorphic on Ω. Relation (2) of the text continues it to ℂ^{n+1}, with poles only on l_r = −k. In the text's own proof it is enough to add that G = V^{−K}e^{−Φ} is entire in K, since V ≥ 1.
2. *J is holomorphic near (n, d/2) for **every** n ∈ ℤ^n, d irrational.*
   - For n ≥ 1: each l_r is irrational, or ≥ 1 by Lemma 1.
   - For an entry ≤ 0, integrate by parts in x_i. With c_γ the coefficients of P,

         J(s,K) = Σ_{γ_i ≥ 1} c_γ γ_i · poch((L+1)K − |s|, L+1−|γ|) · [∏_j poch(s_j,γ_j)]/s_i · J(s+γ, K+1).

     The bracket divided by s_i is a polynomial, since γ_i ≥ 1. Repeat until all entries are ≥ 1.
3. *The Lean line.* All slopes are ≥ 1, so the line lies in Ω for Re λ large. There `Iline` = J. By step 2, `val n d` = J(n, d/2), for every allowed direction.
   The same holds for any line with eventual convergence, also with zero entries in w. This is the content of fact 5.
4. *Identities between finite sums.* For each T the set {all Re l_r > T} contains large multiples of (s*,K). So any finite number of shifted terms converge together there. An identity that holds there, with coefficients polynomial in (s,K), holds everywhere.
5. *Powers ≤ 0 on the face.* On such a set, integration by parts gives

       J(s − k e_i, K) = normalization × ∫x^{s−1}(−∂_i)^k P^{−K}.

   Let s_i → 0. A term x^α P^{−K−j} carries poch(s_i, α_i), which goes to 0 unless α_i = 0. This is the `jetVal` rule for n_i = −k.
6. *A line b off the face (the numerator).* D_b^k in the momentum integral is (−∂_b)^k at x_b = 0 of U^{−K}e^{−F/U}, with U, F in all nine variables. Integrate over the overall scale before differentiating: this gives factor (1) of the text with |s| replaced by |s| − k = Σn. Negative coefficients in x_b do no harm, because only derivatives at x_b = 0 enter.
7. *Constants.* The term c·x^α with power j has the coefficient

       (−1)^j poch(K,j) · [Γ(K)/Γ((L+1)K − Σn)] / ∏Γ(n_i)

   in front of M(n⁺+α, K+j). Divide by the normalization of J(n⁺+α, K+j). Γ(K+j) cancels, and what remains is

       (−1)^j · poch(L_p d/2 − Σn, L_p j − |α| − |n⁻|) · ∏ poch(n_i⁺, α_i).

   With (−1)^{|n⁻|} in front, this is `jetVal` (`DimReg/F3cJetFamily.lean:97`) term by term. ∎

**Conclusion.** jetVal n d = value of the lifted Schwinger terms, each divided by ∏Γ(ν_e) = the regional value in Euclidean normalization. The sign (−1)^{Σn} of I_f is extra, as in PLAN.md.

**[N]** `jetcheck`: one-loop on-shell function with two extra lines that repeat a momentum, so the exact value is known. 432 labels, powers ≤ 0 on and off the face, irrational d: `jetVal` formula and exact value agree to 5·10⁻³⁶.

**How often it matters [X]** (`targets`). The eight families with explicit target lists have 12,432 labels in V_f. **12,144 of them have an entry ≤ 0 on a parent line.** So step 2 and step 5 are the normal case. No target label has a positive power off the parent lines; such labels occur only inside the IBP certificates (GATE0 §2) and need no regional value.

## 2. The attacks that failed

**Lemma 1.**
- *Lines with equal momentum are merged.* Φ depends only on the sum of their parameters, so the resistance argument applies with all of it on one line. In all twelve graphs the merged U has degree ≤ 1 in each variable and coefficients 1 [X].
- *Greedy step.* An order that sorts r also sorts r⁺ and r⁻, with ties. One basis is therefore minimal for all three.
- *Is the cone really a cone of the fan?* Yes. Newt(U) is the face of degree L of Newt(U+F), so each vertex of Newt(U) is a vertex of Newt(U+F). The fan is pointed, because the polytope has full dimension.
- *Cut fan.* r, r⁺, r⁻ lie in the same closed orthant of photon signs. So the argument is unchanged.
- *Rays on the border of a non-polar cone.* If such a ray is polar, a monomial of U is minimal there too. So it is a ray of the cone used in the proof.

**Lemma 1′.** Lines of equal momentum lie under the same photons, so S_l is well defined.

**Lemma 2.** Exponents of U − U span dimension n − 1 [X]. ε has to be small only against finitely many rays. The set S′ is the same for all Q.

**Proposition 3.** The mixed corner, some q_j = 0 and others > 0: derivatives in t_j bring down powers ∏t_k^{−q_k}, and the exponential absorbs them. Integers q_j, so G is smooth.

**Theorem 5.1.** The domain of Z_Q contains s0 + (δ,0) for large s and is convex, so the restriction is the same branch. All monomials converge there together. So the regional value also does not depend on how the numerator is written.

**Theorem 5.2.**
- Slacks never decrease and the used one grows by ≥ 1, so the process stops for every order.
- Facets with g = 0 have slack ≥ 1, but may be used if the margin is larger. No division by 0.
- **"−(1,…,1) is the only non-polar facet normal" needs no computer.** On a non-polar facet all monomials belong to F, so the facet lies in the plane of degree L+1. The reservation at the end of §9 of the text can be deleted.
- [N] random adaptive orders with random margins, one loop, d = 3.798, 3.9, 4.1: agreement with the exact value to 2·10⁻³⁹.

**Factor (1).** Recomputed. With α = λβ:
- Z gives Γ(|s| − LK)·Φ^{LK−|s|}U^{−K};
- the U + F integral gives Γ(|s| − LK)Γ((L+1)K − |s|)/Γ(K) times the same function.
- It agrees with `normF` (`DimReg/ThreeLoopLineVal.lean`) for K = d/2. For a term with U^{−d/2−j} both K and |s| are those of the term, as the text says.

## 3. Small corrections to the text

1. §1, "the missing powers *and the irreducible numerator* are polynomials in the denominators": false for the irreducible numerator, which is independent of the parent denominators. What is used, and is true: it is a polynomial in the loop momenta, so its Gaussian mean has the stated form.
2. Lemma 2 needs K > 0. "d real and irrational" in Theorem 5 therefore means d > 0. With §1 this restriction disappears.
3. §3, "a label with an index ≤ 0 may be used directly only as J": right, but it needs step 2 of §1.

## 4. Compared with the fixed word (AUDIT.md §1.5)

- The fixed word is one of the allowed orders. The two results agree.
- **For Lean it does not simplify §1.5 or fact 5.** Order independence is proved by continuation in several variables. The fixed word avoids that: two directions through the same point give the same expression.
- A recursion that chooses facets by the size of the slack is not one formula along the line. So the fixed word should stay the definition.
- What can be used: Lemma 1 explains without lists why μ ≥ 0 when m = 0. The check in the kernel is cheap anyway.
- §1 proves fact 5 once more on paper, independently.

## 5. Second program for the cut fans [X]

`cutfan.py` builds U and F from the photon words by determinants. For each monomial B of U and each photon sign pattern it computes the extreme rays by integer double description.

- **All twelve graphs: S, the rays added by the cut, and the values of h equal the lists in §9 of the text.**
- No ray has mixed signs. All rays with h = 0 are unit vectors. max |h| = 4 at two loops, 6 at three.
- All coefficients of F are positive. The only non-polar facet normal is −(1,…,1).
- `schemeB/DRSIDE.md` §3 says that the only new ray with h = 0 has 1 on every electron. My lists do not show this: for f3h the new ones are the unit vectors 5 and 6. I did not look at that program. All of them have slack ≥ 1, so nothing depends on it.

At fixed K = 2 I also looked for a common point of convergence for the terms of `jetVal` in f3c (linear programs, twelve derivative patterns, up to 47,288 terms): it exists in all of them [N]. So the reason for §1 is the moving d, not an empty domain.

## 6. Not checked

- The regional value was taken as defined in §6 of the text; I did not compare it with the definition in the gap note.
- Trace = labels + completion; the UV and soft letters.
- Any three-loop value numerically. The laptop's own numbers were not run again.
- §1 is mine and has had no second reader.
