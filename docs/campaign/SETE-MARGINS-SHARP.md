# Set (e): ray margins with sharp damping

Date: 2026-12-24, laptop session, at the request of the scheme-comparison session. Offline computation, **not Lean
proofs**. Marks: [C] computed, [A] argued, [O] open. Margins are ray checks; they do not give a majorant.

## 1. Definitions used

- UV term of a block A: `T_A X = e^(−a_A) L_A X + [(f_d w + ρ_d) e^(−e²w) − f_d w e^(−a_A)] I_A X`, where a_A is the
  photon parameter, e the electron parameter, w = 1/(a_A + e), x = e·w, L_A the critical coefficient, I_A the mass
  insertion, `f_d = 2 + (d²−4)x/2`, `ρ_d = x(2−x)(2 + (d−2)x)`. Every block carries its exact power w^(d/2).
- True insertion: `I_A = (M + (d−2)²/(2(d−1)) · graph)/2`, with the non-mass shape (d+2)x − 4.
- **The subtracted leading part must carry e^(−a_A).** Without it the margin is 0 on the ray where the block
  parameters grow (f3b, f3e, f3g, f3j) [C].
- Blocks P of f3i and f3j: sharp mass. In f3j the leading term along P is taken first, then A. The other order has
  margin 0 [C].
- Soft letters carry no damping of their own (section 4).

## 2. Two-loop check [C]

| definition | expected | DR, ε = 1e-6 | model, λ = 1e-6, Λ = 1e8 |
|---|---|---|---|
| true insertion | −9 | −9.00005 | −8.99996 |
| lifted row M | −10 | −10.00006 | −9.99995 |
| sharp mass | −15 | −15.00008 | −14.99992 |
| study damping | −127/3 | −42.33349 | −42.33318 |
| insertion coefficient 1/2 (wrong) | not −9 | −9.25005 | −9.24996 |

**Only this check tests the insertion coefficient.** With 1/2 or 0 in its place all margins tested (f3b, f3e,
f3g, f3h, f3j, and the two-loop mass shift) are still 1. The −127/3 row omits the ρ_d term.

## 3. Margins [C]

λ = 0, all soft terms, repaired engine, D-68 forests. d = 4 and two random d (mod 2^61 − 1). Every scan listed is
complete, with **minimum margin 1**; none has a nonpositive margin.

| family | vectors, d = 4 (entries ≤ 2) | vectors, largest random-d scan | entries |
|---|---|---|---|
| f3a | 464 | 498 | ≤ 3 |
| f3b | 1543 | 4619 | ≤ 3 |
| f3c | 105 | 109 | ≤ 3 |
| f3d | 222 | 246 | ≤ 3 |
| f3e | 1543 | 1543 | ≤ 2 |
| f3f | 222 | 246 | ≤ 3 |
| f3g | 1286 | 3429 | ≤ 3 |
| f3h | 88 | 113 | ≤ 3 |
| f3i | 337 | 629 | ≤ 3 |
| f3j | 310 | 679 | ≤ 3 |

- The second random d was scanned with entries ≤ 2 in all ten families.
- At the scanned rays the margins stay positive for −1/3 < d − 4 < 2/3; computed for terms of order ≤ 2, [A] for
  higher orders. Other rays, and uniformity in d: [A].
- **Controls** at all three d: the bare integrand, each forest element removed and each single-letter
  coefficient altered all fail, in all ten families (in f3h B only by symmetry with A). In f3h the C₂ of the study damping also fails.

## 4. Where the damping sits relative to the soft letters [C]

Checked by listing the forests of f3b, f3e, f3g, f3i, f3j: every sharp factor belongs to a UV letter, and its block
lies either wholly in the hard part of the soft letter or wholly among its soft lines. No block straddles.

- f3i C, f3j C and D, f3g D, f3b E, f3e E: only in the hard part.
- **f3b D and f3e D: in the terms with B, respectively A, the factor is e^(−a) for one of the soft photons.** The
  same happens in f3h: D with A, E with B.
- Nothing depends on parameters of the whole graph.

## 5. f3h: C₂ for sharp damping [C]

C₂ is derived from T_C applied to (1 − T_A)(1 − T_B)X. Soft orders 0 and 1 cancel identically. What remains is one
plain label, **(1,2): D₀ to the power 1, D₃ to the power 2, coefficient 1**, times an inner object. Relative to the
parent powers (1,4) this is the factor D₃².

- Variables: photons a₁, a₂, electrons e₁, e₂; w = 1/(a+e), x = e·w, δ = a·x.
- Weights: `E = exp(−e²w)`, `S = exp(−a)`. **Rule: each w₁ comes with (E₁ − S₁); a monomial without w₁ has E₁. The same
  for block 2.** Checked as an identity at d = 4, 5, 7 and one random d.
- Block powers: (w₁w₂)^(d/2). Measure: a₁, a₂ to the power 0, e₁, e₂ to the power 1 [A].
- Soft photon: plain label, undamped, λ = 0. Weight exp(−a₀D₀ − a₃D₃), D₀ = k², D₃ = (k−p)² + 1 (Euclidean). After
  the k integral the exponential is exp(−a₃²/(a₀+a₃)). No δ remains in this exponent.
- At d = 4 the inner object is 768·K (raw normalization, no −1/8 applied), with K symmetric under 1↔2:

Symmetric terms, once:

    − 8·x₁·x₂ − 4·x₁²·x₂² − 19·x₁³·x₂³ − 16·w₁·w₂ − 27·w₁·x₁·w₂·x₂

Terms to add together with their 1↔2 image:

    + 4·x₁ − 8·x₁·x₂·δ₁ − 18·x₁²·x₂ − 4·x₁²·x₂·δ₁ − 2·x₁³ + 20·x₁³·x₂ + 4·x₁³·x₂·δ₂ + 4·x₁³·x₂·δ₁
    + 11·x₁³·x₂² + 2·x₁³·x₂²·δ₂ − 2·x₁³·x₂³·δ₁ − 4·w₁ + 10·w₁·x₂ + 8·w₁·x₂·δ₂ + 22·w₁·x₂²
    + 4·w₁·x₂²·δ₂ − 23·w₁·x₂³ − 4·w₁·x₂³·δ₂ + 6·w₁·x₁ − 12·w₁·x₁·x₂ − 12·w₁·x₁·x₂·δ₂
    − 33·w₁·x₁·x₂² − 6·w₁·x₁·x₂²·δ₂ + 33·w₁·x₁·x₂³ + 6·w₁·x₁·x₂³·δ₂ + 21·w₁·x₁·w₂

At other d the same rule holds with d-dependent coefficients: `c2_compact.py d`.

## 6. Reruns of the withdrawn scans of SETE-MARGINS-D.md [C]

Study damping, repaired engine, all complete, **minimum margin 1**. Largest random-d scan: f3b 1394 vectors
(entries ≤ 3), f3e 571 (≤ 2), f3g 1071 (≤ 3), f3i 382 (≤ 3), f3j 326 (≤ 3). f3b, f3g and f3i were also rerun at
d = 4 and a second random d (≤ 2). Controls at one random d: all fail as they should.

## 7. Lower loops [C]

- **Two-loop mass shift** (f2a, f2b): margin 1 at d = 4 and two random d. The density f_d w + ρ_d needs electron
  power 2 in block A. With the sharp mass in place of the on-shell insertion, f2b has margin 0 on a soft ray.
- **Two-loop F1 (f2a, f2b), j₂:** with the soft letters of `ASSEMBLY.md` section 3.2 (branch `he6-scheme-notes`,
  09e884c) the **minimum margin is 1** for both graphs, at d = 4 and three random d.

  | graph | forests | vectors | d − 4 at the scanned rays |
  |---|---|---|---|
  | f2a | 13: 1, A, B, P, PA, PB; C, CA, E, EB; D, DC, DE | 64 | (−1/2, 1) |
  | f2b | 10: 1, A, P, PA; C, CA; D, DA, DC, DAC | 32 | (−1/2, 1) |

  - Letters and coefficients were derived from the bare numerators, not fitted; they agree with S₁, L and T_C L.
    D of f2a needs **three** labels, (2,1,1), (1,2,1), (1,1,2); without the middle one a logarithm remains.
  - Ray entries up to 8 give the same rays as entries up to 3.
  - Controls: bare, UV letters only (margin 0 on the soft rays), each letter removed, each coefficient altered,
    and nested terms removed all fail. S₂ = L alone, which is the same as using the product of the two
    coefficients, leaves a logarithm in f2b; in f2a it changes nothing [A].
  - The mass row in D of f2b cancels identically between DA and DAC, so no scan tests it.
  - With C fixed by S₁, a wrong insertion coefficient (1/2 or 0) gives margin 0 in f2b: a second test of it.

## 8. Open [O]

- Rays above the entry bounds; f3e only up to 2.
- The value of j₂ was not computed here.
- Every majorant.

Scripts: folder `sharp/` of branch `set-e-study-scripts`.
