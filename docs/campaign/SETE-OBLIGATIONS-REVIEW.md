# Review of OBLIGATIONS-EXACT.md (21722e2), refute-first

Marks: [C] verified by my own computation, [H] verified by hand, [S] suspected.
Repo read-only, no fetch, no agents, at most 2 processes. My programs and outputs are in
``.

## Verdict

1. **The exact items (O2, O3, O4 K1 and D values, O5, O6, O12) are the statements that rows 4, 8 and 9 use.** I found nothing false. Three small gaps are listed below (findings 1 to 3). "Exact" means a polynomial identity with d symbolic, except O3, where it means an exact lower bound (finding 4). That bound is the direction that matters.
2. **The C-letter values now have an exact proof.**
   - For the bare C letters of f3i and f3j I give an exact computer-algebra proof **at fixed photon parameters**, from the Lean tables, with d symbolic (§2).
   - The same holds for the reduced graph of AC and BC of f3i.
   - The rest (AC and the P terms of f3j, PC, PAC, PBC of f3i, and the one-soft letters of f3b, f3e, f3h) follows from Theorem 1 of PROOF-SOFT-v6 by hand. I checked that proof step by step. It is complete once one short lemma is written down (Lemma B, §3).
3. **Row 8** is closed on paper once findings 1 to 3 and Lemma B are written in. None of them is open mathematics.
4. **On paper, the only open mathematical item for hcross is then (FAM) for f3b, g, h, i** (f3e by mirror). The writing and reading items from my round-8 list still stand (§5).

The supporting programs of OBLIGATIONS-EXACT (`plans/scheme/work/obl/`, `plans/f3hdef/`) are **not in 21722e2**: the commit only adds the .md file and changes LOWER.md. So I could not rerun the author's checks. Wherever I say "rerun" below, I mean my own independent program.

## 1. Point 1: statement against use, and how exact it is

| item | what rows 4/8/9 need | what is claimed | finding |
|---|---|---|---|
| O2 mass rows | (H2): Ins = M/2 + cG, used in Lemma R/W and Theorem 1 | polynomial identity M/2 = Ins − cG for f3b, g, j, h (A, B, AB); e by mirror | matches. The one-loop self-energies occur exactly in b, e, g, h, j (words with a repeated adjacent letter), so the coverage is complete [H]. LOW: the phrase "the only one among 100 pairs of factors tried" reads as if the factors were fitted. Say instead that the pair is the one fixed by the definition, with the sign convention of the traces (−Δ − cG) stated |
| O3 orders | every term of soft order ≤ 0 needs a letter or vanishes | lowest weight of N on the 7 faces u_X, d symbolic; table | see finding 4. The faces with order ≤ 0 are exactly the letters of the lists (b: E, D; g: D; h: C, D, E; i: C; j: C, D) [H, compared with H3-v4 §3b]. Other rays: (FAM), correctly said |
| O3 after UV letters | same | a sharp letter keeps a part of the monomials, so the minimum weight cannot drop; Δ checked separately | the argument is sound for compatible blocks [H]. Incompatible blocks are covered by P0′, as before |
| O4 K1 | row 4 (Prop. C, splitting lemma) | list per family | **finding 2** (f3h list incomplete); f3i BC, PBC "by exact symmetry 1 ↔ 2" is the reflection of the word, so cite MIRROR/row 23 for the table |
| O4 D values | Theorem 2: 16F × label for b, e, g, h, j | b, g, j exact by formula (1); e by mirror | **finding 1**: f3h is missing |
| formula (1) | ∫c = 16∫F at fixed photon parameter | c − 16F = d/dα[α²V^{−d/2}e^{−Vx²}uq] | [C] `form1.py`: the derivative identity holds exactly (sympy), and the boundary terms vanish at α = 0 and α = ∞. I did not recompute c itself (the author's program is missing) |
| O5 T_C(T_D) | nested terms of Theorem S | b, j, h exact | matches |
| O6 | Lemma V pairs | b: weight 7 > 3; h: {D,A} − {D,C,A} = 0 as polynomials | matches |
| O12 f2a, f2b | S₂, K, j₂ (row 8, L2) | lead_D = 128·lead(...), 128[2,2] + 256[3,1]; controls fail | matches Theorem 2's table (16·8, two μ gaps for 1221). My round-6 check gave the same factor mod p (own traces). Not rerun exactly here |

**Finding 1 (MEDIUM, wording only).** Theorem 2 needs the D-letter value of f3h (16F per label, labels [3,0,1] − [3,1,0] at μ gaps 1 and 3) as well as those of b, g, j. OBLIGATIONS-EXACT lists the D values as exact only for f3b, f3g, f3j. f3h appears only under K1 and O5. In H3-v4 its value is [X] (`h3_hs`, mod p). *Repair:* run the formula-(1) comparison on the f3h D letter (E follows by reflection, since 011220 is self-mirror), or name the exact program that already does it.

**Finding 2 (LOW).** The K1 list for f3h is D, E, AD, and the C sum. The 16-term list {1, A, B, AB} × {1, C, D, E, DC, EC} also has BD, ABD, AE, ABE (and BE as the reflection of AD). Reflection gives BE from AD and ABE from ABD. It does not give BD or ABD themselves. *Repair:* add BD and ABD, or the one-line argument that a hard block outside the soft pair factorizes from the D leading part.

**Finding 3 (LOW, record).** The programs and outputs named in the table (`b, g, j.out`, `soft_*.out`, `delta.out`, `two.out`, `ccoef3.py`, `ctest.out`, `plans/f3hdef/*`) are not committed. For the record of row 8 they should be.

**Finding 4 (LOW, definition of "exact" in O3).** The minimum weight of N in ℤ[means, covariances, d] is an exact **lower bound** for the order of the function. It equals the order only if the leading part does not vanish once the means and covariances, which are not independent functions of α, are put in. So the table proves "order ≥ entry" exactly, and that is the direction O3 needs: no letter is missing where the entry is ≥ 1. Where an entry is ≤ 0, the letter is in the list anyway. If the true order were higher, the letter would simply be zero. The statement should say "order ≥" instead of "order =". The two weights (soft means 1, soft covariances 2, mixed covariances 2) are valid lower bounds on every u_X [H].

[C] `cmomx.py`, independent and exact in Q(d): the order −1 coefficient of the soft expansion along u_C vanishes **identically** for f3i and f3j, already at the momentum integrand (pointwise in the hard momenta). This is consistent with the 0 entries for face 0.

## 2. Point 2: an exact proof of the C values of f3i and f3j

**Method.**
1. Take the Lean target + Lean completion of f3i and f3j as a rational function of the momenta. My inputs are the same as Lean's: the fitted completions equal `f3{h,i,j}ScalelessCompletion` of `SetETraceCompletionHIJ.lean` on he6, 66/34/0 labels, all equal [C].
2. Expand in the soft momentum k₀ with D₃ exact, take the transverse average and put p·k₀ = (K − D)/2. Collect the coefficient h(k₁,k₂) of K⁻¹D₃⁻² as a Laurent polynomial in the five two-loop denominators, exactly in Q(d).
3. Compare it with the two-loop F₂ table (F2aV0p resp. F2bV0p + completion), under the line map 1,2,4,5,6 → f2a and 1,2,4,5,8 → f2b.

**Results.**
- *Pointwise (in the hard momenta) the identity is false* [C, `cmomx_*.out`, `cmom_*.out`]. For f3j the label ratios h/T₂ are 4, 4(d+1)/d, 8(d+2)/(3d), …. So neither the parametric numerators (the author's finding) nor the momentum integrands give a polynomial identity. Any exact proof needs an integration identity.
- *Integrated over everything in DR* [C, `cibp.py`, `cibp_j.py`]. I reduced h and T₂ with my own IBP over Q(d) (the code of `drsplit/ctsym.py`, with a second family for f2b). On every master the ratio is 4 (f3i: 5 masters; f3j: 2). The difference is zero in Q(d). For λ = −4 and λ = 8 it is not.
- *At fixed photon parameters* [C, `fibp.py` → `fibp_i.out`, `fibp_j.out`]. This is the statement Theorem S uses.
  - The identity holds for all (a₁, a₂) if and only if it holds for the Laplace transforms in a₁, a₂.
  - With the lift ν_photon = 1, the photon factor of a label K^{−l} is e^{−aK_E}K_E^{1−l}. Its Laplace transform, written in Kira signs, is K^{1−l}/(K − μ), with no label-dependent sign (checked by hand).
  - So the statement becomes an identity for **massive photons with symbolic masses μ₁, μ₂**. I reduced both sides with my own IBP over Q(d, μ₁, μ₂). The scalar products were tested at random points, and the zero sectors were found by the rank criterion with symbolic masses.
  - Result: **h ≡ 4·T₂ exactly**, on 27 integrals for f3i and 13 for f3j. A control that changes one coefficient by +1 fails.
- *Reduced graph of AC, BC (f3i)* [C, `c2loop.py`]. I did the same for f2b with photon 0 soft against the one-loop F₂ table (F1aV0p + completion), with a massive photon μ, own one-loop IBP over Q(d, μ). The order −1 part vanishes, the identity h ≡ 4·F holds, and the control fails. Pointwise it is again false: for example 16(d−2)²(d+1) against 4d(d−2)².

The 4 is the Kira-sign form of σ = 1/(KD²), so 4σ = S₁ ↔ −4J(1,2). This is the −4 found by the auditor.

**What this proves.** At fixed photon parameters, the electron-integrated bare C letters of f3i and f3j are exactly 4σ ⊗ F₂[f2a] and 4σ ⊗ F₂[f2b], for symbolic d, from the Lean tables. Two arguments are needed in addition, both short:
- Lemma B (§3), which links the parametric letter c_C·Λ_C to the momentum coefficient h;
- the Laplace step. For Re d small enough, every label is absolutely convergent both as a density at fixed a > 0 (Gaussian photons, massive electrons) and as its Laplace integral, and IBP holds there as an identity of meromorphic functions. Laplace uniqueness in (μ₁, μ₂) then gives the density identity for those d, and analyticity in d at fixed a gives it for all d [H].

This route does **not** use O1 (trace = table) for these two letters: it is table against table.

## 3. Theorem 1 by hand, for exactly these values

I read §§1–7 of PROOF-SOFT-v6 again, with these values in mind.

**Lemma B (to be added; the parametric letter is the momentum letter) [H].**
- The lifted density of a label is ∏α^{ν−1}/Γ(ν)·∫d^dk e^{−ΣαD}∏D^{ν−l}. This is the form `der` computes in `dens.py`.
- Integrated over all electron parameters at fixed photon parameters, it is ∫∏_photons e^{−aK}K^{1−l}·∏_electrons D^{−l}. So it depends only on the momentum integrand, not on the lift.
- Along u_C, scale a₀ → a/τ² and the soft electron parameters by 1/τ, and substitute k = τκ. The τ-leading coefficient is then the Schwinger form of the momentum-space soft leading term, in its eikonal form. The pairing is: the hard exponent linear in k goes with the Taylor term of 1/D_h, and β ↔ (−2p·k)^{−ν}.
- The k⊥-odd terms integrate to zero. p·k = (K − D)/2 is an identity.
- With K1, lead(ρ) = c_C·lead(Λ_C). Hence ∫c_C (hard electrons) = photon density of h at fixed (a₁, a₂).
- This is an identity, not an estimate. Fubini holds by Step 0.

H3-v4 §1 says "this is the definition above" for c_S·Λ_S. Lemma B is the reason, and it should be written there or in PS §1.

**f3i, f3j** [H]:
1. *μ inside the hard interval.* Everything is pointwise: H₊γ^νH₊ = 2p₊^νH₊ with p₊² = 1 + O(q²), and 1/(D₊D₋) = 1/(D² − (q·k)²) has no term linear in q. P₂ is linear in q ↦ H₊ΓH₋, so the result is 4σ·P₂[V₂].
2. *μ outside* (two-loop self-energy on the soft line). The pointwise mismatch of §2 comes from here: these terms vanish only after the hard integral. Write Σ = m + wL + L·Z(P), with Lemma R applied to the integrated Σ, which is covariant at fixed photon parameters. Then Z·S → κS + C(0): κS has μ bare (scalar × γ^μ), and C(0) has ω = 1. The m term is one unit insertion, which is zero by Lemma M.
3. *PC, PAC, PBC.* μ inside: the sharp vertex constant is ∝ γ^μ, so there is no F₂. μ outside: sharp mass × unit insertion, zero by Lemma M.
4. *AC, BC* (f3i). The letter is c_A ⊗ T_C(reduced graph). The reduced graph is the f2b graph, which §2 settles exactly. The factorization T_A = constant × reduced graph is O2 / Prop. I (row 7).
5. *AC, PAC* (f3j). A is the one-loop self-energy of photon 2: its row and Lemma R inside the hard interval, the same argument.

**f3b, f3e, f3h** [H]. These are Lemma R (κ = Σ′_os − w), Lemma W (end block −κ·2p_ν, with the same W♯ as the kinetic row, by (D1)), and the exact row identity of O2. The values are b = −κ₁V₂, e = −κ₂V₁, h = κ₁V₂ + κ₂V₁. Their sum is zero only after symmetrization, or after renaming in the family integrals (§5 of PS), which is how Theorem S uses them.

**Inputs of the hand proof:**
- Lemma P;
- the eikonal identity;
- Lemmas R, W, M and S, with (2) and rule H3-0;
- rule 5 and Prop. I(c) (row 7);
- the rows (H2) with the exact O2 identity;
- K1 (O4);
- the renaming of §5;
- Lemma B;
- O1 in d: row 5 for f3b, e, h and for the non-bare terms, row 6 for f2a, f2b.

For the bare C letters of i and j, and the reduced graph of AC/BC, §2 replaces O1.

I found no gap besides Lemma B.

## 4. Status of row 8

- **Exact:** O2, O3 (as a lower bound; finding 4), K1 (finding 2 for f3h), the D values of b, g, j (e by mirror), O5, O6, O12.
- **C values:** exact for the bare letters of i and j and for the reduced graph of AC/BC of i (§2). The rest by hand (§3).
- **Still to do, all writing:** findings 1–3 and Lemma B. Finding 1 needs one run of an existing kind of check.

## 5. Open items for hcross on paper after this round

- **Open mathematics:** (FAM) for f3b, g, h, i (f3e by mirror). This is the only open item.
- **To write:**
  - findings 1–8 of REVIEW-GAP6;
  - findings 1–4 above and Lemma B;
  - one proof of row 22;
  - an exact certificate for row 18.
- **To read:**
  - the unread part of row 2;
  - row 25 where a Lean bound is quoted;
  - second readers for rows 13, 14, 23.
- **Lean only:** as before. The final theorem also needs hmodel, hDR, hasm, h1, hN, hN0.

## 6. Not checked

- The author's own obl programs (not committed).
- The value of c in formula (1) itself; only the total-derivative identity was checked.
- O12 exactly (my earlier check was mod p).
- The Laplace window argument is by hand only.
