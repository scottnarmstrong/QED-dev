# Audit of row 2 of ASSEMBLY-GAP-v6: the values of `onePv`, `twoPv` are the lower functions

Packet scheme, 2026-12-24. Refute first. Text read: `plans/iprime/LAPTOP-TOTM-INPUTS.md` §§1–2 ("INPUTS", laptop session). Lean read, not built: `wt/verify`, 5f686da. Scripts: `plans/scheme/work/row2/`.
Marks: [P] by hand here; [CA] exact; [N] numerical; [L] statement read in Lean.

## 0. Result

**Row 2 holds. I found no wrong factor, sign or insertion count.** One small gap (R1) is closed below; no value changes. Row 2 can read "[P], read", with R1. It stays a paper statement: Lean has no F_{2,n}(h) and no ∂_h.

**Whose text.**

| part | author | my role |
|---|---|---|
| the proof, INPUTS §§1–2 | laptop | independent second reader |
| the *statement* with the factors i e xⁿ, first numerical table: `plans/scheme/ASSEMBLY.md` §2 (TOT-M, inputs (i)–(iii)) | **me** | not a reader; the laptop's proof is the check of it |
| `num2l.py` (used in §3, first check), LOWER.md §2 | **me** | a tool. It is independent of Lean and of the laptop's engine, but not of my own table |
| INPUTS §1.2 step 4, §2.2, §3 | laptop | already read in A1 §§1–6. I re-read §2.2 and step 4, not §3 |

## 1. Repairs

**R1 (gap, closed) [P].** Theorem (i) gives the values at unit vectors. `ctTotalValue` has `twoPv ![δ, δm−δ]` and `onePv ![δ′, δm′−δ′, 0]`. INPUTS says "no linearity needed", which is true for (i), but TOT-M then needs linearity in c. No linearity lemma is in Lean (`onePv`, `twoPv` occur in five files only), and neither INPUTS nor my ASSEMBLY.md mentions it.
*Repair, without linearity.* D is arbitrary, so read the values at general c from the class sums:
- `pauli_ctTwo` has c = (5δ₁−4δ₂, δm−δ₂), which takes every value in ℝ². By Lemma 0 the graphs add up to (5δ₁−4δ₂)·bare + (δm−δ₂)·∂_h(bare). So m⁸twoPv_s(c₀,c₁) = i e x²(c₀F^s_{2,2} + c₁∂_hF^s_{2,2}).
- `pauli_ctLvl` has c = (3δ₁−2δ₂, δm−δ₂, 0), again every (c₀, c₁, 0).
- `pauli_ctOne` at δ₁ = δ₂ has c = (0, 0, (δm−δ₂)²).

These are exactly the three arguments in `ctTotalValue`. ∎

**R2 (wording).** The factor e⁻¹ of the projector is a free real in Lean, and e = 0 gives 0. "Take e = P.e" needs e ≠ 0, which is a standing hypothesis.

**R3 (wording).** For (i), Lean needs only m, m_γ, Λ > 0. The conditions m_γ < Λ and m_γ < 2m are used in §3 and in (ii) (`level_zero`).

**R4 (record).** `exact.py` and `counting.py` of INPUTS are not in this checkout, so I could not rerun them. §3 below replaces the first; the algebra of the second I did by hand, and A5 `ring.py` has it by computer.

## 2. Attacks that failed

| attack | outcome |
|---|---|
| Lean changed since the cited commit 26371fc | no difference in the `SetECt*`, `SetESplit*`, `SetEFixed*`, `SetEEnumReps`, F1a/F2a/F2b target files; all line numbers of INPUTS §1.1 are right |
| `onePv` depends on the counterterms in Q | no: `oneS`, `oneP`, `twoS`, `twoP` use only e, m, m_γ, Λ |
| hidden on-shell condition on D | none; hypotheses are `hM`, `hmγ`, `hΛ` |
| wrong number of `gaugeCt` places | the external vertex is included: v ∈ Fin 5 and Fin 3, so 5δ₁ and 3δ₁ |
| missing or double graphs | s = 0: (02)(13), s = 1: (03)(12), three positions each: the six 1PI graphs without a closed loop, weight 1. (01)(23) is reducible |
| power of i, one loop | (ie)³(1/i)²(1/i) = e³, contour I, so i |
| power of i, two loops | (ie)⁵(1/i)⁴(1/i)² = −ie⁵, contour I², so i |
| powers of m, π | the prefactors of `oneP`, `twoP` times m⁴, m⁸ and π², π⁴ give e x·(Λ̂²−λ²), e x²·(Λ̂²−λ²)² |
| sign of the insertion | `fermionCt` = −i(δ₂k̸+δm m) in `vertexFactor`; Lemma 0 recomputed; the same as −48·(trace) = target in `seCtTwoU_one`, `seCtOneU_one` |
| two insertions | words (2,0), (1,1), (0,2), each once: ½∂_h² and not ∂_h² |
| scaleless terms dropped | no: `twoPv` contains the `Rem` lists. They vanish only for massless photons, and here they are needed (§3) |
| sign of F₂ | the projector returns −2mβ/e, with vertex αγ + β(p′+p); F_{2,1} → +2, so F₂ = +α/2π |
| (ii): distribution of the subgraph counterterms | `innerSE`: C1, C2 at s = 0, F at s = 1; `innerVtx`: three `gaugeCt`, two `fermionCt`. So +2z₁−z₁ and +3z₁−2z₁, as used |
| (ii): sign of the shell condition | f = Π_loops − (δ₂z+δm), f(−1) = f′(−1) = 0. Order x: h₁ = π₁, z₁ = π₁′; order x²: as in INPUTS |
| (ii): circular use of level 1 | no: `IsInnerSplit` reads level 0 only |

## 3. Computer checks

1. **Integrands [CA]** (`exact4.py`). My numerators at d = 4, with (−1)ⁿ for n insertions, equal target + `Rem` as read from the Lean source, exactly, for all seven pieces (F1a: n = 0, 1, 2; F2a, F2b: n = 0, 1). Without `Rem` the F2a, F2b and F1aV0 rows fail in exactly the `Rem` terms. Changing one coefficient fails in every row.
2. **Values from the Lean definition [N]** (`cont.cpp`: contour k⁰ = σ + ik⁴, the integral that `integral_eq_pvL` identifies with `pvL`). Point: m = 1.3, m_γ = 1.1, Λ = 4. The entries are divided by i e xⁿ.

| | from Lean's polynomials | other source |
|---|---|---|
| onePv, c = e₀, e₁, e₂ | 0.39858548, 0.9591039013, −1.8032580964 | 0.3985854679, 0.9591039013, −1.8032580964 (textbook Feynman-parameter formula with internal mass 1+h) |
| twoPv₀ | 1.61799759, 0.37201343 | 1.6179976187, 0.3720134738 (laptop) |
| twoPv₁ | 2.6481568, −14.3133434 | 2.6481567722, −14.3133434550 (my densities) |

   The first row of twoPv confirms the laptop's correction of my table in ASSEMBLY.md §2. With λ < σ the one-loop value changes, as it must.
3. **External value [N]** (`a2lim.py`). F_{2,2} − F_{1,1}F_{2,1} − m₁∂_hF_{2,1}, with `onePv`, `twoPv` from Lean and textbook F_{1,1}, m₁, must tend to 16·(−0.344166…) = −5.5067, the two-loop coefficient without vacuum polarization. At (λ, Λ̂) = (0.05, 60), (0.025, 60) it is −5.792, −5.689. The error behaves like λ ln λ; a two-point fit gives −5.52. At (0.025, 200) the value is −5.721, so the fit is good to a few hundredths only. The terms reach size 90, so a wrong sign or factor 2 in any one of these three terms is excluded. The values at c = (0,1) of `twoPv` and (0,0,1) of `onePv` are not tested by this limit, only by 1 and 2.

## 4. What Lean already has

Folder `QED/ChainProof/` unless another is given.

| fact | file:line |
|---|---|
| definitions `onePv`, `twoPv` | `SetECtProjOnePv.lean:269`, `SetECtProjTwoPv.lean:381` |
| numerators = integrands with target + `Rem` | `polyF_oneP` :153, `polyF_twoP` :337 (same files) |
| contour value = `pvL` | `eq_pvL_one` :224, `eq_pvL_two` :386; `SetECtProjParam.lean:591` |
| limits of the class projections | `tendsto_oneFF` :297, `tendsto_levelOneF` :338, `tendsto_levelOneG` :351; `tendsto_twoG` :459, `tendsto_twoF` :472 |
| the same for the sums, general c (R1) | `SetECtTotalSum.lean:140, 156, 173` |
| traces = targets | `QED/ThreeLoopE/SetECtNum.lean:204–254` (seven classes) |
| `gaugeCt` = δ₁·`gauge` | integrand `QED/ThreeLoopE/SetECtNumAlg.lean:259, 286`; value `SetEFixedCt.lean:94, 182` |
| values purely imaginary | `SetECtTotalReal.lean:136, 141` |
| assembled value, `ctCoeff`, link | `SetECtTotalMain.lean:93, 106, 110` |
| δ₁ = δ₂ | level 0 `SetECtTotalWard.lean:67`, level 1 :83 |
| split: definition, existence and uniqueness, sum | `SetESplit.lean:127`, `SetESplitLimit.lean:272`, `SetESplitMain.lean:154` |

**Not in Lean:** F_{2,n}(h), F_{1,n}(h), Σ_n(h); the step from an insertion to ∂_h under the integral; linearity in c; the formulas for z₂ and h₂.

## 5. Not checked

- No Lean build and no axiom check; a text search finds no `sorry` in the `SetECt*` and `SetESplit*` files.
- The interchange of ∂_h and the integral: read; proof in INPUTS §3 with the repairs R1, R2 of A1, which I did not audit again.
- Σ₂ and F_{1,2} against a Lean integrand: Lean states only conditions on them. INPUTS says so too.
- The two-loop values are numerical to 6–8 digits; the proof does not use them.
