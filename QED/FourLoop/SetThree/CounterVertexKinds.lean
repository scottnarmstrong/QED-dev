/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterVertexOne
public import QED.ThreeLoopE.SetECtNum

/-!
# The graphs with one photon: the sums over the two kinds

* `Word`, `Word.graph`: the words of the open-line graphs with `c` photons.
* `innerWord`, `doubleWord`: the 5 graphs with one counterterm of level `1`, and the 12 graphs with
  two counterterms of level `0`.
* `linkProj_inner`, `linkProj_double`: the sums of the projected integrands. If the vertex and the
  kinetic counterterm agree, the first contains the traces with `0` and `1` mass insertions and the
  second only the trace with two.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel QED.OrderNine QED.Dirac QED.Algebra.DiracTrace
open QED.ChainPilot
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.ChainProof.SetEFixed QED.ChainProof.SetECtNumLink
open QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

open LineGraph Step

/-- The words of the open-line graphs with `c` photons. -/
abbrev Word (c : ℕ) := Σ m : ℕ, Fin (m + 1) → Step c

/-- The graph of a word. -/
abbrev Word.graph {c : ℕ} (x : Word c) : LineGraph := ⟨x.1, c, x.2⟩

/-- The graphs with one photon and one counterterm of level `1`: at a vertex or on a line. -/
def innerWord : Fin 3 ⊕ Fin 2 → Word 1
  | .inl v => ![⟨2, ![outCt 1 0, ext, back 0]⟩, ⟨2, ![out 0, extCt 1, back 0]⟩,
      ⟨2, ![out 0, ext, backCt 1 0]⟩] v
  | .inr l => ![⟨3, ![out 0, line 1, ext, back 0]⟩, ⟨3, ![out 0, ext, line 1, back 0]⟩] l

/-- The graphs with one photon and two counterterms of level `0`: at the vertices other than `v`,
at the vertex `v` and on the line `l`, or both on the lines. -/
def doubleWord : Fin 3 ⊕ (Fin 3 × Fin 2) ⊕ Fin 3 → Word 1
  | .inl v => ![⟨2, ![out 0, extCt 0, backCt 0 0]⟩, ⟨2, ![outCt 0 0, ext, backCt 0 0]⟩,
      ⟨2, ![outCt 0 0, extCt 0, back 0]⟩] v
  | .inr (.inl (v, l)) => ![
      ![⟨3, ![outCt 0 0, line 0, ext, back 0]⟩, ⟨3, ![outCt 0 0, ext, line 0, back 0]⟩],
      ![⟨3, ![out 0, line 0, extCt 0, back 0]⟩, ⟨3, ![out 0, extCt 0, line 0, back 0]⟩],
      ![⟨3, ![out 0, line 0, ext, backCt 0 0]⟩, ⟨3, ![out 0, ext, line 0, backCt 0 0]⟩]] v l
  | .inr (.inr r) => ![⟨4, ![out 0, line 0, line 0, ext, back 0]⟩,
      ⟨4, ![out 0, line 0, ext, line 0, back 0]⟩, ⟨4, ![out 0, ext, line 0, line 0, back 0]⟩] r

/-- The numbers of the graphs of `innerWord`. -/
def innerIdx : Fin 3 ⊕ Fin 2 → Fin 121
  | .inl v => ![106, 107, 108] v
  | .inr l => ![104, 105] l

/-- The numbers of the graphs of `doubleWord`. -/
def doubleIdx : Fin 3 ⊕ (Fin 3 × Fin 2) ⊕ Fin 3 → Fin 121
  | .inl v => ![120, 119, 118] v
  | .inr (.inl (v, l)) => ![![112, 113], ![114, 116], ![115, 117]] v l
  | .inr (.inr r) => ![109, 110, 111] r

theorem inner_table : (∀ r, graphThree (innerIdx r) = (innerWord r).graph) ∧
    Function.Injective innerIdx ∧
      Finset.univ.image innerIdx =
        Finset.univ.filter fun i : Fin 121 => 104 ≤ i.val ∧ i.val < 109 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem double_table : (∀ r, graphThree (doubleIdx r) = (doubleWord r).graph) ∧
    Function.Injective doubleIdx ∧
      Finset.univ.image doubleIdx = Finset.univ.filter fun i : Fin 121 => 109 ≤ i.val := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ### The projected integrands -/

section Sums

variable {P : Params} (hm : P.m ≠ 0) {E : Ct} (Φ : ℝ → ℂ → ℂ) (k : Fin 1 → Fin 4 → ℂ)
  (hD : ∀ i, seCtDen1 (-k 0) i ≠ 0)

/-- The projection of the integrand of a graph with one photon at the photon momentum `m k`. -/
noncomputable def projOne (P : Params) (E : Ct) (Φ : ℝ → ℂ → ℂ) (k : Fin 1 → Fin 4 → ℂ)
    (x : Word 1) : ℂ :=
  linkProj P.m (x.graph.ker P E (fun _ => .scalar Φ) 0 fun c => (P.m : ℂ) • k c)

/-- The factor of the graphs with one photon. -/
noncomputable def oneC (P : Params) (Φ : ℝ → ℂ → ℂ) (k : Fin 4 → ℂ) : ℂ :=
  Mixed.norm 1 * Φ 0 ((P.m : ℂ) ^ 2 * dotV k k) * oneK P * dotV k k

/-- The coefficient of a vertex counterterm of level `n`. -/
noncomputable def levV (P : Params) (E : Ct) (n : ℕ) : ℂ :=
  ((P.e ^ (2 * (n + 1)) * E.d₁ electron n : ℝ) : ℂ)

include hm hD

private theorem proj_of {n : ℕ} {s₀ s₁ s₂ : Step 1} {m : ℕ} {s : Fin (m + 1) → Step 1}
    {ν : Fin 2 → ℕ} (hu : ∀ i, under ⟨m, 1, s⟩ i 0 = true) (hL : LineOne P E n s₀ s₁ s₂ s ν)
    {w : Fin 3 → ℂ} (hw : ![stepWt P E s₀, stepWt P E s₁, stepWt P E s₂] = w) :
    projOne P E Φ k ⟨m, s⟩ = oneC P Φ (-k 0) * seCtOne w ν (levK P E n) (levM P E n) (-k 0) := by
  subst hw
  rw [projOne, linkProj_one hm hu hL Φ k hD, oneC]
  ring

theorem proj_innerG (v : Fin 3) : projOne P E Φ k (innerWord (.inl v)) =
    oneC P Φ (-k 0) * seCtOneG v (levV P E 1) (-k 0) := by
  have h (w : Fin 3 → ℂ) : seCtOne w ![0, 0] (levK P E 1) (levM P E 1) (-k 0) =
      seCtOne w 0 0 0 (-k 0) := by
    unfold seCtOne
    congr 2
    funext i a
    fin_cases i <;> rfl
  rw [seCtOneG, ← h]
  fin_cases v
  all_goals
    refine proj_of hm Φ k hD (by decide) (line_00 rfl rfl rfl) ?_
    funext i
    fin_cases i <;> simp [stepWt, levV]

theorem proj_innerF (l : Fin 2) : projOne P E Φ k (innerWord (.inr l)) =
    oneC P Φ (-k 0) * seCtOneF l (levK P E 1) (levM P E 1) (-k 0) := by
  have h1 : ![stepWt P E (out 0 : Step 1), stepWt P E (ext : Step 1),
      stepWt P E (back 0 : Step 1)] = 1 := by
    funext i
    fin_cases i <;> simp [stepWt]
  have e0 : (Pi.single 0 1 : Fin 2 → ℕ) = ![1, 0] := by decide
  have e1 : (Pi.single 1 1 : Fin 2 → ℕ) = ![0, 1] := by decide
  fin_cases l
  · refine (proj_of hm Φ k hD (by decide) (line_10 rfl rfl rfl hm) h1).trans ?_
    simp only [seCtOneF, Fin.zero_eta, e0]
  · refine (proj_of hm Φ k hD (by decide) (line_01 rfl rfl rfl hm) h1).trans ?_
    simp only [seCtOneF, Fin.mk_one, e1]

/-- **The graphs with one counterterm of level `1`.** -/
theorem linkProj_inner : 48 * ∑ r, projOne P E Φ k (innerWord r) = oneC P Φ (-k 0) *
    ((3 * levV P E 1 - 2 * levK P E 1) * seCtTarget1 0 (-k 0) +
      (levM P E 1 - levK P E 1) * seCtTarget1 1 (-k 0)) := by
  simp only [Fintype.sum_sum_type, proj_innerG hm Φ k hD, proj_innerF hm Φ k hD, ← Finset.mul_sum]
  linear_combination oneC P Φ (-k 0) * (seCtOneG_sum hD (levV P E 1) +
    seCtOneF_sum hD (levK P E 1) (levM P E 1))

theorem proj_doubleG (v : Fin 3) : projOne P E Φ k (doubleWord (.inl v)) =
    oneC P Φ (-k 0) * seCtOneGG v (levV P E 0) (-k 0) := by
  have h (w : Fin 3 → ℂ) : seCtOne w ![0, 0] (levK P E 0) (levM P E 0) (-k 0) =
      seCtOne w 0 0 0 (-k 0) := by
    unfold seCtOne
    congr 2
    funext i a
    fin_cases i <;> rfl
  rw [seCtOneGG, ← h]
  fin_cases v
  all_goals
    refine proj_of hm Φ k hD (by decide) (line_00 rfl rfl rfl) ?_
    funext i
    fin_cases i <;> simp [stepWt, levV]

theorem proj_doubleGF (v : Fin 3) (l : Fin 2) : projOne P E Φ k (doubleWord (.inr (.inl (v, l)))) =
    oneC P Φ (-k 0) * seCtOneGF v l (levV P E 0) (levK P E 0) (levM P E 0) (-k 0) := by
  have e0 : (Pi.single 0 1 : Fin 2 → ℕ) = ![1, 0] := by decide
  have e1 : (Pi.single 1 1 : Fin 2 → ℕ) = ![0, 1] := by decide
  fin_cases l
  · simp only [seCtOneGF, Fin.zero_eta, e0]
    fin_cases v
    all_goals
      refine proj_of hm Φ k hD (by decide) (line_10 rfl rfl rfl hm) ?_
      funext i
      fin_cases i <;> simp [stepWt, levV]
  · simp only [seCtOneGF, Fin.mk_one, e1]
    fin_cases v
    all_goals
      refine proj_of hm Φ k hD (by decide) (line_01 rfl rfl rfl hm) ?_
      funext i
      fin_cases i <;> simp [stepWt, levV]

theorem proj_doubleFF (r : Fin 3) : projOne P E Φ k (doubleWord (.inr (.inr r))) =
    oneC P Φ (-k 0) * seCtOneFF r (levK P E 0) (levM P E 0) (-k 0) := by
  have h1 : ![stepWt P E (out 0 : Step 1), stepWt P E (ext : Step 1),
      stepWt P E (back 0 : Step 1)] = 1 := by
    funext i
    fin_cases i <;> simp [stepWt]
  fin_cases r
  · exact proj_of hm Φ k hD (by decide) (line_20 rfl rfl rfl hm) h1
  · exact proj_of hm Φ k hD (by decide) (line_11 rfl rfl rfl hm) h1
  · exact proj_of hm Φ k hD (by decide) (line_02 rfl rfl rfl hm) h1

/-- **The graphs with two counterterms of level `0`.** -/
theorem linkProj_double (hE : levV P E 0 = levK P E 0) :
    48 * ∑ r, projOne P E Φ k (doubleWord r) = oneC P Φ (-k 0) *
      ((levM P E 0 - levK P E 0) ^ 2 * seCtTarget1 2 (-k 0)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, proj_doubleG hm Φ k hD,
    proj_doubleGF hm Φ k hD, proj_doubleFF hm Φ k hD, ← Finset.mul_sum]
  rw [hE]
  linear_combination oneC P Φ (-k 0) * (seCtOneGG_sum hD (levK P E 0) +
    seCtOneGF_sum hD (levK P E 0) (levK P E 0) (levM P E 0) +
      seCtOneFF_sum hD (levK P E 0) (levM P E 0))

end Sums

end QED.FourLoop.Rows

end
