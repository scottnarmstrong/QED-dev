/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterVertexPair
import QED.ChainProof.SetECtNumLinkTwo

/-!
# The projection of the graphs with two photons and one counterterm

* `pairG_word`, `pairF_word`: the ordered product of a graph of `pairWord s` is `twoK` times
  `seCtLine` of the skeleton `s`.
* `proj_pairG`, `proj_pairF`: the projection of the integrand is `seCtTwoG` or `seCtTwoF`.
* `sums_pair`: **the sum over the 27 graphs of a skeleton**, `SumsTwo`.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel QED.OrderNine QED.Dirac QED.Algebra.DiracTrace
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.ChainProof.SetEFixed QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetEEnum (seIns)
open QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

open LineGraph Step

/-! ### Routing -/

/-- The photons over the segment `e` of a two-loop skeleton. -/
private def segU (e : Fin 5) (c : Fin 2) : Bool :=
  ![![false, false], ![false, false], ![true, false], ![true, true], ![false, true]] e c

private theorem under_G : ∀ s j v i c, under ⟨4, 2, pairG s j v⟩ i c =
    segU (seCtSeg2 s (j.predAbove i)) c := by decide +kernel

private theorem under_F : ∀ s j l i c, under ⟨5, 2, pairF s j l⟩ i c =
    segU (seCtSeg2 s (j.predAbove (l.predAbove i))) c := by decide +kernel

private theorem passed_G : ∀ s j v i, passed ⟨4, 2, pairG s j v⟩ i none =
    decide (j.val < i.val) := by decide +kernel

private theorem passed_F : ∀ s j l i, passed ⟨5, 2, pairF s j l⟩ i none =
    decide (j.val < (l.predAbove i).val) := by decide +kernel

private theorem coef_eq (j : Fin 3) (i : Fin 4) :
    (if decide (j.val < i.val) = true then (1 / 2 : ℂ) else -1 / 2) = seCtCoeff j i := by
  unfold seCtCoeff
  by_cases h : i.val ≤ j.val
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]

private theorem mom_eq (s : Fin 2) (j : Fin 3) (k : Fin 2 → Fin 4 → ℂ) (i : Fin 4) :
    sdUnitRestMomentum + ∑ c, (if segU (seCtSeg2 s (j.predAbove i)) c = true then k c else 0) =
      seCtQ2 s j (-k 0) (-k 1) i := by
  unfold seCtQ2 seCtMom2
  rw [seCtSeg2_predAbove]
  fin_cases s <;> fin_cases j <;> fin_cases i <;> simp [segU, Fin.sum_univ_two, add_assoc]

private theorem den_eq (s : Fin 2) (j : Fin 3) (k₁ k₂ : Fin 4 → ℂ) (i : Fin 4) :
    dotV (seCtQ2 s j k₁ k₂ i) (seCtQ2 s j k₁ k₂ i) + 1 =
      seCtDen2 s k₁ k₂ (seCtSeg2 s (j.predAbove i)) := by
  have h : ∀ (s : Fin 2) (j : Fin 3) (i : Fin 4), (![0, 0, 1, 1, ![1, 0] s] : Fin 5 → ℕ)
      (seCtSeg2 s (j.predAbove i)) = 1 := by
    decide
  have h' : (![0, 0, 1, 1, ![1, 0] s] : Fin 5 → ℂ) (seCtSeg2 s (j.predAbove i)) =
      (((![0, 0, 1, 1, ![1, 0] s] : Fin 5 → ℕ) (seCtSeg2 s (j.predAbove i)) : ℕ) : ℂ) := by
    generalize seCtSeg2 s (j.predAbove i) = e
    fin_cases s <;> fin_cases e <;> simp
  rw [seCtDen2, h', h, seCtQ2, Nat.cast_one]

private theorem coef_G (s : Fin 2) (j : Fin 3) (v : Fin 5) (i : Fin 4) :
    coefU ⟨4, 2, pairG s j v⟩ i = seCtCoeff j i := by
  rw [← coef_eq]
  exact congrArg (fun b : Bool => if b = true then (1 / 2 : ℂ) else -1 / 2) (passed_G s j v i)

private theorem coef_F (s : Fin 2) (j : Fin 3) (l : Fin 4) (i : Fin 5) :
    coefU ⟨5, 2, pairF s j l⟩ i = seCtCoeff j (l.predAbove i) := by
  rw [← coef_eq]
  exact congrArg (fun b : Bool => if b = true then (1 / 2 : ℂ) else -1 / 2) (passed_F s j l i)

private theorem mom_G (s : Fin 2) (j : Fin 3) (v : Fin 5) (k : Fin 2 → Fin 4 → ℂ) (i : Fin 4) :
    momU ⟨4, 2, pairG s j v⟩ k i = seCtQ2 s j (-k 0) (-k 1) i := by
  rw [← mom_eq]
  exact congrArg (sdUnitRestMomentum + ·) (Finset.sum_congr rfl fun c _ =>
    congrArg (fun b : Bool => if b = true then k c else 0) (under_G s j v i c))

private theorem mom_F (s : Fin 2) (j : Fin 3) (l : Fin 4) (k : Fin 2 → Fin 4 → ℂ) (i : Fin 5) :
    momU ⟨5, 2, pairF s j l⟩ k i = seCtQ2 s j (-k 0) (-k 1) (l.predAbove i) := by
  rw [← mom_eq]
  exact congrArg (sdUnitRestMomentum + ·) (Finset.sum_congr rfl fun c _ =>
    congrArg (fun b : Bool => if b = true then k c else 0) (under_F s j l i c))

/-! ### Vertices -/

private theorem vertex_eq {m : ℕ} (t : Fin (m + 1) → Step 2) (s : Fin 2) (j : Fin 3)
    (r : Fin 2 → Fin 4) (μ : Fin 4) (i : Fin 5) :
    gamma (index ⟨m, 2, t⟩ μ (fun c => (r c, r c)) (skelPort s j i)) =
      seCtVertex (seCtOrd2 s) j r μ i := by
  fin_cases s <;> fin_cases j <;> fin_cases i <;> rfl

private theorem port_G (s : Fin 2) (j : Fin 3) (v i : Fin 5) :
    (pairG s j v i).port = some (skelPort s j i) := by
  unfold pairG
  split_ifs <;> rfl

private theorem port_F (s : Fin 2) (j : Fin 3) (l : Fin 4) (i : Fin 5) :
    pairF s j l ((seIns l).succAbove i) = .gauge (skelPort s j i) := by
  have h1 : (seIns l).succAbove i ≠ l.succ.castSucc := Fin.succAbove_ne _ _
  have h2 : ∀ (l : Fin 4) (i : Fin 5), l.succ.predAbove ((seIns l).succAbove i) = i := by decide
  rw [pairF, ite_eq_right h1, h2]

private theorem dualProd_four (α b : ℂ) (G : Fin 5 → SeCtDual) (g : Fin 5 → SeCtDual)
    (E : Fin 4 → SeCtDual) (P : Fin 4 → SeCtDual) (hG : ∀ i, G i = α • g i)
    (hE : ∀ i, E i = b • P i) : dualProd 4 G E = (α ^ 5 * b ^ 4) •
      (g 4 * P 3 * g 3 * P 2 * g 2 * P 1 * g 1 * P 0 * g 0) := by
  change G 4 * E 3 * G 3 * E 2 * G 2 * E 1 * G 1 * E 0 * G 0 = _
  simp only [hG, hE, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

section Graphs

variable {P : Params} (hm : P.m ≠ 0) (E : Ct) (s : Fin 2) (j : Fin 3)

/-- The electron slots of the graphs with two photons. -/
noncomputable def slotTwo (P : Params) (E : Ct) (s : Fin 2) (j : Fin 3) (ν : Fin 4 → ℕ)
    (k : Fin 2 → Fin 4 → ℂ) (i : Fin 4) (a : Fin 3) : SeCtDual :=
  seCtSlot (levK P E 0) (levM P E 0) (seCtCoeff j i) (seCtQ2 s j (-k 0) (-k 1) i) a (ν i)

theorem pairG_word (v : Fin 5) (k : Fin 2 → Fin 4 → ℂ) (a : Fin 3) (μ : Id) (r : Fin 2 → Id) :
    dualWord ⟨4, 2, pairG s j v⟩ P E k a μ r = twoK P •
      seCtLine (seCtOrd2 s) j (Function.update 1 v (levV P E 0))
        (fun i => slotTwo P E s j 0 k i a) r μ := by
  have hg (i : Fin 5) (z : ℂ) (κ : Fin 4 → ℂ) :
      stepD P E (index ⟨4, 2, pairG s j v⟩ μ fun c => (r c, r c)) z κ a (pairG s j v i) =
        (I * P.e) • twoVert s j (Function.update 1 v (levV P E 0)) r μ i := by
    rw [stepD_port (port_G s j v i), vertex_eq, twoVert]
    congr 3
    unfold pairG
    by_cases h : i = v
    · subst h
      simp [stepWt, levV]
    · simp [h, stepWt]
  have he (i : Fin 4) : ((1 / I) * (P.m : ℂ)⁻¹) • seCtProp (coefU ⟨4, 2, pairG s j v⟩ i)
      (momU ⟨4, 2, pairG s j v⟩ k i) a =
        ((1 / I) * (P.m : ℂ)⁻¹) • slotTwo P E s j 0 k i a := by
    rw [coef_G, mom_G]
    rfl
  rw [seCtLine_two]
  exact dualProd_four (I * P.e) ((1 / I) * (P.m : ℂ)⁻¹) _
    (twoVert s j (Function.update 1 v (levV P E 0)) r μ) _ (fun i => slotTwo P E s j 0 k i a)
    (fun i => hg i _ _) he

include hm in
theorem pairF_word (l : Fin 4) (k : Fin 2 → Fin 4 → ℂ) (a : Fin 3) (μ : Id) (r : Fin 2 → Id) :
    dualWord ⟨5, 2, pairF s j l⟩ P E k a μ r = twoK P •
      seCtLine (seCtOrd2 s) j 1 (fun i => slotTwo P E s j (Pi.single l 1) k i a) r μ := by
  have hm' : (P.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hg (i : Fin 5) (z : ℂ) (κ : Fin 4 → ℂ) :
      stepD P E (index ⟨5, 2, pairF s j l⟩ μ fun c => (r c, r c)) z κ a
        (pairF s j l ((seIns l).succAbove i)) = (I * P.e) • twoVert s j 1 r μ i := by
    rw [port_F, stepD_port (b := skelPort s j i) rfl, vertex_eq, twoVert]
    rfl
  have hx (z : ℂ) (κ : Fin 4 → ℂ) :
      stepD P E (index ⟨5, 2, pairF s j l⟩ μ fun c => (r c, r c)) z κ a (pairF s j l (seIns l)) =
        (-I * P.m) • seCtIns (levK P E 0) (levM P E 0) z κ a := by
    rw [show pairF s j l (seIns l) = .kinetic 0 from ite_eq_left rfl, stepD_line]
  have hi : coefI ⟨5, 2, pairF s j l⟩ (seIns l) = seCtCoeff j l ∧
      momI ⟨5, 2, pairF s j l⟩ k (seIns l) = seCtQ2 s j (-k 0) (-k 1) l := by
    have h : l.predAbove l.castSucc = l := by simp
    have h1 := coef_F s j l l.castSucc
    have h2 := mom_F s j l k l.castSucc
    rw [h] at h1 h2
    exact ⟨h1, h2⟩
  have he (i : Fin 5) : ((1 / I) * (P.m : ℂ)⁻¹) • seCtProp (coefU ⟨5, 2, pairF s j l⟩ i)
      (momU ⟨5, 2, pairF s j l⟩ k i) a = ((1 / I) * (P.m : ℂ)⁻¹) •
        seCtProp (seCtCoeff j (l.predAbove i)) (seCtQ2 s j (-k 0) (-k 1) (l.predAbove i)) a := by
    rw [coef_F, mom_F]
  have hX := hx (coefI ⟨5, 2, pairF s j l⟩ (seIns l)) (momI ⟨5, 2, pairF s j l⟩ k (seIns l))
  rw [hi.1, hi.2] at hX
  rw [seCtLine_two]
  refine dualProd_two_insert l (I * P.e) ((1 / I) * (P.m : ℂ)⁻¹) (-I * P.m) (by field_simp) _
    (twoVert s j 1 r μ) _ (fun i => seCtProp (seCtCoeff j i) (seCtQ2 s j (-k 0) (-k 1) i) a)
    (seCtIns (levK P E 0) (levM P E 0) (seCtCoeff j l) (seCtQ2 s j (-k 0) (-k 1) l) a)
    (fun i => slotTwo P E s j (Pi.single l 1) k i a)
    (by simp [slotTwo, seCtSlot]) (fun i hi => by simp [slotTwo, seCtSlot, hi])
    (fun i => hg i _ _) ?_ he
  dsimp only
  rw [hi.1, hi.2]
  exact hX

variable (Φ : Fin 2 → ℝ → ℂ → ℂ) (k : Fin 2 → Fin 4 → ℂ)
  (hD : ∀ i, seCtDen2 s (-k 0) (-k 1) i ≠ 0)

include hm hD

private theorem proj_two {m : ℕ} {t : Fin (m + 1) → Step 2}
    (hu : ∀ i, ∃ i', momU ⟨m, 2, t⟩ k i = seCtQ2 s j (-k 0) (-k 1) i') {w : Fin 5 → ℂ}
    {ν : Fin 4 → ℕ} (h : ∀ a μ r, dualWord ⟨m, 2, t⟩ P E k a μ r = twoK P •
      seCtLine (seCtOrd2 s) j w (fun i => slotTwo P E s j ν k i a) r μ) :
    projTwo P E Φ k ⟨m, t⟩ = twoC P Φ (-k) *
      seCtTwo s j w ν (levK P E 0) (levM P E 0) (-k 0) (-k 1) := by
  have hs (c : Fin 2) : dotV (-k c) (-k c) = dotV (k c) (k c) := by simp [dotV]
  have h0 : dotV (-k 0) (-k 0) ≠ 0 := by simpa [seCtDen2, seCtMom2] using hD 0
  have h1 : dotV (-k 1) (-k 1) ≠ 0 := by simpa [seCtDen2, seCtMom2] using hD 1
  have h2 := linkProj_ker_trace ⟨m, 2, t⟩ P hm E Φ k (fun i => by
    obtain ⟨i', hi⟩ := hu i
    rw [hi, den_eq]
    exact hD _) (seCtOrd2 s) j w (fun i a => slotTwo P E s j ν k i a) (twoK P) h
  refine h2.trans ?_
  have h3 : ∏ c : Fin 2, Φ c 0 ((P.m : ℂ) ^ 2 * dotV (k c) (k c)) =
      Φ 0 0 ((P.m : ℂ) ^ 2 * dotV (-k 0) (-k 0)) * Φ 1 0 ((P.m : ℂ) ^ 2 * dotV (-k 1) (-k 1)) := by
    rw [Fin.prod_univ_two, hs, hs]
  rw [seCtTwo, twoC]
  refine (congrArg (fun z => Mixed.norm 2 * z * twoK P * _) h3).trans ?_
  change _ = Mixed.norm 2 * _ * twoK P * (dotV (-k 0) (-k 0) * dotV (-k 1) (-k 1)) * _
  rw [mul_assoc _ (dotV (-k 0) (-k 0) * dotV (-k 1) (-k 1)),
    mul_inv_cancel_left₀ (mul_ne_zero h0 h1)]
  rfl

theorem proj_pairG (v : Fin 5) : projTwo P E Φ k (pairWord s (j, .inl v)) =
    twoC P Φ (-k) * seCtTwoG s j v (levV P E 0) (-k 0) (-k 1) := by
  have h (w : Fin 5 → ℂ) : seCtTwo s j w 0 (levK P E 0) (levM P E 0) (-k 0) (-k 1) =
      seCtTwo s j w 0 0 0 (-k 0) (-k 1) := by
    unfold seCtTwo
    congr 2
  rw [seCtTwoG, ← h]
  exact proj_two hm E s j Φ k hD (fun i => ⟨i, mom_G s j v k i⟩) (pairG_word E s j v k)

theorem proj_pairF (l : Fin 4) : projTwo P E Φ k (pairWord s (j, .inr l)) =
    twoC P Φ (-k) * seCtTwoF s j l (levK P E 0) (levM P E 0) (-k 0) (-k 1) := by
  exact proj_two hm E s j Φ k hD (fun i => ⟨l.predAbove i, mom_F s j l k i⟩)
    (pairF_word hm E s j l k)

end Graphs

/-- **The sum over the 27 graphs of a skeleton.** -/
theorem sums_pair {X : Params} (hm : X.m ≠ 0) (E : Ct) (s : Fin 2) : SumsTwo X E s (pairWord s)
    ![5 * levV X E 0 - 4 * levK X E 0, levM X E 0 - levK X E 0] := fun Φ k hD => by
  have h (a b : ℂ) (T : Fin 2 → ℂ) : ∑ n, (![a, b] : Fin 2 → ℂ) n * T n = a * T 0 + b * T 1 := by
    simp [Fin.sum_univ_two]
  rw [h]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, proj_pairG hm E s _ Φ k hD,
    proj_pairF hm E s _ Φ k hD, ← Finset.mul_sum, Finset.sum_add_distrib]
  linear_combination twoC X Φ (-k) * (seCtTwoG_sum s hD (levV X E 0) +
    seCtTwoF_sum s hD (levK X E 0) (levM X E 0))

end QED.FourLoop.Rows

end
