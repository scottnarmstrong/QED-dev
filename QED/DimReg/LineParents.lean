/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetSym
public import QED.DimReg.LineVal
import QED.DimReg.ThreeLoopPolyEval

/-!
# Two line families with all lines but one in common

`F` and `F'` have `N + 1` lines each, of which `N` are common: all but `a` in `F`, all but `b` in
`F'`. If their polynomials agree on the common lines, their values agree at the labels with power
`0` at the extra line.

* `LineFamily.val_eq_of_common`: at every label, from the case of positive common powers.
* `LineFamily.val_pos_of_common`: that case.
* `F3cJet.JetFamily.jetVal_eq_of_common`: two jet families with the same polynomial on two such
  faces have the same values at the labels that are nonpositive at both extra lines.
-/

public section

open Complex Filter Topology Set QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop
open QED.Algebra.IBPCert (toVec)
open QED.DimReg.TwoLoopSESector (Irr poch poch_eq_zero)

namespace QED.DimReg.LineCont

variable {N : ℕ}

/-- The label with power `0` at the line `a` and the powers `n` at the other lines. -/
@[expose] def zeroAt (a : Fin (N + 1)) (n : Fin N → ℤ) : Fin (N + 1) → ℤ :=
  a.insertNth (α := fun _ => ℤ) 0 n

@[simp] theorem zeroAt_same (a : Fin (N + 1)) (n : Fin N → ℤ) : zeroAt a n a = 0 :=
  Fin.insertNth_apply_same _ _ _

@[simp] theorem zeroAt_succAbove (a : Fin (N + 1)) (n : Fin N → ℤ) (i : Fin N) :
    zeroAt a n (a.succAbove i) = n i := Fin.insertNth_apply_succAbove _ _ _ _

namespace LineFamily

/-- The coefficients of `val_eq_raised` in terms of the common lines. -/
private noncomputable def coefC (L : ℕ) (i : Fin N) (n : Fin N → ℤ) (d : ℂ) (γ : Fin N → ℕ) : ℂ :=
  poch (L * d / 2 - ∑ j, (n j : ℂ)) (L - ∑ j, γ j) *
    (poch (n i + 1) (γ i - 1) * ∏ j ∈ Finset.univ.erase i, poch (n j) (γ j))

private theorem prod_erase_succAbove (a : Fin (N + 1)) (i : Fin N) (f : Fin (N + 1) → ℂ) :
    ∏ j ∈ Finset.univ.erase (a.succAbove i), f j =
      f a * ∏ j ∈ Finset.univ.erase i, f (a.succAbove j) := by
  have h : Finset.univ.erase (a.succAbove i) =
      insert a ((Finset.univ.erase i).map a.succAboveEmb) := by
    ext j
    rcases Fin.eq_self_or_eq_succAbove a j with rfl | ⟨k, rfl⟩
    · simp [Fin.ne_succAbove]
    · simp [Fin.succAbove_ne]
  rw [h, Finset.prod_insert (by simp [Fin.succAbove_ne]), Finset.prod_map]
  rfl

private theorem rho'_zeroAt (F : LineFamily (N + 1)) (a : Fin (N + 1)) (i : Fin N)
    (n : Fin N → ℤ) (d : ℂ) (γ : Fin (N + 1) → ℕ) :
    F.rho' (a.succAbove i) (zeroAt a n) d γ 0 =
      if γ a = 0 then coefC F.Lp i n d (γ ∘ a.succAbove) else 0 := by
  rw [rho', prod_erase_succAbove]
  simp only [lineNu, lineD, mul_zero, add_zero, zeroAt_same, zeroAt_succAbove,
    Fin.sum_univ_succAbove _ a, Int.cast_zero, zero_add]
  split_ifs with h
  · simp [coefC, h, poch]
  · rw [show poch (0 : ℂ) (γ a) = 0 by simpa using poch_eq_zero (m := 0) le_rfl (k := γ a) (by omega)]
    simp

/-- The terms of `x_i ∂_i G` without the line `a`. -/
@[expose] def commonTerms (F : LineFamily (N + 1)) (a : Fin (N + 1)) (i : Fin N) : MonoList N :=
  ((F.R (a.succAbove i)).filter fun t => t.2 a = 0).map fun t => (t.1, t.2 ∘ a.succAbove)

private theorem val_zeroAt_raised (F : LineFamily (N + 1)) (a : Fin (N + 1)) (i : Fin N)
    (n : Fin N → ℤ) {d : ℂ} (hd : Irr d) :
    F.val (zeroAt a n) d = ((F.commonTerms a i).map fun t =>
      (t.1 : ℂ) * coefC F.Lp i n d t.2 * F.val (zeroAt a (n + natZ t.2)) (d + 2)).sum := by
  rw [F.val_eq_raised (a.succAbove i) _ hd, commonTerms]
  induction F.R (a.succAbove i) with
  | nil => rfl
  | cons t R ih =>
    rw [List.map_cons, List.sum_cons, ih, rho'_zeroAt, List.filter_cons]
    by_cases h : t.2 a = 0
    · rw [ite_eq_left h, ite_eq_left (decide_eq_true h), List.map_cons, List.map_cons,
        List.sum_cons]
      congr 3
      funext j
      rcases Fin.eq_self_or_eq_succAbove a j with rfl | ⟨k, rfl⟩ <;> simp [natZ, h]
    · rw [ite_eq_right h, ite_eq_right (by simpa using h), mul_zero, zero_mul, zero_add]

/-- **Agreement of two parents**, from the labels with positive powers at the common lines. -/
theorem val_eq_of_common (F F' : LineFamily (N + 1)) (hLp : F.Lp = F'.Lp) (a b : Fin (N + 1))
    (hR : ∀ i, (F.commonTerms a i).Perm (F'.commonTerms b i))
    (hpos : ∀ n : Fin N → ℤ, (∀ i, 1 ≤ n i) → ∀ d, Irr d →
      F.val (zeroAt a n) d = F'.val (zeroAt b n) d) (n : Fin N → ℤ) {d : ℂ} (hd : Irr d) :
    F.val (zeroAt a n) d = F'.val (zeroAt b n) d := by
  suffices h : ∀ k, ∀ n : Fin N → ℤ, defic n ≤ k → ∀ d, Irr d →
      F.val (zeroAt a n) d = F'.val (zeroAt b n) d from h _ n le_rfl d hd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n hk d hd
  by_cases hn : ∀ i, 1 ≤ n i
  · exact hpos n hn d hd
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  rw [F.val_zeroAt_raised a i n hd, F'.val_zeroAt_raised b i n hd, ← ((hR i).map _).sum_eq, hLp]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  have h1 := (F.raise_spec _ u (List.mem_filter.1 hu).1).1
  rw [ih _ ((defic_lt (by omega : n i ≤ 0) (γ := u.2 ∘ a.succAbove) h1).trans_le hk) _ le_rfl _
    hd.add_two]

/-- **Agreement of two parents at positive common powers.** The label `q` lists the common lines
and `B` certifies the convergence. -/
theorem val_pos_of_common (F F' : LineFamily (N + 1)) (hLp : F.Lp = F'.Lp) (a b : Fin (N + 1))
    {G G' : NPoly} (hG : F.S.G = G) (hG' : F'.S.G = G')
    (hface : ∀ x : Fin N → ℝ, G.eval (mellinZeroExtend a.succAboveEmb x) =
      G'.eval (mellinZeroExtend b.succAboveEmb x)) {q : List ℤ}
    (hq : ∀ j, 0 < toVec (N + 1) q j ↔ j ≠ a)
    {B : List (ℕ × List ℤ)} (hB : lineFaceBasisOk (N + 1) G (lineFaceActive (N + 1) q) B = true)
    (hlin : ∀ j ∉ Set.range a.succAboveEmb, ∃ t ∈ G, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range a.succAboveEmb, i ≠ j → t.1.getD i 0 = 0)
    (hlin' : ∀ j ∉ Set.range b.succAboveEmb, ∃ t ∈ G', 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range b.succAboveEmb, i ≠ j → t.1.getD i 0 = 0) (n : Fin N → ℤ) (hn : ∀ i, 1 ≤ n i)
    {d : ℂ} (hd : Irr d) : F.val (zeroAt a n) d = F'.val (zeroAt b n) d := by
  have hr (c : Fin (N + 1)) (j) : j ∈ Set.range c.succAboveEmb ↔ j ≠ c := by simp
  have hz (c : Fin (N + 1)) (j) : j ∈ Set.range c.succAboveEmb ↔ 0 < zeroAt c n j := by
    rw [hr]
    rcases Fin.eq_self_or_eq_succAbove c j with rfl | ⟨k, rfl⟩
    · simp
    · simpa [Fin.succAbove_ne] using Int.lt_of_lt_of_le zero_lt_one (hn k)
  have hm (c : Fin (N + 1)) (j) : 0 ≤ zeroAt c n j := by
    rcases Fin.eq_self_or_eq_succAbove c j with rfl | ⟨k, rfl⟩
    · simp
    · simpa using (hn k).trans' zero_le_one
  have hact (i : Fin (N + 1)) :
      i.val ∈ lineFaceActive (N + 1) q ↔ i ∈ Set.range a.succAboveEmb := by
    rw [hr, ← hq]
    simp [lineFaceActive, toVec, i.isLt]
  refine F.val_eq_of_face F' hLp _ _ none none (fun i => by linarith [hm a i])
    (fun i => iff_of_false (by linarith [hm a i]) (by simp)) (fun i => by linarith [hm b i])
    (fun i => iff_of_false (by linarith [hm b i]) (by simp)) rfl a.succAboveEmb b.succAboveEmb
    (hz a) (hz b) (fun i => by simp) (fun x _ => by rw [hG, hG', hface x]) (by simp)
    (fun x hx => by rw [hG]; exact lineFaceBasis_eval_pos hB _ hact x hx) (hG ▸ hlin) (hG' ▸ hlin')
    (fun i => lineFaceBasisSlope G B (a.succAboveEmb i)) (lineFaceBasisDim (N + 1) B)
    (lineFaceBasisDim_pos hB) (fun c s => ?_) hd
  rw [hG]
  exact eventually_integrableOn_of_lineFaceBasis G _ B hB _ hact (mellinZeroExtend _)
    (measurable_mellinZeroExtend _)
    (fun x hx => mellinZeroExtend_nonneg _ fun i => (mem_posOrthant.1 hx i).le)
    (fun x i => mellinZeroExtend_apply _ x i) c s

end LineFamily

end QED.DimReg.LineCont

namespace QED.DimReg.F3cJet.JetFamily

open QED.DimReg.LineCont

variable {N K : ℕ}

/-- **Agreement of two jet families** with the same polynomial, over faces with all lines but one
in common, at the labels that are nonpositive at both extra lines. -/
theorem jetVal_eq_of_common (A B : JetFamily (N + 1) K) (hP : A.P = B.P) (hLp : A.F.Lp = B.F.Lp)
    (a b : Fin (N + 1)) (hc : ∀ i, A.g (a.succAbove i) = B.g (b.succAbove i))
    (hA : ∀ j, A.g j ≠ B.g b) (hB : ∀ j, B.g j ≠ A.g a)
    (hv : ∀ (n : Fin N → ℤ) (d : ℂ), Irr d → A.F.val (zeroAt a n) d = B.F.val (zeroAt b n) d)
    {n : Fin K → ℤ} (h1 : n (A.g a) ≤ 0) (h2 : n (B.g b) ≤ 0) {d : ℂ} (hd : Irr d) :
    A.jetVal n d = B.jetVal n d := by
  classical
  have key (A B : JetFamily (N + 1) K) (a b : Fin (N + 1))
      (hc : ∀ i, A.g (a.succAbove i) = B.g (b.succAbove i)) (hB : ∀ j, B.g j ≠ A.g a)
      (α : Option (Fin K) →₀ ℕ) (hα : A.OnFace α) (h0 : α (some (A.g a)) = 0) : B.OnFace α := by
    intro c hcB
    by_cases hcA : c ∈ Set.range A.g
    · obtain ⟨j, rfl⟩ := hcA
      rcases Fin.eq_self_or_eq_succAbove a j with rfl | ⟨k, rfl⟩
      · exact h0
      · exact absurd ⟨_, (hc k).symm⟩ hcB
    · exact hα c hcA
  have term (A : JetFamily (N + 1) K) (a : Fin (N + 1)) (h1 : n (A.g a) ≤ 0)
      (α : Option (Fin K) →₀ ℕ) (h0 : α (some (A.g a)) = 0) :
      A.posFace n + LineFamily.natZ (A.faceExp α) =
        zeroAt a (fun i => max (n (A.g (a.succAbove i))) 0 + (α (some (A.g (a.succAbove i))) : ℤ)) ∧
      ∏ i, poch (A.posFace n i : ℂ) (A.faceExp α i) =
        ∏ i, poch ((max (n (A.g (a.succAbove i))) 0 : ℤ) : ℂ) (α (some (A.g (a.succAbove i)))) := by
    refine ⟨funext fun j => ?_, ?_⟩
    · rcases Fin.eq_self_or_eq_succAbove a j with rfl | ⟨k, rfl⟩
      · simp [posFace, LineFamily.natZ, faceExp, h0, h1]
      · simp [posFace, LineFamily.natZ, faceExp]
    · rw [Fin.prod_univ_succAbove _ a]
      simp [posFace, faceExp, h0, poch]
  rw [jetVal, jetVal, hP, hLp]
  congr 2
  refine congrArg jetLin (funext fun α => ?_)
  have hz (A : JetFamily (N + 1) K) (a : Fin (N + 1)) (h1 : n (A.g a) ≤ 0)
      (h : α (some (A.g a)) ≠ 0) : ∏ i, poch (A.posFace n i : ℂ) (A.faceExp α i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) (by
      rw [show A.posFace n a = 0 from max_eq_right h1]
      exact poch_eq_zero le_rfl (by simp only [faceExp]; omega))
  by_cases hAα : A.OnFace α
  · by_cases h0 : α (some (A.g a)) = 0
    · have hBα := key A B a b hc hB α hAα h0
      have h0' : α (some (B.g b)) = 0 := hAα _ fun ⟨j, hj⟩ => hA j hj
      rw [ite_eq_left hAα, ite_eq_left hBα, (term A a h1 α h0).1, (term A a h1 α h0).2,
        (term B b h2 α h0').1, (term B b h2 α h0').2, hv _ _ (irr_add_two_mul hd _)]
      simp only [hc]
    · rw [ite_eq_left hAα, hz A a h1 h0, ite_eq_right fun h => h0 (h _ fun ⟨j, hj⟩ => hB j hj)]
      simp
  · rw [ite_eq_right hAα]
    split_ifs with hBα
    · rw [hz B b h2 fun h => hAα (key B A b a (fun i => (hc i).symm) hA α hBα h)]
      simp
    · rfl

end QED.DimReg.F3cJet.JetFamily
