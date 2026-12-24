/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussLift
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The order of insertions

`foldr_gIns_perm`: on an open set where the function is smooth, insertions of the nine denominators
along two lists of lines that are permutations of each other agree.
-/

public section

open scoped ContDiff

namespace QED.ThreeLoopE.SetEGauss

variable {Ω : Set (Fin 9 → ℝ)}

/-- An insertion is a directional derivative. -/
private theorem gIns_eq (hΩ : IsOpen Ω) {f : (Fin 9 → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin 9)
    {β : Fin 9 → ℝ} (hβ : β ∈ Ω) : gIns i f β = -fderiv ℝ f β (Pi.single i 1) := by
  have h1 : HasFDerivAt f (fderiv ℝ f β) (Function.update β i (β i)) := by
    rw [Function.update_eq_self]
    exact ((hf.contDiffAt (hΩ.mem_nhds hβ)).differentiableAt (by simp)).hasFDerivAt
  exact congrArg Neg.neg (h1.comp_hasDerivAt (β i) (hasDerivAt_update β i (β i))).deriv

open Classical in
/-- An insertion as an operator on the functions that are smooth on `Ω`. -/
private noncomputable def insOp (hΩ : IsOpen Ω) (i : Fin 9)
    (f : {f : (Fin 9 → ℝ) → ℂ // ContDiffOn ℝ ∞ f Ω}) :
    {f : (Fin 9 → ℝ) → ℂ // ContDiffOn ℝ ∞ f Ω} :=
  ⟨Ω.indicator (gIns i f.1),
    (((f.2.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const).neg).congr fun β hβ => by
      rw [Set.indicator_of_mem hβ, gIns_eq hΩ f.2 i hβ]⟩

private theorem insOp_comm (hΩ : IsOpen Ω) (i j : Fin 9) :
    Function.Commute (insOp hΩ i) (insOp hΩ j) := by
  refine fun f => Subtype.ext (funext fun β => ?_)
  by_cases hβ : β ∈ Ω
  swap
  · simp only [insOp, Set.indicator_of_notMem hβ]
  have h (i j : Fin 9) : (insOp hΩ i (insOp hΩ j f)).1 β =
      fderiv ℝ (fderiv ℝ f.1) β (Pi.single i 1) (Pi.single j 1) := by
    have he : (insOp hΩ j f).1 =ᶠ[nhds β] fun r => -fderiv ℝ f.1 r (Pi.single j 1) := by
      filter_upwards [hΩ.mem_nhds hβ] with r hr
      exact (Set.indicator_of_mem hr _).trans (gIns_eq hΩ f.2 j hr)
    have hd := ((((f.2.fderiv_of_isOpen hΩ (m := ∞) (by simp)).contDiffAt
      (hΩ.mem_nhds hβ)).differentiableAt (by simp)).hasFDerivAt).clm_apply
      (hasFDerivAt_const (Pi.single j 1 : Fin 9 → ℝ) β)
    refine (Set.indicator_of_mem hβ _).trans ?_
    rw [gIns_eq hΩ (insOp hΩ j f).2 i hβ, he.fderiv_eq, hd.fun_neg.fderiv]
    simp
  rw [h, h, ((f.2.contDiffAt (hΩ.mem_nhds hβ)).isSymmSndFDerivAt (by simp)).eq]

private theorem gIns_congr (hΩ : IsOpen Ω) {f g : (Fin 9 → ℝ) → ℂ} (h : Set.EqOn f g Ω)
    (i : Fin 9) : Set.EqOn (gIns i f) (gIns i g) Ω := fun β hβ => by
  have h1 : Filter.Tendsto (fun t => Function.update β i t) (nhds (β i)) (nhds β) := by
    simpa using ((continuous_const (y := β)).update i (continuous_id (X := ℝ))).tendsto (β i)
  exact congrArg Neg.neg (Filter.EventuallyEq.deriv_eq ((h1.eventually (hΩ.mem_nhds hβ)).mono
    fun _ ht => h ht))

private theorem foldr_eq_insOp (hΩ : IsOpen Ω) (f : {f : (Fin 9 → ℝ) → ℂ // ContDiffOn ℝ ∞ f Ω})
    (k : Fin 9 → ℕ) (l : List (Fin 9)) :
    Set.EqOn (l.foldr (fun i g => (gIns i)^[k i] g) f.1)
      (l.foldr (fun i g => (insOp hΩ i)^[k i] g) f).1 Ω := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    simp only [List.foldr_cons]
    induction k i with
    | zero => exact ih
    | succ n ihn =>
      simp only [Function.iterate_succ_apply']
      exact fun β hβ => (gIns_congr hΩ ihn i hβ).trans (Set.indicator_of_mem hβ _).symm

/-- **The order of the insertions is irrelevant** for a function that is smooth on an open set. -/
theorem foldr_gIns_perm (hΩ : IsOpen Ω) {f : (Fin 9 → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f Ω)
    (k : Fin 9 → ℕ) {l l' : List (Fin 9)} (h : l.Perm l') :
    Set.EqOn (l.foldr (fun i g => (gIns i)^[k i] g) f)
      (l'.foldr (fun i g => (gIns i)^[k i] g) f) Ω := by
  have : LeftCommutative fun (i : Fin 9) g => (insOp hΩ i)^[k i] g :=
    ⟨fun i j g => ((insOp_comm hΩ i j).iterate_iterate (k i) (k j)).eq g⟩
  intro β hβ
  rw [foldr_eq_insOp hΩ ⟨f, hf⟩ k l hβ, h.foldr_eq, ← foldr_eq_insOp hΩ ⟨f, hf⟩ k l' hβ]

end QED.ThreeLoopE.SetEGauss
