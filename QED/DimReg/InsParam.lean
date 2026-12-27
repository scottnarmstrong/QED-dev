/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.InsSmooth
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Iterated derivatives of a function with a parameter

`hasDerivAt_insPow`: if `f t y` is smooth in `(t, y)`, the derivative in `t` commutes with the
iterated derivatives `insPow k` in `y`.
-/

@[expose] public section

open Set QED.DimReg QED.DimReg.ThreeLoop

namespace QED.DimReg.F3cJet

variable {K : ℕ} {Ω : Set (Fin K → ℝ)}

section

variable {F : ℝ × (Fin K → ℝ) → ℂ}

theorem hasFDerivAt_of_smooth (hO : IsOpen Ω) (h : ContDiffOn ℝ ⊤ F (univ ×ˢ Ω)) (t : ℝ)
    {y : Fin K → ℝ} (hy : y ∈ Ω) : HasFDerivAt F (fderiv ℝ F (t, y)) (t, y) :=
  ((h.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ t, hy⟩)).differentiableAt
    (by simp)).hasFDerivAt

theorem hasDerivAt_fst (hO : IsOpen Ω) (h : ContDiffOn ℝ ⊤ F (univ ×ˢ Ω)) (t : ℝ)
    {y : Fin K → ℝ} (hy : y ∈ Ω) :
    HasDerivAt (fun t => F (t, y)) (fderiv ℝ F (t, y) (1, 0)) t :=
  (hasFDerivAt_of_smooth hO h t hy).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))

theorem ins_snd (hO : IsOpen Ω) (h : ContDiffOn ℝ ⊤ F (univ ×ˢ Ω)) (i : Fin K) (t : ℝ)
    {y : Fin K → ℝ} (hy : y ∈ Ω) :
    ins i (fun y => F (t, y)) y = -fderiv ℝ F (t, y) (0, Pi.single i 1) := by
  have h1 : HasFDerivAt (fun y => F (t, y))
      ((fderiv ℝ F (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ))) y :=
    (hasFDerivAt_of_smooth hO h t hy).comp y (hasFDerivAt_prodMk_right t y)
  rw [ins, (hasDerivAt_comp_update h1 i).deriv]
  simp

end

/-- **The derivative in a parameter** commutes with the iterated derivatives. -/
theorem hasDerivAt_insPow (hO : IsOpen Ω) {f f' : ℝ → (Fin K → ℝ) → ℂ}
    (h : ContDiffOn ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) => f p.1 p.2) (univ ×ˢ Ω))
    (h' : ∀ t, ∀ y ∈ Ω, HasDerivAt (fun t => f t y) (f' t y) t) (k : Fin K → ℕ) (t : ℝ)
    {y : Fin K → ℝ} (hy : y ∈ Ω) :
    HasDerivAt (fun t => insPow k (f t) y) (insPow k (f' t) y) t := by
  have key := insPow_induction (ι := ℝ × Bool) (p := fun _ g =>
    ContDiffOn ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) => g (p.1, true) p.2) (univ ×ˢ Ω) ∧
      ∀ t, ∀ y ∈ Ω, HasDerivAt (fun t => g (t, true) y) (g (t, false) y) t)
    (f := fun q => bif q.2 then f q.1 else f' q.1) (fun _ i g hg => ?_) ⟨h, h'⟩ k
  · exact key.2 t y hy
  obtain ⟨h1, h2⟩ := hg
  have hP : IsOpen ((univ : Set ℝ) ×ˢ Ω) := isOpen_univ.prod hO
  have h3 := h1.fderiv_of_isOpen (m := ⊤) hP (by simp)
  have h4 : ∀ p ∈ (univ : Set ℝ) ×ˢ Ω, ins i (g (p.1, true)) p.2 =
      -fderiv ℝ (fun p : ℝ × (Fin K → ℝ) => g (p.1, true) p.2) p (0, Pi.single i 1) :=
    fun p hp => ins_snd hO h1 i p.1 hp.2
  refine ⟨(h3.clm_apply contDiffOn_const).neg.congr h4, fun t y hy => ?_⟩
  set G : ℝ × (Fin K → ℝ) → ℂ := fun p => g (p.1, true) p.2
  have hty : (t, y) ∈ (univ : Set ℝ) ×ˢ Ω := ⟨mem_univ t, hy⟩
  have h5 (v : ℝ × (Fin K → ℝ)) :
      ContDiffOn ℝ ⊤ (fun p => fderiv ℝ G p v) (univ ×ˢ Ω) := h3.clm_apply contDiffOn_const
  have h6 (v w : ℝ × (Fin K → ℝ)) :
      fderiv ℝ (fun p => fderiv ℝ G p v) (t, y) w = fderiv ℝ (fderiv ℝ G) (t, y) w v := by
    have h7 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (t, y)) (t, y) :=
      ((h3.contDiffAt (hP.mem_nhds hty)).differentiableAt (by simp)).hasFDerivAt
    have h8 := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (t, y) h7
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ G) (t, y) w = _
    rw [h8.fderiv]
    simp
  have hs : IsSymmSndFDerivAt ℝ G (t, y) :=
    (h1.contDiffAt (hP.mem_nhds hty)).isSymmSndFDerivAt (by simp)
  -- the derivative in the parameter of the derivative in `y i`
  have h9 := (hasDerivAt_fst hO (h5 (0, Pi.single i 1)) t hy).fun_neg
  rw [h6] at h9
  have h10 : (fun t => ins i (g (t, true)) y) =
      fun t => -fderiv ℝ G (t, y) (0, Pi.single i 1) :=
    funext fun t => h4 (t, y) ⟨mem_univ t, hy⟩
  have h11 : ins i (g (t, false)) y = -fderiv ℝ (fderiv ℝ G) (t, y) (0, Pi.single i 1) (1, 0) := by
    have h12 : EqOn (g (t, false)) (fun y => fderiv ℝ G (t, y) (1, 0)) Ω := fun y hy =>
      (h2 t y hy).unique (hasDerivAt_fst hO h1 t hy)
    rw [Smooth.ins_congr hO h12 i hy, ins_snd hO (h5 (1, 0)) i t hy, h6]
  change HasDerivAt (fun t => ins i (g (t, true)) y) (ins i (g (t, false)) y) t
  rw [h10, h11, hs.eq]
  exact h9

end QED.DimReg.F3cJet
