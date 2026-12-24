/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELowOne
public import QED.ChainProof.SetECrossDeduce

/-!
# Tools for the lower functions of two photons

* `phAll_sepDom`: a dominated density is integrable over the electrons for almost every photon point,
  for any number of photons.
* `integrableOn_letter_head`: the first letter of data converges, if the density and the other
  letters do. The unsubtracted term needs no bound of its own.
* `lowEq₂_of`: `LowEq₂` from the equality at almost every photon point.
-/

public section

open MeasureTheory Set Topology
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.SetESep
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ChainProof.SetECrossMaj

/-- **The electron integral of a dominated density converges** at almost every photon point. -/
theorem phAll_sepDom {p q : ℕ} {f : ℂ → (Fin (p + q) → ℝ) → ℂ} {N : Set ℂ} (hN : N ∈ 𝓝 (4 : ℂ))
    (h : SepDom volume (orth (Fin (p + q))) N f) (hm : ∀ d, Measurable (f d)) :
    PhAll fun d a => IntegrableOn (fun y => f d (Fin.append a y)) (orth (Fin q)) := by
  obtain ⟨r, hr, hd⟩ := eventually_real hN
  obtain ⟨g, hg, b⟩ := h
  refine ⟨r, hr, ?_⟩
  filter_upwards [(integrableOn_append.1 hg).prod_right_ae, ae_restrict_mem measurableSet_orth]
    with a h2 ha d _ h3 h4
  have m : Measurable fun y : Fin q → ℝ => Fin.append a y := by
    have := (appendE p q).measurable.comp (measurable_prodMk_left (x := a))
    simpa only [Function.comp_def, appendE_apply] using this
  refine Integrable.mono' h2 ((hm d).comp m).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_orth).mono fun y hy => ?_)
  refine b d (hd d h3 h4) _ (mem_orth.2 ((Fin.forall_fin_add _).2 ⟨fun i => ?_, fun i => ?_⟩))
  exacts [by simpa using mem_orth.1 ha i, by simpa using mem_orth.1 hy i]

/-- The density of a dominated term with data. -/
theorem ETerm.Dom.phAll {p q : ℕ} {c : ℂ → ℂ} {D : ThmR.Data}
    (h : (⟨q, c, D.dens⟩ : ETerm p).Dom) :
    PhAll fun d (a : Fin p → ℝ) =>
      IntegrableOn (fun y => D.dens d (Fin.append a y)) (orth (Fin q)) := by
  obtain ⟨-, N, hN, h⟩ := h
  exact phAll_sepDom hN h (measurable_dens D)

/-- **The first letter converges** if the density and the other letters do. -/
theorem integrableOn_letter_head {p q : ℕ} {D : ThmR.Data} {X : ThmR.Term} {l : List ThmR.Term}
    (hT : D.terms = X :: l) {d : ℂ} {a : Fin p → ℝ}
    (h : IntegrableOn (fun y : Fin q → ℝ => D.dens d (Fin.append a y)) (orth (Fin q)))
    (hl : ∀ Y ∈ l, IntegrableOn (fun y : Fin q → ℝ => D.letter Y d (Fin.append a y))
      (orth (Fin q))) :
    IntegrableOn (fun y : Fin q → ℝ => D.letter X d (Fin.append a y)) (orth (Fin q)) := by
  have e (y : Fin q → ℝ) : D.letter X d (Fin.append a y) = D.dens d (Fin.append a y) -
      (l.map fun Y => D.letter Y d (Fin.append a y)).sum := by
    rw [eq_sub_iff_add_eq]
    simp only [ThmR.Data.dens, ThmR.Data.letter, List.sum_map_mul_left, hT, List.map_cons,
      List.sum_cons, mul_add]
  have hs : IntegrableOn (fun y : Fin q → ℝ =>
      (l.map fun Y => D.letter Y d (Fin.append a y)).sum) (orth (Fin q)) := by
    clear hT e
    induction l with
    | nil => simp
    | cons Y l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hl Y (by simp)).add (ih fun Z hZ => hl Z (by simp [hZ]))
  simp only [e]
  exact h.sub hs

/-- **`LowEq₂` from the equality at almost every photon point.** -/
theorem lowEq₂_of {A B : ETerm 2} {g : ℂ → ℝ → ℝ → ℂ}
    (h : PhAll fun d a => A.val d a + B.val d a = g d (a 0) (a 1)) : LowEq₂ A B g := by
  refine h.perm.mono fun d a _ h => ?_
  have e : ![a 1, a 0] = a ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i; fin_cases i <;> simp
  have h1 := h 1
  have h2 := h (Equiv.swap 0 1)
  rw [← e] at h2
  simp only [Equiv.Perm.coe_one, Function.comp_id] at h1
  simp only [photonSym₂, h1, h2]

end QED.ChainProof.SetECrossMaj
