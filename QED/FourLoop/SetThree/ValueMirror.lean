/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.ValueFamily

/-!
# Families that differ by the names of their momenta

Reading the electron line backwards maps the family f3e to f3b, f3f to f3d and f3h to itself, with
a permutation `σ` of the three photons. For the integrands this is a finite check.

* `Renames f f' σ τ`: with the photons renamed by `σ`, the denominators of `f'` are those of `f` in
  the order `τ`, and the labels of the two traces agree.
* `famIntegrand_renames`: the integrands of the two families then agree for all photon functions.
* `FamilyValue.renames`: the value of `f` follows from that of `f'`.
* `renames_f3h`, `familyValue_f3h_mirror`: the test on f3h, which is its own mirror image.
* `familyValue_f3e_of`, `familyValue_f3f_of`: f3e from f3b and f3f from f3d.
-/

@[expose] public section

open Complex MeasureTheory
open QED.Algebra.IBPCert QED.Algebra.DiracTrace
open QED.ThreeLoopE.SetETrace
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj QED.ChainProof.SetEThree
open QED.ChainProof.SetECrossDom (bareRho)

namespace QED.FourLoop.SetThree

/-- The permutation `τ` of the nine positions of a label. -/
def moveLabel (τ : Equiv.Perm (Fin 9)) (t : List ℤ) : List ℤ :=
  List.ofFn fun i => t.getD (τ i).val 0

/-- The photon `c` of the family `f'` is the photon `σ c` of `f`, and the denominator `i` of `f'` is
the denominator `τ i` of `f`. The labels of the two families agree up to their order. -/
structure Renames (f f' : Fin 10) (σ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 9)) : Prop where
  line : ∀ i c, lineCo f (τ i) (σ c) = lineCo f' i c
  ext : ∀ i, extCo f (τ i) = extCo f' i
  mass : ∀ i, seTraceMassSq f (τ i) = seTraceMassSq f' i
  labels : ((labelsThree f).map fun t => (moveLabel τ t.1, t.2)).Perm (labelsThree f')

theorem eval_perm {J : List ℤ → ℂ} {d : ℂ} {S T : LinComb} (h : S.Perm T) :
    LinComb.eval J d S = LinComb.eval J d T := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [LinComb.eval_cons, LinComb.eval_cons, ih]
  | swap x y l => simp only [LinComb.eval_cons]; ring
  | trans _ _ h1 h2 => exact h1.trans h2

theorem evalKira_moveLabel (D : Fin 9 → ℂ) (τ : Equiv.Perm (Fin 9)) (t : List ℤ) :
    seTraceEvalKiraLabel (fun i => D (τ i)) (moveLabel τ t) = seTraceEvalKiraLabel D t := by
  change (∏ i : Fin 9, (-D (τ i)) ^ (-((moveLabel τ t).getD i.val 0))) =
    ∏ i : Fin 9, (-D i) ^ (-(t.getD i.val 0))
  rw [← Equiv.prod_comp τ fun i => (-D i) ^ (-(t.getD i.val 0))]
  exact Finset.prod_congr rfl fun i _ => by
    simp only [moveLabel, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.2, dite_true,
      Option.getD_some, Fin.eta]

theorem eval_moveLabel (D : Fin 9 → ℂ) (τ : Equiv.Perm (Fin 9)) (d : ℂ) (T : LinComb) :
    LinComb.eval (seTraceEvalKiraLabel fun i => D (τ i)) d
      (T.map fun t => (moveLabel τ t.1, t.2)) = LinComb.eval (seTraceEvalKiraLabel D) d T := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [List.map_cons, LinComb.eval_cons, LinComb.eval_cons, ih, evalKira_moveLabel]

variable {f f' : Fin 10} {σ : Equiv.Perm (Fin 3)} {τ : Equiv.Perm (Fin 9)}

theorem denW_renames (h : Renames f f' σ τ) (k : Fin 3 → Fin 4 → ℂ) :
    denW f' (k ∘ σ) = fun i => denW f k (τ i) := by
  funext i
  have e (μ : Fin 4) : ∑ s, (lineCo f (τ i) s : ℂ) * k s μ =
      ∑ s, (lineCo f' i s : ℂ) * (k ∘ σ) s μ := by
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun c _ => by rw [h.line, Function.comp_apply]
  simp only [denW_eq, h.ext, h.mass, e]

/-- **The integrands of the two families agree**, with the photon functions and the momenta
renamed. -/
theorem famIntegrand_renames (h : Renames f f' σ τ) (φ : Fin 3 → ℂ → ℂ)
    (k : Fin 3 → Fin 4 → ℂ) : famIntegrand f φ k = famIntegrand f' (φ ∘ σ) (k ∘ σ) := by
  have e : LinComb.eval (seTraceEvalKiraLabel (denW f' (k ∘ σ))) 4 (labelsThree f') =
      LinComb.eval (seTraceEvalKiraLabel (denW f k)) 4 (labelsThree f) := by
    rw [denW_renames h, ← eval_perm h.labels, eval_moveLabel]
  simp only [famIntegrand]
  change _ * (_ * LinComb.eval (seTraceEvalKiraLabel (denW f k)) 4 _) =
    _ * (_ * LinComb.eval (seTraceEvalKiraLabel (denW f' (k ∘ σ))) 4 _)
  rw [e, ← Equiv.prod_comp σ]
  rfl

/-- Renaming of the three momenta preserves the measure. -/
theorem mp_momenta (σ : Equiv.Perm (Fin 3)) :
    MeasurePreserving fun ℓ : Fin 3 → Fin 4 → ℝ => ℓ ∘ σ := by
  have hm := (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => Fin 4 → ℝ) σ).symm
  have hf : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => Fin 4 → ℝ) σ).symm =
      fun ℓ => ℓ ∘ σ := by
    funext ℓ i
    exact Equiv.piCongrLeft_symm_apply (P := fun _ : Fin 3 => Fin 4 → ℝ) σ ℓ i
  rwa [hf] at hm

theorem measurableEmbedding_momenta (σ : Equiv.Perm (Fin 3)) :
    MeasurableEmbedding fun ℓ : Fin 3 → Fin 4 → ℝ => ℓ ∘ σ := by
  have hf : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => Fin 4 → ℝ) σ).symm =
      fun ℓ => ℓ ∘ σ := by
    funext ℓ i
    exact Equiv.piCongrLeft_symm_apply (P := fun _ : Fin 3 => Fin 4 → ℝ) σ ℓ i
  exact hf ▸ MeasurableEquiv.measurableEmbedding _

/-- **The value of `f` from that of `f'`**, when the two have the same density. -/
theorem FamilyValue.renames (h : Renames f f' σ τ) (hρ : bareRho 4 f = bareRho 4 f')
    {ρ : Equiv.Perm (Fin 3)} (H : FamilyValue f' ρ) : FamilyValue f (σ * ρ) := by
  intro κ w β hw hβ hP
  have hs (φ : Fin 3 → ℂ → ℂ) : (fun ℓ => famIntegrand f φ (shiftPt I β ℓ)) =
      (fun ℓ => famIntegrand f' (φ ∘ σ) (shiftPt I (β ∘ σ) ℓ)) ∘ fun ℓ => ℓ ∘ σ :=
    funext fun ℓ => famIntegrand_renames h φ _
  have hβ' : ShiftThree (√κ) (β ∘ σ) :=
    ⟨fun s => hβ.1 (σ s), (Equiv.sum_comp σ β).trans_lt hβ.2⟩
  have hP' : DoublePole f' κ (β ∘ σ) := by
    rw [DoublePole, hs] at hP
    exact ((mp_momenta σ).integrable_comp_emb (measurableEmbedding_momenta σ)).1 hP
  obtain ⟨h1, h2, h3⟩ := H κ (w ∘ σ) (β ∘ σ) (fun c => hw (σ c)) hβ' hP'
  rw [hρ, hs]
  refine ⟨((mp_momenta σ).integrable_comp_emb (measurableEmbedding_momenta σ)).2 h1, h2, ?_⟩
  exact ((mp_momenta σ).integral_comp (measurableEmbedding_momenta σ) fun ℓ =>
    famIntegrand f' ((fun c => photonOf (w c)) ∘ σ) (shiftPt I (β ∘ σ) ℓ)).trans h3

/-! ### The mirror images -/

/-- The renaming of the photons that exchanges the last two. -/
def mirrorH : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩

/-- The renaming of the photons for f3e and f3f. -/
def mirrorEF : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

/-- **The test**: f3h is its own mirror image. -/
theorem renames_f3h : Renames 7 7 mirrorH
    ⟨![0, 2, 1, 3, 5, 4, 7, 6, 8], ![0, 2, 1, 3, 5, 4, 7, 6, 8], by decide, by decide⟩ :=
  ⟨by decide, by decide, by decide, by decide +kernel⟩

/-- The family f3e is the mirror image of f3b. -/
theorem renames_f3e : Renames 4 1 mirrorEF
    ⟨![2, 0, 1, 6, 5, 3, 4, 8, 7], ![1, 2, 0, 5, 6, 4, 3, 8, 7], by decide, by decide⟩ :=
  ⟨by decide, by decide, by decide, by decide +kernel⟩

/-- The family f3f is the mirror image of f3d. -/
theorem renames_f3f : Renames 5 3 mirrorEF
    ⟨![2, 0, 1, 7, 6, 5, 4, 3, 8], ![1, 2, 0, 7, 6, 5, 4, 3, 8], by decide, by decide⟩ :=
  ⟨by decide, by decide, by decide, by decide +kernel⟩

/-- For f3h the last two photons can be exchanged in the value. -/
theorem familyValue_f3h_mirror (H : FamilyValue 7 1) : FamilyValue 7 mirrorH :=
  H.renames renames_f3h rfl

theorem familyValue_f3e_of (H : FamilyValue 1 1) : FamilyValue 4 mirrorEF :=
  H.renames renames_f3e rfl

theorem familyValue_f3f_of (H : FamilyValue 3 1) : FamilyValue 5 mirrorEF :=
  H.renames renames_f3f rfl

end QED.FourLoop.SetThree

end
