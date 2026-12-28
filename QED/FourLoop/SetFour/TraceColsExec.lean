/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceColsRun

/-!
# The model computes the sum over the words

* `WordAt`: the number `r` has the letters of a word, whose indices may have other names;
* `runC_exec`: **the model computes the sum over the words** of the traces of their steps, with all
  insertions of the letters at the sites `3` and `4`;
* `runC_exec_plain`: the same for a list without insertions, whose start has only the family with
  both insertions. The two letters are then among the letters in the list.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceBlade.Code

open QED.DimReg.FormalTrace
open QED.FourLoop.TraceModel (State Cols Quad Data dg Fine StepsOk isOpen)
open QED.FourLoop.TraceKernel (Steps)

variable {V' : Type*}

/-- **The number `r` has the letters `z` of a word** at the five sites. The digits `1`, `3`, `5`
are the vectors `y 1`, `y 3`, `y 5`. The index `8 + j` of the number has the name `σ j` in the
word. All sites are still to come. -/
structure WordAt (y : ℕ → V') (r : ℕ) (σ : ℕ → ℕ) (z : ℕ → Letter V') : Prop where
  fine : Fine r
  start : ∀ s < 5, dg r s ≠ 0 ∧ dg r s ≠ 6 ∧ dg r s ≠ 7
  read : ∀ s < 5, z s = if dg r s ≤ 5 then .vec (y (dg r s)) else .idx (σ (dg r s - 8))
  inj : Set.InjOn σ (nms r)

section Start

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] {G : Gammas R A D}
  [Invertible (2 : R)] {V : ℕ → Fin D → R}

theorem val_one (β : ℕ → Fin D) : val G V β (.single 0 1) = 1 := by
  have h := val_single G V β (t := 0) (b := 0) (by norm_num) 1
  rw [show 128 * 0 + 0 = 0 from rfl] at h
  rw [h]
  have h1 : blade (vecs V β) 0 = 1 := by
    rw [blade, show bits 0 = [] by decide]
    rfl
  rw [h1, G.blade_one]
  simp [tagVal, digit, dig]

omit [Invertible (2 : R)] in
theorem opn_start {y : ℕ → V'} {r : ℕ} {σ : ℕ → ℕ} {z : ℕ → Letter V'} (h : WordAt y r σ z) :
    opn r = fun _ => false := by
  funext i
  by_cases hi : i < 2
  · rw [opn_lt hi, Bool.eq_false_iff]
    intro h1
    obtain ⟨s, h2⟩ := of_decide_eq_true h1
    have h3 := TraceModel.kind_one.1 h2
    have := h.start s s.is_lt
    omega
  · simp [opn, hi]

omit [Invertible (2 : R)] in
theorem good_start {ι : Type*} (S : Finset ι) {y : ℕ → V'} {r : ι → ℕ} {σ : ι → ℕ → ℕ}
    {z : ι → ℕ → Letter V'} (h : ∀ w ∈ S, WordAt y (r w) (σ w) (z w)) (c : ι → R) {P : Finset ℕ}
    (hP : ∀ s ∈ P, s < 5) :
    Good P (∑ w ∈ S, c w • (Finsupp.single (r w) (Finsupp.single 0 1) : Cols R)) := by
  refine good_sum _ _ fun w hw => Good.smul _ (good_single ⟨(h w hw).fine, fun s hs =>
    ((h w hw).start s (hP s hs)).1⟩ ?_)
  rw [opn_start (h w hw)]
  exact single_mem_leg (t := 0) (b := 0) (by norm_num) (by norm_num) (by decide) 1

/-- The value of the start. -/
theorem tot_start {ι : Type*} (S : Finset ι) (r : ι → ℕ) (c : ι → R) (F : Rest R A D)
    (i₀ : Fin D) :
    tot G V i₀ F (∑ w ∈ S, c w • (Finsupp.single (r w) (Finsupp.single 0 1) : Cols R)) =
      ∑ w ∈ S, c w * ∑ i : nms (r w) → Fin D, F (r w) (names (nms (r w)) i₀ i) 1 := by
  rw [map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [map_smul, smul_eq_mul, tot_single]
  simp only [val_one]

end Start

variable {D : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {G : Gammas ℂ A D}
  {τ : A →ₗ[ℂ] ℂ} {V : ℕ → Fin D → ℂ} {W Q : ℕ → Fin D → ℂ} {e : ℕ → ℕ → ℂ} {E : Data ℂ}

/-- The letters of the number are the letters of the word, for the directions `i ∘ σ`. -/
theorem WordAt.reads {y : ℕ → V'} {r : ℕ} {σ : ℕ → ℕ} {z : ℕ → Letter V'} (h : WordAt y r σ z)
    {v : V' → Fin D → ℂ} (hW : ∀ s, W s = v (y s)) (i : ℕ → Fin D) {P : Finset ℕ}
    (hP : ∀ s ∈ P, s < 5) : Reads v W i (fun j => i (σ j)) r z P := fun s hs => by
  refine ⟨hP s hs, ?_⟩
  have h1 := h.start s (hP s hs)
  rw [h.read s (hP s hs)]
  split_ifs with h2
  · rw [letterAt_vec W h2, hW]
    rfl
  · rw [letterAt, ite_eq_right h2, ite_eq_right (by omega)]
    rfl

/-- The sum over the directions of the indices, with the names in the word. -/
theorem sum_rename {r : ℕ} (hr : Fine r) {σ : ℕ → ℕ} (hσ : Set.InjOn σ (nms r)) (i₀ : Fin D)
    {F : Rest ℂ A D} (hF : Local F) (a : A) :
    ∑ i : nms r → Fin D, F r (names (nms r) i₀ i) a =
      ∑ i : ↥((nms r).image σ) → Fin D, F r (fun j => names ((nms r).image σ) i₀ i (σ j)) a := by
  classical
  let f : nms r ≃ ↥((nms r).image σ) := Equiv.ofBijective
    (fun j => ⟨σ j, mem_image_of_mem σ j.2⟩)
    ⟨fun j k h => Subtype.ext (hσ j.2 k.2 (congrArg Subtype.val h)), fun j => by
      obtain ⟨k, hk, h⟩ := mem_image.1 j.2
      exact ⟨⟨k, hk⟩, Subtype.ext h⟩⟩
  refine Fintype.sum_equiv (Equiv.arrowCongr f (Equiv.refl _)) _ _ fun i => ?_
  refine congrArg (fun g : A →ₗ[ℂ] ℂ => g a) (hF r _ _ hr fun j hj => ?_)
  have h1 : σ j ∈ (nms r).image σ := mem_image_of_mem σ hj
  rw [names, dite_eq_left hj, names, dite_eq_left h1]
  change _ = i (f.symm ⟨σ j, h1⟩)
  rw [show (⟨σ j, h1⟩ : ↥((nms r).image σ)) = f ⟨j, hj⟩ from rfl, f.symm_apply_apply]

variable (hD : Even D) (hτ : ∀ x y, τ (x * y) = τ (y * x)) (h4 : τ 1 = 4)
  (hE : IsData V W Q e E) {v : V' → Fin D → ℂ} {y q : ℕ → V'} (hW : ∀ s, W s = v (y s))
  {l : Steps} (hl : StepsOk l) (h1 : Once l)
  (hq : AllLines (fun k => v (q k) = Q k ∧ E.x k = norm E.mass v (q k)) l)
  {ι : Type*} (S : Finset ι) {r : ι → ℕ} {σ : ι → ℕ → ℕ} {z : ι → ℕ → Letter V'}
  (hS : ∀ w ∈ S, WordAt y (r w) (σ w) (z w)) (c : ι → ℂ) (i₀ : Fin D)

include hD hτ h4 hE hW hl h1 hq hS

/-- **The model computes the sum over the words**: four times the coefficient at the end is the
sum of the traces of the steps, with the names of the indices in the words. The sites `3` and `4`
are the insertions, and the sites `0`, `1`, `2` are in the list. -/
theorem runC_exec (hs : sites l = {0, 1, 2}) :
    4 * (E.runC e l ⟨∑ w ∈ S, c w • .single (r w) (.single 0 1), 0, 0, 0⟩).s3 0 0 =
      ∑ w ∈ S, c w * ∑ i : ↥((nms (r w)).image (σ w)) → Fin D,
        τ (exec G E.mass v (names ((nms (r w)).image (σ w)) i₀ i) (z w 3) (z w 4)
          (toSteps q (z w) l) 1).both := by
  have n3 : 3 ∉ sites l := by rw [hs]; decide
  have n4 : 4 ∉ sites l := by rw [hs]; decide
  have hP : ∀ s ∈ insert 3 (insert 4 (sites l)), s < 5 := by rw [hs]; decide
  have hP' : ∀ s < 5, s ∈ insert 3 (insert 4 (sites l)) := by rw [hs]; decide
  have hX : GoodQ (sites l) (⟨∑ w ∈ S, c w • .single (r w) (.single 0 1), 0, 0, 0⟩ : Quad ℂ) :=
    ⟨good_start S hS c hP, good_zero, good_zero, good_zero⟩
  obtain ⟨h5, h6⟩ := tot_runC (G := G) (i₀ := i₀) hD hτ hE hl h1 n3 n4 hX
  rw [tot_end hD hτ h4 h6] at h5
  rw [h5, totQ, map_zero, map_zero, map_zero, add_zero, add_zero, add_zero, tot_start]
  refine sum_congr rfl fun w hw => ?_
  have hw := hS w hw
  rw [sum_rename hw.fine hw.inj i₀ (fits_rests hτ _ _ hl).l0]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← rests_exec hl h1 n3 n4 hq hw.fine (hw.reads hW _ hP) fun s hs hn => absurd (hP' s hs) hn]
  simp only [valQ, Four.none_one, Four.fst_one, Four.snd_one, Four.both_one, map_zero, add_zero]

/-- **The same for a list without insertions**: the start has only the family with both
insertions, and all five letters are in the list. -/
theorem runC_exec_plain (hn : Plain l) (hs : sites l = range 5) (x x' : Letter V') :
    4 * (E.runC e l ⟨0, 0, 0, ∑ w ∈ S, c w • .single (r w) (.single 0 1)⟩).s3 0 0 =
      ∑ w ∈ S, c w * ∑ i : ↥((nms (r w)).image (σ w)) → Fin D,
        τ (exec G E.mass v (names ((nms (r w)).image (σ w)) i₀ i) x x'
          (toSteps q (z w) l) ⟨0, 0, 0, 1⟩).both := by
  have hP : ∀ s ∈ sites l, s < 5 := fun s h => by rwa [hs, mem_range] at h
  obtain ⟨h5, h6⟩ := tot_runC_plain (G := G) (i₀ := i₀) hD hτ hE hl h1 hn
    (X := ⟨0, 0, 0, ∑ w ∈ S, c w • .single (r w) (.single 0 1)⟩) (good_start S hS c hP)
  rw [tot_end hD hτ h4 h6] at h5
  rw [h5, tot_start]
  refine sum_congr rfl fun w hw => ?_
  have hw := hS w hw
  rw [sum_rename hw.fine hw.inj i₀ (fits_rests hτ _ _ hl).l3]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  exact rests_exec_plain x x' hl h1 hn hq hw.fine (hw.reads hW _ hP)
    (fun s h h' => absurd (by rw [hs, mem_range]; exact h) h') ⟨0, 0, 0, 1⟩

end QED.FourLoop.TraceBlade.Code

end
