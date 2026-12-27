/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopRadMass
public import QED.FourLoop.SetFour.LoopOuter

/-!
# Group IV(b): the renormalized loop with five sites satisfies the bounds of the outer integral

* `exists_pieceBounds`: the bounds of the self-energy, the vertex correction, the inner photon
  around two sites and the remaining mass insertion, with one constant and the weight
  `radWeight s`;
* `measurable_radFive`: the renormalized loop is measurable in the momenta;
* `aestronglyMeasurable_radFive`: it is measurable in the parameter `s > 0` and the momenta
  together.
-/

public section

open MeasureTheory Set Matrix
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-- **The bounds of the pieces with the inner photon**, for all parameters `s`. -/
theorem exists_pieceBounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → PieceBounds C (radWeight s) s := by
  obtain ⟨C₁, h₁, b₁⟩ := vertRen_sub
  obtain ⟨C₂, h₂, b₂⟩ := selfRen_sub
  obtain ⟨C₃, h₃, b₃⟩ := pairE_le
  obtain ⟨C₄, h₄, b₄⟩ := pairE_sub
  obtain ⟨C₅, h₅, b₅⟩ := massRen_le
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅, by positivity, fun s hs => ?_⟩
  have hw := radWeight_nonneg hs
  have up {c x X : ℝ} (hc : c ≤ C₁ + C₂ + C₃ + C₄ + C₅) (hX : 0 ≤ X)
      (h : x ≤ c * radWeight s * X) : x ≤ (C₁ + C₂ + C₃ + C₄ + C₅) * radWeight s * X :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw) hX)
  refine ⟨vertRen_zero hs, fun μ p q p' q' => up (by linarith) (by positivity) (b₁ s hs _ _ _ _ _),
    selfRen_zero hs, fun p p' => up (by linarith) (by positivity) (b₂ s hs _ _),
    fun μ σ p q r => up (by linarith) (by positivity) (b₃ s hs _ _ _ _ _),
    fun μ σ p q r p' q' r' => up (by linarith) (by positivity) (b₄ s hs _ _ _ _ _ _ _ _), ?_⟩
  exact (b₅ s hs).trans (mul_le_mul_of_nonneg_right (by linarith) hw)

/-! ### Measurability -/

section

variable {T : Type*} [MeasurableSpace T]

/-- Every entry is measurable. -/
private structure Ent (A : T → Mat) : Prop where
  entry : ∀ i j, Measurable fun x => A x i j

private theorem Ent.mul {A B : T → Mat} (hA : Ent A) (hB : Ent B) : Ent fun x => A x * B x := by
  refine ⟨fun i j => ?_⟩
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun l _ => (hA.entry i l).mul (hB.entry l j)

private theorem Ent.fixed (A : Mat) : Ent fun _ : T => A := ⟨fun _ _ => measurable_const⟩

private theorem Ent.prop {p : T → E4} (hp : Measurable p) : Ent fun x => propE (p x) :=
  ⟨fun i j => (continuous_propE.matrix_elem i j).measurable.comp hp⟩

private theorem Ent.update {N : T → Fin 5 → Mat} {A : T → Mat} (hN : ∀ k, Ent fun x => N x k)
    (hA : Ent A) (l k : Fin 5) : Ent fun x => Function.update (N x) l (A x) k := by
  by_cases h : k = l
  · subst h; simpa using hA
  · simpa [h] using hN k

private theorem Ent.five {N S : T → Fin 5 → Mat} (hN : ∀ k, Ent fun x => N x k)
    (hS : ∀ k, Ent fun x => S x k) : Measurable fun x => five (N x) (S x) := by
  have h (k : Fin 5) := (hN k).mul (hS k)
  have e (x : T) : LoopB.five (N x) (S x) = trace (N x 0 * S x 0 * (N x 1 * S x 1) *
      (N x 2 * S x 2) * (N x 3 * S x 3) * (N x 4 * S x 4)) := by
    simp [LoopB.five, ringProd, Matrix.mul_assoc]
  simp only [e, Matrix.trace, Matrix.diag_apply]
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((((h 0).mul (h 1)).mul (h 2)).mul (h 3)).mul (h 4) |>.entry i i

end

private theorem mom (k : Fin 5) : Measurable fun x : ℝ × (Fin 5 → E4) => x.2 k :=
  (measurable_pi_apply k).comp measurable_snd

private theorem ent_props (k : Fin 5) : Ent fun x : ℝ × (Fin 5 → E4) => props x.2 k :=
  Ent.prop (mom k)

private theorem measurable_selfRad (m : Fin 5 → Fin 4) (j : Fin 5) :
    Measurable fun x : ℝ × (Fin 5 → E4) => selfRad x.1 m x.2 j := by
  have h : Ent fun x : ℝ × (Fin 5 → E4) => selfRen x.1 (x.2 j) :=
    ⟨fun a b => (measurable_selfRen a b).comp
      (f := fun x : ℝ × (Fin 5 → E4) => (x.1, x.2 j)) (measurable_fst.prodMk (mom j))⟩
  have hm : Ent fun x : ℝ × (Fin 5 → E4) =>
      propE (x.2 j) * selfRen x.1 (x.2 j) * propE (x.2 j) :=
    ((Ent.prop (mom j)).mul h).mul (Ent.prop (mom j))
  have hS := Ent.update (N := fun x : ℝ × (Fin 5 → E4) => props x.2) ent_props hm j
  have hN (k : Fin 5) : Ent fun _ : ℝ × (Fin 5 → E4) => gammaE (m k) := Ent.fixed _
  exact Ent.five (T := ℝ × (Fin 5 → E4)) (N := fun _ i => gammaE (m i)) hN hS

private theorem measurable_vertRad (m : Fin 5 → Fin 4) (j : Fin 5) :
    Measurable fun x : ℝ × (Fin 5 → E4) => vertRad x.1 m x.2 j := by
  have h : Ent fun x : ℝ × (Fin 5 → E4) => vertRen x.1 (m j) (x.2 (j - 1)) (x.2 j) :=
    ⟨fun a b => (measurable_vertRen (m j) a b).comp
      (f := fun x : ℝ × (Fin 5 → E4) => (x.1, x.2 (j - 1), x.2 j))
      (measurable_fst.prodMk ((mom (j - 1)).prodMk (mom j)))⟩
  have hN (k : Fin 5) : Ent fun _ : ℝ × (Fin 5 → E4) => gammaE (m k) := Ent.fixed _
  have h1 := Ent.update (N := fun (_ : ℝ × (Fin 5 → E4)) i => gammaE (m i)) hN h j
  exact Ent.five (T := ℝ × (Fin 5 → E4)) (S := fun x => props x.2) h1 ent_props

private theorem measurable_pairRad (m : Fin 5 → Fin 4) (j : Fin 5) :
    Measurable fun x : ℝ × (Fin 5 → E4) => pairRad x.1 m x.2 j := by
  have h : Ent fun x : ℝ × (Fin 5 → E4) =>
      pairE x.1 (m j) (m (j + 1)) (x.2 (j - 1)) (x.2 j) (x.2 (j + 1)) :=
    ⟨fun a b => (measurable_pairE (m j) (m (j + 1)) a b).comp
      (f := fun x : ℝ × (Fin 5 → E4) => (x.1, x.2 (j - 1), x.2 j, x.2 (j + 1)))
      (measurable_fst.prodMk ((mom (j - 1)).prodMk ((mom j).prodMk (mom (j + 1)))))⟩
  have hN (k : Fin 5) : Ent fun _ : ℝ × (Fin 5 → E4) => gammaE (m k) := Ent.fixed _
  have h0 : Ent fun _ : ℝ × (Fin 5 → E4) => (1 : Mat) := Ent.fixed 1
  have h1 := Ent.update (N := fun (_ : ℝ × (Fin 5 → E4)) i => gammaE (m i)) hN h j
  have h2 := Ent.update (N := fun x : ℝ × (Fin 5 → E4) => Function.update
    (fun i => gammaE (m i)) j (pairE x.1 (m j) (m (j + 1)) (x.2 (j - 1)) (x.2 j) (x.2 (j + 1))))
    h1 h0 (j + 1)
  have h3 := Ent.update (N := fun x : ℝ × (Fin 5 → E4) => props x.2) ent_props h0 j
  exact Ent.five (T := ℝ × (Fin 5 → E4)) h2 h3

/-- The loop with five sites without the mass insertion is measurable. -/
private theorem measurable_pieces (m : Fin 5 → Fin 4) : Measurable fun x : ℝ × (Fin 5 → E4) =>
    ∑ j, (selfRad x.1 m x.2 j + vertRad x.1 m x.2 j + pairRad x.1 m x.2 j) :=
  Finset.measurable_fun_sum _ fun j _ =>
    ((measurable_selfRad m j).add (measurable_vertRad m j)).add (measurable_pairRad m j)

theorem measurable_massFive (m : Fin 5 → Fin 4) :
    Measurable fun P : Fin 5 → E4 => massFive (fun i => gammaE (m i)) P := by
  have hS (k : Fin 5) : Ent fun P : Fin 5 → E4 => propE (P k) := Ent.prop (measurable_pi_apply k)
  exact Finset.measurable_fun_sum _ fun j _ =>
    Ent.five (N := fun _ i => gammaE (m i)) (fun k => Ent.fixed _)
      (Ent.update (N := fun P => props P) hS ((hS j).mul (hS j)) j)

/-- The renormalized loop is measurable in the momenta. -/
theorem measurable_radFive (s : ℝ) (m : Fin 5 → Fin 4) : Measurable (radFive s m) :=
  ((measurable_pieces m).comp (f := fun P : Fin 5 → E4 => (s, P)) (by fun_prop)).add
    ((measurable_massFive m).const_mul _)

/-- The renormalized loop is measurable in the parameter `s > 0` and the momenta together. -/
theorem aestronglyMeasurable_radFive {T : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    {f : T → Fin 5 → E4} (hf : Measurable f) (m : Fin 5 → Fin 4) :
    AEStronglyMeasurable (fun x : ℝ × T => radFive x.1 m (f x.2))
      ((volume.restrict (Ioi 0)).prod ν) := by
  have h1 : Measurable fun x : ℝ × T => (x.1, f x.2) := by fun_prop
  refine ((measurable_pieces m).comp h1).aestronglyMeasurable.add
    (AEStronglyMeasurable.mul ?_
      ((measurable_massFive m).comp (hf.comp measurable_snd)).aestronglyMeasurable)
  exact Complex.continuous_ofReal.comp_aestronglyMeasurable measurable_massRen.comp_fst

end QED.FourLoop.LoopB

end
