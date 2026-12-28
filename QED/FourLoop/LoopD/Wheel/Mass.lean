/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.Wheel.Orthant
public import QED.FourLoop.LoopD.Wheel.Plane

/-!
# The wheel with four massive spokes

The integral over the parameters of the four spokes `a₀, a₁, a₂, a₃` with the mass and of the four
lines `b₀, b₁, b₂, b₃` of the rim.

* `wheelDet`: the determinant; `wheelDet_rot`: the rotation of the wheel; `wheelDet_eq`: the
  determinant after the integration over two spokes with their neighbours;
* `lintegral_wheel`: **the integral with the mass square `t` is `1 / (4 t)` times the integral of
  the square of the function `tri`** over the half plane.

The variables have the order `a₀, a₂, a₁, b₀, b₁, a₃, b₃, b₂`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal

namespace QED.FourLoop.LoopD.Wheel

/-! ### The determinant -/

/-- The determinant of the wheel. -/
def wheelDet (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) : ℝ :=
  (a₀ + b₃ + b₀) * (a₁ + b₀ + b₁) * (a₂ + b₁ + b₂) * (a₃ + b₂ + b₃) -
    b₀ ^ 2 * ((a₂ + b₁ + b₂) * (a₃ + b₂ + b₃)) - b₁ ^ 2 * ((a₀ + b₃ + b₀) * (a₃ + b₂ + b₃)) -
    b₂ ^ 2 * ((a₀ + b₃ + b₀) * (a₁ + b₀ + b₁)) - b₃ ^ 2 * ((a₁ + b₀ + b₁) * (a₂ + b₁ + b₂)) +
    b₀ ^ 2 * b₂ ^ 2 + b₁ ^ 2 * b₃ ^ 2 - 2 * (b₀ * b₁ * b₂ * b₃)

theorem wheelDet_rot (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    wheelDet a₁ a₂ a₃ a₀ b₁ b₂ b₃ b₀ = wheelDet a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ := by
  unfold wheelDet
  ring

/-- The determinant of the eight variables. -/
def detZ (z : Fin 8 → ℝ) : ℝ := wheelDet (z 0) (z 2) (z 1) (z 5) (z 3) (z 4) (z 7) (z 6)

theorem measurable_detZ : Measurable detZ := by
  unfold detZ wheelDet
  fun_prop

/-- The parameters of the star at `a₁`. -/
def sA (y : Fin 7 → ℝ) : ℝ := y 1 + y 2 + y 3

/-- The parameters of the star at `a₃`. -/
def sB (y : Fin 7 → ℝ) : ℝ := y 4 + y 5 + y 6

/-- The coefficient of the square of the distance of the second point from the origin. -/
noncomputable def cC (y : Fin 7 → ℝ) : ℝ := y 0 + y 1 * y 3 / sA y + y 4 * y 6 / sB y

/-- The coefficient of the square of the distance of the two points. -/
noncomputable def cR (y : Fin 7 → ℝ) : ℝ := y 2 * y 3 / sA y + y 5 * y 6 / sB y

/-- The coefficient of the square of the distance of the first point from the origin. -/
noncomputable def cP (y : Fin 7 → ℝ) : ℝ := y 1 * y 2 / sA y + y 4 * y 5 / sB y

/-- The same coefficient after the integration over the second point. -/
noncomputable def cK (y : Fin 7 → ℝ) : ℝ := cP y + cC y * cR y / (cC y + cR y)

section Pos

variable {y : Fin 7 → ℝ} (hy : y ∈ orth (Fin 7))
include hy

theorem sA_pos : 0 < sA y := by
  have h := mem_orth.1 hy
  have := h 1; have := h 2; have := h 3
  unfold sA
  positivity

theorem sB_pos : 0 < sB y := by
  have h := mem_orth.1 hy
  have := h 4; have := h 5; have := h 6
  unfold sB
  positivity

theorem cC_pos : 0 < cC y := by
  have h := mem_orth.1 hy
  have := h 0; have := h 1; have := h 3; have := h 4; have := h 6
  have := sA_pos hy; have := sB_pos hy
  unfold cC
  positivity

theorem cR_pos : 0 < cR y := by
  have h := mem_orth.1 hy
  have := h 2; have := h 3; have := h 5; have := h 6
  have := sA_pos hy; have := sB_pos hy
  unfold cR
  positivity

theorem cP_pos : 0 < cP y := by
  have h := mem_orth.1 hy
  have := h 1; have := h 2; have := h 4; have := h 5
  have := sA_pos hy; have := sB_pos hy
  unfold cP
  positivity

theorem cK_pos : 0 < cK y := by
  have := cC_pos hy; have := cR_pos hy; have := cP_pos hy
  unfold cK
  positivity

/-- **The determinant** after the integration over two spokes with their neighbours. -/
theorem detZ_cons (a : ℝ) :
    detZ (Fin.cons a y) = sA y * sB y * (cC y + cR y) * (a + cK y) := by
  have h1 := (sA_pos hy).ne'
  have h2 := (sB_pos hy).ne'
  have h3 := (add_pos (cC_pos hy) (cR_pos hy)).ne'
  have h4 : sA y * sB y * (cC y + cR y) * (a + cK y) =
      sA y * sB y * ((a + cP y) * (cC y + cR y) + cC y * cR y) := by
    unfold cK
    field_simp
    ring
  rw [h4]
  have h5 : detZ (Fin.cons a y) = wheelDet a (y 1) (y 0) (y 4) (y 2) (y 3) (y 6) (y 5) := rfl
  rw [h5]
  unfold cC cR cP
  unfold sA at h1 ⊢
  unfold sB at h2 ⊢
  unfold wheelDet
  field_simp
  ring

theorem cK_smul {c : ℝ} (hc : 0 < c) : cK (fun i => c * y i) = c * cK y := by
  have h1 := (sA_pos hy).ne'
  have h2 := (sB_pos hy).ne'
  have h3 := (add_pos (cC_pos hy) (cR_pos hy)).ne'
  have e1 : sA (fun i => c * y i) = c * sA y := by unfold sA; ring
  have e2 : sB (fun i => c * y i) = c * sB y := by unfold sB; ring
  have e3 : cC (fun i => c * y i) = c * cC y := by
    unfold cC; rw [e1, e2]; field_simp
  have e4 : cR (fun i => c * y i) = c * cR y := by
    unfold cR; rw [e1, e2]; field_simp
  have e5 : cP (fun i => c * y i) = c * cP y := by
    unfold cP; rw [e1, e2]; field_simp
  unfold cK
  rw [e3, e4, e5, ← mul_add]
  field_simp

end Pos

theorem measurable_sA : Measurable sA := by unfold sA; fun_prop
theorem measurable_sB : Measurable sB := by unfold sB; fun_prop
theorem measurable_cC : Measurable cC := by
  have := measurable_sA; have := measurable_sB
  unfold cC; fun_prop
theorem measurable_cR : Measurable cR := by
  have := measurable_sA; have := measurable_sB
  unfold cR; fun_prop
theorem measurable_cP : Measurable cP := by
  have := measurable_sA; have := measurable_sB
  unfold cP; fun_prop
theorem measurable_cK : Measurable cK := by
  have := measurable_cC; have := measurable_cR; have := measurable_cP
  unfold cK; fun_prop

/-! ### The mass -/

/-- The rotation of the wheel in the eight variables. -/
def rot : Fin 8 ≃ Fin 8 :=
  ⟨![2, 5, 1, 4, 7, 0, 3, 6], ![5, 2, 0, 6, 3, 1, 7, 4], by decide, by decide⟩

/-- The homogeneous factor. -/
noncomputable def detSq (z : Fin 8 → ℝ) : ENNReal := ENNReal.ofReal ((detZ z ^ 2)⁻¹)

theorem measurable_detSq : Measurable detSq := by
  have := measurable_detZ
  unfold detSq
  fun_prop

/-- The sum of the spokes. -/
def spokes (z : Fin 8 → ℝ) : ℝ := z 0 + z 1 + z 2 + z 5

theorem spokes_rot (z : Fin 8 → ℝ) : spokes (z ∘ rot) = spokes z := by
  change z 2 + z 5 + z 1 + z 0 = z 0 + z 1 + z 2 + z 5
  ring

theorem detSq_rot (z : Fin 8 → ℝ) : detSq (z ∘ rot) = detSq z := by
  have h : detZ (z ∘ rot) = detZ z := by
    change wheelDet (z 2) (z 1) (z 5) (z 0) (z 4) (z 7) (z 6) (z 3) = _
    exact wheelDet_rot ..
  rw [detSq, h, detSq]

/-- All four spokes give the same. -/
theorem lintegral_spoke (t : ℝ) (i : Fin 8) :
    ∫⁻ z in orth (Fin 8), ENNReal.ofReal (z (rot i) * Real.exp (-(t * spokes z))) * detSq z =
      ∫⁻ z in orth (Fin 8), ENNReal.ofReal (z i * Real.exp (-(t * spokes z))) * detSq z := by
  rw [← lintegral_orth_perm rot fun z =>
    ENNReal.ofReal (z i * Real.exp (-(t * spokes z))) * detSq z]
  refine lintegral_congr fun z => ?_
  rw [spokes_rot, detSq_rot]
  rfl

/-- **The mass is removed**: one spoke with its parameter and the mass square `t`. -/
theorem lintegral_mass {t : ℝ} (ht : 0 < t) :
    ∫⁻ z in orth (Fin 8), ENNReal.ofReal (z 0 * Real.exp (-(t * spokes z))) * detSq z =
      ENNReal.ofReal (1 / (4 * t)) * ∫⁻ z in orth (Fin 8),
        ENNReal.ofReal (cK (Fin.tail z) * Real.exp (-cK (Fin.tail z))) * detSq z := by
  have hm := measurable_detSq
  have hK := measurable_cK
  have hs : Measurable spokes := by unfold spokes; fun_prop
  have htl : Measurable (Fin.tail : (Fin 8 → ℝ) → Fin 7 → ℝ) :=
    .of_eval fun i => measurable_pi_apply i.succ
  have htail (z : Fin 8 → ℝ) (hz : z ∈ orth (Fin 8)) : Fin.tail z ∈ orth (Fin 7) :=
    mem_orth.2 fun i => mem_orth.1 hz i.succ
  set J : Fin 8 → ENNReal := fun i =>
    ∫⁻ z in orth (Fin 8), ENNReal.ofReal (z i * Real.exp (-(t * spokes z))) * detSq z with hJ
  have h2 : J 2 = J 0 := lintegral_spoke t 0
  have h1 : J 1 = J 2 := lintegral_spoke t 2
  have h5 : J 5 = J 1 := lintegral_spoke t 1
  have hsum : ∫⁻ z in orth (Fin 8), ENNReal.ofReal (spokes z * Real.exp (-(t * spokes z))) *
      detSq z = 4 * J 0 := by
    have e : ∀ z ∈ orth (Fin 8), ENNReal.ofReal (spokes z * Real.exp (-(t * spokes z))) * detSq z =
        ENNReal.ofReal (z 0 * Real.exp (-(t * spokes z))) * detSq z +
        ENNReal.ofReal (z 1 * Real.exp (-(t * spokes z))) * detSq z +
        ENNReal.ofReal (z 2 * Real.exp (-(t * spokes z))) * detSq z +
        ENNReal.ofReal (z 5 * Real.exp (-(t * spokes z))) * detSq z := by
      intro z hz
      have h := mem_orth.1 hz
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h5 := h 5
      rw [← add_mul, ← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      unfold spokes
      ring
    rw [setLIntegral_congr_fun measurableSet_orth e, lintegral_add_right _ (by fun_prop),
      lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop)]
    change J 0 + J 1 + J 2 + J 5 = _
    rw [h5, h1, h2]
    ring
  have hcone := lintegral_cone (n := 8) (F := detSq) (l := spokes)
    (m := fun z => cK (Fin.tail z)) hm hs (hK.comp htl) (fun z hz => by
      have h := mem_orth.1 hz
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h5 := h 5
      unfold spokes; positivity) (fun z hz => cK_pos (htail z hz)) (fun c hc z hz => by
      have e : detZ (fun i => c * z i) = c ^ 4 * detZ z := by unfold detZ wheelDet; ring
      rw [detSq, detSq, e, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp) (fun c _ z _ => by unfold spokes; ring)
      (fun c hc z hz => cK_smul (htail z hz) hc) ht
  rw [hsum] at hcone
  have h4 : (4 : ENNReal) = ENNReal.ofReal 4 := by norm_num
  have e1 : J 0 = ENNReal.ofReal (1 / 4) * (4 * J 0) := by
    rw [h4, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  change J 0 = _
  rw [e1, hcone, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  congr 2
  field_simp

/-! ### The two points -/

/-- The integral over the spoke without the mass. -/
theorem lintegral_first :
    ∫⁻ z in orth (Fin 8), ENNReal.ofReal (cK (Fin.tail z) * Real.exp (-cK (Fin.tail z))) *
      detSq z = ∫⁻ y in orth (Fin 7), ENNReal.ofReal (Real.exp (-cP y) / (sA y * sB y) ^ 2) *
        ENNReal.ofReal (Real.exp (-(cC y * cR y / (cC y + cR y))) / (cC y + cR y) ^ 2) := by
  have hm := measurable_detSq
  have hK := measurable_cK
  have htl : Measurable (Fin.tail : (Fin 8 → ℝ) → Fin 7 → ℝ) :=
    .of_eval fun i => measurable_pi_apply i.succ
  have hcons : Measurable fun p : ℝ × (Fin 7 → ℝ) => (Fin.cons p.1 p.2 : Fin 8 → ℝ) :=
    .of_eval fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact measurable_fst
      · exact (measurable_pi_apply j).comp measurable_snd
  have hK' := hK.comp htl
  have hf : Measurable fun z : Fin 8 → ℝ =>
      ENNReal.ofReal (cK (Fin.tail z) * Real.exp (-cK (Fin.tail z))) * detSq z := by
    simp only [Function.comp_def] at hK'
    fun_prop
  rw [lintegral_orth_succ hf]
  refine (lintegral_lintegral_swap (f := fun (a : ℝ) (y : Fin 7 → ℝ) =>
    ENNReal.ofReal (cK (Fin.tail (Fin.cons a y : Fin 8 → ℝ)) *
      Real.exp (-cK (Fin.tail (Fin.cons a y : Fin 8 → ℝ)))) * detSq (Fin.cons a y))
        (hf.comp hcons).aemeasurable).trans ?_
  refine setLIntegral_congr_fun measurableSet_orth fun y hy => ?_
  have h1 := sA_pos hy
  have h2 := sB_pos hy
  have h3 := cC_pos hy
  have h4 := cR_pos hy
  have h5 := cK_pos hy
  have e (a : ℝ) : ENNReal.ofReal (cK (Fin.tail (Fin.cons a y : Fin 8 → ℝ)) *
      Real.exp (-cK (Fin.tail (Fin.cons a y : Fin 8 → ℝ)))) * detSq (Fin.cons a y) =
        ENNReal.ofReal (cK y * Real.exp (-cK y) / (sA y * sB y * (cC y + cR y)) ^ 2) *
          ENNReal.ofReal (((a + cK y) ^ 2)⁻¹) := by
    rw [Fin.tail_cons, detSq, detZ_cons hy, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, mul_inv]
    ring
  simp only [e]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_inv_sq_Ioi h5,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e2 : Real.exp (-cK y) = Real.exp (-cP y) *
      Real.exp (-(cC y * cR y / (cC y + cR y))) := by
    rw [← Real.exp_add]
    congr 1
    unfold cK
    ring
  rw [e2]
  field_simp

/-- The integrand of one star. -/
noncomputable def star (ρ Q a b c : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-((a * b + a * c * ρ + b * c * Q) / (a + b + c))) / (a + b + c) ^ 2)

/-- Three variables of a product. -/
theorem lintegral_three {n : ℕ} {s : ℝ → ℝ → ℝ → ENNReal} {f : (Fin n → ℝ) → ENNReal}
    (hs : Measurable fun p : ℝ × ℝ × ℝ => s p.1 p.2.1 p.2.2) (hf : Measurable f) :
    ∫⁻ y in orth (Fin (n + 3)), s (y 0) (y 1) (y 2) * f (fun i => y i.succ.succ.succ) =
      (∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), s a b c) *
        ∫⁻ y in orth (Fin n), f y := by
  have h1 (a b : ℝ) : Measurable fun c => s a b c :=
    hs.comp (f := fun c : ℝ => (a, b, c)) (by fun_prop)
  have h2 (a : ℝ) : Measurable fun p : ℝ × ℝ => s a p.1 p.2 :=
    hs.comp (f := fun p : ℝ × ℝ => (a, p.1, p.2)) (by fun_prop)
  have g3 : Measurable fun y : Fin (n + 3) → ℝ => s (y 0) (y 1) (y 2) *
      f (fun i => y i.succ.succ.succ) :=
    (hs.comp (f := fun y : Fin (n + 3) → ℝ => (y 0, y 1, y 2)) (by fun_prop)).mul
      (hf.comp (.of_eval fun i => measurable_pi_apply _))
  have g2 (a : ℝ) : Measurable fun y : Fin (n + 2) → ℝ => s a (y 0) (y 1) *
      f (fun i => y i.succ.succ) :=
    (hs.comp (f := fun y : Fin (n + 2) → ℝ => (a, y 0, y 1)) (by fun_prop)).mul
      (hf.comp (.of_eval fun i => measurable_pi_apply _))
  have g1 (a b : ℝ) : Measurable fun y : Fin (n + 1) → ℝ => s a b (y 0) *
      f (fun i => y i.succ) :=
    (hs.comp (f := fun y : Fin (n + 1) → ℝ => (a, b, y 0)) (by fun_prop)).mul
      (hf.comp (.of_eval fun i => measurable_pi_apply _))
  have e1 (a b : ℝ) : ∫⁻ y in orth (Fin (n + 1)), s a b (y 0) * f (fun i => y i.succ) =
      (∫⁻ c in Ioi (0 : ℝ), s a b c) * ∫⁻ y in orth (Fin n), f y := by
    rw [lintegral_orth_succ (g1 a b), ← lintegral_mul_const _ (h1 a b)]
    refine lintegral_congr fun c => ?_
    change ∫⁻ y in orth (Fin n), s a b c * f y = _
    rw [lintegral_const_mul _ hf]
  have e2 (a : ℝ) : ∫⁻ y in orth (Fin (n + 2)), s a (y 0) (y 1) * f (fun i => y i.succ.succ) =
      (∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), s a b c) * ∫⁻ y in orth (Fin n), f y := by
    rw [lintegral_orth_succ (g2 a), ← lintegral_mul_const _ (h2 a).lintegral_prod_right']
    exact lintegral_congr fun b => e1 a b
  have h3 : Measurable fun a => ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), s a b c := by
    have h4 : Measurable fun p : ℝ × ℝ => ∫⁻ c in Ioi (0 : ℝ), s p.1 p.2 c :=
      Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => s q.1.1 q.1.2 q.2)
        (hs.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) (by fun_prop))
    exact h4.lintegral_prod_right'
  rw [lintegral_orth_succ g3, ← lintegral_mul_const _ h3]
  exact lintegral_congr fun a => e2 a

/-- The integral over the seven parameters, for fixed points. -/
theorem lintegral_seven {ρ Q : ℝ} (hρ : 0 < ρ) (hQ : 0 < Q) :
    ∫⁻ y in orth (Fin 7), ENNReal.ofReal (Real.exp (-(ρ * y 0))) *
      (star ρ Q (y 1) (y 2) (y 3) * star ρ Q (y 4) (y 5) (y 6)) =
        ENNReal.ofReal (1 / ρ) * tri ρ Q ^ 2 := by
  have h1 : ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), star ρ Q a b c =
      tri ρ Q := lintegral_star hρ hQ
  have hst : Measurable fun p : ℝ × ℝ × ℝ => star ρ Q p.1 p.2.1 p.2.2 := by
    unfold star
    fun_prop
  have hs3 : Measurable fun y : Fin 3 → ℝ => star ρ Q (y 0) (y 1) (y 2) :=
    hst.comp (f := fun y : Fin 3 → ℝ => (y 0, y 1, y 2)) (by fun_prop)
  have hs6 : Measurable fun y : Fin 6 → ℝ =>
      star ρ Q (y 0) (y 1) (y 2) * star ρ Q (y 3) (y 4) (y 5) :=
    (hst.comp (f := fun y : Fin 6 → ℝ => (y 0, y 1, y 2)) (by fun_prop)).mul
      (hst.comp (f := fun y : Fin 6 → ℝ => (y 3, y 4, y 5)) (by fun_prop))
  have h3 : ∫⁻ y in orth (Fin 3), star ρ Q (y 0) (y 1) (y 2) = tri ρ Q := by
    have h := lintegral_three (n := 0) (f := fun _ => 1) hst measurable_const
    rw [lintegral_orth_zero, mul_one, h1] at h
    simpa using h
  have h6 : ∫⁻ y in orth (Fin 6), star ρ Q (y 0) (y 1) (y 2) * star ρ Q (y 3) (y 4) (y 5) =
      tri ρ Q * tri ρ Q := by
    have h := lintegral_three (n := 3) hst hs3
    rw [h1, h3] at h
    exact h
  have hm : Measurable fun y : Fin 7 → ℝ => ENNReal.ofReal (Real.exp (-(ρ * y 0))) *
      (star ρ Q (y 1) (y 2) (y 3) * star ρ Q (y 4) (y 5) (y 6)) :=
    Measurable.mul (by fun_prop) (hs6.comp (g := fun y : Fin 6 → ℝ =>
      star ρ Q (y 0) (y 1) (y 2) * star ρ Q (y 3) (y 4) (y 5)) (f := fun y : Fin 7 → ℝ =>
        fun i : Fin 6 => y i.succ) (.of_eval fun i => measurable_pi_apply _))
  rw [lintegral_orth_succ hm, sq, ← h6, ← lintegral_exp_Ioi hρ, ← lintegral_mul_const _
    (by fun_prop)]
  refine lintegral_congr fun a => ?_
  change ∫⁻ y in orth (Fin 6), ENNReal.ofReal (Real.exp (-(ρ * a))) *
    (star ρ Q (y 0) (y 1) (y 2) * star ρ Q (y 3) (y 4) (y 5)) = _
  rw [lintegral_const_mul _ hs6]

/-- The exponents of the two stars and of the second spoke. -/
theorem star_mul_star {y : Fin 7 → ℝ} (hy : y ∈ orth (Fin 7)) {k ρ Q : ℝ} (hk : 0 ≤ k) :
    ENNReal.ofReal (Real.exp (-cP y) / (sA y * sB y) ^ 2) *
      ENNReal.ofReal (k * Real.exp (-(cC y * ρ) - cR y * Q)) =
    ENNReal.ofReal k * (ENNReal.ofReal (Real.exp (-(ρ * y 0))) *
      (star ρ Q (y 1) (y 2) (y 3) * star ρ Q (y 4) (y 5) (y 6))) := by
  have h1 := sA_pos hy
  have h2 := sB_pos hy
  have e1 : y 1 + y 2 + y 3 = sA y := rfl
  have e2 : y 4 + y 5 + y 6 = sB y := rfl
  unfold star
  rw [e1, e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e3 : Real.exp (-cP y) * Real.exp (-(cC y * ρ) - cR y * Q) = Real.exp (-(ρ * y 0)) *
      (Real.exp (-((y 1 * y 2 + y 1 * y 3 * ρ + y 2 * y 3 * Q) / sA y)) *
        Real.exp (-((y 4 * y 5 + y 4 * y 6 * ρ + y 5 * y 6 * Q) / sB y))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold cP cC cR
    field_simp
    ring
  calc _ = k * (Real.exp (-cP y) * Real.exp (-(cC y * ρ) - cR y * Q)) / (sA y * sB y) ^ 2 := by
        ring
    _ = _ := by
        rw [e3]
        field_simp

/-- **The wheel** with the mass square `t` of the spokes, one of them with its parameter. -/
theorem lintegral_wheel {t : ℝ} (ht : 0 < t) :
    ∫⁻ z in orth (Fin 8), ENNReal.ofReal (z 0 * Real.exp (-(t * spokes z))) * detSq z =
      ENNReal.ofReal (1 / (4 * t)) * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo 0 Real.pi,
        ENNReal.ofReal (4 / Real.pi * r * Real.sin θ ^ 2) *
          tri (r ^ 2) (1 - 2 * r * Real.cos θ + r ^ 2) ^ 2 := by
  have mA := measurable_sA
  have mB := measurable_sB
  have mC := measurable_cC
  have mR := measurable_cR
  have mP := measurable_cP
  rw [lintegral_mass ht, lintegral_first]
  congr 1
  let G : (Fin 7 → ℝ) → ℝ → ℝ → ENNReal := fun y r θ =>
    ENNReal.ofReal (Real.exp (-cP y) / (sA y * sB y) ^ 2) *
      ENNReal.ofReal (4 / Real.pi * r ^ 3 * Real.sin θ ^ 2 *
        Real.exp (-(cC y * r ^ 2) - cR y * (1 - 2 * r * Real.cos θ + r ^ 2)))
  have h1 : ∀ y ∈ orth (Fin 7), ENNReal.ofReal (Real.exp (-cP y) / (sA y * sB y) ^ 2) *
      ENNReal.ofReal (Real.exp (-(cC y * cR y / (cC y + cR y))) / (cC y + cR y) ^ 2) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo 0 Real.pi, G y r θ := by
    intro y hy
    rw [← lintegral_gauss (cC_pos hy) (cR_pos hy),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun r => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  rw [setLIntegral_congr_fun measurableSet_orth h1]
  have m3 : Measurable fun q : ((Fin 7 → ℝ) × ℝ) × ℝ => G q.1.1 q.1.2 q.2 := by
    unfold G
    fun_prop
  refine (lintegral_lintegral_swap (f := fun y r => ∫⁻ θ in Ioo 0 Real.pi, G y r θ)
    (Measurable.lintegral_prod_right' (ν := volume.restrict (Ioo 0 Real.pi))
      m3).aemeasurable).trans ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  refine (lintegral_lintegral_swap (f := fun y θ => G y r θ) (Measurable.aemeasurable (m3.comp
    (f := fun p : (Fin 7 → ℝ) × ℝ => ((p.1, r), p.2)) (by fun_prop)))).trans ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hθ : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hp := Real.pi_pos
  have hQ : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (r - Real.cos θ), pow_pos hθ 2]
  have hk : 0 ≤ 4 / Real.pi * r ^ 3 * Real.sin θ ^ 2 := by positivity
  refine (setLIntegral_congr_fun measurableSet_orth fun y hy => star_mul_star hy hk).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_seven (pow_pos hr 2) hQ,
    ← mul_assoc, ← ENNReal.ofReal_mul hk]
  congr 2
  field_simp

end QED.FourLoop.LoopD.Wheel

end
