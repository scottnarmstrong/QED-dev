/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemLoop

/-!
# Integrable majorants of the twelve loop integrands

For every `i` the function `(1 - t²)^(-1/2) momentumWeight_i |loopInt_i|` has an integrable majorant
on `domain ×ˢ feynTri`; the momentum weight is `1` for the first four loop integrands and
`Q₁² + Q₂²` for the other eight (`exists_loop_majorant`).
-/

@[expose] public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-- `1` for the kernels of degree `-6`, `Q₁² + Q₂²` for the kernels of degree `-4`. -/
noncomputable def momentumWeight (Q₁ Q₂ : ℝ) : Fin 12 → ℝ :=
  let M := Q₁ ^ 2 + Q₂ ^ 2
  ![1, 1, 1, 1, M, M, M, M, M, M, M, M]

/-- `F` has an integrable majorant with the angular weight. -/
def HasMajorant (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ G : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ, IntegrableOn G (domain ×ˢ feynTri) ∧
    ∀ q ∈ domain ×ˢ feynTri, (√(1 - q.1.2.2 ^ 2))⁻¹ * F q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 ≤ G q

/-- The conditions on the coefficients of a basic majorant. -/
def Admissible (n a b : ℝ × ℝ → ℝ) (C : ℝ) : Prop :=
  (Measurable n ∧ Measurable a ∧ Measurable b) ∧ 0 ≤ C ∧
    ∀ x y : ℝ, 0 < x → 0 < y → 0 < 1 - x - y → 0 ≤ n (x, y) ∧ 0 < a (x, y) ∧ 0 < b (x, y) ∧
      (n (x, y) ^ 2 * (x * y) ≤ C ^ 2 * (a (x, y) * b (x, y)) ∨
        n (x, y) ^ 2 * (x * (1 - x - y)) ≤ C ^ 2 * (a (x, y) * b (x, y)) ∨
        n (x, y) ^ 2 * (y * (1 - x - y)) ≤ C ^ 2 * (a (x, y) * b (x, y)))

theorem Admissible.integrableOn {V : ℝ → ℝ → ℝ} (hV : IsForm V) {n a b : ℝ × ℝ → ℝ} {C : ℝ}
    (h : Admissible n a b C) : IntegrableOn (coreMaj V n a b) (domain ×ˢ feynTri) := by
  obtain ⟨⟨hn, ha, hb⟩, hC, h⟩ := h
  have h' := fun p (hp : p ∈ feynTri) =>
    h p.1 p.2 hp.1 hp.2.1 (by have := hp.2.2; linarith)
  exact integrableOn_core hV hn ha hb (fun p hp => (h' p hp).1) (fun p hp => (h' p hp).2.1)
    (fun p hp => (h' p hp).2.2.1) (C := C) fun p hp =>
      le_triWeight hp hC (h' p hp).2.1.le (h' p hp).2.2.1.le (h' p hp).2.2.2

theorem hasMajorant_of_le {V V' : ℝ → ℝ → ℝ} (hV : IsForm V) (hV' : IsForm V')
    {n a b n' a' b' : ℝ × ℝ → ℝ} {C C' : ℝ} (h : Admissible n a b C) (h' : Admissible n' a' b' C')
    {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ Q₁ Q₂ t x y : ℝ, 0 < Q₁ → 0 < Q₂ → -1 < t → t < 1 → 0 < x → 0 < y → 0 < 1 - x - y →
      F Q₁ Q₂ t x y ≤
        n (x, y) * ((1 + a (x, y) * Q₁ ^ 2)⁻¹ * (1 + b (x, y) * V Q₁ Q₂ ^ 2)⁻¹) +
        n' (x, y) * ((1 + a' (x, y) * Q₁ ^ 2)⁻¹ * (1 + b' (x, y) * V' Q₁ Q₂ ^ 2)⁻¹)) :
    HasMajorant F := by
  refine ⟨fun q => coreMaj V n a b q + coreMaj V' n' a' b' q,
    (h.integrableOn hV).add (h'.integrableOn hV'), ?_⟩
  rintro ⟨⟨Q₁, Q₂, t⟩, x, y⟩ ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
  have := hF Q₁ Q₂ t x y h1 h2 h3.1 h3.2 h4 h5 (by simp only at h6; linarith)
  unfold coreMaj
  simp only
  rw [← mul_add]
  gcongr

/-- The coefficients of the basic majorants are at least `x y (1 - x - y)`. -/
def Floor (a : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → 0 < 1 - x - y → x * y * (1 - x - y) ≤ a (x, y)

/-- `F` is bounded by two basic majorants whose coefficients are not too small. This is what the
bounds of the loop integrands give; it implies `HasMajorant`, also with a weight that grows slowly
in the momenta. -/
def HasCore (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (V V' : ℝ → ℝ → ℝ) (n a b n' a' b' : ℝ × ℝ → ℝ) (C C' : ℝ),
    (IsForm V ∧ IsForm V') ∧ (Admissible n a b C ∧ Admissible n' a' b' C') ∧
    ((Floor a ∧ Floor b) ∧ Floor a' ∧ Floor b') ∧
    ∀ Q₁ Q₂ t x y : ℝ, 0 < Q₁ → 0 < Q₂ → -1 < t → t < 1 → 0 < x → 0 < y → 0 < 1 - x - y →
      F Q₁ Q₂ t x y ≤
        n (x, y) * ((1 + a (x, y) * Q₁ ^ 2)⁻¹ * (1 + b (x, y) * V Q₁ Q₂ ^ 2)⁻¹) +
        n' (x, y) * ((1 + a' (x, y) * Q₁ ^ 2)⁻¹ * (1 + b' (x, y) * V' Q₁ Q₂ ^ 2)⁻¹)

theorem HasCore.hasMajorant {F F' : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (h : HasCore F)
    (hF : ∀ Q₁ Q₂ t x y : ℝ, 0 < Q₁ → 0 < Q₂ → -1 < t → 0 < x → 0 < y → 0 < 1 - x - y →
      F' Q₁ Q₂ t x y ≤ F Q₁ Q₂ t x y) : HasMajorant F' := by
  obtain ⟨V, V', n, a, b, n', a', b', C, C', ⟨hV, hV'⟩, ⟨h1, h2⟩, -, h⟩ := h
  exact hasMajorant_of_le hV hV' h1 h2 fun Q₁ Q₂ t x y a1 a2 a3 a4 a5 a6 a7 =>
    (hF Q₁ Q₂ t x y a1 a2 a3 a5 a6 a7).trans (h Q₁ Q₂ t x y a1 a2 a3 a4 a5 a6 a7)

theorem hasCore_of_le {V V' : ℝ → ℝ → ℝ} (hV : IsForm V) (hV' : IsForm V')
    {n a b n' a' b' : ℝ × ℝ → ℝ} {C C' : ℝ} (h : Admissible n a b C) (h' : Admissible n' a' b' C')
    {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hf : (Floor a ∧ Floor b) ∧ Floor a' ∧ Floor b')
    (hF : ∀ Q₁ Q₂ t x y : ℝ, 0 < Q₁ → 0 < Q₂ → -1 < t → t < 1 → 0 < x → 0 < y → 0 < 1 - x - y →
      F Q₁ Q₂ t x y ≤
        n (x, y) * ((1 + a (x, y) * Q₁ ^ 2)⁻¹ * (1 + b (x, y) * V Q₁ Q₂ ^ 2)⁻¹) +
        n' (x, y) * ((1 + a' (x, y) * Q₁ ^ 2)⁻¹ * (1 + b' (x, y) * V' Q₁ Q₂ ^ 2)⁻¹)) :
    HasCore F :=
  ⟨V, V', n, a, b, n', a', b', C, C', ⟨hV, hV'⟩, ⟨h, h'⟩, hf, hF⟩

theorem floor_xy : Floor fun p => p.1 * p.2 := fun x y hx hy _ => by
  have := mul_pos (mul_pos hx hy) hx
  have := mul_pos (mul_pos hx hy) hy
  simp only
  linarith

theorem floor_xz : Floor fun p => p.1 * (1 - p.1 - p.2) := fun x y hx hy hz => by
  have := mul_pos (mul_pos hx hz) (by linarith : 0 < 1 - y)
  simp only
  linarith

theorem floor_yz : Floor fun p => p.2 * (1 - p.1 - p.2) := fun x y hx hy hz => by
  have := mul_pos (mul_pos hy hz) (by linarith : 0 < 1 - x)
  simp only
  linarith

theorem floor_xx : Floor fun p => p.1 * (1 - p.1) := fun x y hx hy hz => by
  have h1 := floor_xy x y hx hy hz
  have h2 := mul_pos hx hz
  simp only at h1 ⊢
  linarith

theorem floor_yy : Floor fun p => p.2 * (1 - p.2) := fun x y hx hy hz => by
  have h1 := floor_xy x y hx hy hz
  have h2 := mul_pos hy hz
  simp only at h1 ⊢
  linarith

theorem floor_one : Floor fun _ => 1 := fun x y hx hy hz => by
  have h1 := floor_xy x y hx hy hz
  have h2 := mul_pos hx (by linarith : 0 < 1 - y)
  simp only at h1 ⊢
  linarith

theorem sq_sub_le_thirdSq {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : -1 < t) :
    (Q₁ - Q₂) ^ 2 ≤ thirdSq Q₁ Q₂ t := by
  unfold thirdSq
  nlinarith [mul_pos (mul_pos h1 h2) (by linarith : 0 < 1 + t)]

theorem isForm_snd : IsForm fun _ Q₂ => Q₂ := Or.inl rfl
theorem isForm_sub : IsForm fun Q₁ Q₂ => Q₁ - Q₂ := Or.inr rfl

theorem sum_sq_le_third (Q₁ Q₂ : ℝ) : Q₁ ^ 2 + Q₂ ^ 2 ≤ 3 * (Q₁ ^ 2 + (Q₁ - Q₂) ^ 2) := by
  nlinarith [sq_nonneg (2 * Q₁ - Q₂ ), sq_nonneg (Q₁ - Q₂), sq_nonneg (Q₁ - 2 * (Q₁ - Q₂))]

/-! ### The positive bounds of the loop integrands -/

/-- The bound of `loopP`. -/
noncomputable def boundP (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  16 * (x * (1 - x - y)) * (denA s₁ s₃ s₂ x y ^ 2)⁻¹ +
    16 * (x * y) * (denA s₁ s₃ s₂ x y * denB s₃ s₂ x y)⁻¹

/-- The bound of `loopQ`. -/
noncomputable def boundQ (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  64 * ((x + y) * (1 - x - y)) * (denA s₃ s₁ s₂ x y ^ 2)⁻¹ +
    32 * (x * y) * (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y)⁻¹

/-- The bound of `loopR`. -/
noncomputable def boundR (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  64 * (x * y ^ 2 * (1 - x - y)) * (denA s₁ s₃ s₂ x y ^ 3)⁻¹

/-- The bound of `loopS`. -/
noncomputable def boundS (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  32 * (x ^ 2 * y ^ 2) * (denA s₃ s₁ s₂ x y ^ 2 * denB s₁ s₂ x y)⁻¹

/-- The bound of `loopT`. -/
noncomputable def boundT (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  64 * (x * y * (1 - x - y) * (y * (x + (1 - x - y)) + x * (1 - x - y))) *
    (denA s₁ s₃ s₂ x y ^ 3)⁻¹

/-- The bound of `loopU`. -/
noncomputable def boundU (s₁ s₂ s₃ x y : ℝ) : ℝ :=
  16 * (x * y * (1 - x - y)) * ((denA s₃ s₁ s₂ x y ^ 2 * denB s₁ s₂ x y)⁻¹ +
    (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y ^ 2)⁻¹)

/-- The bounds of the twelve loop integrands. -/
noncomputable def loopBound (s₁ s₂ s₃ x y : ℝ) : Fin 12 → ℝ :=
  ![boundP s₁ s₂ s₃ x y, boundP s₁ s₃ s₂ x y, boundQ s₁ s₂ s₃ x y, boundQ s₁ s₃ s₂ x y,
    boundR s₁ s₂ s₃ x y, boundR s₃ s₁ s₂ x y, boundR s₁ s₃ s₂ x y, boundS s₃ s₂ s₁ x y,
    boundS s₁ s₂ s₃ x y, boundT s₁ s₂ s₃ x y, boundU s₁ s₃ s₂ x y, boundU s₁ s₂ s₃ x y]

theorem abs_loopInt_le_loopBound {s₁ s₂ s₃ x y : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ 1 - x - y) (i : Fin 12) :
    |loopInt s₁ s₂ s₃ x y i| ≤ loopBound s₁ s₂ s₃ x y i := by
  fin_cases i
  · exact abs_loopP_le h1 h2 h3 hx hy hz
  · exact abs_loopP_le h1 h3 h2 hx hy hz
  · exact abs_loopQ_le h1 h2 h3 hx hy hz
  · exact abs_loopQ_le h1 h3 h2 hx hy hz
  · exact abs_loopR_le h1 h2 h3 hx hy hz
  · exact abs_loopR_le h3 h1 h2 hx hy hz
  · exact abs_loopR_le h1 h3 h2 hx hy hz
  · exact abs_loopS_le h3 h2 h1 hx hy hz
  · exact abs_loopS_le h1 h2 h3 hx hy hz
  · exact abs_loopT_le h1 h2 h3 hx hy hz
  · exact (abs_neg _).trans_le (abs_loopU_le h1 h3 h2 hx hy hz)
  · exact abs_loopU_le h1 h2 h3 hx hy hz

/-! ### The first four loop integrands -/

section lists

variable {s₁ s₂ s₃ x y u v : ℝ}

theorem boundP_le_of_le (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) {R R' : ℝ} (hR : (denA s₁ s₃ s₂ x y ^ 2)⁻¹ ≤ R)
    (hR' : (denA s₁ s₃ s₂ x y * denB s₃ s₂ x y)⁻¹ ≤ R') :
    boundP s₁ s₂ s₃ x y ≤ 16 * (x * (1 - x - y)) * R + 16 * (x * y) * R' := by
  unfold boundP
  gcongr

theorem loopP_le_of_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) {R R' : ℝ} (hR : (denA s₁ s₃ s₂ x y ^ 2)⁻¹ ≤ R)
    (hR' : (denA s₁ s₃ s₂ x y * denB s₃ s₂ x y)⁻¹ ≤ R') :
    |loopP s₁ s₂ s₃ x y| ≤ 16 * (x * (1 - x - y)) * R + 16 * (x * y) * R' := by
  exact (abs_loopP_le h1 h2 h3 hx.le hy.le hz.le).trans
    (boundP_le_of_le hx hy hz hR hR')

theorem boundQ_le_of_le (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) {R R' : ℝ} (hR : (denA s₃ s₁ s₂ x y ^ 2)⁻¹ ≤ R)
    (hR' : (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y)⁻¹ ≤ R') :
    boundQ s₁ s₂ s₃ x y ≤ 64 * ((x + y) * (1 - x - y)) * R + 32 * (x * y) * R' := by
  unfold boundQ
  gcongr

theorem loopQ_le_of_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) {R R' : ℝ} (hR : (denA s₃ s₁ s₂ x y ^ 2)⁻¹ ≤ R)
    (hR' : (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y)⁻¹ ≤ R') :
    |loopQ s₁ s₂ s₃ x y| ≤ 64 * ((x + y) * (1 - x - y)) * R + 32 * (x * y) * R' := by
  exact (abs_loopQ_le h1 h2 h3 hx.le hy.le hz.le).trans
    (boundQ_le_of_le hx hy hz hR hR')

theorem admissible_P1 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (p.1 * (1 - p.1 - p.2))) (fun p => p.1 * p.2)
    (fun p => p.1 * (1 - p.1 - p.2)) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  refine ⟨by positivity, by positivity, by positivity, Or.inr (Or.inr ?_)⟩
  have : 0 ≤ (1 - (1 - x - y) ^ 2) * (x ^ 2 * y * (1 - x - y)) :=
    mul_nonneg (by nlinarith) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_P2 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (p.1 * p.2)) (fun p => p.1 * p.2)
    (fun p => p.2 * (1 - p.2)) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  have hy1 : 0 < 1 - y := by linarith
  refine ⟨by positivity, by positivity, by positivity, Or.inl ?_⟩
  have : 0 ≤ ((1 - y) - x * (x * y)) * (x * y ^ 2) :=
    mul_nonneg (by nlinarith [mul_pos hx hy]) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_P3 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (p.1 * p.2)) (fun p => p.1 * p.2)
    (fun p => p.1 * (1 - p.1)) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  have hx1 : 0 < 1 - x := by linarith
  refine ⟨by positivity, by positivity, by positivity, Or.inl ?_⟩
  have : 0 ≤ ((1 - x) - y * (x * y)) * (x ^ 2 * y) :=
    mul_nonneg (by nlinarith [mul_pos hx hy]) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_Q1 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * ((p.1 + p.2) * (1 - p.1 - p.2)))
    (fun p => p.1 * (1 - p.1 - p.2)) (fun p => p.2 * (1 - p.1 - p.2)) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  refine ⟨by positivity, by positivity, by positivity, Or.inl ?_⟩
  have : 0 ≤ (1 - (x + y) ^ 2) * (x * y * (1 - x - y) ^ 2) :=
    mul_nonneg (by nlinarith) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_Q2 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (p.1 * p.2))
    (fun p => p.1 * (1 - p.1 - p.2)) (fun p => p.2 * (1 - p.2)) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  have hy1 : 0 < 1 - y := by linarith
  refine ⟨by positivity, by positivity, by positivity, Or.inr (Or.inr ?_)⟩
  have : 0 ≤ ((1 - y) - y * (x * y)) * (x * y * (1 - x - y)) :=
    mul_nonneg (by nlinarith [mul_pos hx hy]) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

end lists

theorem hasCore_loop0 : HasCore fun Q₁ Q₂ t x y =>
    boundP (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y := by
  refine hasCore_of_le isForm_sub isForm_snd (admissible_P1 (K := 16) (by norm_num))
    (admissible_P2 (K := 16) (by norm_num))
    ⟨⟨floor_xy, floor_xz⟩, floor_xy, floor_yy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  refine boundP_le_of_le hx hy hz
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (mul_nonneg hy.le (by linarith)) (sq_nonneg _)
      (sq_nonneg _) ?_ ?_)
  · have a1 := mul_le_mul_of_nonneg_left hv (mul_pos hx hz).le
    have a2 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
    unfold denA
    linarith
  · have a1 : 0 ≤ thirdSq Q₁ Q₂ t * (x * (1 - x - y)) := by positivity
    have a2 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
    unfold denA
    linarith
  · have a1 : 0 ≤ thirdSq Q₁ Q₂ t * (x * (1 - x)) :=
      mul_nonneg h3 (mul_nonneg hx.le (by linarith))
    unfold denB
    linarith

theorem hasMajorant_loop0 : HasMajorant fun Q₁ Q₂ t x y =>
    |loopP (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y| :=
  hasCore_loop0.hasMajorant fun Q₁ Q₂ t x y h1 h2 ht hx hy hz => by
    have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
    exact abs_loopP_le (sq_nonneg _) (sq_nonneg _) h3 hx.le hy.le hz.le

theorem hasCore_loop1 : HasCore fun Q₁ Q₂ t x y =>
    boundP (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y := by
  refine hasCore_of_le isForm_snd isForm_snd (admissible_P1 (K := 16) (by norm_num))
    (admissible_P3 (K := 16) (by norm_num))
    ⟨⟨floor_xy, floor_xz⟩, floor_xy, floor_xx⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
  refine boundP_le_of_le hx hy hz
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (mul_nonneg hx.le (by linarith)) (sq_nonneg _)
      (sq_nonneg _) ?_ ?_)
  · have a2 : 0 ≤ thirdSq Q₁ Q₂ t * (y * (1 - x - y)) := by positivity
    unfold denA
    linarith
  · have a1 : 0 ≤ Q₂ ^ 2 * (x * (1 - x - y)) := by positivity
    have a2 : 0 ≤ thirdSq Q₁ Q₂ t * (y * (1 - x - y)) := by positivity
    unfold denA
    linarith
  · have a1 : 0 ≤ thirdSq Q₁ Q₂ t * (y * (1 - y)) :=
      mul_nonneg h3 (mul_nonneg hy.le (by linarith))
    unfold denB
    linarith

theorem hasMajorant_loop1 : HasMajorant fun Q₁ Q₂ t x y =>
    |loopP (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y| :=
  hasCore_loop1.hasMajorant fun Q₁ Q₂ t x y h1 h2 ht hx hy hz => by
    have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
    exact abs_loopP_le (sq_nonneg _) h3 (sq_nonneg _) hx.le hy.le hz.le

theorem hasCore_loop2 : HasCore fun Q₁ Q₂ t x y =>
    boundQ (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y := by
  refine hasCore_of_le isForm_snd isForm_snd (admissible_Q1 (K := 64) (by norm_num))
    (admissible_Q2 (K := 32) (by norm_num))
    ⟨⟨floor_xz, floor_yz⟩, floor_xz, floor_yy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
  have a2 : 0 ≤ thirdSq Q₁ Q₂ t * (x * y) := by positivity
  refine boundQ_le_of_le hx hy hz
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (mul_nonneg hy.le (by linarith)) (sq_nonneg _)
      (sq_nonneg _) ?_ ?_)
  · unfold denA
    linarith
  · have a1 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
    unfold denA
    linarith
  · have a1 : 0 ≤ Q₁ ^ 2 * (x * (1 - x)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hx.le (by linarith))
    unfold denB
    linarith

theorem hasMajorant_loop2 : HasMajorant fun Q₁ Q₂ t x y =>
    |loopQ (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y| :=
  hasCore_loop2.hasMajorant fun Q₁ Q₂ t x y h1 h2 ht hx hy hz => by
    have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
    exact abs_loopQ_le (sq_nonneg _) (sq_nonneg _) h3 hx.le hy.le hz.le

theorem hasCore_loop3 : HasCore fun Q₁ Q₂ t x y =>
    boundQ (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y := by
  refine hasCore_of_le isForm_sub isForm_sub (admissible_Q1 (K := 64) (by norm_num))
    (admissible_Q2 (K := 32) (by norm_num))
    ⟨⟨floor_xz, floor_yz⟩, floor_xz, floor_yy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  have a2 : 0 ≤ Q₂ ^ 2 * (x * y) := by positivity
  refine boundQ_le_of_le hx hy hz
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (mul_nonneg hy.le (by linarith)) (sq_nonneg _)
      (sq_nonneg _) ?_ ?_)
  · have a1 := mul_le_mul_of_nonneg_left hv (mul_pos hy hz).le
    unfold denA
    linarith
  · have a1 : 0 ≤ thirdSq Q₁ Q₂ t * (y * (1 - x - y)) := by positivity
    unfold denA
    linarith
  · have a0 := mul_le_mul_of_nonneg_left hv (mul_pos hy (by linarith : 0 < 1 - y)).le
    have a1 : 0 ≤ Q₁ ^ 2 * (x * (1 - x)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hx.le (by linarith))
    unfold denB
    linarith

theorem hasMajorant_loop3 : HasMajorant fun Q₁ Q₂ t x y =>
    |loopQ (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y| :=
  hasCore_loop3.hasMajorant fun Q₁ Q₂ t x y h1 h2 ht hx hy hz => by
    have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
    exact abs_loopQ_le (sq_nonneg _) h3 (sq_nonneg _) hx.le hy.le hz.le

/-! ### The other eight loop integrands -/

section kinds

variable {s₁ s₂ s₃ x y u v M a b R R' : ℝ}

/-- The seventh kind, for denominators `≥ 1 + (x y) u + (y z) v` in either order. -/
theorem boundR_le_of_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) (hM : M ≤ 3 * (u + v))
    (hR : (u + v) * (denA s₁ s₃ s₂ x y ^ 3)⁻¹ ≤ ((x * y)⁻¹ + (y * (1 - x - y))⁻¹) * R) :
    M * boundR s₁ s₂ s₃ x y ≤ 192 * (y * (x + (1 - x - y))) * R := by
  have hA := one_le_denA h1 h3 h2 hx.le hy.le hz.le
  have hA' : 0 ≤ (denA s₁ s₃ s₂ x y ^ 3)⁻¹ := by positivity
  unfold boundR
  calc _ ≤ 3 * (u + v) * (64 * (x * y ^ 2 * (1 - x - y)) * (denA s₁ s₃ s₂ x y ^ 3)⁻¹) := by gcongr
    _ = 192 * (x * y ^ 2 * (1 - x - y)) * ((u + v) * (denA s₁ s₃ s₂ x y ^ 3)⁻¹) := by ring
    _ ≤ 192 * (x * y ^ 2 * (1 - x - y)) * (((x * y)⁻¹ + (y * (1 - x - y))⁻¹) * R) := by gcongr
    _ = _ := by field_simp; ring

/-- The same bound for `loopR`. -/
theorem loopR_le_of_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) (hM0 : 0 ≤ M) (hM : M ≤ 3 * (u + v))
    (hR : (u + v) * (denA s₁ s₃ s₂ x y ^ 3)⁻¹ ≤ ((x * y)⁻¹ + (y * (1 - x - y))⁻¹) * R) :
    M * |loopR s₁ s₂ s₃ x y| ≤ 192 * (y * (x + (1 - x - y))) * R :=
  (mul_le_mul_of_nonneg_left (abs_loopR_le h1 h2 h3 hx.le hy.le hz.le) hM0).trans
    (boundR_le_of_le h1 h2 h3 hx hy hz hM hR)

/-- The thirty-ninth kind, split into two parts. -/
theorem boundT_le_of_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) (hM : M ≤ 3 * (u + v)) (hM' : M ≤ 3 * (u + b))
    (hR : (u + v) * (denA s₁ s₃ s₂ x y ^ 3)⁻¹ ≤ ((x * y)⁻¹ + (y * (1 - x - y))⁻¹) * R)
    (hR' : (u + b) * (denA s₁ s₃ s₂ x y ^ 3)⁻¹ ≤ ((x * y)⁻¹ + (x * (1 - x - y))⁻¹) * R') :
    M * boundT s₁ s₂ s₃ x y ≤ 192 * (y * (x + (1 - x - y)) ^ 2) * R +
      192 * (x * (1 - x - y) * (y + (1 - x - y))) * R' := by
  have hA := one_le_denA h1 h3 h2 hx.le hy.le hz.le
  have hA' : 0 ≤ (denA s₁ s₃ s₂ x y ^ 3)⁻¹ := by positivity
  unfold boundT
  generalize (denA s₁ s₃ s₂ x y ^ 3)⁻¹ = D at *
  have e1 : M * D ≤ 3 * (((x * y)⁻¹ + (y * (1 - x - y))⁻¹) * R) := by
    calc _ ≤ 3 * (u + v) * D := by gcongr
      _ = 3 * ((u + v) * D) := by ring
      _ ≤ _ := by gcongr
  have e2 : M * D ≤ 3 * (((x * y)⁻¹ + (x * (1 - x - y))⁻¹) * R') := by
    calc _ ≤ 3 * (u + b) * D := by gcongr
      _ = 3 * ((u + b) * D) := by ring
      _ ≤ _ := by gcongr
  calc _ = 64 * (x * y * (1 - x - y) * (y * (x + (1 - x - y)))) * (M * D) +
        64 * (x * y * (1 - x - y) * (x * (1 - x - y))) * (M * D) := by ring
    _ ≤ 64 * (x * y * (1 - x - y) * (y * (x + (1 - x - y)))) *
          (3 * (((x * y)⁻¹ + (y * (1 - x - y))⁻¹) * R)) +
        64 * (x * y * (1 - x - y) * (x * (1 - x - y))) *
          (3 * (((x * y)⁻¹ + (x * (1 - x - y))⁻¹) * R')) := by gcongr
    _ = _ := by field_simp; ring

/-- The same bound for `loopT`. -/
theorem loopT_le_of_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) (hM0 : 0 ≤ M) (hM : M ≤ 3 * (u + v)) (hM' : M ≤ 3 * (u + b))
    (hR : (u + v) * (denA s₁ s₃ s₂ x y ^ 3)⁻¹ ≤ ((x * y)⁻¹ + (y * (1 - x - y))⁻¹) * R)
    (hR' : (u + b) * (denA s₁ s₃ s₂ x y ^ 3)⁻¹ ≤ ((x * y)⁻¹ + (x * (1 - x - y))⁻¹) * R') :
    M * |loopT s₁ s₂ s₃ x y| ≤ 192 * (y * (x + (1 - x - y)) ^ 2) * R +
      192 * (x * (1 - x - y) * (y + (1 - x - y))) * R' :=
  (mul_le_mul_of_nonneg_left (abs_loopT_le h1 h2 h3 hx.le hy.le hz.le) hM0).trans
    (boundT_le_of_le h1 h2 h3 hx hy hz hM hM' hR hR')

/-- The fifty-fourth kind. -/
theorem boundU_le_of_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hM : M ≤ 3 * (u + v))
    (hB : 1 + x * (1 - x) * u + y * (1 - y) * v ≤ denB s₁ s₂ x y)
    (hR : (denA s₃ s₁ s₂ x y ^ 2)⁻¹ ≤ R)
    (hR' : (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y)⁻¹ ≤ R') :
    M * boundU s₁ s₂ s₃ x y ≤ 96 * (1 - x - y) * R + 96 * (1 - x - y) * R' := by
  have hA1 := one_le_denA h3 h1 h2 hx.le hy.le hz.le
  have hB1 := one_le_denB h1 h2 hx.le hy.le hz.le
  unfold boundU
  generalize denA s₃ s₁ s₂ x y = A at *
  generalize denB s₁ s₂ x y = B at *
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  have e0 : u + v ≤ ((x * (1 - x))⁻¹ + (y * (1 - y))⁻¹) * B := by
    have p1 : 0 ≤ x * (1 - x) * u := by positivity
    have p2 : 0 ≤ y * (1 - y) * v := by positivity
    have c1 : u ≤ (x * (1 - x))⁻¹ * B := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have c2 : v ≤ (y * (1 - y))⁻¹ * B := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  have e1 : x * y * (1 - x - y) * ((x * (1 - x))⁻¹ + (y * (1 - y))⁻¹) ≤ 2 * (1 - x - y) := by
    have c1 : y / (1 - x) ≤ 1 := div_le_one_of_le₀ (by linarith) hx1.le
    have c2 : x / (1 - y) ≤ 1 := div_le_one_of_le₀ (by linarith) hy1.le
    calc _ = (y / (1 - x) + x / (1 - y)) * (1 - x - y) := by field_simp
      _ ≤ (1 + 1) * (1 - x - y) := by gcongr
      _ = _ := by ring
  calc _ ≤ 3 * (u + v) * (16 * (x * y * (1 - x - y)) *
        ((A ^ 2 * B)⁻¹ + (A * B ^ 2)⁻¹)) := by gcongr
    _ ≤ 3 * (((x * (1 - x))⁻¹ + (y * (1 - y))⁻¹) * B) * (16 * (x * y * (1 - x - y)) *
        ((A ^ 2 * B)⁻¹ + (A * B ^ 2)⁻¹)) := by gcongr
    _ = 48 * (x * y * (1 - x - y) * ((x * (1 - x))⁻¹ + (y * (1 - y))⁻¹)) *
        ((A ^ 2)⁻¹ + (A * B)⁻¹) := by
        have : B * ((A ^ 2 * B)⁻¹ + (A * B ^ 2)⁻¹) = (A ^ 2)⁻¹ + (A * B)⁻¹ := by field_simp
        rw [← this]
        ring
    _ ≤ 48 * (2 * (1 - x - y)) * (R + R') := by gcongr
    _ = _ := by ring

/-- The same bound for `loopU`. -/
theorem loopU_le_of_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hM : M ≤ 3 * (u + v))
    (hB : 1 + x * (1 - x) * u + y * (1 - y) * v ≤ denB s₁ s₂ x y)
    (hR : (denA s₃ s₁ s₂ x y ^ 2)⁻¹ ≤ R)
    (hR' : (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y)⁻¹ ≤ R') :
    M * |loopU s₁ s₂ s₃ x y| ≤ 96 * (1 - x - y) * R + 96 * (1 - x - y) * R' :=
  (mul_le_mul_of_nonneg_right (le_max_left M 0) (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left (abs_loopU_le h1 h2 h3 hx.le hy.le hz.le) (le_max_right M 0)).trans
      (boundU_le_of_le h1 h2 h3 hx hy hz hu hv
        (max_le hM (by positivity)) hB hR hR'))

/-- The seventeenth kind, with one factor from each denominator. -/
theorem boundS_le_of_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) (hc : x * y ≤ b)
    (hM : M ≤ 3 * (u + v))
    (hA : x * y * u ≤ denA s₃ s₁ s₂ x y) (hB : b * v ≤ denB s₁ s₂ x y)
    (hR : (denA s₃ s₁ s₂ x y ^ 2)⁻¹ ≤ R)
    (hR' : (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y)⁻¹ ≤ R') :
    M * boundS s₁ s₂ s₃ x y ≤ 96 * (x * y) * R + 96 * (x * y) * R' := by
  have hA1 := one_le_denA h3 h1 h2 hx.le hy.le hz.le
  have hB1 := one_le_denB h1 h2 hx.le hy.le hz.le
  unfold boundS
  generalize denA s₃ s₁ s₂ x y = A at *
  generalize denB s₁ s₂ x y = B at *
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  have hxy : 0 < x * y := by positivity
  have hb : 0 < b := by linarith
  have e0 : u + v ≤ (x * y)⁻¹ * A + b⁻¹ * B := by
    have c1 : u ≤ (x * y)⁻¹ * A := by
      rw [inv_mul_eq_div, le_div_iff₀ hxy]
      linarith
    have c2 : v ≤ b⁻¹ * B := by
      rw [inv_mul_eq_div, le_div_iff₀ hb]
      linarith
    linarith
  have e1 : x ^ 2 * y ^ 2 * b⁻¹ ≤ x * y := by
    rw [← div_eq_mul_inv, div_le_iff₀ hb]
    nlinarith
  calc _ ≤ 3 * (u + v) * (32 * (x ^ 2 * y ^ 2) * (A ^ 2 * B)⁻¹) := by gcongr
    _ ≤ 3 * ((x * y)⁻¹ * A + b⁻¹ * B) * (32 * (x ^ 2 * y ^ 2) * (A ^ 2 * B)⁻¹) := by gcongr
    _ = 96 * (x ^ 2 * y ^ 2 * b⁻¹) * (A ^ 2)⁻¹ + 96 * (x * y) * (A * B)⁻¹ := by
        field_simp
        ring
    _ ≤ _ := by gcongr

/-- The same bound for `loopS`. -/
theorem loopS_le_of_le (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) (hc : x * y ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hM : M ≤ 3 * (u + v))
    (hA : x * y * u ≤ denA s₃ s₁ s₂ x y) (hB : b * v ≤ denB s₁ s₂ x y)
    (hR : (denA s₃ s₁ s₂ x y ^ 2)⁻¹ ≤ R)
    (hR' : (denA s₃ s₁ s₂ x y * denB s₁ s₂ x y)⁻¹ ≤ R') :
    M * |loopS s₁ s₂ s₃ x y| ≤ 96 * (x * y) * R + 96 * (x * y) * R' :=
  (mul_le_mul_of_nonneg_right (le_max_left M 0) (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left (abs_loopS_le h1 h2 h3 hx.le hy.le hz.le) (le_max_right M 0)).trans
      (boundS_le_of_le h1 h2 h3 hx hy hz hc
        (max_le hM (by positivity)) hA hB hR hR'))

end kinds

theorem admissible_S1 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (p.1 * p.2))
    (fun p => p.1 * p.2) (fun p => p.2 * (1 - p.1 - p.2)) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  refine ⟨by positivity, by positivity, by positivity, Or.inr <| Or.inl ?_⟩
  have : 0 ≤ (1 - x ^ 2) * (x * y ^ 2 * (1 - x - y)) :=
    mul_nonneg (by nlinarith) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_S2 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (p.1 * p.2))
    (fun p => p.1 * (1 - p.1)) (fun p => p.1 * p.2) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  refine ⟨by positivity, by positivity, by positivity, Or.inl ?_⟩
  have : 0 ≤ ((1 - x) - y * (x * y)) * (x ^ 2 * y) :=
    mul_nonneg (by nlinarith [mul_pos hx hy]) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_S3 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (p.1 * p.2))
    (fun p => p.1 * (1 - p.1 - p.2)) (fun p => p.1 * p.2) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  refine ⟨by positivity, by positivity, by positivity, Or.inr <| Or.inr ?_⟩
  have : 0 ≤ (1 - y ^ 2) * (x ^ 2 * y * (1 - x - y)) :=
    mul_nonneg (by nlinarith) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_R1 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (p.2 * (p.1 + (1 - p.1 - p.2))))
    (fun p => p.1 * p.2) (fun p => p.2 * (1 - p.1 - p.2)) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  refine ⟨by positivity, by positivity, by positivity, Or.inr <| Or.inl ?_⟩
  have : 0 ≤ (1 - (x + (1 - x - y)) ^ 2) * (x * y ^ 2 * (1 - x - y)) :=
    mul_nonneg (by nlinarith) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_R2 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (p.2 * (p.1 + (1 - p.1 - p.2))))
    (fun p => p.2 * (1 - p.1 - p.2)) (fun p => p.1 * p.2) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  refine ⟨by positivity, by positivity, by positivity, Or.inr <| Or.inl ?_⟩
  have : 0 ≤ (1 - (x + (1 - x - y)) ^ 2) * (x * y ^ 2 * (1 - x - y)) :=
    mul_nonneg (by nlinarith) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_T1 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (p.2 * (p.1 + (1 - p.1 - p.2)) ^ 2))
    (fun p => p.1 * p.2) (fun p => p.2 * (1 - p.1 - p.2)) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  refine ⟨by positivity, by positivity, by positivity, Or.inr <| Or.inl ?_⟩
  have : 0 ≤ (1 - (1 - y) ^ 4) * (x * y ^ 2 * (1 - x - y)) :=
    mul_nonneg (sub_nonneg.2 (pow_le_one₀ hy1.le (by linarith))) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_T2 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (p.1 * (1 - p.1 - p.2) * (p.2 + (1 - p.1 - p.2))))
    (fun p => p.1 * p.2) (fun p => p.1 * (1 - p.1 - p.2)) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  refine ⟨by positivity, by positivity, by positivity, Or.inr <| Or.inr ?_⟩
  have a1 : (1 - x - y) ^ 2 ≤ 1 := pow_le_one₀ hz.le (by linarith)
  have a2 : (1 - x) ^ 2 ≤ 1 := pow_le_one₀ hx1.le (by linarith)
  have a3 : (1 - x - y) ^ 2 * (1 - x) ^ 2 ≤ 1 :=
    (mul_le_mul a1 a2 (by positivity) zero_le_one).trans (one_mul 1).le
  have : 0 ≤ (1 - (1 - x - y) ^ 2 * (1 - x) ^ 2) * (x ^ 2 * y * (1 - x - y)) :=
    mul_nonneg (sub_nonneg.2 a3) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_U1 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (1 - p.1 - p.2))
    (fun p => p.1 * (1 - p.1 - p.2)) (fun p => p.2 * (1 - p.1 - p.2)) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  refine ⟨by positivity, by positivity, by positivity, Or.inl ?_⟩
  have : 0 ≤ (0 : ℝ) * (x * y) :=
    mul_nonneg (le_rfl) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_U2 {K : ℝ} (hK : 0 ≤ K) :
    Admissible (fun p => K * (1 - p.1 - p.2))
    (fun p => p.1 * (1 - p.1 - p.2)) (fun p => p.2 * (1 - p.2)) K := by
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, hK, fun x y hx hy hz => ?_⟩
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  refine ⟨by positivity, by positivity, by positivity, Or.inl ?_⟩
  have : 0 ≤ ((1 - y) - (1 - x - y)) * (x * y * (1 - x - y)) :=
    mul_nonneg (by linarith) (by positivity)
  have := mul_nonneg (sq_nonneg K) this
  simp only
  linarith

theorem admissible_zero : Admissible (fun _ => 0) (fun _ => 1) (fun _ => 1) 0 :=
  ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, le_rfl, fun x y _ _ _ => by simp⟩

theorem sum_sq_le_snd (Q₁ Q₂ : ℝ) : Q₁ ^ 2 + Q₂ ^ 2 ≤ 3 * (Q₁ ^ 2 + Q₂ ^ 2) := by
  nlinarith [sq_nonneg Q₁, sq_nonneg Q₂]

theorem hasCore_loop4 : HasCore fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundR (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y := by
  refine hasCore_of_le isForm_snd isForm_snd (admissible_R1 (K := 192) (by norm_num))
    admissible_zero
    ⟨⟨floor_xy, floor_yz⟩, floor_one, floor_one⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
  rw [zero_mul, add_zero]
  refine boundR_le_of_le (sq_nonneg _) (sq_nonneg _) h3 hx hy hz
    (sum_sq_le_snd Q₁ Q₂) (inv_cube_le_product (by positivity) (by positivity) (sq_nonneg _)
      (sq_nonneg _) ?_)
  have a2 : 0 ≤ thirdSq Q₁ Q₂ t * (x * (1 - x - y)) := by positivity
  unfold denA
  linarith

theorem hasMajorant_loop4 : HasMajorant fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * |loopR (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y| :=
  hasCore_loop4.hasMajorant fun Q₁ Q₂ t x y h1 h2 ht hx hy hz => by
    have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
    exact mul_le_mul_of_nonneg_left (abs_loopR_le (sq_nonneg _) (sq_nonneg _) h3 hx.le hy.le hz.le)
      (by positivity)

theorem hasCore_loop5 : HasCore fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundR (thirdSq Q₁ Q₂ t) (Q₁ ^ 2) (Q₂ ^ 2) x y := by
  refine hasCore_of_le isForm_sub isForm_snd (admissible_R2 (K := 192) (by norm_num))
    admissible_zero
    ⟨⟨floor_yz, floor_xy⟩, floor_one, floor_one⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  rw [zero_mul, add_zero]
  refine boundR_le_of_le h3 (sq_nonneg _) (sq_nonneg _) hx hy hz
    (sum_sq_le_third Q₁ Q₂) ?_
  rw [add_comm (x * y)⁻¹]
  refine inv_cube_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_
  have a1 := mul_le_mul_of_nonneg_left hv (mul_pos hx hy).le
  have a2 : 0 ≤ Q₂ ^ 2 * (x * (1 - x - y)) := by positivity
  unfold denA
  linarith

theorem hasMajorant_loop5 : HasMajorant fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * |loopR (thirdSq Q₁ Q₂ t) (Q₁ ^ 2) (Q₂ ^ 2) x y| :=
  hasCore_loop5.hasMajorant fun Q₁ Q₂ t x y h1 h2 ht hx hy hz => by
    have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
    exact mul_le_mul_of_nonneg_left (abs_loopR_le h3 (sq_nonneg _) (sq_nonneg _) hx.le hy.le hz.le)
      (by positivity)

theorem hasCore_loop6 : HasCore fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundR (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y := by
  refine hasCore_of_le isForm_sub isForm_snd (admissible_R1 (K := 192) (by norm_num))
    admissible_zero
    ⟨⟨floor_xy, floor_yz⟩, floor_one, floor_one⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  rw [zero_mul, add_zero]
  refine boundR_le_of_le (sq_nonneg _) h3 (sq_nonneg _) hx hy hz
    (sum_sq_le_third Q₁ Q₂) (inv_cube_le_product (by positivity) (by positivity) (sq_nonneg _)
      (sq_nonneg _) ?_)
  have a1 := mul_le_mul_of_nonneg_left hv (mul_pos hy hz).le
  have a2 : 0 ≤ Q₂ ^ 2 * (x * (1 - x - y)) := by positivity
  unfold denA
  linarith

theorem hasMajorant_loop6 : HasMajorant fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * |loopR (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y| :=
  hasCore_loop6.hasMajorant fun Q₁ Q₂ t x y h1 h2 ht hx hy hz => by
    have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
    exact mul_le_mul_of_nonneg_left (abs_loopR_le (sq_nonneg _) h3 (sq_nonneg _) hx.le hy.le hz.le)
      (by positivity)

theorem hasCore_loop7 : HasCore fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundS (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) (Q₁ ^ 2) x y := by
  refine hasCore_of_le isForm_snd isForm_snd (admissible_S1 (K := 96) (by norm_num))
    (admissible_P2 (K := 96) (by norm_num))
    ⟨⟨floor_xy, floor_yz⟩, floor_xy, floor_yy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have a1 : 0 ≤ thirdSq Q₁ Q₂ t * (x * (1 - x - y)) := by positivity
  have a2 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
  have a3 : 0 ≤ thirdSq Q₁ Q₂ t * (x * (1 - x)) := by positivity
  refine boundS_le_of_le (u := Q₁ ^ 2) (v := Q₂ ^ 2) (b := y * (1 - y)) h3 (sq_nonneg _)
    (sq_nonneg _) hx hy hz (by nlinarith)
    (sum_sq_le_snd Q₁ Q₂) ?_ ?_
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_ ?_)
  · unfold denA; linarith
  · unfold denB; linarith
  · unfold denA; linarith
  · unfold denA; linarith
  · unfold denB; linarith

theorem hasMajorant_loop7 : HasMajorant fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * |loopS (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) (Q₁ ^ 2) x y| :=
  hasCore_loop7.hasMajorant fun Q₁ Q₂ t x y h1 h2 ht hx hy hz => by
    have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
    exact mul_le_mul_of_nonneg_left (abs_loopS_le h3 (sq_nonneg _) (sq_nonneg _) hx.le hy.le hz.le)
      (by positivity)

theorem hasCore_loop8 : HasCore fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundS (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y := by
  refine hasCore_of_le isForm_sub isForm_sub (admissible_S3 (K := 96) (by norm_num))
    (admissible_S2 (K := 96) (by norm_num))
    ⟨⟨floor_xz, floor_xy⟩, floor_xx, floor_xy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have a0 := mul_le_mul_of_nonneg_left hv (mul_pos hx hy).le
  have a1 : 0 ≤ Q₁ ^ 2 * (x * (1 - x - y)) := by positivity
  have a2 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
  have a3 : 0 ≤ Q₂ ^ 2 * (y * (1 - y)) := by positivity
  refine boundS_le_of_le (u := (Q₁ - Q₂) ^ 2) (v := Q₁ ^ 2) (b := x * (1 - x)) (sq_nonneg _)
    (sq_nonneg _) h3 hx hy hz (by nlinarith)
    (by linarith [sum_sq_le_third Q₁ Q₂]) ?_ ?_
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_) ?_
  · unfold denA; linarith
  · unfold denB; linarith
  · unfold denA; linarith
  · rw [mul_comm (denA _ _ _ _ _)]
    refine inv_mul_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_ ?_
    · unfold denB; linarith
    · unfold denA; linarith

theorem hasMajorant_loop8 : HasMajorant fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * |loopS (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y| :=
  hasCore_loop8.hasMajorant fun Q₁ Q₂ t x y h1 h2 ht hx hy hz => by
    have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
    exact mul_le_mul_of_nonneg_left (abs_loopS_le (sq_nonneg _) (sq_nonneg _) h3 hx.le hy.le hz.le)
      (by positivity)

theorem hasCore_loop9 : HasCore fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundT (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y := by
  refine hasCore_of_le isForm_snd isForm_sub (admissible_T1 (K := 192) (by norm_num))
    (admissible_T2 (K := 192) (by norm_num))
    ⟨⟨floor_xy, floor_yz⟩, floor_xy, floor_xz⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  have a1 := mul_le_mul_of_nonneg_left hv (mul_pos hx hz).le
  have a2 : 0 ≤ thirdSq Q₁ Q₂ t * (x * (1 - x - y)) := by positivity
  have a3 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
  refine boundT_le_of_le (u := Q₁ ^ 2) (v := Q₂ ^ 2) (b := (Q₁ - Q₂) ^ 2) (sq_nonneg _)
    (sq_nonneg _) h3 hx hy hz (sum_sq_le_snd Q₁ Q₂) (sum_sq_le_third Q₁ Q₂)
    (inv_cube_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_cube_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
  · unfold denA; linarith
  · unfold denA; linarith

theorem hasMajorant_loop9 : HasMajorant fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * |loopT (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y| :=
  hasCore_loop9.hasMajorant fun Q₁ Q₂ t x y h1 h2 ht hx hy hz => by
    have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
    exact mul_le_mul_of_nonneg_left (abs_loopT_le (sq_nonneg _) (sq_nonneg _) h3 hx.le hy.le hz.le)
      (by positivity)

theorem hasCore_loop10 : HasCore fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundU (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y := by
  refine hasCore_of_le isForm_sub isForm_sub (admissible_U1 (K := 96) (by norm_num))
    (admissible_U2 (K := 96) (by norm_num))
    ⟨⟨floor_xz, floor_yz⟩, floor_xz, floor_yy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have hv := sq_sub_le_thirdSq h1 h2 ht
  have h3 := (sq_nonneg _).trans hv
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have a1 := mul_le_mul_of_nonneg_left hv (mul_pos hy hz).le
  have a2 := mul_le_mul_of_nonneg_left hv (mul_pos hy hy1).le
  have a3 : 0 ≤ Q₂ ^ 2 * (x * y) := by positivity
  have a4 : 0 ≤ thirdSq Q₁ Q₂ t * (y * (1 - x - y)) := by positivity
  have a5 : 0 ≤ Q₁ ^ 2 * (x * (1 - x)) := by positivity
  refine boundU_le_of_le (u := Q₁ ^ 2) (v := (Q₁ - Q₂) ^ 2) (sq_nonneg _) h3 (sq_nonneg _) hx hy hz
    (sq_nonneg _) (sq_nonneg _) (sum_sq_le_third Q₁ Q₂) ?_
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_ ?_)
  · unfold denB; linarith
  · unfold denA; linarith
  · unfold denA; linarith
  · unfold denB; linarith

theorem hasMajorant_loop10 : HasMajorant fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * |-loopU (Q₁ ^ 2) (thirdSq Q₁ Q₂ t) (Q₂ ^ 2) x y| :=
  hasCore_loop10.hasMajorant fun Q₁ Q₂ t x y h1 h2 ht hx hy hz => by
    have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
    exact mul_le_mul_of_nonneg_left ((abs_neg _).trans_le
      (abs_loopU_le (sq_nonneg _) h3 (sq_nonneg _) hx.le hy.le hz.le))
      (by positivity)

theorem hasCore_loop11 : HasCore fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * boundU (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y := by
  refine hasCore_of_le isForm_snd isForm_snd (admissible_U1 (K := 96) (by norm_num))
    (admissible_U2 (K := 96) (by norm_num))
    ⟨⟨floor_xz, floor_yz⟩, floor_xz, floor_yy⟩ ?_
  intro Q₁ Q₂ t x y h1 h2 ht _ hx hy hz
  have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have a3 : 0 ≤ thirdSq Q₁ Q₂ t * (x * y) := by positivity
  have a4 : 0 ≤ Q₂ ^ 2 * (y * (1 - x - y)) := by positivity
  have a5 : 0 ≤ Q₁ ^ 2 * (x * (1 - x)) := by positivity
  refine boundU_le_of_le (u := Q₁ ^ 2) (v := Q₂ ^ 2) (sq_nonneg _) (sq_nonneg _) h3 hx hy hz
    (sq_nonneg _) (sq_nonneg _) (sum_sq_le_snd Q₁ Q₂) ?_
    (inv_sq_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_)
    (inv_mul_le_product (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _) ?_ ?_)
  · unfold denB; linarith
  · unfold denA; linarith
  · unfold denA; linarith
  · unfold denB; linarith

theorem hasMajorant_loop11 : HasMajorant fun Q₁ Q₂ t x y =>
    (Q₁ ^ 2 + Q₂ ^ 2) * |loopU (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y| :=
  hasCore_loop11.hasMajorant fun Q₁ Q₂ t x y h1 h2 ht hx hy hz => by
    have h3 := (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)
    exact mul_le_mul_of_nonneg_left (abs_loopU_le (sq_nonneg _) (sq_nonneg _) h3 hx.le hy.le hz.le)
      (by positivity)

/-- Every bound of a loop integrand, times its momentum weight, has two basic majorants. -/
theorem hasCore_loopBound (i : Fin 12) : HasCore fun Q₁ Q₂ t x y =>
    momentumWeight Q₁ Q₂ i * loopBound (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y i := by
  fin_cases i
  · simpa [momentumWeight, loopBound] using hasCore_loop0
  · simpa [momentumWeight, loopBound] using hasCore_loop1
  · simpa [momentumWeight, loopBound] using hasCore_loop2
  · simpa [momentumWeight, loopBound] using hasCore_loop3
  · simpa [momentumWeight, loopBound] using hasCore_loop4
  · simpa [momentumWeight, loopBound] using hasCore_loop5
  · simpa [momentumWeight, loopBound] using hasCore_loop6
  · simpa [momentumWeight, loopBound] using hasCore_loop7
  · simpa [momentumWeight, loopBound] using hasCore_loop8
  · simpa [momentumWeight, loopBound] using hasCore_loop9
  · simpa [momentumWeight, loopBound] using hasCore_loop10
  · simpa [momentumWeight, loopBound] using hasCore_loop11

/-- Every loop integrand, times its momentum weight, has an integrable majorant. -/
theorem exists_loop_majorant (i : Fin 12) : HasMajorant fun Q₁ Q₂ t x y =>
    momentumWeight Q₁ Q₂ i * |loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y i| := by
  fin_cases i
  · simpa [momentumWeight, loopInt] using hasMajorant_loop0
  · simpa [momentumWeight, loopInt] using hasMajorant_loop1
  · simpa [momentumWeight, loopInt] using hasMajorant_loop2
  · simpa [momentumWeight, loopInt] using hasMajorant_loop3
  · exact hasMajorant_loop4
  · exact hasMajorant_loop5
  · exact hasMajorant_loop6
  · exact hasMajorant_loop7
  · exact hasMajorant_loop8
  · exact hasMajorant_loop9
  · exact hasMajorant_loop10
  · exact hasMajorant_loop11

end QED.TotalProof.Lbl

end
