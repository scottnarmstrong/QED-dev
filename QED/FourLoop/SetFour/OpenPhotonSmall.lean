/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhotonLead

/-!
# Group IV(c): the renormalized line at small photon parameter

`radLine_small`: for `0 < s ≤ 1` the renormalized line is at most
`C lineSize k₁ k₃ min (1 / s) ((1 + |k₁| + |k₃|) / √s)`, with one constant for all momenta.

Each of the three vertices gives `1 / (4 s)` times the line without inner photon, each of the two
self-energies `-1 / (4 s)`, and the charge counterterm `-1 / (4 s)`: the sum is zero. The other
three places are of higher order. For momenta above `1 / √s` this cancellation is not yet
effective, and the first bound holds.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open scoped Matrix.Norms.Operator
open QED.TotalProof.Lbl (gammaE pauliE electronDen electronLine sqE sqE_nonneg)
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.OpenPhoton

/-- The scale of the outer momenta. -/
noncomputable def outerScale (k₁ k₃ : E4) : ℝ := 1 + ‖k₁‖ + ‖k₃‖

theorem one_le_outerScale (k₁ k₃ : E4) : 1 ≤ outerScale k₁ k₃ := by
  unfold outerScale; linarith [norm_nonneg k₁, norm_nonneg k₃]

private theorem one_le_scale {k : E4} (hk : k ≠ 0) {K : ℝ} (hK : 1 + ‖k‖ ≤ K) :
    1 ≤ 2 * K * lineRoot k := by
  have h := one_le_lineRoot hk
  have := lineRoot_nonneg k
  nlinarith

private theorem lineRoot_le_propSize (k : E4) : lineRoot k ≤ propSize k :=
  le_add_of_nonneg_right (sq_nonneg _)

private theorem lineRoot_sq_le_propSize (k : E4) : lineRoot k ^ 2 ≤ propSize k :=
  le_add_of_nonneg_left (lineRoot_nonneg _)

/-! ### The photon over more than one vertex -/

private theorem triple_real {a b c w K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hK : 1 ≤ 2 * K * w) (hK0 : 1 ≤ K) (haw : a ≤ 3 * w) :
    (a + a ^ 2) * (b + b ^ 2) * (c + c ^ 2) ≤ 15 * K * (w + w ^ 2) *
      (a ^ 3 + b ^ 3 + c ^ 3 + a ^ 4 + b ^ 4 + c ^ 4) := by
  obtain ⟨m, ham, hbm, hcm, hm⟩ : ∃ m, a ≤ m ∧ b ≤ m ∧ c ≤ m ∧
      m ^ 3 + m ^ 4 ≤ a ^ 3 + b ^ 3 + c ^ 3 + a ^ 4 + b ^ 4 + c ^ 4 := by
    have a3 := pow_nonneg ha 3; have a4 := pow_nonneg ha 4
    have b3 := pow_nonneg hb 3; have b4 := pow_nonneg hb 4
    have c3 := pow_nonneg hc 3; have c4 := pow_nonneg hc 4
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3
    · exact ⟨c, h3, h2, le_rfl, by linarith⟩
    · exact ⟨c, h1.trans h2, h2, le_rfl, by linarith⟩
    · exact ⟨b, h1, le_rfl, h2, by linarith⟩
    · exact ⟨b, h1, le_rfl, h2, by linarith⟩
    · exact ⟨c, h3, h2, le_rfl, by linarith⟩
    · exact ⟨a, le_rfl, h1, h3, by linarith⟩
    · exact ⟨c, h3, h1.trans h3, le_rfl, by linarith⟩
    · exact ⟨a, le_rfl, h1, h3, by linarith⟩
  have hm0 : 0 ≤ m := ha.trans ham
  have e1 : (a + a ^ 2) * (b + b ^ 2) * (c + c ^ 2) ≤ (a + a ^ 2) * (m + m ^ 2) * (m + m ^ 2) := by
    gcongr
  have t1 : a * m ^ 2 ≤ m * m ^ 2 := by gcongr
  have t2 : a * m ^ 3 ≤ m * m ^ 3 := by gcongr
  have t3 : a * m ^ 4 ≤ 3 * w * m ^ 4 := by gcongr
  have t4 : a * a * m ^ 2 ≤ m * m * m ^ 2 := by gcongr
  have t5 : a * a * m ^ 3 ≤ 3 * w * m * m ^ 3 := by gcongr
  have t6 : a * a * m ^ 4 ≤ 3 * w * (3 * w) * m ^ 4 := by gcongr
  have w1 : 3 ≤ 6 * K * (w + w ^ 2) := by
    nlinarith [mul_nonneg (zero_le_one.trans hK0) (sq_nonneg w)]
  have w2 : 9 * (w + w ^ 2) ≤ 9 * K * (w + w ^ 2) := by nlinarith [sq_nonneg w]
  have m3 := pow_nonneg hm0 3
  have m4 := pow_nonneg hm0 4
  calc _ ≤ (a + a ^ 2) * (m + m ^ 2) * (m + m ^ 2) := e1
    _ ≤ (m ^ 3 + m ^ 4) * (3 + 9 * (w + w ^ 2)) := by
        nlinarith [mul_nonneg hw m3, mul_nonneg (sq_nonneg w) m3]
    _ ≤ (m ^ 3 + m ^ 4) * (15 * K * (w + w ^ 2)) := by gcongr; linarith
    _ = 15 * K * (w + w ^ 2) * (m ^ 3 + m ^ 4) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left hm ?_
        have := zero_le_one.trans hK0
        positivity

/-- The sum of the third and fourth powers for the three lines. -/
noncomputable def innerCube (k₁ k₃ l : E4) : ℝ :=
  lineRoot (0 + l) ^ 3 + lineRoot (k₁ + l) ^ 3 + lineRoot (k₃ + l) ^ 3 +
    lineRoot (0 + l) ^ 4 + lineRoot (k₁ + l) ^ 4 + lineRoot (k₃ + l) ^ 4

private theorem triple_size {k x y z : E4} {K Q : ℝ} (hk : k ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : y - x = k) (hK : 1 + ‖k‖ ≤ K)
    (hQ : lineRoot x ^ 3 + lineRoot y ^ 3 + lineRoot z ^ 3 +
      lineRoot x ^ 4 + lineRoot y ^ 4 + lineRoot z ^ 4 ≤ Q) :
    propSize x * propSize y * propSize z ≤ 15 * K * propSize k * Q := by
  have hne : y ≠ x := fun h => hk (by rw [← hxy, h, sub_self])
  have h1 := one_le_scale hk hK
  have hK1 : 1 ≤ K := by linarith [norm_nonneg k]
  have ux := lineRoot_nonneg x; have uy := lineRoot_nonneg y; have uz := lineRoot_nonneg z
  have uk := lineRoot_nonneg k
  have hc : 0 ≤ 15 * K * propSize k := by have := propSize_nonneg k; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ hc)
  have hm := lineRoot_min hy hx hne
  rw [hxy] at hm
  unfold propSize
  rcases hm with h | h
  · have := triple_real uy ux uz uk h1 hK1 h
    linarith
  · have := triple_real ux uy uz uk h1 hK1 h
    linarith

private theorem gauss_innerCube : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ k₁ k₃ : E4,
    Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * innerCube k₁ k₃ l) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * innerCube k₁ k₃ l ≤ C / √s := by
  obtain ⟨C, hC, h⟩ := gauss_vertexRest
  refine ⟨2 * C, by positivity, fun s hs k₁ k₃ => ?_⟩
  have hm : Measurable (innerCube k₁ k₃) := by
    have m := fun k : E4 => measurable_lineRoot.comp (measurable_const_add k)
    exact ((((((m 0).pow_const 3).add ((m k₁).pow_const 3)).add ((m k₃).pow_const 3)).add
      ((m 0).pow_const 4)).add ((m k₁).pow_const 4)).add ((m k₃).pow_const 4)
  have h0 : ∀ l, 0 ≤ innerCube k₁ k₃ l := fun l => by
    have a := lineRoot_nonneg (0 + l); have b := lineRoot_nonneg (k₁ + l)
    have c := lineRoot_nonneg (k₃ + l)
    unfold innerCube; positivity
  have g := gauss_mono hm h0 (Filter.Eventually.of_forall fun l => ?_)
    (gauss_add (h s hs 0 k₁) (h s hs 0 k₃))
  · exact ⟨g.1, g.2.trans_eq (by ring)⟩
  · have a := lineRoot_nonneg (0 + l); have b := root_nonneg (0 + l)
    have a3 := pow_nonneg a 3; have a4 := pow_nonneg a 4; have b3 := pow_nonneg b 3
    unfold innerCube vertexRest
    linarith

/-- The photon over more than one vertex, at small photon parameter. -/
private theorem long_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 →
    ∀ c ∈ ({(0, 2), (0, 3), (1, 3)} : Finset (Fin 4 × Fin 4)), ∀ a u ρ,
      ‖chordLine s c k₁ k₃ a u ρ‖ ≤
        C * (propSize k₁ * propSize k₃) * (outerScale k₁ k₃ / √s) := by
  obtain ⟨A, hA, hw⟩ := long_word_le
  obtain ⟨B, hB, hi⟩ := gauss_innerCube
  refine ⟨4 * (405 * A) * B, by positivity, fun s hs k₁ k₃ h₁ h₃ c hc a u ρ => ?_⟩
  set K := outerScale k₁ k₃ with hKdef
  have hK1 : 1 ≤ K := one_le_outerScale _ _
  have hk1 : 1 + ‖k₁‖ ≤ K := by rw [hKdef, outerScale]; linarith [norm_nonneg k₃]
  have hk3 : 1 + ‖k₃‖ ≤ K := by rw [hKdef, outerScale]; linarith [norm_nonneg k₁]
  have g1 := propSize_nonneg k₁
  have g3 := propSize_nonneg k₃
  have key : ∀ᵐ l : E4, ∀ ν, ‖lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ‖ ≤
      405 * A * (propSize k₁ * propSize k₃) * K * innerCube k₁ k₃ l := by
    filter_upwards [ae_generic k₁ k₃] with l hl ν
    obtain ⟨hl0, hl1, hl3⟩ := hl
    have x0 := propSize_nonneg (0 + l)
    have x1 := propSize_nonneg (k₁ + l)
    have x3 := propSize_nonneg (k₃ + l)
    have d1 : k₁ + l - (0 + l) = k₁ := by abel
    have d3 : k₃ + l - (0 + l) = k₃ := by abel
    have r0 := lineRoot_nonneg (0 + l); have r1 := lineRoot_nonneg (k₁ + l)
    have r3 := lineRoot_nonneg (k₃ + l)
    have hQ0 : 0 ≤ innerCube k₁ k₃ l := by unfold innerCube; positivity
    have t1 := triple_size (z := k₃ + l) (Q := innerCube k₁ k₃ l) h₁ hl0 hl1 d1 hk1 le_rfl
    have t3 := triple_size (z := k₁ + l) (Q := innerCube k₁ k₃ l) h₃ hl0 hl3 d3 hk3
      (by unfold innerCube; linarith)
    have t3' := triple_size (z := 0 + l) (Q := 2 * innerCube k₁ k₃ l) h₃ hl0 hl3 d3 hk3 (by
      have := pow_nonneg r1 3; have := pow_nonneg r1 4
      have := pow_nonneg r3 3; have := pow_nonneg r3 4
      unfold innerCube; linarith)
    have pm := propSize_mul hl1 hl0 (by simpa using h₁)
    rw [d1] at pm
    obtain ⟨w1, w2, w3⟩ := hw k₁ k₃ l ν a u ρ
    have hT : 0 ≤ (propSize k₁ * propSize k₃) * K * innerCube k₁ k₃ l := by positivity
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · refine w1.trans ?_
      calc _ ≤ A * (15 * K * propSize k₁ * innerCube k₁ k₃ l * propSize k₃) := by gcongr
        _ = A * (15 * ((propSize k₁ * propSize k₃) * K * innerCube k₁ k₃ l)) := by ring
        _ ≤ A * (405 * ((propSize k₁ * propSize k₃) * K * innerCube k₁ k₃ l)) := by
            gcongr; norm_num
        _ = _ := by ring
    · refine w2.trans ?_
      calc _ = A * (propSize (k₁ + l) * propSize (0 + l) * (propSize (0 + l) *
              propSize (k₃ + l))) := by ring
        _ ≤ A * (9 * propSize k₁ * (propSize (k₁ + l) + propSize (0 + l)) * (propSize (0 + l) *
              propSize (k₃ + l))) := by gcongr
        _ = A * (9 * propSize k₁ * (propSize (0 + l) * propSize (k₃ + l) * propSize (k₁ + l) +
              propSize (0 + l) * propSize (k₃ + l) * propSize (0 + l))) := by ring
        _ ≤ A * (9 * propSize k₁ * (15 * K * propSize k₃ * innerCube k₁ k₃ l +
              15 * K * propSize k₃ * (2 * innerCube k₁ k₃ l))) := by gcongr
        _ = A * (405 * ((propSize k₁ * propSize k₃) * K * innerCube k₁ k₃ l)) := by ring
        _ ≤ _ := by linarith [mul_nonneg hA hT]
    · refine w3.trans ?_
      calc _ = A * (propSize (0 + l) * propSize (k₃ + l) * propSize (k₁ + l) *
              propSize k₁) := by ring
        _ ≤ A * (15 * K * propSize k₃ * innerCube k₁ k₃ l * propSize k₁) := by gcongr
        _ = A * (15 * ((propSize k₁ * propSize k₃) * K * innerCube k₁ k₃ l)) := by ring
        _ ≤ A * (405 * ((propSize k₁ * propSize k₃) * K * innerCube k₁ k₃ l)) := by
            gcongr; norm_num
        _ = _ := by ring
  have h := gauss_norm (F := fun l => ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ)
    (G := fun l => 4 * (405 * A * (propSize k₁ * propSize k₃) * K) * innerCube k₁ k₃ l)
    (Finset.measurable_fun_sum _ fun ν _ => measurable_word k₁ k₃ c ν a u ρ)
    (key.mono fun l hl => (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun ν _ => hl ν).trans_eq (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)))
    (gauss_const_mul (by positivity) (hi s hs k₁ k₃))
  refine (norm_quarter_mul _).trans ((norm_integral_le_integral_norm _).trans (h.2.trans_eq ?_))
  ring

/-! ### The line without inner photon -/

private theorem line_sizes : ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₃ : E4, ∀ a u ρ,
    ‖electronLine 1 k₁ k₃ a u ρ‖ ≤ C * (propSize k₁ * propSize k₃) ∧
    ‖cutOne k₃ a u ρ‖ ≤ C * propSize k₃ ∧ ‖cutTwo k₁ a u ρ‖ ≤ C * propSize k₁ ∧
    ‖lineProp k₁ * gammaE (a 1) * lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ‖ ≤
      C * (propSize k₁ * propSize k₃) ∧
    ‖gammaE (a 0) * lineProp k₁‖ * ‖lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ‖ ≤
      C * (propSize k₁ * propSize k₃) ∧
    ‖gammaE (a 0) * lineProp k₁ * gammaE (a 1) * lineProp k₃‖ * ‖pauliE 1 u ρ‖ ≤
      C * (propSize k₁ * propSize k₃) := by
  obtain ⟨P, hP, hp⟩ := exists_pauli_bound
  refine ⟨100 * P, by positivity, fun k₁ k₃ a u ρ => ?_⟩
  have g1 := propSize_nonneg k₁
  have g3 := propSize_nonneg k₃
  have s1 := norm_lineProp k₁
  have s3 := norm_lineProp k₃
  have m : ∀ (A B : Mat) (p q : ℝ), ‖A‖ ≤ p → ‖B‖ ≤ q → ‖A * B‖ ≤ p * q := fun A B p q h h' =>
    (norm_mul_le _ _).trans (mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h))
  have g : ∀ (A : Mat) (μ : Fin 4) (p : ℝ), ‖A‖ ≤ p → ‖A * gammaE μ‖ ≤ p := fun A μ p h =>
    (norm_mul_gamma_le A μ).trans h
  have g' : ∀ (A : Mat) (μ : Fin 4) (p : ℝ), ‖A‖ ≤ p → ‖gammaE μ * A‖ ≤ p := fun A μ p h =>
    (norm_gamma_mul_le A μ).trans h
  have hG : 0 ≤ P * (propSize k₁ * propSize k₃) := by positivity
  have hG1 : 0 ≤ P * propSize k₁ := by positivity
  have hG3 : 0 ≤ P * propSize k₃ := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [electronLine_eq]
    refine (mat_trace_le _).trans ((mul_le_mul_of_nonneg_left
      (m _ _ _ _ (g _ _ _ (m _ _ _ _ (g _ _ _ (g' _ _ _ s1)) s3)) (hp u ρ)) zero_le_four).trans ?_)
    linarith
  · refine (mat_trace_le _).trans ((mul_le_mul_of_nonneg_left
      (m _ _ _ _ (g _ _ _ (m _ _ _ _ (g _ _ _ (norm_gammaE (a 0))) s3)) (hp u ρ))
        zero_le_four).trans ?_)
    linarith
  · refine (mat_trace_le _).trans ((mul_le_mul_of_nonneg_left
      (m _ _ _ _ (g _ _ _ (g _ _ _ (g' _ _ _ s1))) (hp u ρ)) zero_le_four).trans ?_)
    linarith
  · refine (m _ _ _ _ (g _ _ _ (m _ _ _ _ (g _ _ _ s1) s3)) (hp u ρ)).trans ?_
    linarith
  · refine (mul_le_mul (g' _ _ _ s1) (m _ _ _ _ (g _ _ _ s3) (hp u ρ)) (norm_nonneg _)
      (by positivity)).trans ?_
    linarith
  · refine (mul_le_mul (m _ _ _ _ (g _ _ _ (g' _ _ _ s1)) s3) (hp u ρ) (norm_nonneg _)
      (by positivity)).trans ?_
    linarith

/-! ### The three vertices -/

private theorem vertex_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ k₁ k₃ : E4,
    ∀ c ∈ ({(0, 1), (1, 2), (2, 3)} : Finset (Fin 4 × Fin 4)), ∀ a u ρ,
      ‖chordLine s c k₁ k₃ a u ρ - 1 / (4 * s) * electronLine 1 k₁ k₃ a u ρ‖ ≤
        C * (propSize k₁ * propSize k₃) * (outerScale k₁ k₃ / √s) := by
  obtain ⟨A, hA, hv⟩ := vertex_lead
  obtain ⟨B, hB, hl⟩ := line_sizes
  refine ⟨A * B, by positivity, fun s hs k₁ k₃ c hc a u ρ => ?_⟩
  obtain ⟨-, -, -, l1, l2, l3⟩ := hl k₁ k₃ a u ρ
  have hsq : 0 < √s := Real.sqrt_pos.2 hs.1
  have n1 := norm_nonneg k₁
  have n3 := norm_nonneg k₃
  have fin : ∀ (κ κ' : E4) (μ : Fin 4) (X Y : Mat),
      ‖X‖ * ‖Y‖ ≤ B * (propSize k₁ * propSize k₃) → 1 + ‖κ‖ + ‖κ'‖ ≤ outerScale k₁ k₃ →
      ‖(4 * (Real.pi : ℂ) ^ 2)⁻¹ * (∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * ∑ ν, trace (X *
        (gammaE ν * lineProp (κ + l) * gammaE μ * lineProp (κ' + l) * gammaE ν) * Y)) -
          1 / (4 * s) * trace (X * gammaE μ * Y)‖ ≤
        A * B * (propSize k₁ * propSize k₃) * (outerScale k₁ k₃ / √s) :=
    fun κ κ' μ X Y h1 h2 => by
      refine (hv s hs κ κ' μ X Y).trans ?_
      calc _ ≤ A * (B * (propSize k₁ * propSize k₃)) * (outerScale k₁ k₃ / √s) := by
            have := propSize_nonneg k₁; have := propSize_nonneg k₃
            gcongr
        _ = _ := by ring
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · have h := fin 0 k₁ (a 0) 1 (lineProp k₁ * gammaE (a 1) * lineProp k₃ * gammaE (a 2) *
      pauliE 1 u ρ) (by rwa [norm_one, one_mul]) (by rw [norm_zero, outerScale]; linarith)
    have e1 : ∀ l ν, lineWord (dressed (segment k₁ k₃) l ν 0 1) a u ρ =
        trace (1 * (gammaE ν * lineProp (0 + l) * gammaE (a 0) * lineProp (k₁ + l) * gammaE ν) *
          (lineProp k₁ * gammaE (a 1) * lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ)) :=
      fun l ν => by simp [lineWord, dressed, bare, segment, mul_assoc]
    have e2 : electronLine 1 k₁ k₃ a u ρ = trace (1 * gammaE (a 0) *
        (lineProp k₁ * gammaE (a 1) * lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ)) := by
      simp only [electronLine_eq, mul_assoc, one_mul]
    simp only [chordLine, e1]
    rw [e2]; exact h
  · have h := fin k₁ k₃ (a 1) (gammaE (a 0) * lineProp k₁) (lineProp k₃ * gammaE (a 2) *
      pauliE 1 u ρ) l2 le_rfl
    have e1 : ∀ l ν, lineWord (dressed (segment k₁ k₃) l ν 1 2) a u ρ =
        trace (gammaE (a 0) * lineProp k₁ * (gammaE ν * lineProp (k₁ + l) * gammaE (a 1) *
          lineProp (k₃ + l) * gammaE ν) * (lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ)) :=
      fun l ν => by simp [lineWord, dressed, bare, segment, mul_assoc]
    have e2 : electronLine 1 k₁ k₃ a u ρ = trace (gammaE (a 0) * lineProp k₁ * gammaE (a 1) *
        (lineProp k₃ * gammaE (a 2) * pauliE 1 u ρ)) := by
      simp only [electronLine_eq, mul_assoc]
    simp only [chordLine, e1]
    rw [e2]; exact h
  · have h := fin k₃ 0 (a 2) (gammaE (a 0) * lineProp k₁ * gammaE (a 1) * lineProp k₃)
      (pauliE 1 u ρ) l3 (by rw [norm_zero, outerScale]; linarith)
    have e1 : ∀ l ν, lineWord (dressed (segment k₁ k₃) l ν 2 3) a u ρ =
        trace (gammaE (a 0) * lineProp k₁ * gammaE (a 1) * lineProp k₃ * (gammaE ν *
          lineProp (k₃ + l) * gammaE (a 2) * lineProp (0 + l) * gammaE ν) * pauliE 1 u ρ) :=
      fun l ν => by simp [lineWord, dressed, bare, segment, mul_assoc]
    simp only [chordLine, e1]
    rw [electronLine_eq]; exact h

/-! ### The two self-energies -/

/-- The bounds of a self-energy place, from its exact form: `L` is the line without inner photon,
`Z` the line without the segment, `x = 1/|D|`. -/
private theorem self_small {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {k : E4} (hk : k ≠ 0) {K B g : ℝ}
    (hB : 0 ≤ B) (hg : 0 ≤ g) (hK : 1 + ‖k‖ ≤ K) {L Z : ℂ} (hL : ‖L‖ ≤ B * (propSize k * g))
    (hZ : ‖Z‖ ≤ B * g) :
    ‖selfF s (electronDen 1 k) * ((electronDen 1 k)⁻¹ * (2 * L - Z)) +
      selfB s (electronDen 1 k) * L‖ ≤ 5 * B * (propSize k * g) * (1 / s) ∧
    ‖selfF s (electronDen 1 k) * ((electronDen 1 k)⁻¹ * (2 * L - Z)) +
      selfB s (electronDen 1 k) * L + 1 / (4 * s) * L‖ ≤
        7 * B * (propSize k * g) * (K / √s) := by
  have hre : 0 ≤ (electronDen 1 k).re := by rw [electronDen_re]; exact sqE_nonneg k
  have hD := den_pos hk
  have hs0 := hs.1
  have hsq : 0 < √s := Real.sqrt_pos.2 hs0
  have hsq1 : √s ≤ 1 := Real.sqrt_le_one.2 hs.2
  have hK1 : 1 ≤ K := by linarith [norm_nonneg k]
  have f1 := (selfF_le hs0 hre).trans (min_le_left _ _)
  have f2 := (selfF_le hs0 hre).trans (min_le_right _ _)
  have b1 := selfB_le hs0 hre
  have b2 := selfB_add_le hs0 hre
  have gk := propSize_nonneg k
  have r0 := lineRoot_nonneg k
  have hGG : 0 ≤ B * (propSize k * g) := by positivity
  have x1 : ‖selfF s (electronDen 1 k) * (electronDen 1 k)⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ f2 hD.le
  have x2 : ‖selfF s (electronDen 1 k) * (electronDen 1 k)⁻¹‖ ≤ 2 / s * propSize k := by
    rw [norm_mul, norm_inv, ← lineRoot_sq]
    exact mul_le_mul f1 (lineRoot_sq_le_propSize k) (sq_nonneg _) (by positivity)
  have is1 : 1 ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith [hs.2]
  have is2 : 1 ≤ K / √s := by rw [le_div_iff₀ hsq]; linarith
  have split : selfF s (electronDen 1 k) * ((electronDen 1 k)⁻¹ * (2 * L - Z)) =
      2 * (selfF s (electronDen 1 k) * (electronDen 1 k)⁻¹ * L) -
        selfF s (electronDen 1 k) * (electronDen 1 k)⁻¹ * Z := by ring
  have y1 : ‖2 * (selfF s (electronDen 1 k) * (electronDen 1 k)⁻¹ * L)‖ ≤
      2 * (B * (propSize k * g)) := by
    rw [norm_mul, norm_mul, Complex.norm_two]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (mul_le_of_le_one_left (norm_nonneg _) x1).trans hL
  constructor
  · have y2 : ‖selfF s (electronDen 1 k) * (electronDen 1 k)⁻¹ * Z‖ ≤
        2 / s * propSize k * (B * g) := by
      rw [norm_mul]; exact mul_le_mul x2 hZ (norm_nonneg _) (by positivity)
    have y3 : ‖selfB s (electronDen 1 k) * L‖ ≤ 1 / (4 * s) * (B * (propSize k * g)) := by
      rw [norm_mul]; exact mul_le_mul b1 hL (norm_nonneg _) (by positivity)
    rw [split]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add y1 y2))
      y3).trans ?_)
    have e : 1 / (4 * s) = 1 / 4 * (1 / s) := by field_simp
    have e' : 2 / s = 2 * (1 / s) := by ring
    rw [e, e']
    nlinarith [mul_le_mul_of_nonneg_left is1 hGG]
  · have c1 : 1 ≤ 2 * K * propSize k := (one_le_scale hk hK).trans
      (mul_le_mul_of_nonneg_left (lineRoot_le_propSize k) (by linarith))
    have y2 : ‖selfF s (electronDen 1 k) * (electronDen 1 k)⁻¹ * Z‖ ≤
        2 * K * (B * (propSize k * g)) := by
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) x1).trans (hZ.trans ?_)
      have := mul_le_mul_of_nonneg_right c1 (mul_nonneg hB hg)
      linarith
    have sq1 : √‖electronDen 1 k‖ ≤ 2 * K := by
      have h1 := one_le_scale hk hK
      rw [lineRoot, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hD)] at h1
      linarith
    have b3 : ‖selfB s (electronDen 1 k) + 1 / (4 * s)‖ ≤ 2 * (K / √s) := by
      refine b2.trans ?_
      have : √‖electronDen 1 k‖ / (2 * √s) ≤ K / √s := by
        rw [div_le_div_iff₀ (by positivity) hsq]; nlinarith
      linarith
    have y3 : ‖(selfB s (electronDen 1 k) + 1 / (4 * s)) * L‖ ≤
        2 * (K / √s) * (B * (propSize k * g)) := by
      rw [norm_mul]; exact mul_le_mul b3 hL (norm_nonneg _) (by positivity)
    have hKs : K ≤ K / √s := by rw [le_div_iff₀ hsq]; nlinarith
    rw [split, add_assoc, ← add_mul]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add y1 y2))
      y3).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left is2 hGG, mul_le_mul_of_nonneg_left hKs hGG]

/-! ### The sum -/

private theorem radLine_split (s : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    radLine s k₁ k₃ a u ρ =
      (chordLine s (1, 1) k₁ k₃ a u ρ - massOne s * massPart 1 k₁ k₃ a u ρ) +
      (chordLine s (2, 2) k₁ k₃ a u ρ - massOne s * massPart 2 k₁ k₃ a u ρ) +
      (chordLine s (0, 1) k₁ k₃ a u ρ + chordLine s (0, 2) k₁ k₃ a u ρ +
        chordLine s (0, 3) k₁ k₃ a u ρ + chordLine s (1, 2) k₁ k₃ a u ρ +
        chordLine s (1, 3) k₁ k₃ a u ρ + chordLine s (2, 3) k₁ k₃ a u ρ) +
      waveOne s * electronLine 1 k₁ k₃ a u ρ := by
  have h : ∑ c ∈ chords, chordLine s c k₁ k₃ a u ρ = chordLine s (1, 1) k₁ k₃ a u ρ +
      (chordLine s (2, 2) k₁ k₃ a u ρ + (chordLine s (0, 1) k₁ k₃ a u ρ +
        (chordLine s (0, 2) k₁ k₃ a u ρ + (chordLine s (0, 3) k₁ k₃ a u ρ +
          (chordLine s (1, 2) k₁ k₃ a u ρ + (chordLine s (1, 3) k₁ k₃ a u ρ +
            chordLine s (2, 3) k₁ k₃ a u ρ)))))) := by
    rw [chords_eq, spans]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [radLine, h, massLine_eq]
  ring

/-- **The renormalized line at small photon parameter.** -/
theorem radLine_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 → ∀ a u ρ,
    ∀ s ∈ Ioc (0 : ℝ) 1, ‖radLine s k₁ k₃ a u ρ‖ ≤
      C * lineSize k₁ k₃ * min (1 / s) ((1 + ‖k₁‖ + ‖k₃‖) / √s) := by
  obtain ⟨A, hA, hlong⟩ := long_small
  obtain ⟨V, hV, hvert⟩ := vertex_small
  obtain ⟨B, hB, hline⟩ := line_sizes
  obtain ⟨E, hE, hall⟩ := chordLine_le
  set C₁ : ℝ := 12 * E + 9 * 13 * B with hC₁
  set C₂ : ℝ := 9 * (3 * A + 3 * V + 17 * B) with hC₂
  refine ⟨C₁ + C₂, by positivity, fun k₁ k₃ h₁ h₃ a u ρ s hs => ?_⟩
  have hs0 := hs.1
  have hsq : 0 < √s := Real.sqrt_pos.2 hs0
  have hsq1 : √s ≤ 1 := Real.sqrt_le_one.2 hs.2
  have hG := propSize_mul_le_lineSize h₁ h₃
  have g1 := propSize_nonneg k₁
  have g3 := propSize_nonneg k₃
  have n1 := norm_nonneg k₁
  have n3 := norm_nonneg k₃
  have hLS : 0 ≤ lineSize k₁ k₃ := by unfold lineSize; positivity
  obtain ⟨l0, z1, z2, -, -, -⟩ := hline k₁ k₃ a u ρ
  have l0' : ‖electronLine 1 k₁ k₃ a u ρ‖ ≤ B * (propSize k₃ * propSize k₁) := by
    rwa [mul_comm (propSize k₃)]
  obtain ⟨p1, q1⟩ := self_small hs h₁ hB g3 (K := outerScale k₁ k₃)
    (by rw [outerScale]; linarith) l0 z1
  obtain ⟨p2, q2⟩ := self_small hs h₃ hB g1 (K := outerScale k₁ k₃)
    (by rw [outerScale]; linarith) l0' z2
  rw [← massPart_one h₁, ← selfEnergy_one hs0 h₁] at p1 q1
  rw [← massPart_two k₁ h₃, ← selfEnergy_two hs0 k₁ h₃] at p2 q2
  have hw := waveOne_add_le hs0
  set L := electronLine 1 k₁ k₃ a u ρ
  set G := propSize k₁ * propSize k₃ with hGdef
  have hG0 : 0 ≤ G := mul_nonneg g1 g3
  rw [mul_comm (propSize k₃), ← hGdef] at p2 q2
  have is1 : 1 ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith [hs.2]
  have hsum := radLine_split s k₁ k₃ a u ρ
  have b1 : ‖radLine s k₁ k₃ a u ρ‖ ≤ C₁ * lineSize k₁ k₃ * (1 / s) := by
    have c := fun c hc => hall s hs0 k₁ k₃ h₁ h₃ c hc a u ρ
    have c01 := c (0, 1) (by decide); have c02 := c (0, 2) (by decide)
    have c03 := c (0, 3) (by decide); have c12 := c (1, 2) (by decide)
    have c13 := c (1, 3) (by decide); have c23 := c (2, 3) (by decide)
    have w1 : ‖(waveOne s : ℂ) * L‖ ≤ 3 * (1 / s) * (B * G) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ?_ l0 (norm_nonneg _) (by positivity)
      have e : 1 / (4 * s) = 1 / 4 * (1 / s) := by field_simp
      rw [e] at hw
      have := abs_le.1 hw
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    rw [hsum]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add p1 p2)) ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add c01 c02))
            c03)) c12)) c13)) c23)))) w1).trans ?_)
    have m1 : E * lineSize k₁ k₃ * (1 + 1 / s) ≤ E * lineSize k₁ k₃ * (2 * (1 / s)) := by
      gcongr; linarith
    have m2 : B * G * (1 / s) ≤ B * (9 * lineSize k₁ k₃) * (1 / s) := by gcongr
    rw [hC₁]
    linarith
  have b2 : ‖radLine s k₁ k₃ a u ρ‖ ≤
      C₂ * lineSize k₁ k₃ * (outerScale k₁ k₃ / √s) := by
    have c := fun c hc => hlong s hs k₁ k₃ h₁ h₃ c hc a u ρ
    have v := fun c hc => hvert s hs k₁ k₃ c hc a u ρ
    have c02 := c (0, 2) (by decide); have c03 := c (0, 3) (by decide)
    have c13 := c (1, 3) (by decide)
    have v01 := v (0, 1) (by decide); have v12 := v (1, 2) (by decide)
    have v23 := v (2, 3) (by decide)
    have is2 : 1 ≤ outerScale k₁ k₃ / √s := by
      rw [le_div_iff₀ hsq]; linarith [one_le_outerScale k₁ k₃]
    have w2 : ‖((waveOne s : ℂ) + 1 / (4 * s)) * L‖ ≤ 5 / 2 * (B * G) := by
      rw [norm_mul]
      refine mul_le_mul ?_ l0 (norm_nonneg _) (by norm_num)
      have e : (waveOne s : ℂ) + 1 / (4 * s) = ((waveOne s + 1 / (4 * s) : ℝ) : ℂ) := by
        push_cast; ring
      rw [e, Complex.norm_real]
      exact hw
    have e : radLine s k₁ k₃ a u ρ =
        (chordLine s (1, 1) k₁ k₃ a u ρ - massOne s * massPart 1 k₁ k₃ a u ρ +
          1 / (4 * s) * L) +
        (chordLine s (2, 2) k₁ k₃ a u ρ - massOne s * massPart 2 k₁ k₃ a u ρ +
          1 / (4 * s) * L) +
        (chordLine s (0, 1) k₁ k₃ a u ρ - 1 / (4 * s) * L) +
        (chordLine s (1, 2) k₁ k₃ a u ρ - 1 / (4 * s) * L) +
        (chordLine s (2, 3) k₁ k₃ a u ρ - 1 / (4 * s) * L) +
        chordLine s (0, 2) k₁ k₃ a u ρ + chordLine s (0, 3) k₁ k₃ a u ρ +
        chordLine s (1, 3) k₁ k₃ a u ρ + ((waveOne s : ℂ) + 1 / (4 * s)) * L := by
      rw [hsum]; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add q1 q2))
            v01)) v12)) v23)) c02)) c03)) c13)) w2).trans ?_)
    have m1 : B * G * 1 ≤ B * G * (outerScale k₁ k₃ / √s) := by gcongr
    have m2 : (3 * A + 3 * V + 17 * B) * G * (outerScale k₁ k₃ / √s) ≤
        (3 * A + 3 * V + 17 * B) * (9 * lineSize k₁ k₃) * (outerScale k₁ k₃ / √s) := by
      gcongr
    rw [hC₂]
    have : 0 ≤ B * G * (outerScale k₁ k₃ / √s) := by
      have := zero_le_one.trans is2; positivity
    linarith
  have hpos1 : 0 ≤ 1 / s := by positivity
  have hpos2 : 0 ≤ outerScale k₁ k₃ / √s := by
    have := zero_le_one.trans (one_le_outerScale k₁ k₃); positivity
  change _ ≤ _ * min (1 / s) (outerScale k₁ k₃ / √s)
  rcases le_total (1 / s) (outerScale k₁ k₃ / √s) with h | h
  · rw [min_eq_left h]
    refine b1.trans ?_
    gcongr
    linarith [(by positivity : 0 ≤ C₂)]
  · rw [min_eq_right h]
    refine b2.trans ?_
    gcongr
    linarith [(by positivity : 0 ≤ C₁)]

/-- At fixed momenta the renormalized line is at most of order `s ^ (-1 / 2)` at small `s`. -/
theorem radLine_zero {k₁ k₃ : E4} (h₁ : k₁ ≠ 0) (h₃ : k₃ ≠ 0) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : ∃ C : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, ‖radLine s k₁ k₃ a u ρ‖ ≤ C / √s := by
  obtain ⟨C, hC, h⟩ := radLine_small
  refine ⟨C * lineSize k₁ k₃ * (1 + ‖k₁‖ + ‖k₃‖), fun s hs =>
    (h k₁ k₃ h₁ h₃ a u ρ s hs).trans ?_⟩
  have hLS : 0 ≤ lineSize k₁ k₃ := by unfold lineSize; positivity
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
  ring

end QED.FourLoop.OpenPhoton

end
