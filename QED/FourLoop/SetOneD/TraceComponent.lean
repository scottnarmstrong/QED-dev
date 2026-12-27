/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceTable

/-!
# The components orthogonal to the external momentum agree

The closed loop is unchanged if two axes orthogonal to the external momentum are exchanged. The
exchange of the axes `a` and `2` is a conjugation of the Euclidean gamma matrices (`conjugate`), and
the loop momenta are exchanged in the integral. Hence `loopTensorAt 0`, up to the sign of the
metric, and `loopTensorAt 3` are equal to `loopTensorAt 2` (`component_swap`), and
`component_third` reduces `ComponentStatement` to the vanishing of the component along the external
momentum.
-/

@[expose] public section
open QED.WickModel QED.OrderNine
namespace QED.FourLoop.QuenchedLoop.Trace
noncomputable section
open Matrix Complex MeasureTheory QED.Dirac QED.Numerical.Level
open QED.ChainProof.RepsIntBB (slashC dotC denC numC epC)
open QED.PowerCounting
open QED.PowerCounting.Plane (point)
open QED.FourLoop.Turn QED.FourLoop.QuenchedLoop.Euclid
open QED.FourLoop.QuenchedLoop.Electron

variable {n r : ℕ} {a : Fin 4}

/-! ### The conjugation -/

/-- The factor between the gamma matrices and the Euclidean ones. -/
def weight : Fin 4 → ℂ := ![-I, 1, 1, 1]

/-- The Euclidean gamma matrices. -/
def euclid (μ : Fin 4) : Mat := weight μ • gamma μ

theorem weight_sq (μ : Fin 4) : weight μ * weight μ = sign μ := by
  fin_cases μ <;> simp [weight, sign, Minkowski.metric]

/-- The matrix that exchanges the axes `a` and `2`; its square is `2`. -/
def exchange (a : Fin 4) : Mat := parity * (euclid a - euclid 2)

theorem exchange_zero : exchange 0 =
    !![0, 0, -I, I; 0, 0, -I, -I; I, I, 0, 0; -I, I, 0, 0] := by
  ext i j
  rw [exchange, parity, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [euclid, gamma, weight]

theorem exchange_one : exchange 1 =
    !![0, 0, 0, 1 + I; 0, 0, 1 - I, 0; 0, 1 + I, 0, 0; 1 - I, 0, 0, 0] := by
  ext i j
  rw [exchange, parity, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [euclid, gamma, weight] <;> ring

theorem exchange_three : exchange 3 =
    !![0, 0, 1, I; 0, 0, -I, -1; 1, I, 0, 0; -I, -1, 0, 0] := by
  ext i j
  rw [exchange, parity, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [euclid, gamma, weight]

theorem axis_cases (h : a ≠ 2) : a = 0 ∨ a = 1 ∨ a = 3 := by
  revert h a
  decide

theorem exchange_sq (h : a ≠ 2) : exchange a * exchange a = (2 : ℂ) • (1 : Mat) := by
  rcases axis_cases h with rfl | rfl | rfl
  · rw [exchange_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · rw [exchange_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      linear_combination -I_sq
  · rw [exchange_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem exchange_euclid_zero (μ : Fin 4) :
    exchange 0 * euclid μ * exchange 0 = (2 : ℂ) • euclid (Equiv.swap 0 2 μ) := by
  rw [exchange_zero, euclid, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [euclid, gamma, weight, Equiv.swap_apply_def] <;> ring_nf

theorem exchange_euclid_one (μ : Fin 4) :
    exchange 1 * euclid μ * exchange 1 = (2 : ℂ) • euclid (Equiv.swap 1 2 μ) := by
  rw [exchange_one, euclid, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [euclid, gamma, weight, Equiv.swap_apply_def] <;> ring_nf <;> simp <;> ring_nf

theorem exchange_euclid_three (μ : Fin 4) :
    exchange 3 * euclid μ * exchange 3 = (2 : ℂ) • euclid (Equiv.swap 3 2 μ) := by
  rw [exchange_three, euclid, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [euclid, gamma, weight, Equiv.swap_apply_def] <;> ring_nf

theorem exchange_euclid (h : a ≠ 2) (μ : Fin 4) :
    exchange a * euclid μ * exchange a = (2 : ℂ) • euclid (Equiv.swap a 2 μ) := by
  rcases axis_cases h with rfl | rfl | rfl
  · exact exchange_euclid_zero μ
  · exact exchange_euclid_one μ
  · exact exchange_euclid_three μ

/-- Conjugation with `exchange a`. -/
def conjugate (a : Fin 4) (M : Mat) : Mat := (1 / 2 : ℂ) • (exchange a * M * exchange a)

theorem conjugate_one (h : a ≠ 2) : conjugate a 1 = 1 := by
  rw [conjugate, Matrix.mul_one, exchange_sq h, smul_smul]
  norm_num

theorem conjugate_mul (h : a ≠ 2) (A B : Mat) :
    conjugate a (A * B) = conjugate a A * conjugate a B := by
  have e : exchange a * A * exchange a * (exchange a * B * exchange a) =
      exchange a * A * (exchange a * exchange a) * B * exchange a := by
    simp only [Matrix.mul_assoc]
  rw [conjugate, conjugate, conjugate, Matrix.smul_mul, Matrix.mul_smul, e, exchange_sq h]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_one, Matrix.mul_assoc]
  norm_num

theorem conjugate_trace (h : a ≠ 2) (A : Mat) : (conjugate a A).trace = A.trace := by
  rw [conjugate, Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    exchange_sq h, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one, smul_smul]
  norm_num

theorem conjugate_sub (A B : Mat) : conjugate a (A - B) = conjugate a A - conjugate a B := by
  simp only [conjugate, Matrix.mul_sub, Matrix.sub_mul, smul_sub]

theorem conjugate_smul (c : ℂ) (A : Mat) : conjugate a (c • A) = c • conjugate a A := by
  simp only [conjugate, Matrix.mul_smul, Matrix.smul_mul, smul_comm c]

theorem conjugate_euclid (h : a ≠ 2) (μ : Fin 4) :
    conjugate a (euclid μ) = euclid (Equiv.swap a 2 μ) := by
  rw [conjugate, exchange_euclid h, smul_smul]
  norm_num

/-! ### The lines -/

/-- The exchange of the axes `a` and `2`. -/
def turnAxes (a : Fin 4) (v : Vec) : Vec := v ∘ Equiv.swap a 2

theorem slash_euclid (v : Vec) :
    slashC (point (turnPlane I) 0 v) = ∑ μ, (v μ : ℂ) • euclid μ := by
  have h (μ : Fin 4) : point (turnPlane I) 0 v μ = (if μ = 0 then I else 1) * v μ := by
    refine Fin.cases ?_ (fun j => ?_) μ <;>
      simp [point, turnPlane, Matrix.mulVec_diagonal, QED.ChainProof.RepsIntBB.cv, Fin.succ_ne_zero]
  simp only [slashC, h, euclid, Fin.sum_univ_four, Minkowski.metric, weight, smul_smul]
  simp
  module

theorem conjugate_sum (h : a ≠ 2) (v : Vec) :
    conjugate a (∑ μ, (v μ : ℂ) • euclid μ) = ∑ μ, (turnAxes a v μ : ℂ) • euclid μ := by
  have e : conjugate a (∑ μ, (v μ : ℂ) • euclid μ) =
      ∑ μ, (v μ : ℂ) • conjugate a (euclid μ) := by
    simp only [Fin.sum_univ_four, conjugate, Matrix.mul_add, Matrix.add_mul, smul_add,
      Matrix.mul_smul, Matrix.smul_mul, smul_comm (1 / 2 : ℂ)]
  rw [e, ← Equiv.sum_comp (Equiv.swap a 2)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [conjugate_euclid h, Equiv.swap_apply_self, turnAxes, Function.comp_apply]

theorem sq4_turn (v : Vec) : sq4 (turnAxes a v) = sq4 v :=
  Equiv.sum_comp (Equiv.swap a 2) fun μ => v μ ^ 2

theorem line_turn (h : a ≠ 2) (M : ℝ) (v : Vec) :
    euclidLine M (turnAxes a v) = conjugate a (euclidLine M v) := by
  rw [euclidLine, euclidLine, epC, epC, denC_euclid, denC_euclid, sq4_turn, conjugate_smul, numC,
    numC, conjugate_sub, conjugate_smul, conjugate_one h, slash_euclid, slash_euclid,
    conjugate_sum h]

theorem lineAfter_turn (x k : Vec) (q : Fin n → Vec) (l : List (Letter n)) :
    lineAfter (turnAxes a x) (turnAxes a k) (fun i => turnAxes a (q i)) l =
      turnAxes a (lineAfter x k q l) := by
  funext μ
  simp only [lineAfter, turnAxes, Pi.add_apply, Finset.sum_apply, Function.comp_apply]
  congr 1
  · split_ifs <;> rfl
  · exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl

/-! ### The words -/

/-- The matrix of a vertex with the Euclidean gamma matrices. -/
def letterEuclid (b : Fin 4) (ν : Fin n → Fin 4) : Letter n → Mat
  | .leg => euclid b
  | .light i => euclid (ν i)
  | .mass => 1

/-- The factor of a vertex. -/
def letterWeight (b : Fin 4) (ν : Fin n → Fin 4) : Letter n → ℂ
  | .leg => weight b
  | .light i => weight (ν i)
  | .mass => 1

/-- `wordProductAt` with the Euclidean gamma matrices. -/
def productEuclid (b : Fin 4) (M : ℝ) (x k : Vec) (q : Fin n → Vec) (ν : Fin n → Fin 4) :
    List (Letter n) → List (Letter n) → Mat
  | _, [] => 1
  | done, c :: l => letterEuclid b ν c * euclidLine M (lineAfter x k q (done ++ [c])) *
      productEuclid b M x k q ν (done ++ [c]) l

theorem product_weight (b : Fin 4) (M : ℝ) (x k : Vec) (q : Fin n → Vec) (ν : Fin n → Fin 4)
    (l done : List (Letter n)) : productEuclid b M x k q ν done l =
      (l.map (letterWeight b ν)).prod • wordProductAt b M x k q ν done l := by
  induction l generalizing done with
  | nil => simp [productEuclid, wordProductAt]
  | cons c l ih =>
    have h : letterEuclid b ν c = letterWeight b ν c • letterMatrixAt b ν c := by
      cases c <;> simp [letterEuclid, letterWeight, letterMatrixAt, euclid]
    rw [productEuclid, ih, h, wordProductAt, List.map_cons, List.prod_cons]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

theorem product_turn (h : a ≠ 2) (b : Fin 4) (M : ℝ) (x k : Vec) (q : Fin n → Vec)
    (ν : Fin n → Fin 4) (l done : List (Letter n)) :
    productEuclid (Equiv.swap a 2 b) M (turnAxes a x) (turnAxes a k) (fun i => turnAxes a (q i))
      (Equiv.swap a 2 ∘ ν) done l = conjugate a (productEuclid b M x k q ν done l) := by
  induction l generalizing done with
  | nil => rw [productEuclid, productEuclid, conjugate_one h]
  | cons c l ih =>
    have e : letterEuclid (Equiv.swap a 2 b) (Equiv.swap a 2 ∘ ν) c =
        conjugate a (letterEuclid b ν c) := by
      cases c <;> simp only [letterEuclid, conjugate_euclid h, conjugate_one h,
        Function.comp_apply]
    rw [productEuclid, productEuclid, ih, e, lineAfter_turn, line_turn h, conjugate_mul h,
      conjugate_mul h]

theorem weight_word {l : List (Letter n)} (hl : l ∈ loopWords n r) (b : Fin 4)
    (ν : Fin n → Fin 4) :
    weight b * (l.map (letterWeight b ν)).prod = sign b * ∏ i, sign (ν i) := by
  have h2 : ∀ L : List (Fin n), ((L.flatMap fun i => [Letter.light i, Letter.light i]).map
      (letterWeight b ν)).prod = (L.map fun i => sign (ν i)).prod := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih]
      simp [letterWeight, ← weight_sq]
  rw [((perm_letters hl).map _).prod_eq, letters, List.map_append, List.prod_append,
    List.map_cons, List.prod_cons, h2, List.map_replicate, List.prod_replicate, letterWeight,
    letterWeight, one_pow, mul_one, ← mul_assoc, weight_sq, ← List.ofFn_eq_map, List.prod_ofFn]

/-- The trace of a word with the Euclidean gamma matrices. -/
theorem trace_euclid {l : List (Letter n)} (hl : l ∈ loopWords n r) (b : Fin 4) (M : ℝ)
    (x k : Vec) (q : Fin n → Vec) : sign b * wordTraceAt b M x k q l =
      ∑ ν : Fin n → Fin 4,
        (euclid b * euclidLine M (lineAfter x k q []) * productEuclid b M x k q ν [] l).trace := by
  rw [wordTraceAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [product_weight, euclid]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have := weight_word hl b ν
  simp only [sign] at this ⊢
  linear_combination -(gamma b * euclidLine M (lineAfter x k q []) *
    wordProductAt b M x k q ν [] l).trace * this

/-- **Exchange of two axes in the trace of a word.** -/
theorem trace_turn (h : a ≠ 2) {l : List (Letter n)} (hl : l ∈ loopWords n r) (b : Fin 4)
    (M : ℝ) (x k : Vec) (q : Fin n → Vec) :
    sign (Equiv.swap a 2 b) * wordTraceAt (Equiv.swap a 2 b) M (turnAxes a x) (turnAxes a k)
      (fun i => turnAxes a (q i)) l = sign b * wordTraceAt b M x k q l := by
  rw [trace_euclid hl, trace_euclid hl,
    ← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.swap a 2))]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have e : Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.swap a 2) ν = Equiv.swap a 2 ∘ ν := rfl
  rw [e, product_turn h, lineAfter_turn, line_turn h, ← conjugate_euclid h, ← conjugate_mul h,
    ← conjugate_mul h, conjugate_trace h]

/-! ### The integral -/

/-- The exchange of the axes `a` and `2` in all loop momenta. -/
def turnLoops (n : ℕ) (a : Fin 4) : (Vec × (Fin n → Vec)) ≃ᵐ (Vec × (Fin n → Vec)) :=
  (MeasurableEquiv.arrowCongr' (Equiv.swap a 2) (MeasurableEquiv.refl ℝ)).prodCongr
    (MeasurableEquiv.piCongrRight fun _ =>
      MeasurableEquiv.arrowCongr' (Equiv.swap a 2) (MeasurableEquiv.refl ℝ))

theorem turnLoops_apply (z : Vec × (Fin n → Vec)) :
    turnLoops n a z = (turnAxes a z.1, fun i => turnAxes a (z.2 i)) := by
  have h (v : Vec) : MeasurableEquiv.arrowCongr' (Equiv.swap a 2) (MeasurableEquiv.refl ℝ) v =
      turnAxes a v := by
    funext μ
    change v ((Equiv.swap a 2).symm μ) = v (Equiv.swap a 2 μ)
    rw [Equiv.symm_swap]
  exact Prod.ext (h _) (funext fun i => h _)

theorem turnLoops_preserving : MeasurePreserving (turnLoops n a) volume volume := by
  have h : MeasurePreserving
      (MeasurableEquiv.arrowCongr' (Equiv.swap a 2) (MeasurableEquiv.refl ℝ)) volume volume :=
    volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)
  exact h.prod (volume_preserving_pi fun _ => h)

/-- The components `a` and `2` agree if the exchange of these axes fixes the external momentum. -/
theorem component_exchange (h : a ≠ 2) (X : Params) (t : Fin n → ℝ) {κ : ℝ}
    (hk : turnAxes a ![0, κ, 0, 0] = ![0, κ, 0, 0]) :
    Minkowski.metric a a * loopTensorAt a X n r t κ = loopTensorAt 2 X n r t κ := by
  have h2 : sign 2 = 1 := by simp [sign, Minkowski.metric]
  have hs : Equiv.swap a 2 2 = a := Equiv.swap_apply_right a 2
  have key (z : Vec × (Fin n → Vec)) : sign a * loopIntegrandAt a X n r t κ (turnLoops n a z) =
      loopIntegrandAt 2 X n r t κ z := by
    rw [turnLoops_apply]
    have hq (i : Fin n) : ∑ j, turnAxes a (z.2 i) j ^ 2 = ∑ j, z.2 i j ^ 2 := sq4_turn _
    simp only [loopIntegrandAt, hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun l hl => ?_
    have := trace_turn h hl 2 (relMass X f) z.1 ![0, κ, 0, 0] z.2
    rw [hk, hs, h2, one_mul] at this
    rw [← this]
    ring
  have e : (Minkowski.metric a a : ℂ) * ∫ z, loopIntegrandAt a X n r t κ z =
      ∫ z, loopIntegrandAt 2 X n r t κ z := by
    rw [← (turnLoops_preserving (n := n) (a := a)).integral_comp
      (turnLoops n a).measurableEmbedding, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ key)
  have e' := congrArg Complex.re e
  have hr : (Minkowski.metric a a : ℂ) = (((Minkowski.metric a a : ℝ)) : ℂ) := by norm_cast
  rw [hr, re_ofReal_mul] at e'
  rw [loopTensorAt, loopTensorAt, ← e']
  ring

/-- **The components `a` and `2` agree**, for an axis `a` orthogonal to the external momentum. -/
theorem component_swap (h : a = 0 ∨ a = 3) (X : Params) (t : Fin n → ℝ) (κ : ℝ) :
    Minkowski.metric a a * loopTensorAt a X n r t κ = loopTensorAt 2 X n r t κ := by
  refine component_exchange (by rcases h with rfl | rfl <;> decide) X t ?_
  rcases h with rfl | rfl <;> funext μ <;> fin_cases μ <;> simp [turnAxes, Equiv.swap_apply_def]

/-- At zero external momentum the component along the axis `1` agrees with the others. -/
theorem component_zero (X : Params) (t : Fin n → ℝ) :
    loopTensorAt 1 X n r t 0 = loopTensorAt 2 X n r t 0 := by
  have h := component_exchange (n := n) (r := r) (a := 1) (by decide) X t (κ := 0) (by
    funext μ
    fin_cases μ <;> simp [turnAxes, Equiv.swap_apply_def])
  have h1 : (Minkowski.metric 1 1 : ℝ) = 1 := by simp [Minkowski.metric]
  rwa [h1, one_mul] at h

/-- A component orthogonal to the external momentum is a third of the trace, if the component
along the external momentum vanishes. -/
theorem component_third (X : Params) (t : Fin n → ℝ) (κ : ℝ)
    (h : loopTensorAt 1 X n r t κ = 0) : loopTensorAt 2 X n r t κ =
      1 / 3 * ∑ a, Minkowski.metric a a * loopTensorAt a X n r t κ := by
  have h0 := component_swap (n := n) (r := r) (a := 0) (.inl rfl) X t κ
  have h3 := component_swap (n := n) (r := r) (a := 3) (.inr rfl) X t κ
  have h2 : (Minkowski.metric 2 2 : ℝ) = 1 := by simp [Minkowski.metric]
  rw [Fin.sum_univ_four, h0, h3, h, h2]
  ring

end
end QED.FourLoop.QuenchedLoop.Trace
end
