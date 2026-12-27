/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopLabelRouteInt

/-!
# The places of the inner photon as traces with five free sites

A place of the inner photon is a sum of traces `five N Y`, in which the five sites `N` are free
matrices and the matrices `Y` between them contain the propagators and the two ends of the inner
photon.

* `five_sum`: the trace is linear in each site;
* `five_turn`: the trace in the reversed order;
* `between`, `placeSum`: the matrices `Y`, and the sum over the ends of the inner photon;
* `subPlace_eq`: `subPlace` is this sum for the propagators of mass `1`;
* `placeSum_sum`: the sum over the five free sites with coefficients;
* `subPlace_turn`, `placeInt_turn`: a place in the reversed loop.
-/

@[expose] public section

open MeasureTheory QED.TotalProof.Lbl Matrix

namespace QED.FourLoop.LoopB.Labels

open QED.FourLoop.Ring

/-! ### Traces with five free sites -/

/-- **The trace is linear in each site.** -/
theorem five_sum (c : Fin 5 → Fin 4 → ℂ) (Y : Fin 5 → Mat) :
    ∑ m : Fin 5 → Fin 4, (∏ j, c j (m j)) * five (fun j => gammaE (m j)) Y =
      five (fun j => ∑ μ, c j μ • gammaE μ) Y := by
  let f : MultilinearMap ℂ (fun _ : Fin 5 => Mat) ℂ :=
    (traceLinearMap (Fin 4) ℂ ℂ).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℂ 5 Mat).compLinearMap fun j => LinearMap.mulRight ℂ (Y j))
  have hf (N : Fin 5 → Mat) : f N = five N Y := by simp [f, five, ringProd]
  rw [← hf, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← hf, f.map_smul_univ, smul_eq_mul]

/-- A multiple of the matrix of charge conjugation. -/
private noncomputable def turnP : Mat := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

private theorem turnP_mul_self : turnP * turnP = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [turnP, Matrix.mul_apply, Fin.sum_univ_four]

/-- Transposition followed by a conjugation: this reverses products and changes the sign of `γ`. -/
@[no_expose] noncomputable def turnM (X : Mat) : Mat := -(turnP * Xᵀ * turnP)

theorem turnM_mul (X Y : Mat) : turnM (X * Y) = turnM Y * turnM X := by
  have h : turnP * Yᵀ * turnP * (turnP * Xᵀ * turnP) =
      turnP * Yᵀ * (turnP * turnP) * Xᵀ * turnP := by simp only [Matrix.mul_assoc]
  simp only [turnM, transpose_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [h, turnP_mul_self]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]

theorem trace_turnM (X : Mat) : trace (turnM X) = trace X := by
  rw [turnM, trace_neg, trace_mul_comm, ← Matrix.mul_assoc, turnP_mul_self, Matrix.neg_mul,
    Matrix.one_mul, trace_neg, neg_neg, trace_transpose]

theorem turnM_gammaE (μ : Fin 4) : turnM (gammaE μ) = -gammaE μ := by
  ext a b
  simp only [turnM, Matrix.neg_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases a <;> fin_cases b <;> simp [turnP, gammaE, Dirac.gamma]

private theorem turnM_smul (c : ℂ) (X : Mat) : turnM (c • X) = c • turnM X := by
  simp only [turnM, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]

private theorem turnM_add (X Y : Mat) : turnM (X + Y) = turnM X + turnM Y := by
  simp only [turnM, transpose_add, Matrix.mul_add, Matrix.add_mul, neg_add]

theorem turnM_slashE (v : Fin 4 → ℂ) : turnM (slashE v) = slashE (-v) := by
  simp only [slashE, Fin.sum_univ_four, turnM_add, turnM_smul, turnM_gammaE, Pi.neg_apply,
    neg_smul, smul_neg]

theorem turnM_propE (p : E4) : turnM (propE p) = propE (-p) := by
  have h1 : turnM 1 = 1 := by
    rw [turnM, transpose_one, Matrix.mul_one, turnP_mul_self, neg_neg]
  have h2 : castE (-p) = -castE p := by
    funext μ
    simp [castE]
  have h3 : sqE (-p) = sqE p := by simp [sqE]
  have h4 (v : Fin 4 → ℂ) : numE 1 (-v) = 1 + slashE v := by
    simp [numE, slashE]
  have h5 (v : Fin 4 → ℂ) : numE 1 v = 1 + slashE (-v) := by
    simp [numE, slashE, sub_eq_add_neg]
  rw [propE, propE, turnM_smul, h2, h3, h4, h5, turnM_add, h1, turnM_slashE, neg_neg]

/-- **The trace read backwards.** -/
theorem five_turn (m : Fin 5 → Fin 4) (Y : Fin 5 → Mat) :
    five (fun j => gammaE (m (-j))) (fun j => turnM (Y (4 - j))) =
      -five (fun j => gammaE (m j)) Y := by
  rw [five_eq, five_eq]
  conv_rhs => rw [← trace_turnM]
  simp only [turnM_mul, turnM_gammaE]
  conv_lhs => rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, trace_neg, Matrix.mul_assoc]
  rfl

/-! ### The matrices between the sites -/

section Between

variable {G : Type*} [AddCommGroup G] (S T : G → Mat) (P : Fin 5 → G) (l : G)

/-- The matrices between the sites for the place `p`, the matrix `X` of the two ends of
the inner photon and one term
`b`. The propagator is `S`, the slash is `T`. -/
noncomputable def between (X : Mat) (b : Bool) (p : Place) : Fin 5 → Mat :=
  let c (q : G) : G := if b then q + l else l
  ![Function.update (S ∘ P) p.2 (S (P p.2) * (X *
      (S l * T (P p.2) * S l * T (P p.2) * S (P p.2 + l)) * X) * S (P p.2)),
    Function.update (Function.update (S ∘ P) (p.2 - 1)
      (S (P (p.2 - 1)) * (X * S (c (P (p.2 - 1)))))) p.2
        (S (c (P p.2)) * X * S (P p.2)),
    Function.update (Function.update (Function.update (S ∘ P) (p.2 - 1)
      (S (P (p.2 - 1)) * (X * S (P (p.2 - 1) + l)))) p.2 (S (P p.2 + l))) (p.2 + 1)
        (S (P (p.2 + 1) + l) * X * S (P (p.2 + 1)))] p.1

/-- The coefficient of the term `b`. -/
def betweenSign (b : Bool) (p : Place) : ℂ := if b then 1 else if p.1 = 1 then -1 else 0

/-- **A place of the inner photon** with the five free sites `N`. -/
noncomputable def placeSum (N : Fin 5 → Mat) (p : Place) : ℂ :=
  ∑ ν, ∑ b, betweenSign b p * five N (between S T P l (gammaE ν) b p)

end Between

private theorem trace_move (A B X : Mat) : (A * (B * X)).trace = (X * (A * B)).trace := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]

theorem subPlace_eq (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) (p : Place) :
    subPlace m P l p =
      placeSum propE (fun q => slashE (castE q)) P l (fun j => gammaE (m j)) p := by
  obtain ⟨k, j⟩ := p
  have h4 : (-1 : Fin 5) = 4 := rfl
  fin_cases k <;> fin_cases j
  case «1».«0» =>
    simp only [subPlace, placeSum, between, betweenSign, five_eq, Joint.vertSub, vertE, props,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_sub, h4]
    simp [Finset.sum_mul, Matrix.mul_assoc, Matrix.sub_mul, trace_sum]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ν _ => ?_)
      (congrArg _ (Finset.sum_congr rfl fun ν _ => ?_)) <;>
    · rw [trace_move (gammaE ν)]
      simp only [Matrix.mul_assoc]
  case «2».«0» =>
    simp only [subPlace, placeSum, between, betweenSign, five_eq, pairFive, props,
      Fin.isValue, Fin.zero_eta, zero_sub, h4]
    simp [Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [trace_move (gammaE ν)]
    simp only [Matrix.mul_assoc, props]
  case «1».«1» | «1».«2» | «1».«3» | «1».«4» =>
    simp [subPlace, placeSum, between, betweenSign, five_eq, Joint.vertSub, vertE, props,
      Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.mul_sub, trace_sum]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  all_goals
    simp [subPlace, placeSum, between, betweenSign, five_eq, Joint.selfSub, pairFive, props,
      Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc, trace_sum]

/-- The five free sites are summed with the coefficients `c`. -/
theorem placeSum_sum {G : Type*} [AddCommGroup G] (S T : G → Mat) (P : Fin 5 → G) (l : G)
    (p : Place) (c : Fin 5 → Fin 4 → ℂ) :
    ∑ m : Fin 5 → Fin 4, (∏ j, c j (m j)) * placeSum S T P l (fun j => gammaE (m j)) p =
      placeSum S T P l (fun j => ∑ μ, c j μ • gammaE μ) p := by
  simp only [placeSum, ← five_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _

/-! ### The reversed loop -/

/-- The remainder of the propagator, with the factors in the reversed order. -/
private theorem rest_comm (p l : E4) : propE l * slashE (castE p) * propE l * slashE (castE p) *
    propE (p + l) = propE (p + l) * slashE (castE p) * propE l * slashE (castE p) * propE l := by
  have h1 := Joint.propE_step p l
  have h2 : propE (p + l) * slashE (castE p) * propE l = propE l - propE (p + l) := by
    have h := propE_sub (p + l) l
    have e : castE (l - (p + l)) = -castE p := by
      funext μ
      simp [castE]
    have e' : slashE (-castE p) = -slashE (castE p) := by simp [slashE]
    rw [e, e', Matrix.mul_neg, Matrix.neg_mul] at h
    rw [← neg_sub, h, neg_neg]
  have h3 : propE l * slashE (castE p) * propE (p + l) = propE l - propE (p + l) := by
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    exact h1
  calc _ = propE l * slashE (castE p) * (propE l * slashE (castE p) * propE (p + l)) := by
        simp only [Matrix.mul_assoc]
    _ = propE (p + l) * slashE (castE p) * propE l * slashE (castE p) * propE l := by
        rw [h3, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h3, h2]

/-- The place in the reversed loop. -/
def turnPlace (p : Place) : Place :=
  (p.1, if p.1 = 1 then ![0, 4, 3, 2, 1] p.2 else ![4, 3, 2, 1, 0] p.2)

private theorem between_turn (P : Fin 5 → E4) (l : E4) (ν : Fin 4) (b : Bool) (p : Place)
    (i : Fin 5) : between propE (fun q => slashE (castE q)) (fun j => -P (4 - j)) (-l) (-gammaE ν)
      b (turnPlace p) i =
        turnM (between propE (fun q => slashE (castE q)) P l (gammaE ν) b p (4 - i)) := by
  have e (q : E4) : castE (-q) = -castE q := by
    funext μ
    simp [castE]
  have h (q : E4) : -q + -l = -(q + l) := (neg_add q l).symm
  have h4 : (-1 : Fin 5) = 4 := rfl
  obtain ⟨k, j⟩ := p
  fin_cases k
  · have h' (q : E4) (A : Mat) := congrArg (· * A) (rest_comm q l)
    simp only [Matrix.mul_assoc] at h'
    fin_cases j <;> fin_cases i <;>
      simp [between, turnPlace, turnM_mul, turnM_gammaE, turnM_propE, turnM_slashE, e, h,
        Matrix.mul_assoc, h']
  · fin_cases j <;> fin_cases i <;> cases b <;>
      simp [between, turnPlace, turnM_mul, turnM_gammaE, turnM_propE, h, Matrix.mul_assoc, h4]
  · fin_cases j <;> fin_cases i <;>
      simp [between, turnPlace, turnM_mul, turnM_gammaE, turnM_propE, h, Matrix.mul_assoc, h4]

private theorem five_between_neg {G : Type*} [AddCommGroup G] (S T : G → Mat) (P : Fin 5 → G)
    (l : G) (X : Mat) (b : Bool) (p : Place) (N : Fin 5 → Mat) :
    five N (between S T P l (-X) b p) = five N (between S T P l X b p) := by
  obtain ⟨k, j⟩ := p
  have h4 : (-1 : Fin 5) = 4 := rfl
  fin_cases k <;> fin_cases j <;> simp [between, five_eq, h4]

/-- **A place in the reversed loop.** -/
theorem subPlace_turn (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) (p : Place) :
    subPlace (fun j => m (-j)) (fun j => -P (4 - j)) (-l) (turnPlace p) = -subPlace m P l p := by
  simp only [subPlace_eq, placeSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_neg, ← five_turn, ← five_between_neg, betweenSign, betweenSign]
  congr 2
  exact funext fun i => between_turn P l ν b p i

/-- **The integral of a place in the reversed loop.** -/
theorem placeInt_turn (m : Fin 5 → Fin 4) (q : Fin 5 → E4) (p : Place) :
    placeInt (fun j => m (-j)) (fun j => -q (4 - j)) (turnPlace p) = -placeInt m q p := by
  have hm : MeasurePreserving fun x : E4 × E4 => (-x.1, -x.2) :=
    (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  have he : MeasurableEmbedding fun x : E4 × E4 => (-x.1, -x.2) :=
    ((MeasurableEquiv.neg E4).prodCongr (MeasurableEquiv.neg E4)).measurableEmbedding
  rw [placeInt, placeInt, ← hm.integral_comp he, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h : (fun j => -x.1 + -q (4 - j)) = fun j => -(x.1 + q (4 - j)) := by
    funext j
    simp [add_comm]
  have h2 : photonE (-x.2) = photonE x.2 := by simp [photonE, sqE]
  simp only [h, h2, ← mul_neg]
  rw [← subPlace_turn m (fun j => x.1 + q j) x.2 p]

end QED.FourLoop.LoopB.Labels

end
