/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InvariantFormB
public import QED.FourLoop.SetFour.LoopJointTensor

/-!
# The two-loop tensor of group IV(b) is real

One matrix `turnC` intertwines each `gammaE μ` with its complex conjugate. So the trace of each
product of the matrices `gammaE`, of slashes of real momenta and of propagators is real.

* `RealMat`: the matrices `M` with `turnC * conj M = M * turnC`, with `RealMat.conj_trace`;
* `conj_subRing`, `conj_massRing_self`: the integrands are real at each point;
* `conj_renTensor`: the renormalized tensor is real;
* `loopPairing_eq`: the contraction with a monomial is equal to its real part `loopPairing`.
-/

@[expose] public section

open MeasureTheory Matrix ComplexConjugate
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB.Labels

open QED.FourLoop.Ring

/-! ### Matrices with a real trace -/

/-- The matrix that takes the conjugate of `gammaE μ` into `gammaE μ`. -/
def turnC : Mat := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

private theorem turnC_sq : turnC * turnC = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnC, Matrix.mul_apply, Fin.sum_univ_four]

/-- The matrices that `turnC` intertwines with their complex conjugates. -/
def RealMat (M : Mat) : Prop := turnC * M.map conj = M * turnC

namespace RealMat

variable {M N : Mat}

theorem one : RealMat 1 := by simp [RealMat]

theorem gamma (μ : Fin 4) : RealMat (gammaE μ) := by
  rw [RealMat]
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [turnC, gammaE, QED.Dirac.gamma, Matrix.mul_apply, Fin.sum_univ_four]

theorem mul (hM : RealMat M) (hN : RealMat N) : RealMat (M * N) := by
  rw [RealMat] at *
  rw [Matrix.map_mul, ← mul_assoc, hM, mul_assoc, hN, mul_assoc]

theorem add (hM : RealMat M) (hN : RealMat N) : RealMat (M + N) := by
  rw [RealMat] at *
  rw [Matrix.map_add _ (map_add conj), mul_add, hM, hN, add_mul]

theorem smul (c : ℝ) (hM : RealMat M) : RealMat ((c : ℂ) • M) := by
  rw [RealMat] at *
  have h : ((c : ℂ) • M).map conj = (c : ℂ) • M.map conj := by
    ext i j
    simp
  rw [h, mul_smul_comm, hM, smul_mul_assoc]

theorem sub (hM : RealMat M) (hN : RealMat N) : RealMat (M - N) := by
  have h := hM.add (hN.smul (-1))
  simpa [sub_eq_add_neg] using h

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Mat} (h : ∀ i ∈ s, RealMat (f i)) :
    RealMat (∑ i ∈ s, f i) :=
  Finset.sum_induction f RealMat (fun _ _ => add) (by simp [RealMat]) h

theorem slash (p : E4) : RealMat (slashE (castE p)) :=
  sum fun μ _ => (gamma μ).smul (p μ)

theorem prop (p : E4) : RealMat (propE p) := by
  have h : RealMat (numE 1 (castE p)) := (one.smul 1).sub (slash p)
  rw [propE, ← Complex.ofReal_inv]
  exact h.smul _

/-- The trace is real. -/
theorem conj_trace (h : RealMat M) : conj M.trace = M.trace := by
  have h1 : (M.map conj).trace = conj M.trace := by simp [Matrix.trace]
  have h2 : (turnC * M.map conj * turnC).trace = (M * turnC * turnC).trace := by rw [h]
  rw [trace_mul_comm, ← mul_assoc, turnC_sq, mul_assoc M, turnC_sq, neg_one_mul, mul_neg, mul_one,
    trace_neg, trace_neg, neg_inj] at h2
  rw [← h1, h2]

theorem five {N S : Fin 5 → Mat} (hN : ∀ i, RealMat (N i)) (hS : ∀ i, RealMat (S i)) :
    conj (five N S) = QED.FourLoop.LoopB.five N S := by
  have h (i : Fin 5) := (hN i).mul (hS i)
  rw [five_eq]
  exact ((h 0).mul ((h 1).mul ((h 2).mul ((h 3).mul (h 4))))).conj_trace

theorem update {N : Fin 5 → Mat} (hN : ∀ i, RealMat (N i)) (j : Fin 5) (hM : RealMat M)
    (i : Fin 5) : RealMat (Function.update N j M i) := by
  by_cases h : i = j
  · subst h
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact hN i

end RealMat

/-! ### The integrands -/

private theorem conj_subFive (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) :
    conj (Joint.subFive m P l) = Joint.subFive m P l := by
  have hg (i : Fin 5) := RealMat.gamma (m i)
  have hp (i : Fin 5) : RealMat (props P i) := RealMat.prop (P i)
  have hv (N : Mat) (hN : RealMat N) (p p' : E4) : RealMat (vertE N p p' l) :=
    RealMat.sum fun ν _ =>
      ((((RealMat.gamma ν).mul (.prop _)).mul hN).mul (.prop _)).mul (.gamma ν)
  have hs (p : E4) : RealMat (Joint.selfSub p l) := RealMat.sum fun ν _ =>
    ((RealMat.gamma ν).mul ((((RealMat.prop l).mul (.slash p)).mul (.prop l)).mul (.slash p) |>.mul
      (.prop _))).mul (.gamma ν)
  simp only [Joint.subFive, pairFive, map_sum, map_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · congr 1
    · exact RealMat.five hg (.update hp j (((RealMat.prop _).mul (hs _)).mul (.prop _)))
    · exact RealMat.five (.update hg j ((hv _ (hg j) _ _).sub (hv _ (hg j) _ _))) hp
  · refine Finset.sum_congr rfl fun ν _ => ?_
    exact RealMat.five (.update (.update hg j (((RealMat.gamma ν).mul (.prop _)).mul (hg j))) _
      (((hg _).mul (.prop _)).mul (.gamma ν))) (.update hp j (.prop _))

private theorem conj_massFive (m : Fin 5 → Fin 4) (P : Fin 5 → E4) :
    conj (massFive (fun i => gammaE (m i)) P) = massFive (fun i => gammaE (m i)) P := by
  simp only [massFive, map_sum]
  exact Finset.sum_congr rfl fun j _ => RealMat.five (fun i => .gamma (m i))
    (.update (fun i => .prop (P i)) j ((RealMat.prop _).mul (.prop _)))

private theorem conj_wordCoeff (i : Fin 6) (t : Fin 4) : conj (wordCoeff i t) = wordCoeff i t := by
  unfold wordCoeff
  split_ifs <;> simp

/-- The subtracted integrand is real. -/
theorem conj_subRing (k₁ k₃ L l : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (Joint.subRing k₁ k₃ L l a u ρ) = Joint.subRing k₁ k₃ L l a u ρ := by
  simp only [Joint.subRing, map_sum, map_mul, conj_wordCoeff, conj_subFive]

/-- The integrand with a mass insertion is real. -/
theorem conj_massRing_self (k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (massRing k₁ k₃ L a u ρ) = massRing k₁ k₃ L a u ρ := by
  simp only [massRing_eq, map_sum, map_mul, conj_wordCoeff, conj_massFive]

/-! ### The tensor -/

private theorem conj_massTensor (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (massTensor k₁ k₃ a u ρ) = massTensor k₁ k₃ a u ρ := by
  simp only [massTensor, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj,
    conj_massRing_self]

/-- **The renormalized tensor is real.** -/
theorem conj_renTensor (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    conj (renTensor k₁ k₃ a u ρ) = renTensor k₁ k₃ a u ρ := by
  simp only [Joint.renTensor_eq, map_add, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj,
    conj_subRing, conj_massTensor]

/-- The contraction of the antisymmetric part with a monomial is equal to its real part. -/
theorem monoPairing_eq_re (k₁ k₃ : E4) (l : Fin 19) :
    ((monoPairing k₁ k₃ (antisym (renTensor k₁ k₃)) l).re : ℂ) =
      monoPairing k₁ k₃ (antisym (renTensor k₁ k₃)) l := by
  refine Complex.conj_eq_iff_re.1 ?_
  simp only [monoPairing, antisym, map_sum, map_mul, map_div₀, map_sub, Complex.conj_ofReal,
    conj_renTensor, map_ofNat]

/-- **`loopPairing` is the contraction itself**, as a complex number. -/
theorem loopPairing_eq (q : ℝ × ℝ × ℝ) (l : Fin 19) : (loopPairing q l : ℂ) =
    monoPairing (refOne q.1) (refThree q.2.1 q.2.2)
      (antisym (renTensor (refOne q.1) (refThree q.2.1 q.2.2))) l :=
  monoPairing_eq_re _ _ l

end QED.FourLoop.LoopB.Labels

end
