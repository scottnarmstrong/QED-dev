/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphPower
public import QED.FourLoop.SetOneD.RowsLine

/-!
# A counterterm next to a propagator

At every `ε ≠ 0` and all momenta, for one flavour,
`(self-energy counterterm) * propagator = -e² d₂ (1 + i ε / D) + (dm - d₂) * (mass insertion)`,
where `D` is the denominator of the propagator (`kinetic_mul_prop`).

* `ring_insert`, `line_insert`: the same splitting for a site inserted in a loop of four lines or in
  an open line of three vertices;
* `ring_scale`, `line_scale`: a factor at one site.

`GraphCounter` applies this to the graphs of IV(b) and IV(c).
-/

@[expose] public section

open QED.WickModel
open QED.ChainPilot.Mixed (Id light realize)
open QED.ChainPilot.Marked (Rule openNode)
open QED.OrderNine QED.TwoLoop
open QED.FourLoop.QuenchedLoop.Rows (unitMass massShift Even)
open QED.OneLoop (electronPropagator)
open Complex

namespace QED.FourLoop.Ring

/-! ### One line -/

/-- The Feynman denominator `k² + M² - i ε`. -/
noncomputable def feyn (M ε : ℝ) (k : Momentum) : ℂ :=
  ((Minkowski.dot k k + M ^ 2 : ℝ) : ℂ) - (ε : ℂ) * I

theorem feyn_ne_zero {M ε : ℝ} (hε : ε ≠ 0) (k : Momentum) : feyn M ε k ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp only [feyn, sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero,
    zero_sub, zero_im, neg_eq_zero] at this
  exact hε this

/-- **A self-energy counterterm times the propagator next to it.** -/
theorem kinetic_mul_prop (P : Params) (D : Ct) (f : Fields) {b : ℕ} (μ : Id) (d : Fin b → Id)
    {ε : ℝ} (hε : ε ≠ 0) (k : Momentum) :
    siteMat P D f μ d k .kinetic * propMat ((flavors P).mass f) ε k =
      (-((P.e ^ 2 * D.d₂ f 0 : ℝ) : ℂ) * (1 + I * ε * (feyn ((flavors P).mass f) ε k)⁻¹)) •
          (1 : Mat) +
        ((D.dm f 0 - D.d₂ f 0 : ℝ) : ℂ) •
          (siteMat P unitMass f μ d k .kinetic * propMat ((flavors P).mass f) ε k) := by
  set M := (flavors P).mass f
  have hD := feyn_ne_zero (M := M) hε k
  have hs (D : Ct) : siteMat P D f μ d k .kinetic =
      (-I) • (((P.e ^ 2 * D.d₂ f 0 : ℝ) : ℂ) • Dirac.slash k +
        ((P.e ^ 2 * D.dm f 0 * M : ℝ) : ℂ) • (1 : Mat)) := by
    ext i j
    rfl
  have hp : propMat M ε k = ((1 / I) * (feyn M ε k)⁻¹) • ((M : ℂ) • (1 : Mat) - Dirac.slash k) := by
    rw [propMat, electronPropagator, smul_smul]
    rfl
  have hq : ((Minkowski.dot k k : ℝ) : ℂ) = feyn M ε k + ε * I - M ^ 2 := by
    simp only [feyn]
    push_cast
    ring
  rw [hs, hs, hp]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Dirac.slash_mul_slash, unitMass]
  push_cast
  rw [hq]
  generalize feyn M ε k = z at hD ⊢
  generalize Dirac.slash k = s
  simp only [smul_add, smul_sub, smul_smul, mul_zero, zero_smul, zero_add, mul_one]
  have hI : (1 : ℂ) / I = -I := by simp
  rw [hI]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  ring_nf
  simp only [hI3, I_sq]
  ring

/-! ### Products with one more site -/

theorem ring_insert (A S : Fin 4 → Mat) (T U : Mat) (v : Fin 4) {x y : ℂ}
    (h : T * S v = x • (1 : Mat) + y • (U * S v)) :
    ringProd (Fin.insertNth (α := fun _ => Mat) v.succ T A)
        (Fin.insertNth (α := fun _ => Mat) v.succ (S v) S) =
      x • ringProd A S + y • ringProd (Fin.insertNth (α := fun _ => Mat) v.succ U A)
        (Fin.insertNth (α := fun _ => Mat) v.succ (S v) S) := by
  have e (T : Mat) : ringProd (Fin.insertNth (α := fun _ => Mat) v.succ T A)
      (Fin.insertNth (α := fun _ => Mat) v.succ (S v) S) =
        ((List.ofFn fun j => A j * S j).take (v.val + 1)).prod * (T * S v) *
          ((List.ofFn fun j => A j * S j).drop (v.val + 1)).prod := by
    fin_cases v <;> simp [ringProd, List.ofFn_succ, Fin.insertNth, Fin.succAboveCases,
      mul_assoc] <;> rfl
  rw [e T, e U, h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, List.prod_take_mul_prod_drop]
  rfl

theorem line_insert (A : Fin 3 → Mat) (S : Fin 2 → Mat) (T U : Mat) (v : Fin 2) {x y : ℂ}
    (h : T * S v = x • (1 : Mat) + y • (U * S v)) :
    lineProd 3 (Fin.insertNth (α := fun _ => Mat) v.castSucc.succ T A)
        (Fin.insertNth (α := fun _ => Mat) v.succ (S v) S) =
      x • lineProd 2 A S + y • lineProd 3 (Fin.insertNth (α := fun _ => Mat) v.castSucc.succ U A)
        (Fin.insertNth (α := fun _ => Mat) v.succ (S v) S) := by
  fin_cases v
  · have h : T * S 0 = x • (1 : Mat) + y • (U * S 0) := h
    change A 2 * S 1 * (A 1 * S 0 * (T * S 0 * A 0)) = x • (A 2 * S 1 * (A 1 * S 0 * A 0)) +
      y • (A 2 * S 1 * (A 1 * S 0 * (U * S 0 * A 0)))
    rw [h]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
  · have h : T * S 1 = x • (1 : Mat) + y • (U * S 1) := h
    change A 2 * S 1 * (T * S 1 * (A 1 * S 0 * A 0)) = x • (A 2 * S 1 * (A 1 * S 0 * A 0)) +
      y • (A 2 * S 1 * (U * S 1 * (A 1 * S 0 * A 0)))
    rw [h]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]

theorem ring_scale (A S : Fin 4 → Mat) (v : Fin 4) (x : ℂ) :
    ringProd (Function.update A v (x • A v)) S = x • ringProd A S := by
  have h : (fun j => Function.update A v (x • A v) j * S j) =
      Function.update (fun j => A j * S j) v (x • (A v * S v)) := by
    funext j
    by_cases h : j = v
    · subst h
      simp only [Function.update_self, Matrix.smul_mul]
    · simp only [Function.update_of_ne h]
  rw [ringProd, h, ringProd]
  fin_cases v <;> simp [List.ofFn_succ, Function.update]

theorem line_scale (A : Fin 3 → Mat) (S : Fin 2 → Mat) (v : Fin 3) (x : ℂ) :
    lineProd 2 (Function.update A v (x • A v)) S = x • lineProd 2 A S := by
  have h (A : Fin 3 → Mat) : lineProd 2 A S = A 2 * S 1 * (A 1 * S 0 * A 0) := rfl
  rw [h, h]
  fin_cases v <;> simp [Function.update]

end QED.FourLoop.Ring

end
