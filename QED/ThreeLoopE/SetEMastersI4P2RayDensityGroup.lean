/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayDensityMoment
public import QED.ThreeLoopE.SetEMastersI4P2ScaleClosed
import QED.ThreeLoopE.SetEMastersI4OuterExactSpecialValues

/-!
# Set (e), master I₄: the closed scale integral in six rational groups

The closed scale integral is linear in the three section moments. Its
coefficients are six word combinations for each moment, with explicit
rational prefactors in `z` and `p`.
-/

@[expose] public section

open Set Real QED.Polylog QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- Word coefficients of the width and of the first and second section moments. -/
structure I4P2Triple where
  width : I4P2Words
  moment : I4P2Words
  square : I4P2Words

/-- Pairing of `w E₁ - J E₂ + J₂ E₃` with the section moments. -/
noncomputable def I4P2Triple.eval (j : I4ReciprocalSector) (z p : ℝ)
    (T : I4P2Triple) : ℝ :=
  i4ScaleWidth z p * I4P2Words.eval j z p T.width -
    i4ScaleJ z p * I4P2Words.eval j z p T.moment + i4ScaleJ₂ z p * I4P2Words.eval j z p T.square

namespace I4P2Words

open I4P2Slope

/-- Sum over the slopes of the scale logarithm `L`. -/
def slopeSum (f : I4P2Slope → I4P2Words) : I4P2Words := sub (add (f .left) (f .right)) (f .prod)

section Group

variable (j : I4ReciprocalSector)

/-- The constant `2 log (z (1 - z) / p) + 4`. -/
def scaleConst : I4P2Words := add (smul 2 (argLog j I4P2Slope.prod.comp)) (const 4)

/-- The product `a * i4ScaleInvValue a`. -/
def inverse (a : I4P2Slope) : I4P2Words := smul (-1) (argLog j a.comp)

/-- The product of `a` with the first moment of `L`. -/
def slopeMixed (a : I4P2Slope) : I4P2Words := slopeSum (mixed j a)

/-- The first moment of `L` at the scale pole. -/
def slopeZero : I4P2Words := smul (-1) (slopeSum (slopeDilog j))

/-- The value of `L` at one. -/
def slopeOne : I4P2Words := slopeSum fun a => argLog j a.comp

/-- The value `i4ScaleTestProductValue`; `none` stands for a pole at the origin. -/
def testProduct (e q : Option I4P2Slope) (a : I4P2Slope) : I4P2Words :=
  match e, q with
  | none, none => slopeTrilog j a
  | none, some b => smul (-1) (sqMixed j b a)
  | some c, none => productZero j c a
  | some c, some b => smul (-1) (sqAffine j b c a)

/-- The value `i4ScaleDilogPoleValue`; `none` stands for a pole at the origin. -/
def dilogPole (e : Option I4P2Slope) : I4P2Words :=
  let V (q : Option I4P2Slope) := slopeSum (testProduct j e q)
  let W := sub (add (V none) (V (some .ray))) (V (some .prod))
  match e with
  | none => W
  | some c => add (mul (argLog j c.comp) (argDilog j I4P2Slope.ray.comp I4P2Slope.ray.arg)) W

/-- The product `a * i4P2ScalePolyValue z p a`. -/
def polyTriple (a : I4P2Slope) : I4P2Triple :=
  let C := scaleConst j
  let V := inverse j a
  let B := add (smul (-2) (slopeDilog j a)) (mixed j a .ray)
  let D := mul C V
  { width := add (add (mul C (add D (smul 2 B))) (smul 16 V))
      (add (smul 8 (slopeTrilog j a)) (add (smul 4 (sqMixed j a .ray)) (sqAffine j a .ray .ray)))
    moment := smul 2 (add D B)
    square := V }

/-- The product `a * i4P2ScaleCorrValue z p a`. -/
def corrTriple (a : I4P2Slope) : I4P2Triple :=
  let M := slopeMixed j a
  { width := add (add (mul (scaleConst j) M) (smul 2 (slopeSum (sqMixed j a))))
      (add (sub (slopeSum (sqAffine j a .ray))
        (smul 2 (slopeSum fun b => slopeSum (sqAffine j a b)))) (dilogPole j (some a)))
    moment := M
    square := [] }

/-- The value `i4P2ScaleCorrZeroValue z p`. -/
def corrZeroTriple : I4P2Triple :=
  let M := slopeZero j
  { width := add (add (mul (scaleConst j) M) (smul 2 (slopeSum (slopeTrilog j))))
      (sub (sub (slopeSum (productZero j .ray))
        (smul 2 (slopeSum fun b => slopeSum (productZero j b)))) (dilogPole j none))
    moment := M
    square := [] }

/-- The value `i4P2ScaleCorrection z p 1`. -/
def corrOneTriple : I4P2Triple :=
  let L := slopeOne j
  { width := sub (mul L (sub (add (scaleConst j) (argLog j I4P2Slope.ray.comp)) (smul 2 L)))
      (argDilog j I4P2Slope.ray.comp I4P2Slope.ray.arg)
    moment := L
    square := [] }

/-- The product of `a` with the moment of the derivative form. -/
def derivTriple (a : I4P2Slope) : I4P2Triple :=
  let V := inverse j a
  { width := sub (add (mul (scaleConst j) V)
      (add (smul (-2) (slopeDilog j a)) (mixed j a .ray))) (smul 4 (slopeMixed j a))
    moment := V
    square := [] }

end Group

section Value

variable {j : I4ReciprocalSector} {z p : ℝ}

theorem eval_slopeSum (f : I4P2Slope → I4P2Words) :
    eval j z p (slopeSum f) = eval j z p (f .left) + eval j z p (f .right) -
      eval j z p (f .prod) := by
  rw [slopeSum, eval_sub, eval_add]

variable (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z))

include hz hp

theorem eval_scaleConst : eval j z p (scaleConst j) = 2 * log (z * (1 - z) / p) + 4 := by
  rw [scaleConst, eval_add, eval_smul, eval_log hz hp, comp_value, eval_const, I4P2Slope.value,
    sub_sub_cancel]
  push_cast
  ring

theorem eval_inverse (a : I4P2Slope) :
    eval j z p (inverse j a) = a.value z p * i4ScaleInvValue (a.value z p) := by
  have h := value_ne_zero j hz hp a
  rw [inverse, eval_smul, eval_log hz hp, comp_value, i4ScaleInvValue, ite_eq_right h]
  push_cast
  field_simp

private theorem slope_dilog (a : I4P2Slope) :
    i4RealDilog (a.value z p) = dilogI (a.value z p) :=
  ite_eq_left (value_lt_one j hz hp a)

private theorem slope_trilog (a : I4P2Slope) :
    i4RealTrilog (a.value z p) = i4Trilog (a.value z p) :=
  ite_eq_left (value_lt_one j hz hp a).le

private theorem slope_log_value (a : I4P2Slope) :
    a.value z p * i4ScaleLogValue (a.value z p) = -i4RealDilog (a.value z p) := by
  have h := value_ne_zero j hz hp a
  rw [i4ScaleLogValue, ite_eq_right h, slope_dilog hz hp]
  field_simp

private theorem eval_testProduct (e q : Option I4P2Slope) (a : I4P2Slope) :
    eval j z p (testProduct j e q a) =
      i4ScaleTestProductValue (e.elim 0 fun c => 1 / c.value z p) (a.value z p)
        (q.elim 0 fun b => 1 / b.value z p) := by
  have hn (c : I4P2Slope) := value_ne_zero j hz hp c
  have hi (c : I4P2Slope) := one_div_ne_zero (hn c)
  rcases e with _ | c <;> rcases q with _ | b <;>
    simp only [testProduct, Option.elim, i4ScaleTestProductValue, ite_true, hi, ite_false,
      one_div_one_div]
  · rw [eval_slopeTrilog hz hp, slope_trilog hz hp]
  · rw [eval_smul, eval_sqMixed hz hp, i4ScaleSqMixedValue]
    have := hn b
    push_cast
    field_simp
  · exact eval_productZero hz hp c a
  · rw [eval_smul, eval_sqAffine hz hp, i4ScaleSqAffineValue]
    have := hn b
    push_cast
    field_simp

private theorem ratio_at_one :
    Li₂ (i4P2ScaleRatio z p 1) = i4RealDilog (I4P2Slope.ray.comp.value z p) := by
  obtain ⟨h0, h1⟩ := i4_outer_sector_point_mem_unit j hz hp
  have hK : z * (1 - z) ≠ 0 := mul_ne_zero hz.1.ne' (by linarith [hz.2])
  have e : i4P2ScaleRatio z p 1 = 1 - p := by
    have := h0.ne'
    unfold i4P2ScaleRatio
    dsimp only
    rw [show 1 - (1 - z * (1 - z) / p) * 1 = z * (1 - z) / p by ring, one_mul, mul_one,
      mul_div_cancel_left₀ _ (div_ne_zero hK this)]
  rw [e, comp_value, I4P2Slope.value, i4RealDilog, ite_eq_left (by linarith),
    dilogI_eq_Li₂ ⟨by linarith, by linarith⟩]

theorem eval_dilogPole (e : Option I4P2Slope) :
    eval j z p (dilogPole j e) =
      i4ScaleDilogPoleValue z p (e.elim 0 fun c => 1 / c.value z p) := by
  have hd := value_ne_zero j hz hp .prod
  simp only [I4P2Slope.value] at hd
  have hV (q : Option I4P2Slope) : eval j z p (slopeSum (testProduct j e q)) =
      i4ScaleComplementPoleValue z p (e.elim 0 fun c => 1 / c.value z p)
        (q.elim 0 fun b => 1 / b.value z p) := by
    rw [eval_slopeSum]
    simp only [eval_testProduct hz hp]
    rfl
  have hW : eval j z p (sub (add (slopeSum (testProduct j e none))
      (slopeSum (testProduct j e (some .ray)))) (slopeSum (testProduct j e (some .prod)))) +
      i4ScaleTestLog (e.elim 0 fun c => 1 / c.value z p) 1 * Li₂ (i4P2ScaleRatio z p 1) =
      i4ScaleDilogPoleValue z p (e.elim 0 fun c => 1 / c.value z p) := by
    rw [eval_sub, eval_add, hV, hV, hV, i4ScaleDilogPoleValue]
    simp only [ite_eq_right hd, Option.elim, I4P2Slope.value]
    ring
  rw [← hW]
  rcases e with _ | c
  · simp [dilogPole, i4ScaleTestLog]
  · have hc := one_div_ne_zero (value_ne_zero j hz hp c)
    simp only [dilogPole, Option.elim, i4ScaleTestLog, ite_eq_right hc, one_div_one_div, mul_one]
    rw [eval_add, eval_mul hz hp, eval_log hz hp, comp_value, ratio_at_one hz hp,
      eval_dilog hz hp (slope_complement' .ray)]
    ring

theorem eval_slopeMixed (a : I4P2Slope) :
    eval j z p (slopeMixed j a) =
      a.value z p * i4ScaleLinProdValue (a.value z p) (i4ScaleLForm z p) i4ScaleOneForm := by
  simp only [slopeMixed, eval_slopeSum, eval_mixed hz hp, i4ScaleLForm, i4ScaleLSlope,
    i4ScaleLinProdValue, i4ScaleLogPairValue, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  simp only [I4P2Slope.value]
  ring

theorem eval_slopeZero :
    eval j z p (slopeZero j) = i4ScaleLinProdZeroValue i4ScaleOneForm (i4ScaleLSlope z p) := by
  simp only [slopeZero, eval_smul, eval_slopeSum, eval_slopeDilog hz hp, slope_dilog hz hp,
    i4ScaleLSlope, i4ScaleLinProdZeroValue, i4ScaleLogPairZero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  simp only [I4P2Slope.value]
  push_cast
  ring

theorem eval_slopeOne : eval j z p (slopeOne j) = i4P2ScaleL z p 1 := by
  simp only [slopeOne, eval_slopeSum, eval_log hz hp, comp_value, I4P2Slope.value, i4P2ScaleL,
    mul_one]

theorem eval_polyTriple (a : I4P2Slope) :
    (polyTriple j a).eval j z p = a.value z p * i4P2ScalePolyValue z p (a.value z p) := by
  have h2 := i4_p2_sq_value (value_lt_one j hz hp a) (value_ne_zero j hz hp a)
  have h1 := slope_log_value hz hp a
  have e : I4P2Slope.ray.value z p = p := rfl
  simp only [i4P2ScalePolyValue, i4ScaleBForm, i4ScaleLinProdValue, i4ScaleLogPairValue,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [I4P2Triple.eval, polyTriple, eval_add, eval_smul, eval_mul hz hp,
    eval_scaleConst hz hp, eval_inverse hz hp, eval_mixed hz hp, eval_sqMixed hz hp,
    eval_sqAffine hz hp, eval_slopeTrilog hz hp, eval_slopeDilog hz hp, e]
  push_cast
  linear_combination (-4 * i4ScaleWidth z p) * h2 -
    (4 * i4ScaleWidth z p * (2 * log (z * (1 - z) / p) + 4) - 4 * i4ScaleJ z p) * h1

theorem eval_corrTriple (a : I4P2Slope) :
    (corrTriple j a).eval j z p = a.value z p * i4P2ScaleCorrValue z p (a.value z p) := by
  have h := value_ne_zero j hz hp a
  have hd : a.value z p * i4ScaleAffineDilogValue z p (a.value z p) =
      -i4ScaleDilogPoleValue z p (1 / a.value z p) := by
    rw [i4ScaleAffineDilogValue]
    field_simp
  simp only [i4P2ScaleCorrValue, i4ScaleCorrForm, i4ScaleLForm, i4ScaleLSlope,
    i4ScaleLinProdValue, i4ScaleLogPairValue, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  simp only [I4P2Triple.eval, corrTriple, slopeMixed, eval_slopeSum, eval_add, eval_sub, eval_smul,
    eval_mul hz hp, eval_scaleConst hz hp, eval_mixed hz hp, eval_sqMixed hz hp,
    eval_sqAffine hz hp, eval_dilogPole hz hp, eval_nil, Option.elim]
  generalize a.value z p = b at *
  simp only [I4P2Slope.value]
  push_cast
  linear_combination i4ScaleWidth z p * hd

theorem eval_corrZeroTriple :
    (corrZeroTriple j).eval j z p = i4P2ScaleCorrZeroValue z p := by
  simp only [i4P2ScaleCorrZeroValue, i4ScaleCorrForm, i4ScaleLSlope, i4ScaleLinProdZeroValue,
    i4ScaleLogPairZero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [I4P2Triple.eval, corrZeroTriple, slopeZero, eval_slopeSum, eval_add, eval_sub,
    eval_smul, eval_mul hz hp, eval_scaleConst hz hp, eval_slopeDilog hz hp, slope_dilog hz hp,
    eval_slopeTrilog hz hp, slope_trilog hz hp, eval_productZero hz hp, eval_dilogPole hz hp,
    eval_nil, Option.elim]
  simp only [I4P2Slope.value]
  push_cast
  ring

theorem eval_corrOneTriple : (corrOneTriple j).eval j z p = i4P2ScaleCorrection z p 1 := by
  have hw : i4P2ScaleCorrection z p 1 =
      (i4ScaleWidth z p * i4P2ScaleB z p 1 - i4ScaleJ z p) * i4P2ScaleL z p 1 -
        2 * i4ScaleWidth z p * i4P2ScaleL z p 1 ^ 2 -
        i4ScaleWidth z p * Li₂ (i4P2ScaleRatio z p 1) := rfl
  rw [hw, ratio_at_one hz hp, i4P2ScaleB]
  simp only [I4P2Triple.eval, corrOneTriple, eval_add, eval_sub, eval_smul, eval_mul hz hp,
    eval_scaleConst hz hp, eval_slopeOne hz hp, eval_log hz hp, comp_value, eval_nil,
    eval_dilog hz hp (slope_complement' .ray), I4P2Slope.value, log_one, mul_one]
  push_cast
  ring

theorem eval_derivTriple (a : I4P2Slope) :
    (derivTriple j a).eval j z p =
      a.value z p * i4ScaleLinProdValue (a.value z p) (i4ScaleDerivForm z p) i4ScaleOneForm := by
  have h1 := slope_log_value hz hp a
  simp only [i4ScaleDerivForm, i4ScaleCorrForm, i4ScaleLForm, i4ScaleLSlope, List.cons_append,
    List.nil_append, i4ScaleLinProdValue, i4ScaleLogPairValue, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  simp only [I4P2Triple.eval, derivTriple, slopeMixed, eval_slopeSum, eval_add, eval_sub,
    eval_smul, eval_mul hz hp, eval_scaleConst hz hp, eval_inverse hz hp, eval_mixed hz hp,
    eval_slopeDilog hz hp, eval_nil]
  generalize i4RealDilog (a.value z p) = D at *
  generalize a.value z p = b at *
  simp only [I4P2Slope.value]
  push_cast
  linear_combination (-2 * i4ScaleWidth z p) * h1

end Value

end I4P2Words

namespace I4P2Triple

open I4P2Words

/-- Sum of word triples. -/
def add (S T : I4P2Triple) : I4P2Triple :=
  ⟨I4P2Words.add S.width T.width, I4P2Words.add S.moment T.moment,
    I4P2Words.add S.square T.square⟩

/-- Rational multiple of a word triple. -/
def smul (c : ℚ) (T : I4P2Triple) : I4P2Triple :=
  ⟨I4P2Words.smul c T.width, I4P2Words.smul c T.moment, I4P2Words.smul c T.square⟩

/-- A word combination multiplied by the section width. -/
def ofWidth (E : I4P2Words) : I4P2Triple := ⟨E, [], []⟩

theorem eval_add (j : I4ReciprocalSector) (z p : ℝ) (S T : I4P2Triple) :
    (S.add T).eval j z p = S.eval j z p + T.eval j z p := by
  simp only [eval, add, I4P2Words.eval_add]
  ring

theorem eval_smul (j : I4ReciprocalSector) (z p : ℝ) (c : ℚ) (T : I4P2Triple) :
    (T.smul c).eval j z p = c * T.eval j z p := by
  simp only [eval, smul, I4P2Words.eval_smul]
  ring

theorem eval_ofWidth (j : I4ReciprocalSector) (z p : ℝ) (E : I4P2Words) :
    (ofWidth E).eval j z p = i4ScaleWidth z p * I4P2Words.eval j z p E := by
  simp only [eval, ofWidth, eval_nil]
  ring

end I4P2Triple

/-- The six rational groups of the closed scale integral. -/
inductive I4P2Group where
  | main
  | pole
  | unit
  | prod
  | left
  | right

namespace I4P2Group

open I4P2Words

/-- Word triple of a rational group. -/
def triple (j : I4ReciprocalSector) : I4P2Group → I4P2Triple
  | .main => ((polyTriple j .ray).add ((polyTriple j .prod).smul (-1))).add
      (((corrTriple j .prod).add ((corrTriple j .ray).smul (-1))).smul 6)
  | .pole => ((corrZeroTriple j).add (corrTriple j .ray)).add
      (.ofWidth (I4P2Words.smul (-3) (I4P2Words.add (slopeZero j) (slopeMixed j .ray))))
  | .unit => (corrOneTriple j).add (.ofWidth (I4P2Words.smul 2 (slopeOne j)))
  | .prod => (((derivTriple j .prod).add ((derivTriple j .ray).smul (-1)))).add
      (.ofWidth (I4P2Words.sub
        (I4P2Words.add (I4P2Words.smul 2 (inverse j .prod)) (slopeMixed j .prod))
        (I4P2Words.add (I4P2Words.smul 2 (inverse j .ray)) (slopeMixed j .ray))))
  | .left => (((derivTriple j .ray).add ((derivTriple j .left).smul (-1)))).add
      (.ofWidth (I4P2Words.smul 2 (I4P2Words.sub (inverse j .ray) (inverse j .left))))
  | .right => (((derivTriple j .ray).add ((derivTriple j .right).smul (-1)))).add
      (.ofWidth (I4P2Words.smul 2 (I4P2Words.sub (inverse j .ray) (inverse j .right))))

/-- Rational prefactor of a group. -/
noncomputable def factor (z p : ℝ) : I4P2Group → ℝ
  | .main => p / (z * (1 - z) * ((p - z) * (p - (1 - z))))
  | .pole => 6 * p / (z * (1 - z)) ^ 2
  | .unit => 6 * p / ((z * (1 - z)) ^ 2 * (1 - p))
  | .prod => 6 * p * (p - z * (1 - z)) / ((z * (1 - z)) ^ 2 * ((p - z) * (p - (1 - z))))
  | .left => 6 * p * z / ((z * (1 - z)) ^ 2 * (p - z))
  | .right => 6 * p * (1 - z) / ((z * (1 - z)) ^ 2 * (p - (1 - z)))

end I4P2Group

private theorem closed_algebra {K p c z d w Pp Pd Cp Cd C0 Z Lp Ld L1 F1 ip id iz ic
    Gp Gd Gz Gc : ℝ} (hK : K ≠ 0) (hp : p ≠ 0) :
    K⁻¹ * ((Pp - Pd) / (p - d) - 6 * ((Cp - Cd) / (p - d)) +
      6 / (K / p) * (C0 + Cp - (3 * w * (Z + Lp) - 2 * w * (L1 / (1 - p) +
        z * ((ip - iz) / (p - z)) + c * ((ip - ic) / (p - c)) - d * ((ip - id) / (p - d))) +
        w * d * ((Lp - Ld) / (p - d)) - z * ((Gp - Gz) / (p - z)) - c * ((Gp - Gc) / (p - c)) +
        d * ((Gp - Gd) / (p - d))) + F1 / (1 - p))) =
      1 / (K * (p - d)) * (Pp + -1 * Pd + 6 * (Cd + -1 * Cp)) +
      6 * p / K ^ 2 * (C0 + Cp + w * (-3 * (Z + Lp))) +
      6 * p / (K ^ 2 * (1 - p)) * (F1 + w * (2 * L1)) +
      6 * p * d / (K ^ 2 * (p - d)) * (Gd + -1 * Gp + w * (2 * id + Ld - (2 * ip + Lp))) +
      6 * p * z / (K ^ 2 * (p - z)) * (Gp + -1 * Gz + w * (2 * (ip - iz))) +
      6 * p * c / (K ^ 2 * (p - c)) * (Gp + -1 * Gc + w * (2 * (ip - ic))) := by
  rw [show 6 / (K / p) = 6 * p / K by field_simp]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem i4_p2_closed_eq_groups (j : I4ReciprocalSector) {z p : ℝ} (hz : z ∈ Ioo 0 (1 / 2))
    (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    i4P2ScaleClosed z p =
      I4P2Group.main.factor z p * (I4P2Group.main.triple j).eval j z p +
      I4P2Group.pole.factor z p * (I4P2Group.pole.triple j).eval j z p +
      I4P2Group.unit.factor z p * (I4P2Group.unit.triple j).eval j z p +
      I4P2Group.prod.factor z p * (I4P2Group.prod.triple j).eval j z p +
      I4P2Group.left.factor z p * (I4P2Group.left.triple j).eval j z p +
      I4P2Group.right.factor z p * (I4P2Group.right.triple j).eval j z p := by
  obtain ⟨h0, hK, hL, hR, h1⟩ := I4P2Argument.factors_ne j hz hp
  have hz0 : z ≠ 0 := hz.1.ne'
  have hz1 : 1 - z ≠ 0 := by linarith [hz.2]
  have hd : p - (1 - z * (1 - z) / p) = (p - z) * (p - (1 - z)) / p := by field_simp; ring
  have hdv : 1 - z * (1 - z) / p = (p - z * (1 - z)) / p := by field_simp
  have r1 : I4P2Group.main.factor z p =
      1 / (z * (1 - z) * (p - (1 - z * (1 - z) / p))) := by
    rw [hd, I4P2Group.factor]
    field_simp
  have r4 : I4P2Group.prod.factor z p = 6 * p * (1 - z * (1 - z) / p) /
      ((z * (1 - z)) ^ 2 * (p - (1 - z * (1 - z) / p))) := by
    rw [hd, hdv, I4P2Group.factor]
    field_simp
  have hpair {a b : ℝ} (h : a - b ≠ 0) : i4ScalePairValue a b =
      (a * i4ScaleInvValue a - b * i4ScaleInvValue b) / (a - b) :=
    ite_eq_right (sub_ne_zero.mp h)
  have hpd : p - (1 - z * (1 - z) / p) ≠ 0 := by
    rw [hd]
    exact div_ne_zero (mul_ne_zero hL hR) h0
  unfold i4P2ScaleClosed i4P2ScaleDerivValue
  dsimp only
  rw [hpair hL, hpair hR, hpair hpd]
  unfold i4ScalePairApply
  rw [closed_algebra (mul_ne_zero hz0 hz1) h0, r1, r4]
  simp only [I4P2Group.triple, I4P2Triple.eval_add, I4P2Triple.eval_smul, I4P2Triple.eval_ofWidth,
    I4P2Words.eval_polyTriple hz hp, I4P2Words.eval_corrTriple hz hp,
    I4P2Words.eval_corrZeroTriple hz hp, I4P2Words.eval_corrOneTriple hz hp,
    I4P2Words.eval_derivTriple hz hp, I4P2Words.eval_add, I4P2Words.eval_sub,
    I4P2Words.eval_smul, I4P2Words.eval_inverse hz hp, I4P2Words.eval_slopeMixed hz hp,
    I4P2Words.eval_slopeZero hz hp, I4P2Words.eval_slopeOne hz hp, I4P2Slope.value,
    I4P2Group.factor, Rat.cast_neg, Rat.cast_one,
    Rat.cast_ofNat]

end QED.ThreeLoopE

end
