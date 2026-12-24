/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayDensityWords
public import QED.ThreeLoopE.SetEMastersI4P2RayDensityIntegral
public import QED.ThreeLoopE.SetEMastersI4P2ScaleLi2Value
import QED.ThreeLoopE.SetEMastersI4OuterExactSpecialValues

/-!
# Set (e), master I₄: the scale moments as word combinations

The four slopes of the scale integrals, their complements and their
differences are monomials in the root factors. Hence every moment of a
product of two scale letters over a simple scale pole is a computable
combination of ray words and sector words.
-/

@[expose] public section

open Set Real QED.Polylog QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The slopes `p`, `1 - z (1 - z) / p`, `z` and `1 - z`. -/
inductive I4P2Slope where
  | ray
  | prod
  | left
  | right
  deriving DecidableEq

namespace I4P2Slope

/-- The value of a slope. -/
noncomputable def value (z p : ℝ) : I4P2Slope → ℝ
  | .ray => p
  | .prod => 1 - z * (1 - z) / p
  | .left => z
  | .right => 1 - z

/-- A slope as a monomial. -/
def arg : I4P2Slope → I4P2Argument
  | .ray => ⟨⟨false, 0, 0, 0, 0⟩, 1, 0, 0, 0, 0⟩
  | .prod => ⟨⟨false, 0, 0, 0, 0⟩, -1, 1, 0, 0, 0⟩
  | .left => ⟨⟨false, 1, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
  | .right => ⟨⟨false, 0, 1, 0, 0⟩, 0, 0, 0, 0, 0⟩

/-- One minus a slope as a monomial. -/
def comp : I4P2Slope → I4P2Argument
  | .ray => ⟨⟨true, 0, 0, 0, 0⟩, 0, 0, 0, 0, 1⟩
  | .prod => ⟨⟨false, 1, 1, 0, 0⟩, -1, 0, 0, 0, 0⟩
  | .left => ⟨⟨false, 0, 1, 0, 0⟩, 0, 0, 0, 0, 0⟩
  | .right => ⟨⟨false, 1, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

/-- The difference of two distinct slopes as a monomial. -/
def diff : I4P2Slope → I4P2Slope → I4P2Argument
  | .ray, .prod => ⟨⟨false, 0, 0, 0, 0⟩, -1, 0, 1, 1, 0⟩
  | .ray, .left => ⟨⟨false, 0, 0, 0, 0⟩, 0, 0, 1, 0, 0⟩
  | .ray, .right => ⟨⟨false, 0, 0, 0, 0⟩, 0, 0, 0, 1, 0⟩
  | .prod, .ray => ⟨⟨true, 0, 0, 0, 0⟩, -1, 0, 1, 1, 0⟩
  | .prod, .left => ⟨⟨false, 0, 1, 0, 0⟩, -1, 0, 1, 0, 0⟩
  | .prod, .right => ⟨⟨false, 1, 0, 0, 0⟩, -1, 0, 0, 1, 0⟩
  | .left, .ray => ⟨⟨true, 0, 0, 0, 0⟩, 0, 0, 1, 0, 0⟩
  | .left, .prod => ⟨⟨true, 0, 1, 0, 0⟩, -1, 0, 1, 0, 0⟩
  | .left, .right => ⟨⟨true, 0, 0, 1, 0⟩, 0, 0, 0, 0, 0⟩
  | .right, .ray => ⟨⟨true, 0, 0, 0, 0⟩, 0, 0, 0, 1, 0⟩
  | .right, .prod => ⟨⟨true, 1, 0, 0, 0⟩, -1, 0, 0, 1, 0⟩
  | .right, .left => ⟨⟨false, 0, 0, 1, 0⟩, 0, 0, 0, 0, 0⟩
  | _, _ => ⟨⟨false, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

section Value

variable (j : I4ReciprocalSector) {z p : ℝ} (hz : z ∈ Ioo 0 (1 / 2))
  (hp : p ∈ Ioo (j.start.value z) (j.finish.value z))

include hz hp

theorem arg_value (a : I4P2Slope) : a.arg.value z p = a.value z p := by
  have h0 := (I4P2Argument.factors_ne j hz hp).1
  cases a <;> simp [arg, value, I4P2Argument.value, I4P2RayMonomial.value, I4P2RayMonomial.sign]
  field_simp

omit hz hp in
theorem comp_value (a : I4P2Slope) : a.comp.value z p = 1 - a.value z p := by
  cases a <;> simp [comp, value, I4P2Argument.value, I4P2RayMonomial.value, I4P2RayMonomial.sign]
  ring

theorem diff_value {a b : I4P2Slope} (h : a ≠ b) :
    (diff a b).value z p = a.value z p - b.value z p := by
  have h0 := (I4P2Argument.factors_ne j hz hp).1
  cases a <;> cases b <;>
    simp [diff, value, I4P2Argument.value, I4P2RayMonomial.value, I4P2RayMonomial.sign] at h ⊢ <;>
    field_simp <;> ring

theorem value_ne_zero (a : I4P2Slope) : a.value z p ≠ 0 := by
  rw [← arg_value j hz hp]
  exact I4P2Argument.value_ne _ j hz hp

theorem comp_ne_zero (a : I4P2Slope) : 1 - a.value z p ≠ 0 := by
  rw [← comp_value]
  exact I4P2Argument.value_ne _ j hz hp

theorem sub_ne {a b : I4P2Slope} (h : a ≠ b) : a.value z p - b.value z p ≠ 0 := by
  rw [← diff_value j hz hp h]
  exact I4P2Argument.value_ne _ j hz hp

theorem value_lt_one (a : I4P2Slope) : a.value z p < 1 := by
  have h := i4_outer_sector_point_mem_unit j hz hp
  have h1 : 0 < 1 - z := by linarith [hz.2]
  cases a
  · exact h.2
  · exact sub_lt_self 1 (div_pos (mul_pos hz.1 h1) h.1)
  · exact sub_pos.mp h1
  · exact sub_lt_self 1 hz.1

end Value

end I4P2Slope

namespace I4P2Words

/-- Value of a combination at the physical point `(z, p)` of a sector. -/
noncomputable def eval (j : I4ReciprocalSector) (z p : ℝ) (E : I4P2Words) : ℝ :=
  value j z (z / (1 - z)) (j.point z p) E

/-- Two arguments with sum one on a sector. -/
def Complement (j : I4ReciprocalSector) (a b : I4P2Argument) : Prop :=
  ∀ ⦃z p : ℝ⦄, z ∈ Ioo 0 (1 / 2) → p ∈ Ioo (j.start.value z) (j.finish.value z) →
    1 - a.value z p = b.value z p

/-- Difference of combinations. -/
def sub (E F : I4P2Words) : I4P2Words := add E (smul (-1) F)

/-- Combination for the primitive of a squared logarithm over a simple pole. -/
def ratioPrim (j : I4ReciprocalSector) (x y V : I4P2Argument) : I4P2Words :=
  let L := argLog j V
  add (mul (mul L L) (argLog j y))
    (add (smul 2 (mul L (argDilog j x y))) (smul (-2) (argTrilog j x y)))

/-- One third of the cube of a logarithm. -/
def logCube (j : I4ReciprocalSector) (V : I4P2Argument) : I4P2Words :=
  let L := argLog j V
  smul (1 / 3) (mul L (mul L L))

section Eval

variable {j : I4ReciprocalSector} {z p : ℝ}

theorem eval_add (E F : I4P2Words) : eval j z p (add E F) = eval j z p E + eval j z p F :=
  value_add ..

theorem eval_smul (c : ℚ) (E : I4P2Words) : eval j z p (smul c E) = c * eval j z p E :=
  value_smul ..

theorem eval_sub (E F : I4P2Words) : eval j z p (sub E F) = eval j z p E - eval j z p F := by
  rw [sub, eval_add, eval_smul]
  push_cast
  ring

theorem eval_nil : eval j z p [] = 0 := rfl

theorem eval_const (c : ℚ) : eval j z p (const c) = c := value_const ..

theorem eval_piSq (c : ℚ) : eval j z p (piSq c) = c * π ^ 2 := value_piSq ..

theorem eval_zeta (c : ℚ) : eval j z p (zetaThree c) = c * zeta3 := value_zetaThree ..

variable (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z))

include hz in
omit hp in
private theorem ray_coordinate :
    z / (1 - z) ∈ Ioo (0 : ℝ) 1 ∧ z / (1 - z) / (1 + z / (1 - z)) = z := by
  have h : 0 < 1 - z := by linarith [hz.2]
  refine ⟨⟨div_pos hz.1 h, (div_lt_one₀ h).2 (by linarith [hz.2])⟩, ?_⟩
  have : 1 + z / (1 - z) = 1 / (1 - z) := by field_simp; ring
  rw [this]
  field_simp

include hz hp

theorem eval_mul (E F : I4P2Words) : eval j z p (mul E F) = eval j z p E * eval j z p F :=
  value_mul j hz (ray_coordinate hz).1 (i4_outer_sector_point_mem j hz hp) E F

theorem eval_log (a : I4P2Argument) : eval j z p (argLog j a) = log (a.value z p) := by
  obtain ⟨hx, e⟩ := ray_coordinate hz
  have H := value_argLog j hx a (i4_outer_sector_point_mem j hz hp)
  rw [e] at H
  rw [eval, H, ← a.value_point j hz]

omit hz hp in
private theorem chart_complement {a b : I4P2Argument} (h : Complement j a b) :
    ∀ z ∈ Ioo (0 : ℝ) (1 / 2), ∀ t ∈ Ioo (0 : ℝ) 1,
      1 - i4P2Monomial (i4P2SectorFun j z) ((a.lead j).value z) a.roots t =
        i4P2Monomial (i4P2SectorFun j z) ((b.lead j).value z) b.roots t := by
  intro z hz t ht
  rw [← a.value_chart j hz, ← b.value_chart j hz]
  have hL := sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)
  exact h hz ⟨by nlinarith [ht.1, mul_pos hL ht.1], by nlinarith [mul_pos hL (sub_pos.mpr ht.2)]⟩

theorem eval_dilog {a b : I4P2Argument} (h : Complement j a b) :
    eval j z p (argDilog j a b) = i4RealDilog (a.value z p) := by
  obtain ⟨hx, e⟩ := ray_coordinate hz
  have H := value_argDilog j hx a b (chart_complement h) (i4_outer_sector_point_mem j hz hp)
  rw [e] at H
  rw [eval, H, ← a.value_point j hz]

theorem eval_trilog {a b : I4P2Argument} (h : Complement j a b) :
    eval j z p (argTrilog j a b) = i4RealTrilog (a.value z p) := by
  obtain ⟨hx, e⟩ := ray_coordinate hz
  have H := value_argTrilog j hx a b (chart_complement h) (i4_outer_sector_point_mem j hz hp)
  rw [e] at H
  rw [eval, H, ← a.value_point j hz]

theorem eval_ratioPrim {x y V : I4P2Argument} (h : Complement j x y) {B v : ℝ}
    (hV : V.value z p = v) (hx : x.value z p = B * v) :
    eval j z p (ratioPrim j x y V) = i4P2RatioPrim B v := by
  simp only [ratioPrim, eval_add, eval_smul, eval_mul hz hp, eval_log hz hp, eval_dilog hz hp h,
    eval_trilog hz hp h, ← h hz hp, hV, hx, i4P2RatioPrim]
  push_cast
  ring

theorem eval_logCube {V : I4P2Argument} {v : ℝ} (hV : V.value z p = v) :
    eval j z p (logCube j V) = log v ^ 3 / 3 := by
  simp only [logCube, eval_smul, eval_mul hz hp, eval_log hz hp, hV]
  push_cast
  ring

end Eval

open I4P2Slope

section Moments

variable (j : I4ReciprocalSector)

/-- Trilogarithm of the quotient `c / b` of two slopes. -/
def quotTrilog (c b : I4P2Slope) : I4P2Words :=
  argTrilog j (c.arg.div b.arg) ((diff b c).div b.arg)

/-- Primitive at the pole `V = b / c`, `V = (1 - b) / (1 - c)`. -/
def quotPrim (b c : I4P2Slope) : I4P2Words :=
  ratioPrim j ((c.arg.div b.arg).mul (b.comp.div c.comp)) ((diff b c).div (b.arg.mul c.comp))
    (b.comp.div c.comp)

/-- The moment `i4P2RatioMoment a b c`. -/
def ratioMoment (a b c : I4P2Slope) : I4P2Words :=
  if b = c then [] else
    let base := add (quotPrim j b c) (smul 2 (quotTrilog j c b))
    if a = b then sub base (logCube j (b.comp.div c.comp))
    else if a = c then base
    else
      let y := (diff a c).div (diff a b)
      sub base (add
        (ratioPrim j (y.mul (b.comp.div c.comp))
          (((diff c b).mul a.comp).div ((diff a b).mul c.comp)) (b.comp.div c.comp))
        (smul 2 (argTrilog j y ((diff c b).div (diff a b)))))

/-- The moment `i4P2RatioMoment a b 0`. -/
def affineMoment (a b : I4P2Slope) : I4P2Words :=
  if a = b then smul (-1) (logCube j b.comp)
  else
    let y := a.arg.div (diff a b)
    smul (-1) (add
      (ratioPrim j (y.mul b.comp) ((b.arg.neg.mul a.comp).div (diff a b)) b.comp)
      (smul 2 (argTrilog j y (b.arg.neg.div (diff a b)))))

/-- The moment `i4P2RatioMomentZero b c`. -/
def ratioMomentZero (b c : I4P2Slope) : I4P2Words :=
  if b = c then [] else
    sub (add (ratioPrim j (b.comp.div c.comp) ((diff b c).div c.comp) (b.comp.div c.comp))
      (zetaThree 2)) (add (quotPrim j b c) (smul 2 (quotTrilog j c b)))

/-- The moment `i4P2RatioMomentZero b 0`. -/
def affineMomentZero (b : I4P2Slope) : I4P2Words :=
  add (ratioPrim j b.comp b.arg b.comp) (zetaThree 2)

/-- The moment `i4P2ScaleRatioMoment a b`. -/
def scaleMoment (a b : I4P2Slope) : I4P2Words :=
  let V := b.comp.pow (-1)
  let E := ratioPrim j (b.arg.neg.mul V) V V
  if a = b then E else sub E (ratioPrim j ((diff a b).mul V) (a.comp.mul V) V)

/-- The product `a * i4ScaleMixedValue a b`. -/
def mixed (a b : I4P2Slope) : I4P2Words :=
  if a = b then
    let L := argLog j a.comp
    smul (-1 / 2) (mul L L)
  else
    let x := b.arg.div (diff b a)
    sub (argDilog j (x.mul a.comp) ((a.arg.neg.mul b.comp).div (diff b a)))
      (add (mul (argLog j ((diff a b).div a.arg)) (argLog j a.comp))
        (argDilog j x (a.arg.neg.div (diff b a))))

/-- The product `a * i4ScaleSqAffineValue a b c`. -/
def sqAffine (a b c : I4P2Slope) : I4P2Words :=
  smul (1 / 2) (sub (add (affineMoment j a b) (affineMoment j a c)) (ratioMoment j a b c))

/-- The trilogarithm of a slope. -/
def slopeTrilog (a : I4P2Slope) : I4P2Words := argTrilog j a.arg a.comp

/-- The dilogarithm of a slope. -/
def slopeDilog (a : I4P2Slope) : I4P2Words := argDilog j a.arg a.comp

/-- The product `a * i4ScaleSqMixedValue a b`. -/
def sqMixed (a b : I4P2Slope) : I4P2Words :=
  smul (1 / 2) (sub (add (smul 2 (slopeTrilog j a)) (affineMoment j a b)) (scaleMoment j a b))

/-- The value `i4ScaleLogProductZeroValue b c`. -/
def productZero (b c : I4P2Slope) : I4P2Words :=
  smul (1 / 2) (sub (add (affineMomentZero j b) (affineMomentZero j c)) (ratioMomentZero j b c))

end Moments

section Sound

variable {j : I4ReciprocalSector} {z p : ℝ} (hz : z ∈ Ioo 0 (1 / 2))
  (hp : p ∈ Ioo (j.start.value z) (j.finish.value z))


theorem slope_complement (a : I4P2Slope) : Complement j a.arg a.comp := by
  intro z p hz hp
  rw [arg_value j hz hp, comp_value]

theorem slope_complement' (a : I4P2Slope) : Complement j a.comp a.arg := by
  intro z p hz hp
  rw [arg_value j hz hp, comp_value]
  ring

private theorem quot_complement {b c : I4P2Slope} (h : b ≠ c) :
    Complement j (c.arg.div b.arg) ((diff b c).div b.arg) := by
  intro z p hz hp
  have hb := value_ne_zero j hz hp b
  simp only [I4P2Argument.value_div _ _ j hz hp, arg_value j hz hp, diff_value j hz hp h]
  field_simp

private theorem quot_ratio_complement {b c : I4P2Slope} (h : b ≠ c) :
    Complement j ((c.arg.div b.arg).mul (b.comp.div c.comp))
      ((diff b c).div (b.arg.mul c.comp)) := by
  intro z p hz hp
  have hb := value_ne_zero j hz hp b
  have hc := comp_ne_zero j hz hp c
  simp only [I4P2Argument.value_div _ _ j hz hp, I4P2Argument.value_mul _ _ j hz hp,
    arg_value j hz hp, comp_value, diff_value j hz hp h]
  field_simp
  ring

private theorem moving_complement {a b c : I4P2Slope} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Complement j ((diff a c).div (diff a b)) ((diff c b).div (diff a b)) := by
  intro z p hz hp
  have h := sub_ne j hz hp hab
  simp only [I4P2Argument.value_div _ _ j hz hp, diff_value j hz hp hab, diff_value j hz hp hac,
    diff_value j hz hp hbc.symm]
  rw [one_sub_div h]
  congr 1
  ring

private theorem moving_ratio_complement {a b c : I4P2Slope} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    Complement j (((diff a c).div (diff a b)).mul (b.comp.div c.comp))
      (((diff c b).mul a.comp).div ((diff a b).mul c.comp)) := by
  intro z p hz hp
  have h := sub_ne j hz hp hab
  have hc := comp_ne_zero j hz hp c
  simp only [I4P2Argument.value_div _ _ j hz hp, I4P2Argument.value_mul _ _ j hz hp,
    comp_value, diff_value j hz hp hab, diff_value j hz hp hac, diff_value j hz hp hbc.symm]
  rw [div_mul_div_comm, one_sub_div (mul_ne_zero h hc)]
  congr 1
  ring

private theorem affine_complement {a b : I4P2Slope} (hab : a ≠ b) :
    Complement j (a.arg.div (diff a b)) (b.arg.neg.div (diff a b)) := by
  intro z p hz hp
  have h := sub_ne j hz hp hab
  simp only [I4P2Argument.value_div _ _ j hz hp, I4P2Argument.value_neg, arg_value j hz hp,
    diff_value j hz hp hab]
  rw [one_sub_div h]
  congr 1
  ring

private theorem affine_ratio_complement {a b : I4P2Slope} (hab : a ≠ b) :
    Complement j ((a.arg.div (diff a b)).mul b.comp)
      ((b.arg.neg.mul a.comp).div (diff a b)) := by
  intro z p hz hp
  have h := sub_ne j hz hp hab
  simp only [I4P2Argument.value_div _ _ j hz hp, I4P2Argument.value_mul _ _ j hz hp,
    I4P2Argument.value_neg, arg_value j hz hp, comp_value, diff_value j hz hp hab]
  rw [div_mul_eq_mul_div, one_sub_div h]
  congr 1
  ring

private theorem comp_ratio_complement {b c : I4P2Slope} (h : b ≠ c) :
    Complement j (b.comp.div c.comp) ((diff b c).div c.comp) := by
  intro z p hz hp
  have hc := comp_ne_zero j hz hp c
  simp only [I4P2Argument.value_div _ _ j hz hp, comp_value, diff_value j hz hp h]
  rw [one_sub_div hc]
  congr 1
  ring

private theorem scale_complement (b : I4P2Slope) :
    Complement j (b.arg.neg.mul (b.comp.pow (-1))) (b.comp.pow (-1)) := by
  intro z p hz hp
  have hb := comp_ne_zero j hz hp b
  simp only [I4P2Argument.value_mul _ _ j hz hp, I4P2Argument.value_pow, I4P2Argument.value_neg,
    arg_value j hz hp, comp_value, zpow_neg_one]
  rw [← div_eq_mul_inv, one_sub_div hb, inv_eq_one_div]
  congr 1
  ring

private theorem scale_moving_complement {a b : I4P2Slope} (h : a ≠ b) :
    Complement j ((diff a b).mul (b.comp.pow (-1))) (a.comp.mul (b.comp.pow (-1))) := by
  intro z p hz hp
  have hb := comp_ne_zero j hz hp b
  simp only [I4P2Argument.value_mul _ _ j hz hp, I4P2Argument.value_pow, comp_value,
    diff_value j hz hp h, zpow_neg_one]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, one_sub_div hb]
  congr 1
  ring

include hz hp

theorem eval_slopeTrilog (a : I4P2Slope) :
    eval j z p (slopeTrilog j a) = i4RealTrilog (a.value z p) := by
  rw [slopeTrilog, eval_trilog hz hp (slope_complement a), arg_value j hz hp]

theorem eval_slopeDilog (a : I4P2Slope) :
    eval j z p (slopeDilog j a) = i4RealDilog (a.value z p) := by
  rw [slopeDilog, eval_dilog hz hp (slope_complement a), arg_value j hz hp]

private theorem eval_quotTrilog {b c : I4P2Slope} (h : b ≠ c) :
    eval j z p (quotTrilog j c b) = i4RealTrilog (c.value z p / b.value z p) := by
  rw [quotTrilog, eval_trilog hz hp (quot_complement h), I4P2Argument.value_div _ _ j hz hp,
    arg_value j hz hp, arg_value j hz hp]

private theorem eval_quotPrim {b c : I4P2Slope} (h : b ≠ c) :
    eval j z p (quotPrim j b c) = i4P2RatioPrim (c.value z p / b.value z p)
      ((1 - b.value z p) / (1 - c.value z p)) := by
  refine eval_ratioPrim hz hp (quot_ratio_complement h) ?_ ?_ <;>
    simp only [I4P2Argument.value_div _ _ j hz hp, I4P2Argument.value_mul _ _ j hz hp,
      arg_value j hz hp, comp_value]

theorem eval_ratioMoment (a b c : I4P2Slope) :
    eval j z p (ratioMoment j a b c) =
      i4P2RatioMoment (a.value z p) (b.value z p) (c.value z p) := by
  have la := value_lt_one j hz hp a
  have lb := value_lt_one j hz hp b
  have lc := value_lt_one j hz hp c
  have na := value_ne_zero j hz hp a
  have nb := value_ne_zero j hz hp b
  unfold ratioMoment
  by_cases hbc : b = c
  · rw [ite_eq_left hbc, hbc, i4_p2_ratio_moment_self, eval_nil]
  rw [ite_eq_right hbc]
  have dbc := sub_ne_zero.mp (sub_ne j hz hp hbc)
  have hV : (b.comp.div c.comp).value z p = (1 - b.value z p) / (1 - c.value z p) := by
    rw [I4P2Argument.value_div _ _ j hz hp, comp_value, comp_value]
  dsimp only
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, i4_p2_ratio_moment_diag la na lc dbc]
    simp only [eval_sub, eval_add, eval_smul, eval_quotPrim hz hp hbc, eval_quotTrilog hz hp hbc,
      eval_logCube hz hp hV]
    push_cast
    ring
  have dab := sub_ne_zero.mp (sub_ne j hz hp hab)
  rw [ite_eq_right hab, i4_p2_ratio_moment la na lb nb lc dab dbc]
  by_cases hac : a = c
  · subst hac
    rw [ite_eq_left rfl, sub_self, zero_div, i4_p2_ratio_prim_zero, i4_real_trilog_zero]
    simp only [eval_add, eval_smul, eval_quotPrim hz hp hbc, eval_quotTrilog hz hp hbc]
    push_cast
    ring
  rw [ite_eq_right hac]
  have hy : ((diff a c).div (diff a b)).value z p =
      (a.value z p - c.value z p) / (a.value z p - b.value z p) := by
    rw [I4P2Argument.value_div _ _ j hz hp, diff_value j hz hp hac, diff_value j hz hp hab]
  simp only [eval_sub, eval_add, eval_smul, eval_quotPrim hz hp hbc, eval_quotTrilog hz hp hbc,
    eval_trilog hz hp (moving_complement hab hac hbc), hy,
    eval_ratioPrim hz hp (moving_ratio_complement hab hac hbc) hV
      (by rw [I4P2Argument.value_mul _ _ j hz hp, hy, hV])]
  push_cast
  ring

theorem eval_affineMoment (a b : I4P2Slope) :
    eval j z p (affineMoment j a b) = i4P2RatioMoment (a.value z p) (b.value z p) 0 := by
  have la := value_lt_one j hz hp a
  have lb := value_lt_one j hz hp b
  have na := value_ne_zero j hz hp a
  have nb := value_ne_zero j hz hp b
  unfold affineMoment
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, i4_p2_ratio_moment_diag la na zero_lt_one na, zero_div,
      i4_p2_ratio_prim_zero, i4_real_trilog_zero, sub_zero, div_one, eval_smul,
      eval_logCube hz hp (comp_value a)]
    push_cast
    ring
  have dab := sub_ne_zero.mp (sub_ne j hz hp hab)
  have hy : (a.arg.div (diff a b)).value z p =
      a.value z p / (a.value z p - b.value z p) := by
    rw [I4P2Argument.value_div _ _ j hz hp, arg_value j hz hp, diff_value j hz hp hab]
  rw [ite_eq_right hab, i4_p2_ratio_moment la na lb nb zero_lt_one dab nb, zero_div,
    i4_p2_ratio_prim_zero, i4_real_trilog_zero, sub_zero, sub_zero, div_one]
  dsimp only
  simp only [eval_add, eval_smul, eval_trilog hz hp (affine_complement hab), hy,
    eval_ratioPrim hz hp (affine_ratio_complement hab) (comp_value b)
      (by rw [I4P2Argument.value_mul _ _ j hz hp, hy, comp_value])]
  push_cast
  ring

theorem eval_ratioMomentZero (b c : I4P2Slope) :
    eval j z p (ratioMomentZero j b c) = i4P2RatioMomentZero (b.value z p) (c.value z p) := by
  unfold ratioMomentZero
  by_cases hbc : b = c
  · rw [ite_eq_left hbc, hbc, i4_p2_ratio_moment_zero_self, eval_nil]
  have hV : (b.comp.div c.comp).value z p = (1 - b.value z p) / (1 - c.value z p) := by
    rw [I4P2Argument.value_div _ _ j hz hp, comp_value, comp_value]
  rw [ite_eq_right hbc, i4_p2_ratio_moment_zero (value_lt_one j hz hp b)
    (value_ne_zero j hz hp b) (value_lt_one j hz hp c) (sub_ne_zero.mp (sub_ne j hz hp hbc))]
  simp only [eval_sub, eval_add, eval_smul, eval_quotPrim hz hp hbc, eval_quotTrilog hz hp hbc,
    eval_zeta, eval_ratioPrim hz hp (comp_ratio_complement hbc) hV (hV.trans (one_mul _).symm)]
  push_cast
  ring

theorem eval_affineMomentZero (b : I4P2Slope) :
    eval j z p (affineMomentZero j b) = i4P2RatioMomentZero (b.value z p) 0 := by
  have nb := value_ne_zero j hz hp b
  rw [i4_p2_ratio_moment_zero (value_lt_one j hz hp b) nb zero_lt_one nb, zero_div,
    i4_p2_ratio_prim_zero, i4_real_trilog_zero, sub_zero, sub_zero, div_one, affineMomentZero,
    eval_add,
    eval_zeta, eval_ratioPrim hz hp (slope_complement' b) (comp_value b)
      ((comp_value b).trans (one_mul _).symm)]
  push_cast
  ring

theorem eval_scaleMoment (a b : I4P2Slope) :
    eval j z p (scaleMoment j a b) = i4P2ScaleRatioMoment (a.value z p) (b.value z p) := by
  have hV : (b.comp.pow (-1)).value z p = 1 / (1 - b.value z p) := by
    rw [I4P2Argument.value_pow, comp_value, zpow_neg_one, one_div]
  have hE := eval_ratioPrim hz hp (scale_complement b) (B := -b.value z p) hV
    (by rw [I4P2Argument.value_mul _ _ j hz hp, I4P2Argument.value_neg, arg_value j hz hp, hV])
  rw [i4_p2_scale_ratio_moment (value_lt_one j hz hp a) (value_ne_zero j hz hp a)
    (value_lt_one j hz hp b)]
  unfold scaleMoment
  dsimp only
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, hE, sub_self, i4_p2_ratio_prim_zero, sub_zero]
  · rw [ite_eq_right hab, eval_sub, hE, eval_ratioPrim hz hp (scale_moving_complement hab) hV
      (by rw [I4P2Argument.value_mul _ _ j hz hp, diff_value j hz hp hab, hV])]

theorem eval_mixed (a b : I4P2Slope) :
    eval j z p (mixed j a b) =
      a.value z p * i4ScaleMixedValue (a.value z p) (b.value z p) := by
  have na := value_ne_zero j hz hp a
  unfold mixed
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, i4_p2_outer_scale_mixed_diagonal na]
    simp only [eval_smul, eval_mul hz hp, eval_log hz hp, comp_value]
    push_cast
    field_simp
  have dab := sub_ne_zero.mp (sub_ne j hz hp hab)
  have hba := Ne.symm hab
  have hx : (b.arg.div (diff b a)).value z p =
      b.value z p / (b.value z p - a.value z p) := by
    rw [I4P2Argument.value_div _ _ j hz hp, arg_value j hz hp, diff_value j hz hp hba]
  rw [ite_eq_right hab, i4_scale_mixed_uniform (value_lt_one j hz hp a) (value_lt_one j hz hp b)
    na dab]
  dsimp only
  simp only [eval_sub, eval_add, eval_mul hz hp, eval_log hz hp,
    eval_dilog hz hp (affine_complement hba), eval_dilog hz hp (affine_ratio_complement hba), hx,
    I4P2Argument.value_mul _ _ j hz hp, comp_value, I4P2Argument.value_div _ _ j hz hp,
    diff_value j hz hp hab, arg_value j hz hp, one_sub_div na]
  ring

theorem eval_sqAffine (a b c : I4P2Slope) :
    eval j z p (sqAffine j a b c) =
      a.value z p * i4ScaleSqAffineValue (a.value z p) (b.value z p) (c.value z p) := by
  rw [i4_p2_sq_affine_value (value_lt_one j hz hp a) (value_ne_zero j hz hp a)
    (value_lt_one j hz hp b) (value_lt_one j hz hp c)]
  simp only [sqAffine, eval_smul, eval_sub, eval_add, eval_affineMoment hz hp,
    eval_ratioMoment hz hp]
  push_cast
  ring

theorem eval_sqMixed (a b : I4P2Slope) :
    eval j z p (sqMixed j a b) =
      a.value z p * i4ScaleSqMixedValue (a.value z p) (b.value z p) := by
  rw [i4_p2_sq_mixed_value (value_lt_one j hz hp a) (value_ne_zero j hz hp a)
    (value_lt_one j hz hp b)]
  simp only [sqMixed, eval_smul, eval_sub, eval_add, eval_affineMoment hz hp,
    eval_scaleMoment hz hp, eval_slopeTrilog hz hp]
  push_cast
  ring

theorem eval_productZero (b c : I4P2Slope) :
    eval j z p (productZero j b c) =
      i4ScaleLogProductZeroValue (b.value z p) (c.value z p) := by
  rw [i4_p2_log_product_zero_value (value_lt_one j hz hp b) (value_lt_one j hz hp c)]
  simp only [productZero, eval_smul, eval_sub, eval_add, eval_affineMomentZero hz hp,
    eval_ratioMomentZero hz hp]
  push_cast
  ring

end Sound

end I4P2Words

end QED.ThreeLoopE

end
