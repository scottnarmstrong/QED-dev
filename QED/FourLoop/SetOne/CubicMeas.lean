/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicJoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral measurability through the iterated radial integrals
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink
open QED.ChainProof.SetCUnitM (ladderDressedRadial)

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem underInt {μ : Measure β} [SFinite μ] {f : α → β → ℝ}
    (hf : Measurable fun u : α × β => f u.1 u.2) :
    Measurable fun x => ∫ y, f x y ∂μ :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

variable {p q : ℝ}

theorem val_comp (p q : ℝ) {t s : α → ℝ} (ht : Measurable t) (hs : Measurable s) :
    Measurable fun u => line3 1 p q (max (t u) 4) (s u) :=
  (measurable_line3 1 p q).comp ((ht.max measurable_const).prodMk hs)

theorem der_comp (hp : 0 < p) (hpq : p < q) {t s : α → ℝ}
    (ht : Measurable t) (hs : Measurable s) :
    Measurable fun u => deriv (line3 1 p q (max (t u) 4)) (s u) :=
  (measurable_slope hp hpq).1.comp (ht.prodMk hs)

theorem measurable_shell3 (hp : 0 < p) (hpq : p < q) :
    Measurable fun T => shell3 (max T 4) (p ^ 2) (q ^ 2) := by
  simp_rw [shell3, restore, intervalIntegral.integral_of_le zero_le_one]
  apply underInt
  exact measurable_snd.mul ((measurable_slope hp hpq).2.comp
    (measurable_fst.prodMk ((measurable_shellArg 1).comp measurable_snd)))

theorem measurable_pauli (p q : ℝ) :
    Measurable fun T => ∫ x in (0 : ℝ)..1, reg3 (max T 4) (p ^ 2) (q ^ 2) x := by
  simp_rw [reg3, restore, intervalIntegral.integral_of_le zero_le_one]
  apply underInt
  exact (measurable_snd.pow_const 2).mul
    (val_comp p q measurable_fst ((measurable_shellArg 1).comp measurable_snd))

theorem measurable_lad (hp : 0 < p) (hpq : p < q) (outer : Bool) :
    Measurable fun T => lad (line3 1 p q (max T 4)) p q outer := by
  have h (μ : ℝ) : Measurable fun u : ((ℝ × ℝ) × ℝ) × ℝ =>
      ladderDressedRadial (line3 1 p q (max u.1.1.1 4)) outer μ u.1.1.2 u.1.2 u.2 := by
    unfold ladderDressedRadial
    dsimp only
    cases outer <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      apply Measurable.sub <;> apply Measurable.mul
    all_goals try first | apply der_comp hp hpq | apply val_comp p q
    all_goals fun_prop
  unfold lad
  apply underInt
  apply underInt
  apply underInt
  exact (h _).sub (h _)

theorem measurable_self (hp : 0 < p) (hpq : p < q) (outer : Bool) :
    Measurable fun T => self (line3 1 p q (max T 4)) p q outer := by
  have h (μ : ℝ) : Measurable fun u : ((ℝ × ℝ) × ℝ) × ℝ =>
      selfDressedRadial (line3 1 p q (max u.1.1.1 4)) outer μ u.1.1.2 u.1.2 u.2 := by
    unfold selfDressedRadial selfDocDressed selfDocA1 selfDocA2
    dsimp only
    apply Measurable.mul _ (by fun_prop)
    cases outer <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      apply Measurable.add <;> apply Measurable.mul
    all_goals try first | apply der_comp hp hpq | apply val_comp p q
    all_goals fun_prop
  unfold self
  apply underInt
  apply underInt
  apply underInt
  exact (h _).sub (h _)

end
end QED.ChainPilot.Cubic
end
