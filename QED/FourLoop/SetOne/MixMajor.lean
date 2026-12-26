/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixClosedBounds

/-!
# Uniformly integrable comparison functions on a line and a pair of lines
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


variable {X : Type} [NormedAddCommGroup X]


def height (x : X) : ℝ := 1+‖x‖
def fall (x : X) := (height x ^ 5)⁻¹
def either (k x : X) := fall x + fall (x+k)
def sepWeight (h i j : X) (q : X × X) :=
  either h q.1 * either i q.2 + either h q.1 * fall (q.1-q.2-j) +
    either i q.2 * fall (q.1-q.2-j)

theorem height_one (x : X) : 1 ≤ height x := le_add_of_nonneg_right (norm_nonneg _)
theorem height_pos (x : X) : 0 < height x := zero_lt_one.trans_le (height_one x)

theorem fall_pos (x : X) : 0 ≤ fall x := by unfold fall; have := height_pos x; positivity
theorem either_pos (k x : X) : 0 ≤ either k x := add_nonneg (fall_pos _) (fall_pos _)
theorem sepWeight_pos (h i j : X) (q : X × X) : 0 ≤ sepWeight h i j q :=
  add_nonneg (add_nonneg (mul_nonneg (either_pos ..) (either_pos ..))
    (mul_nonneg (either_pos ..) (fall_pos _))) (mul_nonneg (either_pos ..) (fall_pos _))

@[fun_prop] theorem fall_cont : Continuous (fall (X:=X)) := by
  refine Continuous.inv₀ ?_ fun x => pow_ne_zero _ (height_pos x).ne'
  unfold height
  fun_prop

@[fun_prop] theorem either_cont : Continuous (fun p : X × X => either p.1 p.2) := by
  unfold either
  fun_prop

theorem sepWeight_cont : Continuous (fun p : (X × X × X) × X × X =>
    sepWeight p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold sepWeight either
  fun_prop


variable [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]

theorem fall_int (hd : Module.finrank ℝ X < 5) : Integrable (fall (X:=X)) := by
  have h := integrable_one_add_norm (E:=X) (μ:=volume) (r:=((5:ℕ):ℝ)) (by exact_mod_cast hd)
  exact h.congr (.of_forall fun x => by
    dsimp only [fall,height]
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast])

variable (hd : Module.finrank ℝ X < 5)
include hd

theorem either_int (k : X) : Integrable (either k) :=
  (fall_int hd).add ((fall_int hd).comp_add_right k)

theorem either_val (k : X) : (∫ x, either k x) = 2 * (∫ x : X, fall x) := by
  unfold either
  rw [integral_add (fall_int hd) ((fall_int hd).comp_add_right k)]
  rw [integral_add_right_eq_self,two_mul]

theorem coupled_int (k : X) (g : X → X → X) (hc : Continuous (Function.uncurry g))
    (hi : ∀ a, Integrable (fun b => fall (g a b)))
    (hh : ∀ a, (∫ b, fall (g a b)) = ∫ x : X, fall x) :
    Integrable (fun q : X × X => either k q.1 * fall (g q.1 q.2)) ∧
    (∫ q : X × X, either k q.1 * fall (g q.1 q.2)) = 2 * (∫ x : X, fall x) * (∫ x : X, fall x) := by
  let c := ∫ x : X, fall x
  have he (a : X) : (∫ b, either k a * fall (g a b)) = either k a * c := by
    rw [integral_const_mul,hh]
  have hm : Continuous (fun q : X × X => either k q.1 * fall (g q.1 q.2)) :=
    (either_cont.comp (continuous_const.prodMk continuous_fst)).mul (fall_cont.comp hc)
  have hint : Integrable (fun q : X × X => either k q.1 * fall (g q.1 q.2)) := by
    rw [Measure.volume_eq_prod,integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨.of_forall fun a => (hi a).const_mul (either k a),?_⟩
    refine ((either_int hd k).mul_const c).congr (.of_forall fun a => ?_)
    dsimp only
    simp only [Real.norm_of_nonneg (mul_nonneg (either_pos ..) (fall_pos _))]
    exact (he a).symm
  refine ⟨hint, (integral_prod _ hint).trans ?_⟩
  simp only [he,integral_mul_const,either_val hd]
  rfl

end

end QED.ChainPilot.Mixed
end
