/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueWard
public import QED.FourLoop.SetOneC.PolarizationValueTransport

/-!
# The longitudinal part of the inner photon does not contribute

The one-loop trace is integrable on the contour at external energy below the electron mass, because
it is the integrand of the one-loop polarization graph. By the Ward identity the main electron loop
with both photon ends contracted is a difference of two translates of this trace, plus a part that
is odd in the photon momentum. Against an even function of the photon momentum both integrate to
zero.
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open QED.WickModel QED.TwoLoop.Enumeration QED.ChainProof.Enum
open QED.GradedProof.VP2 QED.GradedProof.SE2
namespace QED.FourLoop.DressedLoop.PolarizationValue
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.Graded QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open Matrix QED.Dirac QED.GradedProof QED.GradedProof.RPi4

/-! ### The one-loop graph -/

/-- Two photon vertices. -/
def twoKinds : Fin 2 → Wick.VertexKind := ![.gauge, .gauge]

/-- The one-loop polarization graph. -/
def loopGraph : Contraction 0 2 twoKinds :=
  ⟨(fermionPerm0 twoKinds [[fvK twoKinds 0, fvK twoKinds 1]],
    photonPerm2 twoKinds
      [(.inl 0, .inr (psK twoKinds 0 0)), (.inl 1, .inr (psK twoKinds 1 0))]),
    by decide +kernel⟩

/-- No inner photon. -/
def loopEnv : Env 0 0 0 0 where
  wire := ![]
  tree := ![]
  transfer := ![]
  bubble := fun j => j.1.elim0
  second := fun j => j.1.elim0

def loopWord : Word 0 0 := [⟨some (.inl 0), ![]⟩, ⟨some (.inl 1), ![]⟩]

def loopPath : Layout loopGraph 0 0 0 2 where
  v := Sum.elim ![fvK twoKinds 0, fvK twoKinds 1] (fun j => j.1.elim0)
  z := ![]
  a := Sum.elim ![psK twoKinds 0 0, psK twoKinds 1 0] (Sum.elim ![] ![])
  e := Sum.elim ![⟨fvK twoKinds 0, by decide +kernel⟩, ⟨fvK twoKinds 1, by decide +kernel⟩]
    (fun j => j.1.elim0)
  p := ![]
  rev := ![]

theorem loopPath_valid : Valid loopEnv loopWord loopPath 0 := by
  constructor
  all_goals first
    | decide +kernel
    | (unfold Pivots; decide +kernel)
    | (unfold Conserved; decide +kernel)

def loopShift : Fin 2 → ℤ := ![-1, 0]

theorem loopShift_le : ∀ i, |loopShift i| ≤ 1 := by decide

theorem loopPath_enters : Enters loopPath loopShift := by
  unfold Enters
  decide +kernel

theorem loopGraph_irreducible : IsOnePI loopGraph := by decide +kernel

theorem loopGraph_count : loopCount loopGraph = 1 := by
  rw [loopCount_eq_card]; decide +kernel

/-! ### Its integrand -/

theorem cycle_two (M : Slot 2 0 → Mat) :
    (∑ a : Indices 2 0, ∏ i, M i (a i) (a (nextSlot i))) =
      (M (.inl 0) * M (.inl 1)).trace := by
  let E : Idx × Idx ≃ Indices 2 0 :=
    ⟨fun a => Sum.elim ![a.1,a.2] (fun j => j.1.elim0), fun a => (a (.inl 0), a (.inl 1)),
      fun _ => rfl, fun a => by
      funext i
      rcases i with i | i
      · fin_cases i <;> rfl
      · exact i.1.elim0⟩
  rw [← E.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum_type, Fin.prod_univ_two, Finset.prod_of_isEmpty, mul_one]
  rfl

theorem integrand_loop (P : Params) (D : Ct) (o : Fin 2 → Idx)
    (a b : Polarization.Step 0 0)
    (p : Slot 2 0 → CVec) (q : Row 0 → CVec) :
    integrand P D 0 loopEnv [a,b] o p q = ∑ f : Fields, ((flavors P).coeff f : ℂ) *
      (packetAt P D 0 loopEnv [a,b] p (fun _ => f) (Sum.elim o (Sum.elim ![] ![]))
          (.inl (0 : Fin 2)) *
        packetAt P D 0 loopEnv [a,b] p (fun _ => f) (Sum.elim o (Sum.elim ![] ![]))
          (.inl (1 : Fin 2))).trace := by
  unfold PolarizationValue.integrand
  rw [paint_zero]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [coefficient_zero]
  let y₀ : PinnedAt 0 o := ⟨Sum.elim o (Sum.elim ![] ![]), fun _ => rfl⟩
  have hu (y : PinnedAt 0 o) : y = y₀ := by
    apply Subtype.ext
    funext i
    rcases i with i | i | i
    · exact y.2 i
    · exact i.elim0
    · exact i.elim0
  rw [Fintype.sum_eq_single y₀ fun y hy => absurd (hu y) hy]
  refine congrArg _ ?_
  rw [← cycle_two (packetAt P D 0 loopEnv [a,b] p (fun _ => f) y₀.1)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [component, Finset.prod_of_isEmpty, one_mul, packetAt, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  rfl

theorem contour_loop (P : Params) (D : Ct) (k : Vec) (o : Fin 2 → Idx) (x : Loops 1) :
    onContour P D loopEnv loopWord loopShift k o x = oneTrace P k o (x 0) := by
  refine (integrand_loop P D o _ _ _ _).trans (Finset.sum_congr rfl fun f _ => ?_)
  have hw : atWire x (![] : Row 0) = 0 := by simp [atWire, realize]
  refine congrArg (_ * ·) ?_
  change (gaugeV P (o 0) * prop P 0 f (bend ((-1 : ℤ) • k) (x 0 + atWire x ![])) *
    (gaugeV P (o 1) * prop P 0 f (bend ((0 : ℤ) • k) (x 0 + atWire x ![])))).trace = _
  rw [hw]
  simp only [neg_one_smul, zero_smul, add_zero]
  rfl

/-- **The one-loop trace is integrable** at external energy below the electron mass. -/
theorem oneTrace_int {P : Params} (hp : Regulated P) {k : Vec} (hk : |k 0| < P.m)
    (o : Fin 2 → Idx) : Integrable (oneTrace P k o) := by
  have hd : PowerCounting.Shared (flavors P) noCt (0 : Grading twoKinds) loopGraph :=
    fun _ _ _ hf => (hf ((by decide : ∀ v, twoKinds v = .gauge) _)).elim
  have hl := (graph_limit (D := noCt) hp (.of_one loopGraph_irreducible (by decide)) hd
    loopGraph_count (by decide) loopPath_valid loopShift_le loopPath_enters hk o).1
  rw [funext (contour_loop P noCt k o)] at hl
  have he := volume_preserving_funUnique (Fin 1) Vec
  exact (he.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) Vec).measurableEmbedding).mp hl

/-! ### The longitudinal part -/

/-- The main loop with both ends of the inner photon contracted with its momentum. -/
def longAt (P : Params) (k : Vec) (o : Fin 2 → Idx) (x q : Vec) : ℂ :=
  ∑ j, ∑ α, ∑ β, lowered (bend 0 q) α * lowered (bend 0 q) β * mainLoop j P k o α β x q

/-- **The longitudinal part of the inner photon integrates to zero.** -/
theorem long_zero {P : Params} (hp : Regulated P) {k : Vec} (hk : |k 0| < P.m) (o : Fin 2 → Idx)
    {h : Vec → ℂ} (he : ∀ q, h (-q) = h q)
    (hi : Integrable (fun x : Loops 2 => h (x 1) * longAt P k o (x 0) (x 1))) :
    ∫ x : Loops 2, h (x 1) * longAt P k o (x 0) (x 1) = 0 := by
  let e := MeasurableEquiv.finTwoArrow (α := Vec)
  have hv : MeasurePreserving e volume volume := volume_preserving_finTwoArrow Vec
  let G : Vec × Vec → ℂ := fun p => h p.2 * longAt P k o p.1 p.2
  have hG : Integrable G := (hv.integrable_comp_emb e.measurableEmbedding).mp hi
  let J : Vec → ℂ := fun q => h q * ((P.e : ℂ) * ∫ x, linear P k o x q)
  have ho := oneTrace_int hp hk o
  have hs : ∀ᵐ q : Vec, ∫ x, G (x,q) = J q := by
    filter_upwards [hG.prod_left_ae] with q hq
    by_cases h0 : h q = 0
    · simp only [G, J, h0, zero_mul, integral_zero]
    have hq' : Integrable fun x => longAt P k o x q := by
      refine (hq.const_mul (h q)⁻¹).congr (Eventually.of_forall fun x => ?_)
      exact inv_mul_cancel_left₀ h0 _
    have ht : Integrable fun x => (P.e : ℂ) ^ 2 * (oneTrace P k o (x+q) - oneTrace P k o x) :=
      ((ho.comp_add_right q).sub ho).const_mul _
    have hw (x : Vec) : longAt P k o x q =
        (P.e : ℂ) ^ 2 * (oneTrace P k o (x+q) - oneTrace P k o x) +
          (P.e : ℂ) * linear P k o x q := main_ward hp hk o x q
    have hl : Integrable fun x => (P.e : ℂ) * linear P k o x q := by
      refine (hq'.sub ht).congr (Eventually.of_forall fun x => ?_)
      change longAt P k o x q - _ = _
      rw [hw]
      ring
    have h1 : ∫ x, (P.e : ℂ) ^ 2 * (oneTrace P k o (x+q) - oneTrace P k o x) = 0 := by
      rw [integral_const_mul, integral_sub (ho.comp_add_right q) ho,
        integral_add_right_eq_self (oneTrace P k o) q, sub_self, mul_zero]
    change ∫ x, h q * longAt P k o x q = h q * _
    rw [integral_const_mul]
    simp only [hw]
    rw [integral_add ht hl, h1, zero_add, integral_const_mul]
  have hodd (q : Vec) : J (-q) = -J q := by
    simp only [J, he, linear_neg, integral_neg, mul_neg]
  have hJ : ∫ q, J q = 0 := by
    have h2 := integral_neg_eq_self J volume
    simp only [hodd, integral_neg] at h2
    exact self_eq_neg.mp h2.symm
  calc _ = ∫ x, G (e x) := rfl
    _ = ∫ p, G p := hv.integral_comp e.measurableEmbedding G
    _ = ∫ q, ∫ x, G (x,q) := integral_prod_symm G hG
    _ = _ := (integral_congr_ae hs).trans hJ

end
end QED.FourLoop.DressedLoop.PolarizationValue
end
