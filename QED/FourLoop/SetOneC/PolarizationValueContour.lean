/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueTrace
public import QED.FourLoop.PowerCounting.PlaneDiagonal

/-!
# The prescription limit of a vacuum polarization graph at external momentum

For external energy below the electron mass the regulated value of a graph with a layout converges
as the prescription tends to `0`. The limit is the integral of the same integrand at prescription
`0`, with every loop momentum on the fixed complex plane `diag`.
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.FourLoop.DressedLoop.PolarizationValue
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
open QED.TwoLoop.Bridge QED.GradedProof
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}

/-! ### Momenta on the contour -/

/-- A momentum on the contour, with the real shift `q`. -/
def bend (q v : Vec) : CVec := Plane.point Plane.diag q v

theorem bend_zero_apply (q v : Vec) : bend q v 0 = zeta * v 0 + q 0 := by
  simp [bend, Plane.point, Plane.diag, Matrix.mulVec_diagonal, cv]

theorem bend_succ_apply (q v : Vec) (i : Fin 3) :
    bend q v i.succ = ((v i.succ + q i.succ : ℝ) : ℂ) := by
  simp [bend, Plane.point, Plane.diag, Matrix.mulVec_diagonal, cv, Fin.succ_ne_zero]

theorem bend_eq (q v : Vec) : bend q v = mk (zeta * v 0 + q 0) (Fin.tail (v + q)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [bend_zero_apply, mk_zero]
  · rw [bend_succ_apply]
    rfl

theorem bend_den {m : ℝ} {q : Vec} (hq : |q 0| < m) (v : Vec) :
    denC m 0 (bend q v) ≠ 0 := by
  have hd : denC m 0 (bend q v) =
      (((v 1 + q 1) ^ 2 + (v 2 + q 2) ^ 2 + (v 3 + q 3) ^ 2 + m ^ 2 -
        ((v 0 + q 0) ^ 2 - v 0 ^ 2 / 4) : ℝ) : ℂ) - ((v 0 * (v 0 + q 0) : ℝ) : ℂ) * I := by
    rw [denC, bend_eq, dotC_mk]
    have hs : sq3 (Fin.tail (v + q)) = (v 1 + q 1) ^ 2 + (v 2 + q 2) ^ 2 + (v 3 + q 3) ^ 2 := by
      simp only [sq3, Fin.sum_univ_three]
      rfl
    rw [hs]
    apply Complex.ext <;> simp [zeta, pow_two] <;> ring
  intro h0
  rw [hd] at h0
  have hr := congrArg Complex.re h0
  have hi := congrArg Complex.im h0
  simp only [sub_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, sub_im, mul_im, mul_zero, mul_one,
    zero_sub, sub_zero, add_zero, zero_re, zero_im, neg_eq_zero] at hr hi
  have hq2 : q 0 ^ 2 < m ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hq (abs_nonneg _) two_ne_zero
  rcases mul_eq_zero.mp hi with h | h
  · rw [h] at hr
    nlinarith [sq_nonneg (v 1 + q 1), sq_nonneg (v 2 + q 2), sq_nonneg (v 3 + q 3)]
  · rw [h] at hr
    nlinarith [sq_nonneg (v 1 + q 1), sq_nonneg (v 2 + q 2), sq_nonneg (v 3 + q 3), sq_nonneg (v 0)]

theorem bend_axis {L : ℕ} (a : Row L) (q : Vec) (x : Loops L) (z : ℝ) :
    Frame.axis (bend q (realize x a)) z = realize (Detour.path 0 x z) a + q := by
  rw [realize_read, bend, Plane.base_eq, Detour.axis_lc, realize_read]
  rfl

theorem spin_axis (δ : Fin w.length → ℤ) (k : Vec) (x : Loops (t+1)) (i : Slot w.length s) (z : ℝ) :
    Frame.axis (bend (slotShift δ i • k) (atSpin B w x i)) z =
      spinAt B w δ k (Detour.path 0 x z) i := by
  rw [spinAt, ← spin_read, ← spin_read, bend_axis]

theorem wire_axis (r : Row t) (x : Loops (t+1)) (z : ℝ) :
    Frame.axis (bend 0 (atWire x r)) z = atWire (Detour.path 0 x z) r := by
  have h (y : Loops (t+1)) : atWire y r = realize y (Fin.cons 0 r) := by
    rw [realize_cons, zero_smul, zero_add]
  rw [h, h, bend_axis, add_zero]

/-! ### Continuation of the factors -/

section
variable (P D) (f : Fields) (v : CVec) (i j : Idx)

theorem insertion_continues (y : Gauge G) (a : Option (Port G)) :
    Continues (fun z => insertion P D f y (cv (Frame.axis v z)) a i j)
      (insertion P D f y v a i j) := by
  cases a with
  | some a => exact Continues.const _
  | none =>
    refine axis_entire v (f:=fun v => kinetic P D f v i j) ?_
    simp only [kinetic,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    exact differentiable_const _ |>.mul
      (((differentiable_const _).mul (slash_diff i j)).add_const _)

theorem photonV_continues :
    Continues (fun z => photonV P D (cv (Frame.axis v z)) i j) (photonV P D v i j) := by
  refine axis_entire v (f:=fun v => photonV P D v i j) ?_
  have he (m : Idx) : Differentiable ℂ (fun v : CVec => v m) := differentiable_apply _
  exact (differentiable_const _).mul ((differentiable_const _).mul
    ((differentiable_dotC.mul_const _).sub ((he i).mul (he j))))

variable {v}

theorem prop_continues (hv : denC ((flavors P).mass f) 0 v ≠ 0) :
    Continues (fun z => prop P (1 * prescriptionAt z) f (cv (Frame.axis v z)) i j)
      (prop P 0 f v i j) := by
  simp only [prop,epC,Matrix.smul_apply,smul_eq_mul]
  apply (Continues.const _).mul
  apply (axis_inv one_ne_zero _ hv).mul
  refine axis_entire v (f:=fun v => numC ((flavors P).mass f) v i j) ?_
  exact (differentiable_const _).sub (slash_diff i j)

theorem bridge_continues (h₁ : denC P.mγ 0 v ≠ 0) (h₂ : denC P.Λ 0 v ≠ 0) :
    Continues (fun z => bridge P (1 * prescriptionAt z) (cv (Frame.axis v z)) i j)
      (bridge P 0 v i j) :=
  (Continues.const _).mul ((Continues.const _).mul
    (continue_sub (axis_inv one_ne_zero _ h₁) (axis_inv one_ne_zero _ h₂)))

end

/-! ### The integrand on the contour -/

/-- The integrand on the contour, at prescription `0`. -/
def onContour (P : Params) (D : Ct) (B : Env t G d s) (w : Word t G) (δ : Fin w.length → ℤ)
    (k : Vec) (e : Fin 2 → Idx) (x : Loops (t+1)) : ℂ :=
  integrand P D 0 B w e (fun i => bend (slotShift δ i • k) (atSpin B w x i))
    (fun r => bend 0 (atWire x r))

theorem slot_small {δ : Fin l → ℤ} (hδ : ∀ i, |δ i| ≤ 1) {m : ℝ} {k : Vec} (hm : 0 < m)
    (hk : |k 0| < m) (i : Slot l s) : |(slotShift δ i • k) 0| < m := by
  rcases i with i | i
  · have h1 : |((δ i : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hδ i
    change |δ i • k 0| < m
    rw [zsmul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hk
  · change |(0 : ℤ) • k 0| < m
    simpa using hm

theorem contour_continues (hp : Regulated P) (D : Ct) (B : Env t G d s) (w : Word t G)
    {δ : Fin w.length → ℤ} (hδ : ∀ i, |δ i| ≤ 1) {k : Vec} (hk : |k 0| < P.m) (e : Fin 2 → Idx)
    (x : Loops (t+1)) :
    Continues (fun z => integrand P D (1 * prescriptionAt z) B w e
      (fun i => cv (spinAt B w δ k (Detour.path 0 x z) i))
      (fun r => cv (atWire (Detour.path 0 x z) r))) (onContour P D B w δ k e x) := by
  simp only [← spin_axis, ← wire_axis]
  unfold integrand onContour integrand
  refine Continues.sum _ fun u _ => (Continues.const _).mul ?_
  refine Continues.sum _ fun y _ => Continues.sum _ fun a _ => Continues.sum _ fun b _ => ?_
  unfold component
  refine Continues.mul (Continues.mul (Continues.prod _ fun i _ => ?_)
    (Continues.prod _ fun j _ => ?_)) (Continues.prod _ fun i _ => ?_)
  · exact photonV_continues ..
  · exact bridge_continues _ _ _ (bend_den (by simpa using hp.hγ) _)
      (bend_den (by simpa using hp.hΛ) _)
  · refine (insertion_continues ..).mul (prop_continues _ _ _ _ (bend_den ?_ _))
    refine (slot_small hδ hp.hm hk i).trans_le ?_
    exact le_leptonFlavors_mass P noHeavy hp.h₁ hp.h₂
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) _

/-! ### Conservation -/

/-- The external momentum enters at the first photon, leaves at the second, and is conserved. -/
def Enters (X : Layout C G d s l) (δ : Fin l → ℤ) : Prop :=
  ∀ v, ∑ i, ((if (X.ends i).2 = v then Sum.elim (slotShift δ) 0 i else 0) -
      (if (X.ends i).1 = v then Sum.elim (slotShift δ) 0 i else 0)) +
    ((if (X.a (.inl 0)).1 = v then (1:ℤ) else 0) - (if (X.a (.inl 1)).1 = v then 1 else 0)) = 0

section
variable (h : Valid B w X g) (δ : Fin w.length → ℤ) (k : Vec) (x : Loops (t+1))

theorem moved_split (f : Line C) : moved h δ k x f =
    realize x (flow B w X.rev (h.arcs.symm f)) +
      (Sum.elim (slotShift δ) 0 (h.arcs.symm f) : ℤ) • k := by
  unfold moved
  rcases h.arcs.symm f with i | j
  · simp only [Sum.elim_inl, spinAt, flow, spin_read]
  · simp only [Sum.elim_inr, flow, light_read, Pi.zero_apply, zero_smul, add_zero]

include h in
theorem external (v : Fin N) : externalMomentum C 0 0 ![k,-k] v =
    ((if (X.a (.inl 0)).1 = v then (1:ℤ) else 0) -
      (if (X.a (.inl 1)).1 = v then 1 else 0)) • k := by
  have hj (j : Fin 2) : (∃ a : PhotonSlot κ, a.1 = v ∧ C.1.2 (.inl j) = .inr a) ↔
      (X.a (.inl j)).1 = v := by
    rw [h.probe j]
    constructor
    · rintro ⟨a, ha, he⟩
      rw [Sum.inr.inj he, ha]
    · intro hv
      exact ⟨_, hv, rfl⟩
  simp only [externalMomentum, Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_two, hj,
    zero_add, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs <;> simp

theorem moved_conserved (he : Enters X δ) : IsConserved C 0 0 ![k,-k] (moved h δ k x) := by
  intro v
  have h₁ := flows (X := h.arcs) (R := flow B w X.rev) h.balanced x v
  rw [vanish, add_zero] at h₁
  have h₂ : inflow (fun f : Line C => (Sum.elim (slotShift δ) 0 (h.arcs.symm f) : ℤ) • k) v =
      (∑ i, ((if (X.ends i).2 = v then Sum.elim (slotShift δ) 0 i else 0) -
        (if (X.ends i).1 = v then Sum.elim (slotShift δ) 0 i else 0)) : ℤ) • k := by
    rw [inflow, ← h.arcs.sum_comp, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.symm_apply_apply]
    change ((if (X.ends i).2 = v then _ else _) - (if (X.ends i).1 = v then _ else _)) = _
    split_ifs <;> simp
  have h₃ : inflow (moved h δ k x) v =
      inflow (fun f => realize x (flow B w X.rev (h.arcs.symm f))) v +
        inflow (fun f : Line C => (Sum.elim (slotShift δ) 0 (h.arcs.symm f) : ℤ) • k) v := by
    simp only [inflow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [moved_split]
    split_ifs <;> abel
  rw [h₃, h₁, zero_add, h₂, external h, ← add_smul, he v, zero_smul]

end

/-! ### The limit -/

/-- **The prescription limit of a graph with a layout.** -/
theorem graph_limit (hp : Regulated P) (hc : External C) (hd : Shared (flavors P) D g C)
    (hn : n C = t+1) (hl : 0 < w.length) (h : Valid B w X g) {δ : Fin w.length → ℤ}
    (hδ : ∀ i, |δ i| ≤ 1) (hx : Enters X δ) {k : Vec} (hk : |k 0| < P.m) (e : Fin 2 → Idx) :
    Integrable (onContour P D B w δ k e) ∧
      Tendsto (fun ε => Graded.contractionValue {P with ε} (flavors P) D C g 0 0 ![k,-k] 0 0 e)
        (𝓝[>] 0) (𝓝 (zeta^(t+1) * ((((2 * Real.pi) ^ (4 * (t+1)) : ℝ) : ℂ)⁻¹ *
          ∫ x, onContour P D B w δ k e x))) := by
  let c : ℂ := (((2 * Real.pi) ^ (4 * (t+1)) : ℝ) : ℂ)
  have hc0 : c ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hr : ∀ x f, IsChord f → moved h δ k x f =
      chordMomentum (matrixAct Vec (chart hn h.arcs (flow B w X.rev)) x +
        chordValues hn (moved h δ k 0)) f := by
    intro x f hf
    have he : matrixAct Vec (chart hn h.arcs (flow B w X.rev)) x +
        chordValues hn (moved h δ k 0) = chordValues hn (moved h δ k x) := by
      funext i
      rw [Pi.add_apply, matrixAct_apply, chordValues, chordValues, moved_split h δ k x,
        moved_split h δ k 0]
      have h0 (r : Row (t+1)) : realize (0 : Loops (t+1)) r = 0 := by simp [realize]
      rw [h0, zero_add]
      rfl
    rw [he, chordMomentum_chordValues hn _ hf]
  have hroom : Detour.Room P (moved h δ k (Detour.base (0 : Times (t+1)))) := by
    have hb : Detour.base (0 : Times (t+1)) = 0 := by
      funext i j
      refine Fin.cases rfl (fun j => rfl) j
    rw [hb]
    intro f
    obtain ⟨i, rfl⟩ := h.arcs.surjective f
    rcases i with i | j
    · change |moved h δ k 0 (.inl (X.e i)) 0| < P.m
      rw [moved_spin, spinAt, ← spin_read]
      simpa [realize] using slot_small hδ hp.hm hk i
    · change |moved h δ k 0 (.inr (X.p j)) 0| < min P.mγ P.Λ
      rw [moved_light]
      have h0 : atWire (0 : Loops (t+1)) (B.wire j) = 0 := by
        unfold atWire realize
        simp [Fin.tail]
      rw [h0]
      cases X.rev j <;> simpa [sense] using ⟨hp.hγ, hp.hΛ⟩
  have key := Detour.custom hp hc hd hn ((0,0,e) : Pins 0 2)
    (unimodular (X := h.arcs) hn h.balanced h.pivots) (moved h δ k)
    (fun x => moved_conserved h δ k x hx) (r := chordValues hn (moved h δ k 0)) hr hroom (c := 1)
    (f := fun ε x => c⁻¹ * integrand P D ε B w e (fun i => cv (spinAt B w δ k x i))
      (fun r => cv (atWire x r)))
    (fun ε x => by
      rw [one_mul, QED.ChainProof.SetANest.routedIntegrand]
      exact congrArg (c⁻¹ * ·) (amplitude_eq {P with ε} D h δ k x ![k,-k] hl e))
    (G := fun x => c⁻¹ * onContour P D B w δ k e x)
    (fun x => (Continues.const _).mul (contour_continues hp D B w hδ hk e x))
  refine ⟨?_, ?_⟩
  · have := key.1.const_mul c
    simpa only [mul_inv_cancel_left₀ hc0] using this
  · have h2 := key.2
    simp only [one_mul, integral_const_mul] at h2
    exact h2

end
end QED.FourLoop.DressedLoop.PolarizationValue
end
