/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ValueTurn
public import QED.FourLoop.SetOneC.PolarizationValueContour

/-!
# The prescription limit as a Euclidean integral

The regulated value of a graph converges, as the prescription tends to `0`, to the integral of the
same integrand with Euclidean loop momenta. This is stated for the routing of the general theory,
with external energies below the masses, and for a vacuum polarization graph with a layout, at
external momentum without energy.
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.FourLoop.Turn
noncomputable section
open Complex QED.ChainProof QED.ChainProof.RepsIntBB QED.GradedProof.X0
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.TwoLoop.Routing QED.Graded QED.TwoLoop.Relabel QED.OrderNine QED.GradedProof.RPi4
open QED.ChainProof.SetANest
open QED.Numerical.Level QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Plane
open QED.PowerCounting.Polarization QED.FourLoop.DressedLoop
open QED.FourLoop.DressedLoop.PolarizationValue
open scoped Classical
open Matrix

/-- The constant in front of an integral over `L` turned loop momenta. -/
def turnConst (w : ℂ) (L : ℕ) : ℂ := w ^ L * (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹

/-! ### The general routing -/

section General
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {P : Params} {D : Ct} {g : Grading κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}

theorem below_of_small (hp : Regulated P) (h : ∀ i, |extPart C po pi q i 0| < threshold P i) :
    Below P (flavors P) (extPart C po pi q) :=
  fun i => ⟨_, h i, fun _ hm => threshold_le hp hm⟩

theorem clear_of_small (hp : Regulated P) (h : ∀ i, |extPart C po pi q i 0| < threshold P i) :
    Clear P (flavors P) po pi q C 0 := by
  have h0 : lineMomentum₂ C po pi q (0 : Loops (n C)) = extPart C po pi q := by
    funext i
    rw [momentum_eq]
    simp [momentum]
  have := Detour.room (v := (0 : Loops (n C))) hp (po := po) (pi := pi) (q := q) (by
    rw [h0]; exact h)
  exact this

/-- **The prescription limit on any turned plane.** -/
theorem turn_limit (hp : Regulated P) (hc : External C) (hd : Shared (flavors P) D g C)
    (h : ∀ i, |extPart C po pi q i 0| < threshold P i) {w : ℂ} (hw : 0 < w.im) (e : Pins nf na) :
    Integrable (evalOn P (flavors P) D g pi q (extPart C po pi q) e (turnPlane w)) ∧
      Tendsto (fun ε => Graded.contractionValue {P with ε} (flavors P) D C g po pi q
        e.1 e.2.1 e.2.2) (𝓝[>] 0) (𝓝 (turnConst w (n C) *
          value P (flavors P) D g pi q (extPart C po pi q) e (turnPlane w))) := by
  have hv := moments hp.ha hp.hb
  have hb := below_of_small hp h
  refine ⟨turn_integrable hc hv hb hw e, ?_⟩
  have key := (prescription P _ D g po pi q e.1 e.2.1 e.2.2 hc hd hv (clear_of_small hp h)).2
  have hz : 0 < zeta.im := by norm_num [zeta]
  have ht := value_turn (D := D) (g := g) (pIn := pi) (qIn := q) hc hv hb hw hz e
  have hr : response P (flavors P) D g po pi q e.1 e.2.1 e.2.2 C 0 =
      turnConst w (n C) * value P (flavors P) D g pi q (extPart C po pi q) e (turnPlane w) := by
    rw [turnConst, mul_right_comm, ht, turn_zeta]
    simp only [response, integralAtZero, deformed, value, evalOn, base_lines, amplitude,
      integral_const_mul, mul_assoc]
    ring
  rwa [hr] at key

/-- **The prescription limit as a Euclidean integral.** -/
theorem euclid_limit (hp : Regulated P) (hc : External C) (hd : Shared (flavors P) D g C)
    (h : ∀ i, |extPart C po pi q i 0| < threshold P i) (e : Pins nf na) :
    Integrable (evalOn P (flavors P) D g pi q (extPart C po pi q) e (turnPlane I)) ∧
      Tendsto (fun ε => Graded.contractionValue {P with ε} (flavors P) D C g po pi q
        e.1 e.2.1 e.2.2) (𝓝[>] 0) (𝓝 (turnConst I (n C) *
          value P (flavors P) D g pi q (extPart C po pi q) e (turnPlane I))) :=
  turn_limit hp hc hd h (by simp) e

end General

/-! ### Graphs with a layout -/

section Path
variable {L : ℕ}

/-- The real path that leads to the turned loop momenta. -/
def tilt (w : ℂ) (x : Loops L) (t : ℝ) : Loops L :=
  fun i => Fin.cons ((w.re + t * w.im) * x i 0) (Fin.tail (x i))

theorem tilt_zero (w : ℂ) (x : Loops L) (t : ℝ) (i : Fin L) :
    tilt w x t i 0 = (w.re + t * w.im) * x i 0 := rfl

theorem tilt_succ (w : ℂ) (x : Loops L) (t : ℝ) (i : Fin L) (j : Fin 3) :
    tilt w x t i j.succ = x i j.succ := rfl

theorem axis_turn (w : ℂ) (q : Vec) (a : Row L) (x : Loops L) (t : ℝ) :
    Frame.axis (point (turnPlane w) q (reading a x)) t = reading a (tilt w x t) + q := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Frame.axis, turn_point, mk_zero, Pi.add_apply, reading, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, tilt_zero, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
    simp only [mul_zero, sub_zero, zero_add, add_zero, Finset.mul_sum]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => by ring)
  · simp [Frame.axis, point, turnPlane, Matrix.mulVec_diagonal, cv, reading, Finset.sum_apply,
      tilt_succ, Fin.succ_ne_zero]

theorem tilt_change (w : ℂ) (M : Detour.ZMat L) (r x : Loops L) (t : ℝ) :
    tilt w (Detour.change M r x) t =
      matrixAct Vec M (tilt w x t) + fun i => Detour.normal (r i) := by
  funext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [tilt_zero, Detour.change, matrixAct_apply, Detour.normal, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, Fin.cons_zero, add_zero]
    simp only [zsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [tilt_succ, Detour.change, matrixAct_apply, Detour.normal, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, Fin.cons_succ, Fin.tail]

/-- **Another routing.** A conserved routing whose chords carry an integer unimodular combination of
the loop momenta, up to a shift without energy, has the same integral on a turned plane. -/
theorem turn_routed {L N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
    {P : Params} {D : Ct} {g : Grading κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
    (hp : Regulated P) (hc : External C) (hd : Shared (flavors P) D g C) (hn : n C = L)
    (e : Pins nf na) {M : Detour.ZMat L} {r : Loops L} (hu : IsUnit M.det)
    (hr : ∀ i, r i 0 = 0) (k : Loops L → Line C → Vec) (hcons : ∀ x, IsConserved C po pi q (k x))
    (hchord : ∀ x i, IsChord i → k x i = chordMomentum (matrixAct Vec M x + r) i)
    (hb : Below P (flavors P) (extPart C po pi q)) {z : ℂ} (hz : 0 < z.im)
    {f : ℝ → Loops L → ℂ} (he : ∀ ε x, Graded.regulatedAmplitude {P with ε} (flavors P) D C g pi q
      (k x) e.1 e.2.1 e.2.2 = f ε x) {G : Loops L → ℂ}
    (ht : ∀ x, Continues (fun y => f (1 * prescriptionAt y) (tilt z x y)) (G x)) :
    Integrable G ∧ (∫ x, G x) =
      value P (flavors P) D g pi q (extPart C po pi q) e (turnPlane z) := by
  subst L
  let F := evalOn P (flavors P) D g pi q (extPart C po pi q) e (turnPlane z)
  have hF : Integrable F := turn_integrable hc (moments hp.ha hp.hb) hb hz e
  have hn : (fun i => Detour.normal (r i)) = r := by
    funext i j
    refine Fin.cases (hr i).symm (fun j => rfl) j
  obtain ⟨ha, hi⟩ := Detour.shift_volume hu r hF
  have hG : G = fun x => F (Detour.change M r x) := by
    funext x
    refine (ht x).unique (axis_amplitude P (flavors P) D g pi q _ one_ne_zero hd
      ((hb.good hz).safe (Detour.change M r x)) e) fun y => ?_
    rw [← he, lineMomentum₂_of_routing k hcons M r hchord]
    have hl : sliced (Plane.lines (extPart C po pi q) (turnPlane z) (Detour.change M r x)) y =
        lineMomentum₂ C po pi q (matrixAct Vec M (tilt z x y) + r) := by
      funext i
      rw [sliced, Plane.lines, axis_turn, tilt_change, hn, momentum_eq]
      rfl
    rw [hl]
    rfl
  rw [hG]
  exact ⟨ha, hi⟩

end Path

section Layout
variable {N t G d s : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
variable {B : Env t G d s} {w : Word t G} {X : Layout C G d s w.length}

/-- The integrand with all loop energies multiplied by `z`, at prescription `0`. -/
def onTurn (z : ℂ) (P : Params) (D : Ct) (B : Env t G d s) (w : Word t G)
    (δ : Fin w.length → ℤ) (k : Vec) (e : Fin 2 → Idx) (x : Loops (t+1)) : ℂ :=
  PolarizationValue.integrand P D 0 B w e
    (fun i => point (turnPlane z) (slotShift δ i • k) (Polarization.atSpin B w x i))
    (fun r => point (turnPlane z) 0 (atWire x r))

theorem turn_den {m : ℝ} {z : ℂ} (hz : 0 < z.im) {q : Vec} (hq : |q 0| < m) (v : Vec) :
    denC m 0 (point (turnPlane z) q v) ≠ 0 := by
  intro h0
  have h := den_lower (m := m) hz (v 0) (q 0) (Fin.tail v + Fin.tail q)
  rw [← turn_point, h0, norm_zero, mul_zero] at h
  have h1 : q 0 ^ 2 < m ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hq (abs_nonneg _) two_ne_zero
  nlinarith [sq3_nonneg (Fin.tail v + Fin.tail q),
    mul_nonneg (normSq_nonneg z) (sq_nonneg (v 0))]

theorem axis_spin (z : ℂ) (δ : Fin w.length → ℤ) (k : Vec) (x : Loops (t+1))
    (i : Slot w.length s) (y : ℝ) :
    Frame.axis (point (turnPlane z) (slotShift δ i • k) (Polarization.atSpin B w x i)) y =
      PolarizationValue.spinAt B w δ k (tilt z x y) i := by
  rw [PolarizationValue.spinAt, ← spin_read, ← spin_read, realize_read, realize_read, axis_turn]

theorem axis_wire (z : ℂ) (r : Row t) (x : Loops (t+1)) (y : ℝ) :
    Frame.axis (point (turnPlane z) 0 (atWire x r)) y = atWire (tilt z x y) r := by
  have h (v : Loops (t+1)) : atWire v r = reading (Fin.cons 0 r : Row (t+1)) v := by
    rw [← realize_read, realize_cons, zero_smul, zero_add]
  rw [h, h, axis_turn, add_zero]

theorem turn_continues (hp : Regulated P) (D : Ct) (B : Env t G d s) (w : Word t G)
    {δ : Fin w.length → ℤ} (hδ : ∀ i, |δ i| ≤ 1) {k : Vec} (hk : |k 0| < P.m) (e : Fin 2 → Idx)
    {z : ℂ} (hz : 0 < z.im) (x : Loops (t+1)) :
    Continues (fun y => PolarizationValue.integrand P D (1 * prescriptionAt y) B w e
      (fun i => cv (PolarizationValue.spinAt B w δ k (tilt z x y) i))
      (fun r => cv (atWire (tilt z x y) r))) (onTurn z P D B w δ k e x) := by
  simp only [← axis_spin, ← axis_wire]
  unfold onTurn PolarizationValue.integrand
  refine Continues.sum _ fun u _ => (Continues.const _).mul ?_
  refine Continues.sum _ fun y _ => Continues.sum _ fun a _ => Continues.sum _ fun b _ => ?_
  unfold PolarizationValue.component
  refine Continues.mul (Continues.mul (Continues.prod _ fun i _ => ?_)
    (Continues.prod _ fun j _ => ?_)) (Continues.prod _ fun i _ => ?_)
  · exact photonV_continues ..
  · exact bridge_continues _ _ _ (turn_den hz (by simpa using hp.hγ) _)
      (turn_den hz (by simpa using hp.hΛ) _)
  · refine (insertion_continues ..).mul (prop_continues _ _ _ _ (turn_den hz ?_ _))
    refine (slot_small hδ hp.hm hk i).trans_le ?_
    exact le_leptonFlavors_mass P noHeavy hp.h₁ hp.h₂
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) _

/-- An external momentum without energy gives no energy to any line. -/
theorem ext_zero (C : Contraction 0 2 κ) {k : Vec} (hk : k 0 = 0) (i : Line C) :
    extPart C 0 0 ![k,-k] i 0 = 0 := by
  unfold extPart
  split_ifs
  · rfl
  · rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp only [externalMomentum, Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    split_ifs <;> simp [hk]

/-- **The prescription limit of a graph with a layout, on any turned plane.** The external momentum
has no energy. -/
theorem graph_turn (hp : Regulated P) (hc : External C) (hd : Shared (flavors P) D g C)
    (hn : n C = t+1) (hl : 0 < w.length) (h : Valid B w X g) {δ : Fin w.length → ℤ}
    (hδ : ∀ i, |δ i| ≤ 1) (hx : Enters X δ) {k : Vec} (hk : k 0 = 0) (e : Fin 2 → Idx) {z : ℂ}
    (hz : 0 < z.im) :
    Integrable (onTurn z P D B w δ k e) ∧
      Tendsto (fun ε => Graded.contractionValue {P with ε} (flavors P) D C g 0 0 ![k,-k] 0 0 e)
        (𝓝[>] 0) (𝓝 (turnConst z (t+1) * ∫ x, onTurn z P D B w δ k e x)) := by
  have hs : ∀ i : Line C, |extPart C 0 0 ![k,-k] i 0| < threshold P i := fun i => by
    rw [ext_zero C hk, abs_zero]; exact threshold_pos hp i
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
  have hr0 : ∀ i, chordValues hn (moved h δ k 0) i 0 = 0 := by
    intro i
    rw [chordValues, moved_split]
    have h0 (r : Row (t+1)) : realize (0 : Loops (t+1)) r = 0 := by simp [realize]
    rw [h0, zero_add, Pi.smul_apply, hk, smul_zero]
  have key := turn_routed (D := D) (g := g) hp hc hd hn ((0,0,e) : Pins 0 2)
    (unimodular (X := h.arcs) hn h.balanced h.pivots) hr0 (moved h δ k)
    (fun x => moved_conserved h δ k x hx) hr (below_of_small hp hs) hz
    (fun ε x => amplitude_eq {P with ε} D h δ k x ![k,-k] hl e)
    (fun x => turn_continues hp D B w hδ (by rw [hk, abs_zero]; exact hp.hm) e hz x)
  refine ⟨key.1, ?_⟩
  rw [key.2, ← hn]
  exact (turn_limit hp hc hd hs hz (0,0,e)).2

/-- **The prescription limit of a graph with a layout as a Euclidean integral.** -/
theorem graph_euclid (hp : Regulated P) (hc : External C) (hd : Shared (flavors P) D g C)
    (hn : n C = t+1) (hl : 0 < w.length) (h : Valid B w X g) {δ : Fin w.length → ℤ}
    (hδ : ∀ i, |δ i| ≤ 1) (hx : Enters X δ) {k : Vec} (hk : k 0 = 0) (e : Fin 2 → Idx) :
    Integrable (onTurn I P D B w δ k e) ∧
      Tendsto (fun ε => Graded.contractionValue {P with ε} (flavors P) D C g 0 0 ![k,-k] 0 0 e)
        (𝓝[>] 0) (𝓝 (turnConst I (t+1) * ∫ x, onTurn I P D B w δ k e x)) :=
  graph_turn hp hc hd hn hl h hδ hx hk e (by simp)

end Layout

end
end QED.FourLoop.Turn
end
