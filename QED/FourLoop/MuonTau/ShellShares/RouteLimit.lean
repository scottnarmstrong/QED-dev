module

public import QED.FourLoop.MuonTau.ShellShares.Affine
public import QED.FourLoop.PowerCounting.DetourLimit
public import QED.GradedProof.LeptonFamilies.Contour

/-! The routed continuation test with counterterms that are constant within
lepton blocks. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Complex
open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel
open Graded PowerCounting PowerCounting.Frame PowerCounting.Detour
open ChainProof.RepsIntBB ChainProof.SetALinkV GradedProof.X0
open TwoLoop TwoLoop.Routing TwoLoop.Relabel TwoLoop.Bridge
open TwoLoop.JointIntegralInvariance ChainProof.SetANest
open LeptonFamilies
open Integration.ThreeLoop

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} [Fintype F] [DecidableEq F]
variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec}

/-- A rational continuation of each coloured amplitude, with the local
counterterms stored at the vertices. -/
theorem axis_leptonAmplitude (w : Line C → CVec) (hw : Safe P Φ w) (e : Pins nf na) :
    Continues (fun t : ℝ => regulatedAmplitude {P with ε := prescriptionAt t} Φ D C g
      pi q (sliced w t) e.1 e.2.1 e.2.2)
      (LeptonFamilies.amplitude P Φ D g pi q e.1 e.2.1 e.2.2 w 0) := by
  have he (t : ℝ) := regulatedAmplitude_eq P Φ D g pi q e.1 e.2.1 e.2.2
    (sliced w t) (prescription_pos t).ne'
  simp_rw [he]
  unfold LeptonFamilies.amplitude
  refine Continues.sum _ fun x _ => (Continues.const _).mul ?_
  refine Continues.sum _ fun α _ => Continues.sum _ fun β _ => Continues.sum _ fun l _ => ?_
  refine (Continues.const _).mul ?_
  simp_rw [colorTerm_real]
  by_cases hp : Permitted α β C
  · rw [colorTerm, ite_eq_left hp]
    have hsk := axis_skeleton P Φ (carry P Φ D g (coloring Φ x)) (spot κ) α β l w one_ne_zero hw
    simp only [one_mul] at hsk
    refine hsk.mul ?_
    refine Continues.prod _ fun f _ => ?_
    have ha := (Continues.const ((Φ.mass (coloring Φ x f.1) : ℂ) ^ massCount α β f)).mul
      (axis_inv one_ne_zero (w (.inl f)) (hw (.inl f) _ ⟨coloring Φ x f.1, rfl⟩))
    simpa only [one_mul, massFactor, labelFactor, kernels, dProd, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, sliced, denC_cv, propDenom] using ha
  · rw [colorTerm, ite_eq_right hp]
    have hz (t : ℝ) : skeleton {P with ε := prescriptionAt t} Φ
        (carry P Φ D g (coloring Φ x)) (spot κ) α β l (sliced w t) = 0 := by
      unfold skeleton
      rw [forbidden {P with ε := prescriptionAt t} Φ _ _ α β l hp
        (fun f => sliced w t (.inl f)), zero_mul]
    simp only [hz, zero_mul]
    exact Continues.const _

omit [Fintype F] [DecidableEq F] in
/-- A common strict energy bound with respect to the electron mass suffices
for all lepton flavours that are at least as heavy. -/
theorem leptonRoom {v : Loops (PowerCounting.n C)} (hp : OrderNine.Regulated P)
    (hm : ∀ f, P.m ≤ Φ.mass f) (hs : Room P (lineMomentum₂ C po pi q v)) :
    Clear P Φ po pi q C (fun _ => times v) := by
  refine ⟨continuous_const, fun i => ?_⟩
  let a := coefficients C i
  let w := extPart C po pi q i
  let d := lineMomentum₂ C po pi q v i 0
  have h₁ : d ^ 2 < (1 - sq3 0) * threshold P i ^ 2 := by
    have h := pow_lt_pow_left₀ (hs i) (abs_nonneg _) (show 2 ≠ 0 by decide)
    simpa [sq3, sq_abs, d] using h
  have h₂ (z : Spaces (PowerCounting.n C)) :
      PowerCounting.offset a w (fun _ => times v) z =
        PowerCounting.project 0 (reading a z + Fin.tail w) + d := by
    simp [PowerCounting.offset, PowerCounting.project, d, momentum_eq, reading, momentum,
      Finset.sum_apply, times, a, w]
  obtain ⟨δ, hδ⟩ := give_gap (threshold_pos hp i) h₁ h₂
  refine ⟨_, _, hδ, fun M hM => ?_⟩
  cases i with
  | inl f =>
    obtain ⟨j, rfl⟩ := hM
    exact pow_le_pow_left₀ hp.hm.le (hm j) 2
  | inr u =>
    exact threshold_le hp (i := .inr u) (show occurs P (OrderNine.flavors P) (.inr u) M from hM)

/-- A routed lepton-family contour test gives an actual prescription limit.
The test can use independent physical blocks in each marked piece. -/
theorem lepton_routed (hp : OrderNine.Regulated P) (hm : ∀ f, P.m ≤ Φ.mass f)
    {rep : F → F} (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    {L : ℕ} (hn : PowerCounting.n C = L) (e : Pins nf na) {M : ZMat L} {r : Loops L} {b : Times L}
    (hu : IsUnit M.det) (k : Loops L → Line C → Vec)
    (hk : ∀ x, k x = lineMomentum₂ C po pi q (matrixAct Vec M x + r))
    (hs : Room P (k (base b))) {c : ℂ} {f : PowerCounting.Family L}
    (he : ∀ ε x, c * routedIntegrand {P with ε} Φ D C g L pi q (k x)
      e.1 e.2.1 e.2.2 = f ε x)
    {G : Loops L → ℂ} (ht : Test f b G) :
    Integrable G ∧ Tendsto (fun ε => c * contractionValue {P with ε} Φ D C g po pi q
      e.1 e.2.1 e.2.2) (𝓝[>] 0) (𝓝 (zeta ^ L * ∫ x, G x)) := by
  subst L
  rw [hk] at hs
  have hclear : Clear P Φ po pi q C (fun _ => head M r b) := leptonRoom hp hm hs
  have h := LeptonFamilies.prescription P po pi q e.1 e.2.1 e.2.2 hB hb hc (line_clear hclear)
  let f₀ := LeptonFamilies.deformed P Φ D g po pi q e.1 e.2.1 e.2.2 C (fun _ => head M r b) 0
  have hF : Integrable f₀ := h.1
  obtain ⟨ha, hb⟩ := shift_volume hu r hF
  have hG : G = fun x => c * f₀ (change M r x) := by
    funext x
    have hw := safe_along P Φ pi q hclear (change M r x)
    have haxis := axis_leptonAmplitude (P := P) (Φ := Φ) (D := D) (g := g)
      (pi := pi) (q := q) _ hw e
    have ht' := (Continues.const (((2 * Real.pi) ^ (4 * PowerCounting.n C) : ℝ) : ℂ)⁻¹).mul haxis
    refine (ht x).unique ((Continues.const c).mul ht') ?_
    intro t
    simp only [← he, hk, one_mul, routedIntegrand, sliced_along]
  rw [hG]
  refine ⟨ha.const_mul _, ?_⟩
  rw [integral_const_mul, hb, mul_left_comm]
  exact h.2.const_mul _

end
end QED.FourLoop.MuonTau

end
