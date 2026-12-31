module

public import QED.FourLoop.MuonTau.ReduceIIa.OpenShare
public import QED.FourLoop.PowerCounting.DetourLimit
public import QED.GradedProof.LeptonFamilies.Contour

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Complex
open QED.WickModel
open QED.Graded QED.GradedProof.X0 QED.TwoLoop QED.TwoLoop.Routing
open QED.TwoLoop.Bridge QED.ChainProof.SetALinkV QED.ChainProof.RepsIntBB
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.ChainProof.SetANest QED.TwoLoop.Relabel
open QED.LeptonFamilies

namespace QED.FourLoop.MuonTau

variable {F : Type} [Fintype F] [DecidableEq F]
variable {N nf na L : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}
variable {rep : F → F} {po pi : Fin nf → Vec} {q : Fin na → Vec}

omit [Fintype F] [DecidableEq F] in
/-- The electron energy routing is admissible for all heavier fermion masses. -/
theorem room_heavier (hp : OrderNine.Regulated P) (hm : ∀ f, P.m ≤ Φ.mass f)
    {v : Loops (PowerCounting.n C)} (hs : Room P (lineMomentum₂ C po pi q v)) :
    LineClear P Φ po pi q C (fun _ => times v) := by
  have h := room hp hs
  refine ⟨h.cont, fun i => ?_⟩
  obtain ⟨m, δ, hg, hM⟩ := h.allowance i
  refine ⟨m, δ, hg, fun M hcar => ?_⟩
  rcases i with f | γ
  · obtain ⟨a, -, rfl⟩ := hcar
    exact (hM P.m ⟨.inl 0, rfl⟩).trans (pow_le_pow_left₀ hp.hm.le (hm a) 2)
  · exact hM M hcar

/-- For complete PV blocks the prescription limit can be computed on a routed
contour by a pointwise continuation test. -/
theorem routed_blocks (hp : OrderNine.Regulated P) (hm : ∀ f, P.m ≤ Φ.mass f)
    (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (hn : PowerCounting.n C = L) (e : Pins nf na) {M : ZMat L} {r : Loops L} {b : Times L}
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
  have hclear := room_heavier hp hm hs
  have h := LeptonFamilies.prescription P po pi q e.1 e.2.1 e.2.2 hB hb hc hclear
  let F := LeptonFamilies.deformed P Φ D g po pi q e.1 e.2.1 e.2.2 C (fun _ => head M r b) 0
  have hF : Integrable F := h.1
  obtain ⟨ha, hv⟩ := shift_volume hu r hF
  have hG : G = fun x => c * F (change M r x) := by
    funext x
    have haxis := LeptonFamilies.axis_amplitude P Φ D g pi q
      (along po pi q C (fun _ => head M r b) (change M r x)) one_ne_zero
      (hclear.safe (change M r x)) e
    simp only [sliced_along] at haxis
    have hnorm := (Continues.const ((((2 * Real.pi) ^ (4 * PowerCounting.n C) : ℝ) : ℂ)⁻¹)).mul haxis
    refine (ht x).unique ((Continues.const c).mul hnorm) ?_
    intro t
    rw [← he, hk]
    rfl
  rw [hG]
  refine ⟨ha.const_mul _, ?_⟩
  rw [integral_const_mul, hv, mul_left_comm]
  exact h.2.const_mul _

end QED.FourLoop.MuonTau

end
end
