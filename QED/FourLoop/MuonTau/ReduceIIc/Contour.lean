module

public import QED.FourLoop.MuonTau.ReduceIIc.Selection
public import QED.FourLoop.PowerCounting.DetourLimit

/-! Transfer of the routed contour test to all lepton masses above the electron mass. -/

@[expose] public section

noncomputable section

open QED.WickModel QED.OrderNine
open Complex MeasureTheory Filter Topology
open QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.TwoLoop.Routing
open QED.ChainProof.SetANest QED.PowerCounting QED.PowerCounting.Frame
open QED.PowerCounting.Detour
open QED.TwoLoop QED.TwoLoop.Relabel QED.TwoLoop.JointIntegralInvariance
open QED.Graded

namespace QED.FourLoop.MuonTau

variable {F : Type} [Fintype F] [DecidableEq F]
variable {L N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec}

omit [Fintype F] [DecidableEq F] in
/-- The contour clearance at the electron mass is enough for every heavier internal flavour. -/
theorem clear_of_mass_ge {θ : Shift (PowerCounting.n C)}
    (hm : 0 < P.m) (hmass : ∀ f, P.m ≤ Φ.mass f)
    (h : Clear P (flavors P) po pi q C θ) : LeptonFamilies.LineClear P Φ po pi q C θ := by
  refine ⟨h.cont, fun i => ?_⟩
  obtain ⟨m,δ,hg,hM⟩ := h.allowance i
  refine ⟨m,δ,hg,fun M hM' => ?_⟩
  rcases i with e | u
  · obtain ⟨f,_,rfl⟩ := hM'
    exact (hM P.m ⟨.inl 0,rfl⟩).trans (pow_le_pow_left₀ hm.le (hmass f) 2)
  · exact hM M hM'

/-- A routed contour representation with arbitrary finite flavour data. -/
theorem routedFlavours (hp : Regulated P) (hmass : ∀ f, P.m ≤ Φ.mass f)
    {rep : F → F} (hB : LeptonFamilies.Blocks Φ rep)
    (hd : LeptonFamilies.Blocked Φ D g rep C) (hc : External C)
    (hn : PowerCounting.n C = L) (e : Pins nf na) {M : ZMat L} {r : PowerCounting.Loops L}
    {b : Times L} (hu : IsUnit M.det) (k : PowerCounting.Loops L → Line C → Vec)
    (hk : ∀ x, k x = lineMomentum₂ C po pi q (matrixAct Vec M x + r))
    (hs : Room P (k (base b))) {c : ℂ} {f : PowerCounting.Family L}
    (he : ∀ ε x, c * routedIntegrand {P with ε} Φ D C g L pi q (k x)
      e.1 e.2.1 e.2.2 = f ε x)
    {G : PowerCounting.Loops L → ℂ} (ht : Test f b G) :
    Integrable G ∧ Tendsto (fun ε => c * Graded.contractionValue {P with ε} Φ D C g po pi q
      e.1 e.2.1 e.2.2) (𝓝[>] 0) (𝓝 (zeta ^ L * ∫ x, G x)) := by
  subst L
  rw [hk] at hs
  have hclear : LeptonFamilies.LineClear P Φ po pi q C (fun _ => head M r b) := clear_of_mass_ge hp.hm hmass (room hp hs)
  have h := LeptonFamilies.prescription P po pi q e.1 e.2.1 e.2.2 hB hd hc hclear
  let V := LeptonFamilies.deformed P Φ D g po pi q e.1 e.2.1 e.2.2 C (fun _ => head M r b) 0
  have hV : Integrable V := h.1
  obtain ⟨hi, hv⟩ := shift_volume hu r hV
  have hG : G = fun x => c * V (change M r x) := by
    funext x
    have haxis := LeptonFamilies.axis_amplitude P Φ D g pi q _ one_ne_zero
      (hclear.safe (change M r x)) e
    simp only [sliced_along] at haxis
    refine (ht x).unique ((Continues.const c).mul ((Continues.const _).mul haxis)) ?_
    intro t
    rw [← he, hk]
    rfl
  rw [hG]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hv, mul_left_comm]
  exact h.2.const_mul _

end QED.FourLoop.MuonTau

end

end
