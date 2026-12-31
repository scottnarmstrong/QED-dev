module

public import QED.FourLoop.MuonTau.ShellShares.SelfReading
public import QED.FourLoop.MuonTau.ShellShares.ChargeReading
public import QED.GradedProof.LeptonFamilies.Leptons

/-! Determine the shell readings from the radial kernels on the rest interval. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Complex MeasureTheory
open scoped Classical ComplexConjugate

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open Graded (leptonRep)
open LeptonFamilies Shares
open Numerical.Level (cleared)
open PowerCounting (lightRadius)
open PowerCounting.Source (temporal)
open ChainProof.SetCRegDisp (seShellVal)
open ChainPilot.Marked.Coil.Panel.Ports (Balance.derivative Single.units)
open Minkowski (dot dot_eq)

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {S : Selection 1 0} {V : Selection 1 1} {R : ℝ → ℝ}

private theorem regulated (hp : Physical P H) : OrderNine.Regulated P :=
  ⟨hp.he, hp.hm, hp.photon, hp.photon.trans hp.ordered, hp.electron.first, hp.electron.second,
    hp.electron.charge, hp.electron.mass⟩

private theorem shell_rest' (hp : Physical P H) (hd : Lower P H D) (hs : Irreducible S)
    {w : ℝ} (hw : |w| < P.m) :
    selectedShell P (leptonFlavors P H) (cleared D 2) S (-w) =
      restOf (selectedSelf P (leptonFlavors P H) (cleared D 2) S (still w)) := by
  have hA := hp.share_admissible
  have hc := BlockedBelow.cleared (show BlockedBelow D leptonRep 2 from hd.1)
  have h : -(reach P (leptonFlavors P H)) ^ 2 < dot (still w) (still w) := by
    rw [still_dot]
    have h₁ := sq_lt_sq' (abs_lt.mp hw).1 (abs_lt.mp hw).2
    have hr := hA.lightRadius_pos
    have hM := hp.hm
    change -(P.m + lightRadius P) ^ 2 < -w ^ 2
    nlinarith
  rw [selectedSelf_form hA hc hs h, PowerCounting.form, rest_add, rest_smul, rest_smul,
    rest_slash, rest_one, still_dot]
  simp only [selectedShell, PowerCounting.scalar, GradedProof.GEx2.shellFun, neg_sq]
  change _ = _
  push_cast
  ring

/-- The radial readings in the rest interval extend to the shell. This uses the
analytic self-energy and the continuous vertex on a neighbourhood of rest. -/
theorem share_iff_of_radial (hp : Physical P H) (hd : Lower P H D)
    (hs : Proper S) (hv : Proper V) (hi : IntegrableOn R (Set.Ioi 0))
    (hS : ∀ z ∈ Set.Ioo (-P.m) (-(P.m / 2)),
      restOf (selectedSelf P (leptonFlavors P H) (cleared D 2) S (still (-z))) =
        ((P.e ^ 6 / (128 * Real.pi ^ 6) * radial R P.m z : ℝ) : ℂ))
    (hV : ∀ z ∈ Set.Ioo (-P.m) (-(P.m / 2)),
      restOf (selectedVertex P (leptonFlavors P H) (cleared D 2) V (still (-z)) (still (-z)) 0) =
        ((-(P.e ^ 7 / (128 * Real.pi ^ 6) * radialD R P.m z) : ℝ) : ℂ))
    (s : ℝ × ℝ × ℝ) : Share P (leptonFlavors P H) D S V s ↔ s = shareOf P R := by
  have hA := hp.share_admissible
  have hc := BlockedBelow.cleared (show BlockedBelow D leptonRep 2 from hd.1)
  let f := selectedShell P (leptonFlavors P H) (cleared D 2) S
  let v := selectedVertex P (leptonFlavors P H) (cleared D 2) V
  let a := P.e ^ 6 / (128 * Real.pi ^ 6)
  let b := P.e ^ 7 / (128 * Real.pi ^ 6)
  have hmass : (leptonFlavors P H).mass (leptonFlavors P H).openLine = P.m := rfl
  have hder := selectedShell_hasDeriv hA hc hs.irreducible
  change HasDerivAt f ((deriv f (-P.m)).re : ℂ) (-P.m) at hder
  have he : ∀ z ∈ Set.Ioo (-P.m) (-(P.m / 2)), f z = ((a * radial R P.m z : ℝ) : ℂ) := by
    intro z hz
    have hw : |(-z)| < P.m := by
      rw [abs_neg]
      exact abs_lt.mpr ⟨hz.1, by linarith [hz.2, hp.hm]⟩
    have h := shell_rest' hp hd hs.irreducible hw
    rw [neg_neg] at h
    exact h.trans (hS z hz)
  have hval : f (-P.m) = ((a * radial R P.m (-P.m) : ℝ) : ℂ) := by
    refine tendsto_nhds_unique (hder.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Tendsto.congr' ?_ ((continuous_ofReal.tendsto _).comp ((radial_limit hi hp.hm).const_mul a)))
    filter_upwards [right_near hp.hm] with z hz using (he z hz).symm
  have hsl : (deriv f (-P.m)).re = a * radialD R P.m (-P.m) := by
    have hr := (((radial_right hi hp.hm).const_mul a).ofReal_comp)
    have hx : f =ᶠ[𝓝[≥] (-P.m)] fun z => ((a * radial R P.m z : ℝ) : ℂ) := by
      filter_upwards [Ico_mem_nhdsGE (show -P.m < -(P.m / 2) by linarith [hp.hm])] with z hz
      rcases hz.1.eq_or_lt with e | e
      · rw [← e, hval]
      · exact he z ⟨e, hz.2⟩
    have hu := (uniqueDiffWithinAt_Ici (-P.m)).eq_deriv _ (hder.hasDerivWithinAt (s := Set.Ici (-P.m)))
      (hr.congr_of_eventuallyEq hx hval)
    exact_mod_cast hu
  have hvcont : Tendsto (fun z : ℝ => restOf (v (still (-z)) (still (-z)) 0)) (𝓝[>] (-P.m))
      (𝓝 (restOf (v (still P.m) (still P.m) 0))) := by
    simp only [rest_expand]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => Tendsto.mul_const _ ?_
    have hcone : VertexCone P (leptonFlavors P H) (still P.m) (still P.m) := by
      have ht : dot (still P.m) (still P.m) = -(leptonFlavors P H).mass (leptonFlavors P H).openLine ^ 2 := by
        rw [hmass, still_dot]
      exact hA.vertex_shell ht ht (by simp [dot_eq])
    have hj := (selectedVertex_differentiable hA hc hv.irreducible (x := fun _ => still P.m)
      hcone 0 i j).continuousAt
    have hl : Continuous fun z : ℝ => (fun _ : Fin 2 => still (-z)) := by
      refine continuous_pi fun _ => continuous_pi fun k => ?_
      fin_cases k <;> simp [still] <;> fun_prop
    have hl' := hl.tendsto (-P.m)
    simp only [neg_neg] at hl'
    exact (hj.tendsto.comp hl').mono_left nhdsWithin_le_nhds
  have hcharge : restOf (v (still P.m) (still P.m) 0) = ((-(b * radialD R P.m (-P.m)) : ℝ) : ℂ) := by
    refine tendsto_nhds_unique hvcont (Tendsto.congr' ?_ ((continuous_ofReal.tendsto _).comp
      ((radialD_limit hi hp.hm).const_mul b).neg))
    filter_upwards [right_near hp.hm] with z hz using (hV z hz).symm
  have hval' := congrArg Complex.re hval
  rw [ofReal_re, radial_shell hp.hm hi] at hval'
  rw [radialD_shell hp.hm hi] at hsl hcharge
  have hread := selectedSelf_reading hA hc hs.irreducible
  have hvread := selectedCharge_reading hA hc hv.irreducible
  change SelfReading P (leptonFlavors P H) (cleared D 2) S (leptonFlavors P H).openLine
    (f (-P.m)).re (deriv f (-P.m)).re at hread
  rw [hval', hsl] at hread
  have hc' : selectedCharge P (leptonFlavors P H) (cleared D 2) V =
      -(b * Balance.derivative P R) := by
    rw [selectedCharge, hmass, temporal_rest (regulated hp)]
    exact congrArg Complex.re hcharge
  rw [hc'] at hvread
  apply share_iff_of_readings hp.he hp.hm hs hv ?_ ?_ s
  · convert hread using 1 <;> simp only [a, Balance.derivative] <;> ring
  · convert hvread using 1
    unfold b
    ring

end
end QED.FourLoop.MuonTau

end
