/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.ElectronForm
public import QED.Textbook.ElectronPole

@[expose] public section

open Filter Topology Matrix QED.WickModel QED.Graded QED.PowerCounting
open QED.LeptonFamilies QED.FourLoop QED.GradedProof.GEx2 QED.OneLoop
open QED.OrderNine (Regulated Ct)
open QED.Minkowski (dot)
open scoped Classical

namespace QED.GradedProof.Bridge

noncomputable section

/-- The full electron self-energy of the indicated order, including its tree counterterm,
has the given two invariant form factors as its entrywise limit on the explicit collar. -/
def electronSelfLimitIs (P : Params) (D : Ct) (k : ℕ) (A B : ℝ → ℂ) : Prop :=
  ∀ p : Vec, -(P.m + lightRadius P) ^ 2 < dot p p → ∀ i j : Fin 4,
    Tendsto (fun ε => selfEnergyPart {P with ε} (electronFlavors P) D (.inl 0) k p i j)
      (𝓝[>] 0) (𝓝 (form P.m A B p i j))

private theorem shell_in_collar {P : Params} (hp : Regulated P) :
    -(P.m + lightRadius P)^2 < -P.m^2 := by
  have hr := electron_radius_pos hp
  nlinarith [hp.hm, mul_pos hp.hm hr]

private theorem electron_limitIs {P : Params} {D : Ct} (hp : Regulated P)
    (hD : BlockedBelow D leptonRep 3) {k : ℕ} (hk : k ≤ 3) :
    electronSelfLimitIs P D k (electronA P D k) (electronB P D k) := by
  intro p hs i j
  have h := electron_self_energy_limit hp hD hk hs
  rw [← h.1]
  exact h.2 i j

/-- The frozen on-shell condition is equivalent to the vanishing of the value and first
derivative of the eigenvalue of the actual analytic electron self-energy at `z = -m`.
Only the agreement of the counterterms within the flavour block is needed for the equivalence. -/
theorem electron_on_shell_iff {P : Params} {D : Ct} (hp : Regulated P)
    (hD : BlockedBelow D leptonRep 3) {k : ℕ} (hk : k ≤ 3) :
    IsOnShellAt P (electronFlavors P) D (.inl 0) k ↔
      shellFun (electronA P D k) (electronB P D k) P.m (-P.m) = 0 ∧
      HasDerivAt (shellFun (electronA P D k) (electronB P D k) P.m) 0 (-P.m) := by
  constructor
  · rintro ⟨r, hr, A, B, hlim, h0, h1⟩
    have hlim' : ∀ p : Vec, -(P.m + r)^2 < dot p p → ∀ i j : Fin 4,
        Tendsto (fun ε => selfEnergyPart {P with ε} (electronFlavors P) D (.inl 0) k p i j)
          (𝓝[>] 0) (𝓝 (form P.m A B p i j)) := hlim
    have hs : -(P.m + r)^2 < -P.m^2 := by nlinarith [hp.hm, mul_pos hp.hm hr]
    have hnear (x : ℝ) (hx : x > -(P.m + lightRadius P)^2) (hx' : x > -(P.m+r)^2) :
        electronA P D k x = A x ∧ electronB P D k x = B x :=
      electron_form_unique hp hD hk hlim' hx hx'
    have he : shellFun (electronA P D k) (electronB P D k) P.m =ᶠ[𝓝 (-P.m)]
        shellFun A B P.m := by
      have hc : ContinuousAt (fun z : ℝ => -z^2) (-P.m) := (continuousAt_id.pow 2).neg
      have hh : ∀ᶠ z : ℝ in 𝓝 (-P.m), -(P.m + lightRadius P)^2 < -z^2 :=
        continuousAt_const.eventually_lt hc (by simpa only [neg_sq] using shell_in_collar hp)
      have hh' : ∀ᶠ z : ℝ in 𝓝 (-P.m), -(P.m+r)^2 < -z^2 :=
        continuousAt_const.eventually_lt hc (by simpa only [neg_sq] using hs)
      filter_upwards [hh, hh'] with z hz hz'
      simp only [shellFun, (hnear _ hz hz').1, (hnear _ hz hz').2]
    refine ⟨he.eq_of_nhds.trans ?_, ?_⟩
    · change A (-P.m^2) * ((-P.m : ℝ) : ℂ) + B (-P.m^2) * P.m = 0 at h0
      simpa only [shellFun, neg_sq] using h0
    · exact (show HasDerivAt (shellFun A B P.m) 0 (-P.m) from h1).congr_of_eventuallyEq he
  · rintro ⟨h0, h1⟩
    refine ⟨lightRadius P, electron_radius_pos hp, electronA P D k, electronB P D k,
      electron_limitIs hp hD hk, ?_, h1⟩
    change electronA P D k (-P.m^2) * ((-P.m : ℝ) : ℂ) + electronB P D k (-P.m^2) * P.m = 0
    simpa only [shellFun, neg_sq] using h0

/-- For the three actual electron self-energies, the frozen conditions at the three orders
are equivalent to unit residue and the free pole position order by order in the Dyson expansion.
Agreement of the counterterms within the flavour block suffices, so either side can be imposed
as the renormalization condition. -/
theorem electron_unit_residue_iff {P : Params} {D : Ct} (hp : Regulated P)
    (hD : BlockedBelow D leptonRep 3) :
    (∀ j : Fin 3, IsOnShellAt P (electronFlavors P) D (.inl 0) (j.val + 1)) ↔
      ElectronUnitResidue P.m (fun j => electronSelfEnergy P D (j.val + 1)) := by
  rw [dyson_regular_iff]
  apply forall_congr'
  intro j
  have hj : j.val + 1 ≤ 3 := by omega
  have ha := electron_form_analytic hp hD hj (shell_in_collar hp)
  rw [electron_on_shell_iff hp hD hj, single_insertion_regular_iff hp.hm ha.1 ha.2]
  apply regularAtShell_congr
  intro p hp'
  have hdot : Continuous (fun q : Vec => dot q q) := by
    unfold dot
    fun_prop
  have hs : -(P.m + lightRadius P)^2 < dot p p := by rw [hp']; exact shell_in_collar hp
  filter_upwards [hdot.continuousAt.eventually (lt_mem_nhds hs)] with q hq _
  simp only [singleInsertion, (electron_self_energy_limit hp hD hj hq).1]

/-- The propagator built from the actual limits of the three self-energies, for counterterms
renormalized through order `e^{6}`, has the free pole position and residue at each order. -/
theorem electron_unit_residue (P : Params) (hp : Regulated P) (D : Ct)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) :
    ElectronUnitResidue P.m (fun j => electronSelfEnergy P D (j.val + 1)) :=
  (electron_unit_residue_iff hp hD.1).mp fun j =>
    ((hD.2 (j.val + 1) (by omega) (by omega)).1 (.inl 0) rfl).1

/-- For the regulated electron model renormalized through order `e^{6}`, every full self-energy
has unique analytic form factors throughout the explicit collar, the two scalar on-shell
conditions and an analytic double zero of its eigenvalue at the physical mass. The three
nonfree Dyson coefficients extend analytically across the pole throughout that collar.
This gives the textbook physical mass and unit residue in the convention with the overall
propagator factor stripped off. -/
theorem electron_pole_bridge_collar (P : Params) (hp : Regulated P) (D : Ct)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) :
    let J := Set.Ioi (-(P.m + lightRadius P)^2)
    let s₀ := -P.m^2
    ∃ A B : Fin 3 → ℝ → ℂ,
      (∀ j : Fin 3,
        AnalyticOnNhd ℝ (A j) J ∧ AnalyticOnNhd ℝ (B j) J ∧
        electronSelfLimitIs P D (j.val + 1) (A j) (B j) ∧
        (∀ A' B' : ℝ → ℂ, electronSelfLimitIs P D (j.val + 1) A' B' →
          Set.EqOn A' (A j) J ∧ Set.EqOn B' (B j) J) ∧
        A j s₀ = B j s₀ ∧
        A j s₀ + ((2 * P.m^2 : ℝ) : ℂ) * (deriv (B j) s₀ - deriv (A j) s₀) = 0 ∧
        ∃ H : ℝ → ℂ, AnalyticAt ℝ H (-P.m) ∧
          ∀ᶠ z : ℝ in 𝓝 (-P.m),
            A j (-z^2) * (z : ℂ) + B j (-z^2) * P.m = ((z + P.m : ℝ) : ℂ)^2 * H z) ∧
      ∃ R : Fin 3 → Vec → SpinMatrix,
        (∀ j i k, AnalyticOnNhd ℝ (fun p => R j p i k) {p | dot p p ∈ J}) ∧
        ∀ p : Vec, dot p p ∈ J → dot p p ≠ s₀ → ∀ j,
          R j p = dysonCorrections P.m p (fun l => form P.m (A l) (B l) p) j := by
  let J := Set.Ioi (-(P.m + lightRadius P)^2)
  have hJ : -P.m^2 ∈ J := shell_in_collar hp
  have hblock : BlockedBelow D leptonRep 3 := hD.1
  let A (j : Fin 3) := electronA P D (j.val + 1)
  let B (j : Fin 3) := electronB P D (j.val + 1)
  have hj (j : Fin 3) : j.val + 1 ≤ 3 := by omega
  have hA (j : Fin 3) : AnalyticOnNhd ℝ (A j) J :=
    fun _ hs => (electron_form_analytic hp hblock (hj j) hs).1
  have hB (j : Fin 3) : AnalyticOnNhd ℝ (B j) J :=
    fun _ hs => (electron_form_analytic hp hblock (hj j) hs).2
  have hOn (j : Fin 3) : shellFun (A j) (B j) P.m (-P.m) = 0 ∧
      HasDerivAt (shellFun (A j) (B j) P.m) 0 (-P.m) :=
    (electron_on_shell_iff hp hblock (hj j)).mp
      ((hD.2 (j.val + 1) (by omega) (hj j)).1 (.inl 0) rfl).1
  refine ⟨A, B, ?_, ?_⟩
  · intro j
    obtain ⟨h0, h1⟩ := (electron_shell_conditions hp.hm (hA j _ hJ) (hB j _ hJ)).mp (hOn j)
    refine ⟨hA j, hB j, electron_limitIs hp hblock (hj j), ?_, h0, h1, ?_⟩
    · intro a b hab
      have h (s : ℝ) (hs : s ∈ J) := electron_form_unique hp hblock (hj j) hab hs hs
      exact ⟨fun s hs => (h s hs).1.symm, fun s hs => (h s hs).2.symm⟩
    · exact electron_shell_double_zero (hA j _ hJ) (hB j _ hJ) (hOn j).1 (hOn j).2
  · have hE (j : Fin 3) := insertion_extension hp.hm hJ (hA j) (hB j) (hOn j).1 (hOn j).2
    choose F hF he using hE
    exact dyson_extension P.m (fun j => form P.m (A j) (B j)) F {p | dot p p ∈ J}
      hF (fun p hp' hn j => he j p hp' hn)


/-- The three pairs of electron form factors are analytic and unique on the explicit collar,
and their on-shell eigenvalues have analytic double zeros. The three nonfree Dyson coefficients
extend analytically across the physical mass shell over the timelike collar, giving unit residue. -/
theorem electron_pole_bridge (P : Params) (hp : Regulated P) (D : Ct)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) :
    let J := Set.Ioi (-(P.m + lightRadius P)^2)
    let s₀ := -P.m^2
    ∃ A B : Fin 3 → ℝ → ℂ,
      (∀ j : Fin 3,
        AnalyticOnNhd ℝ (A j) J ∧ AnalyticOnNhd ℝ (B j) J ∧
        electronSelfLimitIs P D (j.val + 1) (A j) (B j) ∧
        (∀ A' B' : ℝ → ℂ, electronSelfLimitIs P D (j.val + 1) A' B' →
          Set.EqOn A' (A j) J ∧ Set.EqOn B' (B j) J) ∧
        A j s₀ = B j s₀ ∧
        A j s₀ + ((2 * P.m^2 : ℝ) : ℂ) * (deriv (B j) s₀ - deriv (A j) s₀) = 0 ∧
        ∃ H : ℝ → ℂ, AnalyticAt ℝ H (-P.m) ∧
          ∀ᶠ z : ℝ in 𝓝 (-P.m),
            A j (-z^2) * (z : ℂ) + B j (-z^2) * P.m = ((z + P.m : ℝ) : ℂ)^2 * H z) ∧
      ∃ R : Fin 3 → Vec → SpinMatrix,
        (∀ j i k, AnalyticOnNhd ℝ (fun p => R j p i k)
          {p | -(P.m + lightRadius P)^2 < dot p p ∧ dot p p < 0}) ∧
        ∀ p : Vec, -(P.m + lightRadius P)^2 < dot p p → dot p p < 0 →
          dot p p ≠ s₀ → ∀ j,
          R j p = dysonCorrections P.m p
            (fun l => A l (dot p p) • Dirac.slash p +
              (B l (dot p p) * P.m) • (1 : SpinMatrix)) j := by
  obtain ⟨A, B, hAB, R, hR, he⟩ := electron_pole_bridge_collar P hp D hD
  exact ⟨A, B, hAB, R, fun j i k p hp' => hR j i k p hp'.1,
    fun p h _ hn j => he p h hn j⟩

end

end QED.GradedProof.Bridge

end
