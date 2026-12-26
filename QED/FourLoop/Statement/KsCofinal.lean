/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsOuter
import QED.Frozen.Graded.VacuumPolarizationPartTwoLeptonLimit

/-!
# A diagonal argument for the nested cutoff quantifiers

Any integer-indexed tests that can individually be guaranteed at the
nested cutoffs can be used together with sequential convergence. This
keeps the threshold for the photon regulators dependent on the chosen
Pauli–Villars data, exactly as in the target.
-/

@[expose] public section
open QED.WickModel (Params)
namespace QED.OrderNine

theorem Cutoffs.diagonal {P : Params} {T : ℕ → Params → Prop} {G : Params → Prop}
    (h : ∀ n, Cutoffs P (T n))
    (he : ∀ X : ℕ → Params, (∀ n, T n (X n)) → ∃ n, G (X n)) :
    Cutoffs P G := by
  by_contra hn
  have bad : ∀ n, ∃ X, T n X ∧ ¬ G X := by
    intro n
    by_contra! hall
    exact hn ((h n).zip (h n) fun X _ _ t _ => hall X t)
  choose X hx hx' using bad
  obtain ⟨n,hg⟩ := he X hx
  exact hx' n hg

end QED.OrderNine
end

@[expose] public section
open Real Set Filter Topology MeasureTheory QED.Graded QED.Chain QED.Chain.ChainB
open QED.ChainProof.HCValue QED.ChainProof.SetAKS QED.ChainProof.SetANestedAt
open QED.ChainProof.SetAPauli QED.ChainProof.SetARegLim QED.ChainPilot
open QED.TwoLoop.UnitVPLink QED.TwoLoop.VPHalf QED.TwoLoop.VPUnit QED.OrderNine
open QED.WickModel (Params)
namespace QED.ChainPilot.KS
noncomputable section

def goal (P : Params) (s : ℝ) : ℂ := ((piHat4 (s/P.m^2)/(16*π^4):ℝ):ℂ)

structure Test (P : Params) (C : ℝ) (n : ℕ) (X : Params) : Prop extends Valid P X where
  far₁ : (n:ℝ) < X.M₁/P.m
  far₂ : (n:ℝ) < X.M₂/P.m
  small : X.mγ < 1/((n:ℝ)+1)
  large : (n:ℝ) < X.Λ
  approx : ∀ s : ℝ, 0 ≤ s → s ≤ n → ‖pol P X s - goal P s‖ < 1/((n:ℝ)+1)
  bound : ∀ s : ℝ, 0 ≤ s → ‖pol P X s‖ ≤ C * (1 + log (1 + s / P.m^2))^2

/-- The original two-loop polarization theorem supplies a single
majorant and simultaneous compact tests for every requested accuracy. -/
theorem tests {P : Params} (he : P.e ≠ 0) (hm : 0 < P.m) :
    ∃ C : ℝ, ∀ n, Cutoffs P (Test P C n) := by
  obtain ⟨Pinf,C,hB⟩ := vacuumPolarizationPart_two_lepton_limit P
    (Fin.elim0 : Fin 0 → ℝ) he hm (fun ℓ => ℓ.elim0)
  have hB' : RPi4Body P (Fin.elim0 : Fin 0 → ℝ) Pinf C := hB
  have hh : ∀ s, 0 ≤ s → Pinf s = goal P s :=
    fun _ hs => setAKS_pinf_eq_of_nonneg P _ he hm
      (GradedProof.RPi4.faceId_decFaceGen_all _) (ksV_setAKSScal_of_core ksWY_ksCore he) hB' hs
  refine ⟨C,fun n => ?_⟩
  have hη : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  obtain ⟨RM,hRM⟩ := setAPol_body he hm hB' (S₀:=0) (S:=n) (by nlinarith) hη
  refine ⟨max RM (n * P.m),?_⟩
  intro M N c d hM hN hM' hN' ha hb
  rw [max_lt_iff] at hM' hN'
  have hne := ChainProof.SetAPauliAssembly.ne_of_pv hm hM ha hb
  obtain ⟨δ,hδ,L,hL⟩ := hRM M N hM'.1 hN'.1 hne
  refine ⟨min δ _,lt_min hδ hη,max L n,?_⟩
  intro g B hg _ hg' hB'
  rw [lt_min_iff] at hg'
  rw [max_lt_iff] at hB'
  obtain ⟨hgB,hl,hu⟩ := hL g B hg hg'.1 hB'.1
  refine ⟨⟨hm,he,hM,hN,hg,hgB⟩,(lt_div_iff₀ hm).mpr hM'.2,
    (lt_div_iff₀ hm).mpr hN'.2,hg'.2,hB'.2,?_,hu⟩
  intro s hs hs'
  rw [← hh s hs]
  exact hl s hs hs'

variable {P : Params} {C : ℝ} {X : ℕ → Params}

theorem Test.pol_lim (h : ∀ n, Test P C n (X n)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => pol P (X n) s) atTop (𝓝 (goal P s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s)] with n hn
  exact ((h n).approx _ hs hn).le

theorem Test.photon_lim (h : ∀ n, Test P C n (X n)) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => s * photonD (X n).mγ (X n).Λ s) atTop (𝓝 1) := by
  have hg : Tendsto (fun n => (X n).mγ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n => (h n).hg.le)
      (fun n => (h n).small.le) tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (h n).hg⟩
  have hL : Tendsto (fun n => (X n).Λ) atTop atTop := tendsto_atTop_mono (fun n => (h n).large.le) tendsto_natCast_atTop_atTop
  have hh := (tendsto_mul_photonD hs).comp (hg.prodMk hL)
  exact hh

theorem Test.bubble_lim (h : ∀ n, Test P C n (X n)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => jSum ((X n).M₁/P.m) ((X n).M₂/P.m) s) atTop (𝓝 (piHat s)) := by
  have ha : Tendsto (fun n => (X n).M₁/P.m) atTop atTop :=
    tendsto_atTop_mono (fun n => (h n).far₁.le) tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n => (X n).M₂/P.m) atTop atTop :=
    tendsto_atTop_mono (fun n => (h n).far₂.le) tendsto_natCast_atTop_atTop
  have hh := (bubble_sum_tendsto hs).comp (ha.prodMk hb)
  exact hh

end
end QED.ChainPilot.KS
end
