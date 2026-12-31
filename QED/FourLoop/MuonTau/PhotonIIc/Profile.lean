module

public import QED.FourLoop.MuonTau.PhotonChain
public import QED.FourLoop.SetOne.CubicHostFold

/-! The folded dispersion for a finite signed family of one-loop bubbles. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open ChainPilot.Same.Folded (profile profile_suitable bubble_has mass factor evaluate resolvent_bound)
open ChainPilot.Insert (photon)
open ChainProof.SetCK (setCKQ setCKKernelPairSum)
open QFT.Corner (μ J inside square both lambdaRoot Has)
open QFT.Fold

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- The complete one-loop density in the common electron mass units. -/
def foldedProfile (P : Params) (H : Fin n → HeavyLepton) (r : ℝ) : ℝ :=
  ∑ f, (leptonFlavors P H).coeff f *
    profile ((leptonFlavors P H).mass f ^ 2 / P.m ^ 2) r

theorem Fermions.ratio_ge (hf : Fermions P H) (f : Flavour n) :
    1 ≤ (leptonFlavors P H).mass f ^ 2 / P.m ^ 2 := by
  have hm := GradedProof.RPi4.le_leptonFlavors_mass P H hf.electron.first hf.electron.second
    hf.heavy (fun i => (hf.pairs i).first) (fun i => (hf.pairs i).second) f
  exact (one_le_div (pow_pos hf.hm 2)).mpr (pow_le_pow_left₀ hf.hm.le hm 2)

theorem suitable_sum {ι : Type} (s : Finset ι) (c a : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ a i) :
    Suitable (fun r => ∑ i ∈ s, c i * profile (a i) r) (∑ i ∈ s, |c i|) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (show Suitable (fun _ => 0) 0 from
      ⟨le_rfl, measurable_const, fun _ _ => rfl, by simp, by simp⟩)
  | @insert i s hi ih =>
    have h₁ := (profile_suitable (h i (Finset.mem_insert_self _ _))).mul (c i)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, mul_one] using h₁.add h₂

theorem Fermions.folded_suitable (hf : Fermions P H) :
    Suitable (foldedProfile P H) (∑ f, |(leptonFlavors P H).coeff f|) :=
  suitable_sum _ _ _ (fun f _ => hf.ratio_ge f)

/-- The transform of the complete density includes every signed copy. -/
theorem Fermions.folded_transform (hf : Fermions P H) {q : ℝ} (hq : 0 ≤ q) :
    transform (foldedProfile P H) q = regulatedP P H (P.m ^ 2 * q) := by
  unfold transform regulatedP
  have he (r : ℝ) : integrand (foldedProfile P H) q r =
      ∑ f, (leptonFlavors P H).coeff f *
        integrand (profile ((leptonFlavors P H).mass f ^ 2 / P.m ^ 2)) q r := by
    unfold foldedProfile integrand
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f _
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro f _
    rw [integral_const_mul]
    change _ * (∫ r, integrand (profile ((leptonFlavors P H).mass f ^ 2 / P.m ^ 2))
      q r ∂ChainPilot.Same.μ) = _
    rw [(bubble_has (hf.ratio_ge f) hq).2]
    congr 1
    rw [div_div_eq_mul_div, mul_comm q]
    rfl
  · intro f _
    exact (bubble_has (hf.ratio_ge f) hq).1.const_mul _

theorem Fermions.folded_square (hf : Fermions P H) {q : ℝ} (hq : 0 ≤ q) :
    Has square (applyTo (foldedProfile P H) (QFT.Fold.resolvent q))
      (regulatedP P H (P.m ^ 2 * q) ^ 2) := by
  obtain ⟨hi, he⟩ := square_formula hf.folded_suitable hq
  exact ⟨hi, he.trans (congrArg (· ^ 2) (hf.folded_transform hq))⟩

/-- The regulated scalar fold has a joint limit for every suitable density. -/
theorem folded_tendsto {h : ℝ → ℝ} {A : ℝ} (hh : Suitable h A)
    (he : P.e ≠ 0) (hm : 0 < P.m) :
    Tendsto (fun p : ℝ × ℝ => fold h (ChainPilot.Cubic.stage P p))
      photon (𝓝 (fold h (factor setCKKernelPairSum))) := by
  have hs := ChainPilot.Cubic.spectral P he hm
  obtain ⟨B, _, hb⟩ := ChainPilot.Same.Folded.rescale hs
  have ht : ∀ᵐ u ∂μ, Tendsto (fun p => ChainPilot.Cubic.stage P p u) photon
      (𝓝 (factor setCKKernelPairSum u)) := inside.mono fun u hu =>
    (hs.lim _ (ChainPilot.Same.Folded.supported hu)).div_const (u^2)
  exact (QFT.Fold.convergence hh (hb.mono fun _ hk => hk.1)
    (hb.mono fun _ hk => hk.2) ht).2

end QED.FourLoop.MuonTau

end

end
