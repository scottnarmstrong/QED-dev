/-
Adapted from QED/ChainProof/SetASpecLimTerm.lean and SetACovTerm.lean.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispSeries

/-!
# A spectral limit theorem for any finite parameter measure

A single atom may have arbitrarily many repeated poles. The numerator
may have powers up to the number of photon-type denominators minus two.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
namespace QED.ChainPilot.Dispersion
noncomputable section


variable {m lo : ℝ} {k j : ℕ} {Ms : Fin (k+2) → ℝ} {N : Vec → ℂ} {p' p : Vec} {α : ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem int_of_dominated {g : ℝ → Ω → ℂ} {f : Ω → ℂ} {h : Ω → ℝ}
    (hi : Integrable h μ) (hw : ∀ ε, 0 < ε → ε ≤ 1 →
      AEStronglyMeasurable (g ε) μ ∧ ∀ᵐ t ∂μ, ‖g ε t‖ ≤ h t)
    (hl : ∀ᵐ t ∂μ, Tendsto (fun ε => g ε t) (𝓝[>] 0) (𝓝 (f t))) :
    Integrable f μ := by
  have hs (n : ℕ) := hw (1/(n+1:ℝ)) (by positivity) (inv_succ_le_one n)
  have ht : ∀ᵐ t ∂μ, Tendsto (fun n : ℕ => g (1/(n+1:ℝ)) t) atTop (𝓝 (f t)) :=
    hl.mono fun _ h => h.comp tendsto_inv_succ_nhdsGT
  refine Integrable.mono' hi (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hs n).1) ht) ?_
  filter_upwards [ht,ae_all_iff.mpr (fun n => (hs n).2)] with t hx hu
  exact le_of_tendsto hx.norm (.of_forall hu)

theorem Density.int_zero (d : Density lo μ) : Integrable (d.w 0) μ := by
  obtain ⟨h,hi,hw⟩ := d.majorant
  exact int_of_dominated hi hw d.lim

def term (m : ℝ) (Ms : Fin (k+2) → ℝ) (N : Vec → ℂ) (p' p : Vec) (j : ℕ)
    (F : Scalar) (ε : ℝ) (ℓ : Vec) :=
  powInt N m j Ms (fun _ => ε) ε p' p ℓ * F ε (Minkowski.dot ℓ ℓ)

def result (m : ℝ) (Ms : Fin (k+2) → ℝ) (N : Vec → ℂ) (p' p : Vec) (j : ℕ)
    (d : Density lo μ) (r : ℕ) (α : ℂ) (t : Ω) :=
  d.w 0 t * specLimit α N m p' p j r Ms (fun _ => d.M t) (fun _ => d.x t)

variable [IsFiniteMeasure μ]

theorem limit (hm : 0 < m) (hlo : 0 < lo) (hs : IsPairQ m p' p) (hn : QuadN N)
    (ha : Leading N α) (hMs : ∀ i, lo ≤ Ms i) (hj : j ≤ k) (d : Density lo μ) (r : ℕ) :
    Integrable (result m Ms N p' p j d r α) μ ∧
    HasValue (term m Ms N p' p j (d.val r)) (∫ t, result m Ms N p' p j d r α t ∂μ) := by
  obtain ⟨_,hNb⟩ := hn.bound
  obtain ⟨h,hi,hw⟩ := d.majorant
  obtain ⟨K,_,hK⟩ := setASpec_exists_good_specPow hm hlo hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    hn.cont ha hNb (le_refl lo) r j k hj
  let T := ∑ i, Ms i ^ 2 + 1
  let C := (1+T)^j*K
  let g := fun ε t => specInt N m j Ms (fun _ => ε) (fun _ : Fin r => d.M t)
    (fun _ => d.x t) ε p' p
  let F := fun t => specLimit α N m p' p j r Ms (fun _ => d.M t) (fun _ => d.x t)
  have hg : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ G, ∀ᵐ t ∂μ, Good (g ε t) C G := by
    intro ε hε h1
    obtain ⟨G,_,hG⟩ := hK ε ε hε hε le_rfl
    refine ⟨fun v => (1+T)^j * G v,?_⟩
    filter_upwards [d.lo,d.mem] with t hM hx
    exact hG T (by unfold T;positivity) Ms (fun _ => ε) hMs (fun _ => le_rfl)
      (fun i _ => norm_massShift_le_T Ms hε.le h1 i) (d.M t) (d.x t) hM hx
  have hgm (ε : ℝ) : Measurable fun q : (Spatial × Ω) × ℝ =>
      g ε q.1.2 (Fin.cons q.2 q.1.1 : Vec) :=
    saLim_measurable_comp_cons (g:=g ε)
      (saLim_measurable_specInt hn.cont m j Ms (fun _ => ε) (Msp:=fun t _ => d.M t)
        (xs:=fun t _ => d.x t) (fun _ => d.mass) (fun _ => d.arg) ε p' p)
  have hl : ∀ᵐ t ∂μ, Tendsto (fun ε => energyFirstIntegral (g ε t)) (𝓝[>] 0) (𝓝 (F t)) := by
    filter_upwards [d.lo,d.mem] with t hM hx
    exact tendsto_efi_specInt hm hlo hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hn.cont ha hNb
      tendsto_id j r k hj Ms (fun t _ => t) (fun _ => d.M t) (fun _ => d.x t)
      hMs (fun _ => hM) (fun _ => hx) (fun _ => tendsto_id)
  have hfub : ∀ᶠ ε in 𝓝[>] (0:ℝ), EFInt (term m Ms N p' p j (d.val r) ε) ∧
      energyFirstIntegral (term m Ms N p' p j (d.val r) ε) =
        ∫ t, d.w ε t * energyFirstIntegral (g ε t) ∂μ := by
    filter_upwards [ev_pos_le_one] with ε he
    have heq : term m Ms N p' p j (d.val r) ε = fun ℓ => ∫ t, d.w ε t * g ε t ℓ ∂μ := by
      funext ℓ
      rw [term,Density.val,← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [g,specInt,Density.line,den,fDen,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin,inv_pow]
      ring
    rw [heq]
    exact saLim_efi_integral_eq _ (d.weight_integrable he.1 he.2) _ (hgm ε)
      (hg _ he.1 he.2).choose_spec
  refine ⟨?_,hfub.mono fun _ hh => hh.1,?_⟩
  · refine int_of_dominated (g:=fun ε t => d.w ε t * energyFirstIntegral (g ε t))
      (hi.mul_const (C*I5)) ?_ ((d.lim.and hl).mono fun _ hh => hh.1.mul hh.2)
    intro ε hε h1
    obtain ⟨G,hG⟩ := hg ε hε h1
    refine ⟨(hw _ hε h1).1.mul (aestronglyMeasurable_efi_param _ (hgm _) hG),?_⟩
    filter_upwards [(hw _ hε h1).2,hG] with t ht hu
    rw [norm_mul]
    exact mul_le_mul ht hu.1.norm_efi_le (norm_nonneg _) ((norm_nonneg _).trans ht)
  · exact (saLim_tendsto d.w (d.w 0) h hi (ev_pos_le_one.mono fun _ he => (hw _ he.1 he.2).1)
      (ev_pos_le_one.mono fun _ he => (hw _ he.1 he.2).2) d.lim g F (C:=C) (.of_forall hgm)
      (ev_pos_le_one.mono fun _ he => hg _ he.1 he.2) hl).congr' (hfub.mono fun _ hh => hh.2.symm)
end
end QED.ChainPilot.Dispersion
end
