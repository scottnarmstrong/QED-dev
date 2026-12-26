/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameSpectralTail
public import QED.FourLoop.SetTwo.SameCuts

/-!
# The exact remaining II(c) comparison with only a compact spectral square on the scalar side
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

open QFT.Corner (J lambdaRoot inside)
open QED.ChainPilot.Insert (vertex_size ratio_half)

namespace Spectral
variable {z w a b : ℝ}

open QED.OrderNine
open QED.WickModel (Params)

def Info (P : Params) (R : PV) :=
  R.a = P.M₁^2/P.m^2 ∧ R.b = P.M₂^2/P.m^2 ∧ R.c = P.c₁ ∧ R.d = P.c₂ ∧
  0 < P.mγ/P.m ∧ P.mγ/P.m ≤ P.Λ/P.m

theorem settings {P : Params} (hm : 0 < P.m) :
    Cutoffs P fun X => ∃ R, Info X R := by
  refine ⟨P.m,fun M N c d hM hN _ _ hc hd => ?_⟩
  have h (u : ℝ) (hu : P.m < u) : 1 ≤ u^2/P.m^2 := by
    rw [← div_pow]
    exact one_le_pow₀ ((one_le_div hm).mpr hu.le)
  have he : 1+c*(M^2/P.m^2)+d*(N^2/P.m^2) = 0 := by
    field_simp
    linarith
  refine ⟨1,one_pos,1,fun a b ha _ ha' hb =>
    ⟨⟨_,_,_,_,h M hM,h N hN,hc,he⟩,rfl,rfl,rfl,rfl,div_pos ha hm,
    div_le_div_of_nonneg_right (ha'.trans hb).le hm.le⟩⟩

def cut (P : Params) (R : PV) (r : ℝ) :=
  truncated R (P.mγ/P.m) (P.Λ/P.m) r r

theorem cut_error {P : Params} {R : PV} (hp : Info P R) {η : ℝ} (he : 0 < η) :
    |markedValue P - cut P R (η/13056)| ≤ η := by
  have h : markedDensity P = fun x => R.physical x * dressing (P.mγ/P.m) (P.Λ/P.m) x := by
    funext x
    rw [PV.physical,R.pol_eq,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1]
    rfl
  rw [markedValue,h]
  exact tolerance R hp.2.2.2.2.1 hp.2.2.2.2.2 he

/-- This remains a genuine vertex comparison. In particular any effect
of cutting the *physical* spectral integrals belongs in its error. -/
def CompactTest (Y : Amplitude) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Small P fun X D p' p => ∃ R, Info X R ∧ Estimate Y (cut X R (η/26112)) η X D p' p

theorem transport {Y : Amplitude} {P : Params} {D : Ct} {p' p : Momentum} {η : ℝ}
    (hh : Estimate Y a (η/2) P D p' p) (h : |a - b| ≤ η/2) :
    Estimate Y b η P D p' p := by
  obtain ⟨V,F,hv,hf,hg⟩ := hh
  refine ⟨V,F,hv,hf,(norm_sub_le_norm_sub_add_norm_sub _ (a:ℂ) _).trans_lt ?_⟩
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  linarith

theorem equivalent {Y : Amplitude} : CompactTest Y ↔ Comparison Y := by
  have eq (η : ℝ) : η/26112 = η/2/13056 := by ring
  constructor
  · intro h P he hm η hη
    apply Cutoffs.zip (h P he hm _ (half_pos hη)) (settings hm)
    rintro X _ _ hX _ D hd
    obtain ⟨δ,hδ,hh⟩ := hX D hd
    refine ⟨δ,hδ,fun p' p hp => ?_⟩
    obtain ⟨R,hr,he'⟩ := hh p' p hp
    refine transport he' ?_
    rw [abs_sub_comm,eq]
    have ht := cut_error hr (half_pos (half_pos hη))
    linarith
  intro h P he hm η hη
  apply Cutoffs.zip (h P he hm _ (half_pos hη)) (settings hm)
  rintro X _ _ hX ⟨R,hr⟩ D hd
  obtain ⟨δ,hδ,hh⟩ := hX D hd
  refine ⟨δ,hδ,fun p' p hp => ⟨R,hr,transport (hh p' p hp) ?_⟩⟩
  rw [eq]
  exact cut_error hr (half_pos hη)

theorem physical {Y : Amplitude} (h : CompactTest Y) : Block Y value :=
  block_of_comparison (equivalent.mp h)


end Spectral

end
end QED.ChainPilot.Same
end
