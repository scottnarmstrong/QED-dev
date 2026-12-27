/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.FourLoop.SetTwo.SolitaryPortion
public import QED.FourLoop.Shares.Existence
public import QED.FourLoop.SetTwo.SameFoldBubble
public import QED.ChainProof.SetCRegDispShare
public import QED.ChainProof.SetCRegDispShellCovHS
public import QED.Frozen.ThreeLoop.ExistsUniqueIsVPShareOnShell
public import QED.FourLoop.Shares.PortionA

/-!
# The portion of group II(b) is the on-shell share

Group II(b) subtracts the part of the level-`1` electron counterterms that belongs to one
second-order vacuum polarization on the photon. This part is the share of the three-loop set (c),
`QED.ThreeLoop.IsVPShareOnShell`. Here the explicit formula `Solitary.portion` of the proofs is
shown to be its only solution, for admissible regulators and counterterms that are renormalized on
shell through order `e⁴`. The two sides are the same spectral integral in two variables: the
velocity `v` with `T = 4 s/(1 - v²)` at three loops, and `u` with `T = 4/u⁴` here. Here `s` is the
squared mass of the fermion in the loop in units of the electron mass, `1` for the electron and
larger for the regulators.
-/

@[expose] public section

open QED.WickModel QED.OrderNine Set MeasureTheory Real
open QED.ChainPilot QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Same.Folded (mass profile profileAt pull cap component)
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetAPauli (regParams regFlavors)
open QFT.Corner (J μ inside)

namespace QED.FourLoop.Shares

noncomputable section

variable {P : Params} {D : Ct} {f : ℝ → ℝ} {s C : ℝ}

/-- The integrand of one flavour in the variable `v`. -/
def velocity (f : ℝ → ℝ) (s v : ℝ) := setCKSpecRho v * f (s * setCKSpecMass v)

/-- The integrand of one flavour in the variable `u`. -/
def spectral (f : ℝ → ℝ) (s u : ℝ) := 4 * profile s u / u * f (mass u)

theorem velocity_integrable (hs : 0 < s) (hf : Measurable f)
    (hC : ∀ T, 0 < T → ‖f T‖ ≤ C / T) : Integrable (velocity f s) μ := by
  have h := integrableOn_dispPVF_of_le (m := 1) (M₁ := 1) (M₂ := 1) (c₁ := 0) (c₂ := 0)
    one_ne_zero one_ne_zero one_ne_zero (u := fun T => ((f (s * T) : ℝ) : ℂ)) (C := C / s)
    (Complex.measurable_ofReal.comp (hf.comp (measurable_const.mul measurable_id)))
    fun T hT => by
      rw [Complex.norm_real, div_div]
      exact hC _ (mul_pos hs hT)
  have h' : Integrable (dispPVF 1 1 1 0 0 fun T => ((f (s * T) : ℝ) : ℂ)) μ := h
  refine h'.re.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [dispPVF, Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_mul, velocity]
  exact Complex.ofReal_re _

/-- **The change of variables** `u⁴ = (1 - v²)/s`. -/
theorem change (hs : 1 ≤ s) (hi : Integrable (velocity f s) μ) :
    Integrable (spectral f s) μ ∧ ∫ u, spectral f s u ∂μ = ∫ v, velocity f s v ∂μ := by
  have hp := zero_lt_one.trans_le hs
  have hinj : InjOn (pull s) J := fun x hx y hy h =>
    (Same.Folded.inversion hp hx).symm.trans
      ((congrArg (Same.Folded.speed s) h).trans (Same.Folded.inversion hp hy))
  have hm : ∀ v ∈ J, |Same.Folded.slope s v| * spectral f s (pull s v) = velocity f s v := by
    intro v hv
    have hq := Same.Folded.pull_pos hp hv
    have hl := hv.1
    have hh : 0 < 1 - v ^ 2 := by nlinarith [hv.2]
    have ht : pull s v ^ 4 = (1 - v ^ 2) / s :=
      Same.Folded.fourth_power (Same.Folded.base_pos hp hv).le
    have he : mass (pull s v) = s * setCKSpecMass v := by
      rw [mass, ht, setCKSpecMass]
      field_simp
    have ha : v / (2 * s * pull s v ^ 3) * (4 * (v * (1 - v ^ 2 / 3) / 2) / pull s v) =
        setCKSpecRho v := by
      have : v / (2 * s * pull s v ^ 3) * (4 * (v * (1 - v ^ 2 / 3) / 2) / pull s v) =
          v ^ 2 * (1 - v ^ 2 / 3) / (s * pull s v ^ 4) := by
        field_simp
        ring
      rw [this, ht, setCKSpecRho]
      field_simp
    rw [Same.Folded.slope, abs_neg, abs_of_pos (by positivity : 0 < v / (2 * s * pull s v ^ 3)),
      spectral, he, profile, Same.Folded.inversion hp hv, Same.Folded.slow, ← mul_assoc, ha,
      velocity]
  have h := (QFT.Corner.reparam (fun _ hv => Same.Folded.derivative hp hv) hinj
    (Same.Folded.image hp) hm hi).gate measurableSet_Ioo
      (Ioo_subset_Ioo_right (Same.Folded.reduced hs))
  have he : (Ioo 0 (cap s)).indicator (spectral f s) =ᵐ[μ] spectral f s := by
    filter_upwards [inside] with u hu
    by_cases h : u < cap s
    · exact indicator_of_mem (show u ∈ Ioo 0 (cap s) from ⟨hu.1, h⟩) _
    rw [indicator_of_notMem (show u ∉ Ioo 0 (cap s) from fun hz => h hz.2)]
    have hh := pow_le_pow_left₀ (show 0 ≤ cap s from Same.Spectral.fourth_nn _) (not_lt.mp h) 4
    rw [cap, Same.Folded.fourth_power (one_div_pos.mpr hp).le] at hh
    have hk : 1 ≤ s * u ^ 4 := by rw [mul_comm]; exact (div_le_iff₀ hp).mp hh
    simp [spectral, Same.Folded.above hk]
  exact ⟨h.1.congr he, (integral_congr_ae he.symm).trans h.2.1⟩

/-- The integral of a combination of three functions. -/
theorem integral_three {F G H : ℝ → ℝ} (hF : Integrable F μ) (hG : Integrable G μ)
    (hH : Integrable H μ) (a b : ℝ) :
    ∫ x, (F x + (a * G x + b * H x)) ∂μ =
      ∫ x, F x ∂μ + (a * ∫ x, G x ∂μ + b * ∫ x, H x ∂μ) := by
  have hG' := hG.const_mul a
  have hH' := hH.const_mul b
  have h : ∫ x, (a * G x + b * H x) ∂μ = a * ∫ x, G x ∂μ + b * ∫ x, H x ∂μ := by
    rw [integral_add hG' hH', integral_const_mul, integral_const_mul]
  rw [← h]
  exact integral_add hF (hG'.add hH')

/-- The spectral integral of a kernel over the three flavours, in the two variables. -/
theorem integralOf_eq (hp : Physical P) (hf : Measurable f)
    (hC : ∀ T, 0 < T → ‖f T‖ ≤ C / T) (c : ℝ) :
    ∫ v in Ioo (0 : ℝ) 1, dispPVF P.m P.M₁ P.M₂ P.c₁ P.c₂ (fun T => ((c * f T : ℝ) : ℂ)) v =
      ((c * Solitary.integralOf P f : ℝ) : ℂ) := by
  have hm := hp.hm
  have h₁ : 1 ≤ P.M₁ ^ 2 / P.m ^ 2 :=
    (one_le_div (pow_pos hm 2)).mpr (pow_le_pow_left₀ hm.le hp.h₁.le 2)
  have h₂ : 1 ≤ P.M₂ ^ 2 / P.m ^ 2 :=
    (one_le_div (pow_pos hm 2)).mpr (pow_le_pow_left₀ hm.le hp.h₂.le 2)
  have hv {s : ℝ} (hs : 1 ≤ s) := velocity_integrable (zero_lt_one.trans_le hs) hf hC
  have e₀ := change le_rfl (hv le_rfl)
  have e₁ := change h₁ (hv h₁)
  have e₂ := change h₂ (hv h₂)
  have hl : ∫ v in Ioo (0 : ℝ) 1,
      dispPVF P.m P.M₁ P.M₂ P.c₁ P.c₂ (fun T => ((c * f T : ℝ) : ℂ)) v =
      ((∫ v, c * (velocity f 1 v + (P.c₁ * velocity f (P.M₁ ^ 2 / P.m ^ 2) v +
        P.c₂ * velocity f (P.M₂ ^ 2 / P.m ^ 2) v)) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [dispPVF, velocity, one_mul]
    push_cast
    ring
  have hr : Solitary.integralOf P f = ∫ u, (spectral f 1 u +
      (P.c₁ * spectral f (P.M₁ ^ 2 / P.m ^ 2) u +
        P.c₂ * spectral f (P.M₂ ^ 2 / P.m ^ 2) u)) ∂μ := by
    refine integral_congr_ae (inside.mono fun u hu => ?_)
    have hu := hu.1.ne'
    simp only [Solitary.massBand, Photon.Distinct.density, QFT.Fold.Extension.simple, profileAt,
      spectral]
    field_simp
  rw [hl, hr, integral_const_mul, integral_three (hv le_rfl) (hv h₁) (hv h₂),
    integral_three e₀.1 e₁.1 e₂.1, e₀.2, e₁.2, e₂.2]

/-- A bound `‖c f‖ ≤ K/T` with `c ≠ 0` gives such a bound for `f`. -/
theorem bound_of_mul {c K : ℝ} (hc : c ≠ 0) (h : ∀ T, 0 < T → ‖((c * f T : ℝ) : ℂ)‖ ≤ K / T) :
    ∀ T, 0 < T → ‖f T‖ ≤ K / ‖c‖ / T := by
  intro T hT
  have h := h T hT
  rw [Complex.norm_real, norm_mul] at h
  rw [div_right_comm, le_div_iff₀ (norm_pos_iff.mpr hc), mul_comm]
  exact h

/-- **The share of one second-order vacuum polarization exists and is unique.** -/
theorem existsUnique_isVPShareOnShell (hp : Physical P) (hd : lower P D) :
    ∃! s : ℝ × ℝ × ℝ, ThreeLoop.IsVPShareOnShell P (flavors P) D s := by
  have hb₁ := QED.GradedProof.RPi4.leptonFlavors_blockPV₁ P
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hp.ha (fun ℓ => ℓ.elim0)
  have hb₂ := QED.GradedProof.RPi4.leptonFlavors_blockPV₂ P
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hp.hb (fun ℓ => ℓ.elim0)
  exact ThreeLoop.existsUnique_isVPShareOnShell P (flavors P) D Graded.leptonRep P.m hp.he hp.hm
    (ChainProof.SetCPauli.regFlavors_mass_ge_c hp.h₁ hp.h₂) hp.hγ hp.hΛ
    QED.GradedProof.RPi4.leptonRep_idem hb₁ hb₂
    (ChainProof.SetCPauli.isRenormalizedThrough_one_of_two hd)

/-- The share of one second-order vacuum polarization is the portion of group II(b). -/
theorem eq_portionB (hp : Physical P) (hd : lower P D) {s : ℝ × ℝ × ℝ}
    (hs : ThreeLoop.IsVPShareOnShell P (flavors P) D s) :
    s = triple (Solitary.portion P) := by
  have hA : ChainProof.SetCPauli.SetCAdm P P.M₁ P.M₂ P.c₁ P.c₂ P.mγ P.Λ D s :=
    ⟨hp.h₁, hp.h₂, hp.ha, hp.hb, hp.hγ, hp.hΛ, hp.hL, hp.ht, hd, hs⟩
  obtain ⟨⟨-, h₂⟩, -, hm⟩ :=
    shareDisp_of_shellDisp (shellDisp_shellKer_C P) P.M₁ P.M₂ P.c₁ P.c₂ P.mγ P.Λ D s hA
  have h₁ := setCAdm_share_fst hp.he hA
  have he := hp.he
  have hm' := hp.hm.ne'
  have hπ := Real.pi_ne_zero
  have hk : P.e ^ 4 / (32 * π ^ 4) ≠ 0 := by positivity
  have hk' : -(P.e ^ 4 * P.m) / (32 * π ^ 4) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 he) hm')) (by positivity)
  have bs := bound_of_mul (f := Solitary.slope P) hk fun T hT =>
    norm_shellKer₁C_le P hp.hγ hp.hΛ hp.hm hT
  have bv := bound_of_mul (f := Solitary.valueShift P) hk' fun T hT =>
    norm_shellKer₀_le P hp.hγ hp.hΛ hp.hm hT
  have i₁ := integralOf_eq hp (Solitary.shell_measurable P).1 bs (P.e ^ 4 / (32 * π ^ 4))
  have hd' : Measurable fun T => Solitary.slope P T - Solitary.valueShift P T :=
    (Solitary.shell_measurable P).1.sub (Solitary.shell_measurable P).2
  have i₂ := integralOf_eq hp hd' (fun T hT => (norm_sub_le _ _).trans
    ((add_le_add (bs T hT) (bv T hT)).trans_eq (add_div _ _ _).symm)) (P.e ^ 4 / (32 * π ^ 4))
  have hsub : Solitary.integralOf P (fun T => Solitary.slope P T - Solitary.valueShift P T) =
      Solitary.integralOf P (Solitary.slope P) - Solitary.integralOf P (Solitary.valueShift P) := by
    rw [Solitary.integralOf, Solitary.integralOf, Solitary.integralOf,
      ← integral_sub (Solitary.integrable hp).1 (Solitary.integrable hp).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [Solitary.massBand]
    ring
  have e₂ := Complex.ofReal_injective (h₂.trans i₁)
  have hker : massKer P (shellKer₀ P) (shellKer₁C P) P.mγ P.Λ = fun T =>
      ((P.e ^ 4 / (32 * π ^ 4) * (Solitary.slope P T - Solitary.valueShift P T) : ℝ) : ℂ) := by
    funext T
    have hc : (P.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm'
    simp only [massKer, shellKer₀, shellKer₁C, Solitary.slope, Solitary.valueShift,
      Ports.Balance.derivative, Ports.Balance.single]
    push_cast
    field_simp
    ring
  rw [hker] at hm
  have eₘ := Complex.ofReal_injective (hm.trans i₂)
  rw [hsub] at eₘ
  have e4 : P.e ^ 4 ≠ 0 := pow_ne_zero 4 he
  have r₂ : s.2.1 = Solitary.integralOf P (Solitary.slope P) / (32 * π ^ 4) := by
    apply mul_left_cancel₀ e4
    rw [e₂]
    ring
  have rₘ : s.2.2 = (Solitary.integralOf P (Solitary.slope P) -
      Solitary.integralOf P (Solitary.valueShift P)) / (32 * π ^ 4) := by
    apply mul_left_cancel₀ e4
    rw [eₘ]
    ring
  exact Prod.ext (h₁.trans r₂) (Prod.ext r₂ rₘ)

/-- **The portion of group II(b) is the on-shell share of one second-order vacuum
polarization.** -/
theorem portion_isVPShareOnShell (hp : Physical P) (hd : lower P D) :
    ThreeLoop.IsVPShareOnShell P (flavors P) D (triple (Solitary.portion P)) := by
  obtain ⟨s, hs, -⟩ := existsUnique_isVPShareOnShell hp hd
  exact eq_portionB hp hd hs ▸ hs

/-- **The on-shell share of one second-order vacuum polarization is the portion of group II(b), and
nothing else.** -/
theorem isVPShareOnShell_iff_portion (hp : Physical P) (hd : lower P D) (s : ℝ × ℝ × ℝ) :
    ThreeLoop.IsVPShareOnShell P (flavors P) D s ↔ s = triple (Solitary.portion P) :=
  ⟨eq_portionB hp hd, fun h => h ▸ portion_isVPShareOnShell hp hd⟩

end

end QED.FourLoop.Shares

end
