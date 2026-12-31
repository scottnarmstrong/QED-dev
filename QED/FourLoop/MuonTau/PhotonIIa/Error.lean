module

public import QED.FourLoop.MuonTau.PhotonIIa.Analytic
public import QED.FourLoop.SetTwo.CenterAxisBound

/-! Uniform control of the dimensionless polarization discrepancy. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set
open scoped Real

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open Graded (leptonRep)
open ChainPilot.Marked.Coil.Panel.Ports.Single
open TraceLine SpectralLift
open Damped (Estimate)
open Damped.Ray (Weighted remainder atPair photons Ready)

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- The error after charge and momentum normalization. -/
def scalarError (P : Params) (H : Fin n → HeavyLepton) (s : ℝ) :=
  Damped.Ray.factor P * (remainder (leptonFlavors P H) leptonRep P.e P.mγ P.Λ (P.m^2*s)).re

/-- Photon dressing in electron mass units. -/
def dressedError (P : Params) (H : Fin n → HeavyLepton) :=
  Damped.insert (lo P) (hi P) (scalarError P H)

theorem Fermions.factor_pos (hf : Fermions P H) : 0 < Damped.Ray.factor P := by
  have := hf.he
  unfold Damped.Ray.factor
  positivity

theorem Fermions.withPhotons (hf : Fermions P H) (p : ℝ × ℝ) :
    Fermions (Damped.Ray.atPair P p) H :=
  ⟨hf.he,hf.hm,hf.heavy,hf.electron,hf.pairs⟩

theorem Fermions.physical_atPair (hf : Fermions P H) :
    ∀ᶠ p in photons, ChainPilot.KS.Physical (atPair P p) ∧
      (atPair P p).mγ < P.m := by
  filter_upwards [Damped.Ray.range (R := P.m) hf.hm] with p hp
  exact ⟨(hf.withPhotons p).species_physical hp.1 hp.2.1 (hp.2.1.trans hp.2.2) none, hp.2.1⟩

/-- Rescaling the weighted remainder preserves both the value and slope bounds. -/
theorem scaled_estimate {m A ε : ℝ} (hm : 0 < m) (hA : 0 < A) (hε : 0 ≤ ε)
    {f : ℝ → ℂ} (hw : Weighted ε f)
    (hsmooth : ∀ s : ℝ, 0 < s → DifferentiableAt ℝ (fun t => A * (f (m^2*t)).re) s) :
    Estimate (A*m*ε) (fun s => A * (f (m^2*s)).re) := by
  refine ⟨by positivity, hsmooth, ?_, ?_⟩
  · intro s hs
    have hq : 0 < m^2*s := by positivity
    rw [abs_mul,abs_of_pos hA]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hw.value _ hq))
      hA.le).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]
    ring
  · intro s hs
    have hq : 0 < m^2*s := by positivity
    have ht : Tendsto (fun y : ℝ => m^2*y) (𝓝 s) (𝓝 (m^2*s)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_comm, ← le_div_iff₀ hs, ← Real.norm_eq_abs]
    apply norm_deriv_le_of_lip' (by positivity)
    filter_upwards [ht.eventually (hw.near _ hq)] with y hxy
    change (m^2*s) * ‖f (m^2*y) - f (m^2*s)‖ ≤
      2*ε*Real.sqrt (m^2*s)*|m^2*y - m^2*s| at hxy
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hm.le, ← mul_sub,abs_mul,
      abs_of_nonneg (sq_nonneg m)] at hxy
    rw [Real.norm_eq_abs, ← mul_sub, ← Complex.sub_re, abs_mul, abs_of_pos hA]
    have hn : ‖f (m^2*y) - f (m^2*s)‖ ≤
        2*ε*(m*Real.sqrt s)*(m^2*|y-s|)/(m^2*s) :=
      (le_div_iff₀ hq).2 (by rw [mul_comm]; exact hxy)
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hn) hA.le).trans_eq ?_
    field_simp
    simp only [Real.norm_eq_abs]

theorem Fermions.error_rate (hf : Fermions P H) {C : ℝ} (hC : 0 < C)
    (hsmooth : ∀ᶠ p in photons, ∀ s, 0 < s →
      DifferentiableAt ℝ (scalarError (atPair P p) H) s) :
    ∀ᶠ p in photons, Estimate C (scalarError (atPair P p) H) := by
  have hk := mul_pos hf.factor_pos hf.hm
  filter_upwards [hf.weighted (div_pos hC hk), hsmooth] with p hw hs
  have h := scaled_estimate hf.hm hf.factor_pos (div_pos hC hk).le hw hs
  change Estimate (Damped.Ray.factor P * P.m * (C / (Damped.Ray.factor P * P.m))) (scalarError (atPair P p) H) at h
  rwa [mul_div_cancel₀ _ hk.ne'] at h

theorem Fermions.error_inside (hf : Fermions P H) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ p in photons, ∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2,
      |scalarError (atPair P p) H x - scalarError (atPair P p) H y| ≤ C*|x-y| := by
  have hk := hf.factor_pos
  let A := P.m^2
  have hA : 0 < A := sq_pos_of_pos hf.hm
  have hy : ∀ x ∈ Icc (0:ℝ) 2, A*x ∈ Icc 0 (A*2) := fun x hx =>
    ⟨mul_nonneg hA.le hx.1, mul_le_mul_of_nonneg_left hx.2 hA.le⟩
  filter_upwards [Damped.Ray.small_on hf.config (show 0 < A*2 by positivity)
    (div_pos hC (mul_pos hk hA))] with p h
  intro x h1 y h2
  change |Damped.Ray.factor P * (remainder (leptonFlavors P H) leptonRep P.e p.1 p.2 (A*x)).re -
    Damped.Ray.factor P * (remainder (leptonFlavors P H) leptonRep P.e p.1 p.2 (A*y)).re| ≤ _
  rw [← mul_sub, ← Complex.sub_re, abs_mul, abs_of_pos hk]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (h _ (hy x h1) _ (hy y h2))) hk.le).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos hA]
  field_simp

theorem Fermions.error_short (hf : Fermions P H) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ p in photons, ∀ x : ℝ, 0 < x → x ≤ 1 →
      |scalarError (atPair P p) H x| ≤ C*x ∧
        |deriv (scalarError (atPair P p) H) x| ≤ C := by
  filter_upwards [hf.error_inside hC] with p h
  intro x hx0 hx1
  have hx2 : x ∈ Icc (0:ℝ) 2 := ⟨hx0.le,by linarith⟩
  constructor
  · have hz : scalarError (atPair P p) H 0 = 0 := by
      change Damped.Ray.factor P * (remainder (leptonFlavors P H) leptonRep P.e p.1 p.2 (P.m^2*0)).re = 0
      rw [mul_zero, Damped.Ray.at_zero hf.config]
      simp
    simpa only [hz,sub_zero,abs_of_pos hx0] using h x hx2 0 ⟨le_rfl, by norm_num⟩
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' hC.le
  filter_upwards [lt_mem_nhds hx0,gt_mem_nhds (show x < 2 by linarith)] with z hz hz2
  simp only [Real.norm_eq_abs]
  exact h z ⟨hz.le,hz2.le⟩ x hx2

theorem Fermions.dressed_short (hf : Fermions P H) {C : ℝ} (hC : 0 < C)
    (hsmooth : ∀ᶠ p in photons, ∀ s, 0 < s →
      DifferentiableAt ℝ (scalarError (atPair P p) H) s) :
    ∀ᶠ p in photons, ∀ x : ℝ, 0 < x → x ≤ 1 →
      |dressedError (atPair P p) H x| ≤ C ∧
        x * |deriv (dressedError (atPair P p) H) x| ≤ 2*C := by
  filter_upwards [hf.error_short hC,hf.error_rate hC hsmooth] with p h he
  intro x hx hx1
  let X := atPair P p
  obtain ⟨h₀,h₁⟩ := Damped.bound (lo X) (hi X) hx
  obtain ⟨hv,hd⟩ := h x hx hx1
  unfold dressedError
  constructor
  · rw [Damped.insert,ite_eq_left hx,abs_mul]
    refine (mul_le_mul hv h₀ (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  rw [(he.derivative _ _ hx).deriv]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hx.le).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul hd h₀ (abs_nonneg _) hC.le)
      (mul_le_mul hv h₁ (abs_nonneg _) (by positivity))) hx.le).trans_eq ?_
  field_simp
  ring

theorem Fermions.error_ready (hf : Fermions P H) {T : ℝ} (ht : 0 < T)
    (hsmooth : ∀ᶠ p in photons, ∀ s, 0 < s →
      DifferentiableAt ℝ (scalarError (atPair P p) H) s)
    (hcurve : ∀ᶠ p in photons, ∃ K, Curve K (dressedError (atPair P p) H)) :
    ∀ᶠ p in photons, Ready T (dressedError (atPair P p) H) := by
  have h1 : 0 < 1/T := by positivity
  have h2 : 0 < 1/(2*Real.sqrt T) := by positivity
  filter_upwards [hcurve, hf.error_rate h1 hsmooth, hf.error_rate h2 hsmooth,
    hf.dressed_short h1 hsmooth] with p hcurve hA hB hc
  refine ⟨ht,by simp [dressedError,Damped.insert],hA.measurable _ _,hcurve,?_,hB.mild _ _⟩
  intro x hx
  rcases le_total x 1 with h' | h'
  · have hh := hc x hx h'
    exact ⟨hh.1,hh.2.trans (by rw [← mul_div_assoc]; gcongr; norm_num)⟩
  have hm := hA.mild (lo (atPair P p)) (hi (atPair P p))
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt h'
  refine ⟨(hm.value x hx).trans (div_le_self h1.le hs), ?_⟩
  refine (mul_le_mul_of_nonneg_left (hm.slope x hx) hx.le).trans ?_
  exact le_trans (le_of_eq (by field_simp : x * (3 * (1 / T) / (x * Real.sqrt x)) =
    3 / T / Real.sqrt x)) (div_le_self (by positivity) hs)

end QED.FourLoop.MuonTau

end

end
