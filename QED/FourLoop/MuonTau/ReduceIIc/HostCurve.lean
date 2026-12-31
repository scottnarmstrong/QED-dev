module

public import QED.FourLoop.MuonTau.ReduceIIc.Radial
public import QED.FourLoop.SetTwo.HostMixRadial

/-! Uniform real value and derivative bounds for the triply propagated marked line. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params)
open QED.Lepton (HeavyLepton)
open QED.OrderNine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Balance (triple)
open QED.TwoLoop.UnitVPLink (photonD)
open Complex Filter Topology Set MeasureTheory

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- The dimensionless line at one folded spectral mass. -/
def tripleField (P : Params) (T : ℝ) (z : ℂ) := z ^ 3 * photon P z ^ 3 / (z + (T : ℂ))

def tripleBudget (P : Params) := 16 * factor P ^ 3 / opening P

theorem tripleField_disks (hp : Regulated P) {T : ℝ} (hT : 1 ≤ T) :
    Disks (opening P / 8) (tripleBudget P) (tripleField P T) := by
  have ho := opening_pos hp
  have hT' := (opening_le hp).trans hT
  refine ⟨by positivity, by unfold tripleBudget factor; positivity, fun s hs z hz => ?_⟩
  have h : Near P s z := hz
  have hpole : AnalyticAt ℂ (photon P) z :=
    (analyticAt_const.div (analyticAt_id.add analyticAt_const) (h.nz hp hs (opening_lo hp))).div
      (analyticAt_id.add analyticAt_const) (h.nz hp hs (opening_hi hp))
  refine ⟨((analyticAt_id.pow 3).mul (hpole.pow 3)).div (analyticAt_id.add analyticAt_const)
    (h.nz hp hs hT'), ?_⟩
  rw [tripleField, norm_div, norm_mul, norm_pow, norm_pow]
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ ‖z‖ ^ 3 * ‖photon P z‖ ^ 3)
    (by positivity : 0 < opening P / 2 * (1 + s)) (h.lower hp hs hT')).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h.norm hp hs) 3)
    (pow_le_pow_left₀ (norm_nonneg _) (h.photon_bound hp hs) 3) (by positivity) (by positivity))
    (by positivity)).trans ?_
  have hf : 0 ≤ factor P := by unfold factor; positivity
  calc
    _ = tripleBudget P / (1 + s) ^ 4 := by unfold tripleBudget; field_simp; ring
    _ ≤ tripleBudget P / (1 + s) ^ 2 := by
      apply div_le_div_of_nonneg_left (by unfold tripleBudget; positivity) (by positivity)
      exact pow_le_pow_right₀ (by linarith : 1 ≤ 1 + s) (by decide : 2 ≤ 4)

/-- The real normalized sampled line is the restriction of the complex rational line. -/
theorem tripleField_real (hp : Physical P H) {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    along (tripleField P T) s = Frame.normalize P (triple P T) s := by
  have h := hp.electronPhysical.toRegulated
  have hm := hp.hm
  have hγ := hp.photon
  have hΛ := hp.photon.trans hp.ordered
  have hab : 0 ≤ (hi P) ^ 2 - (lo P) ^ 2 := sub_nonneg.mpr (Frame.ordered hp.electronPhysical)
  have hD : photonD (lo P) (hi P) s = ((hi P) ^ 2 - (lo P) ^ 2) /
      ((s + (lo P) ^ 2) * (s + (hi P) ^ 2)) := by
    rw [photonD]
    field_simp [lo, hi]
    ring
  rw [along, tripleField, photon_eq h hs, hD, ← ofReal_pow, ← ofReal_pow, ← ofReal_mul,
    ← ofReal_add, ← ofReal_div, ofReal_re, Frame.normalize, triple, ChainPilot.Cubic.line3]
  unfold lo hi
  rw [abs_of_nonneg (by nlinarith [hp.ordered] : 0 ≤ P.Λ ^ 2 - P.mγ ^ 2)]
  field_simp

/-- All sampled normalized lines have a common real curve bound for spectral masses at least one. -/
theorem tripleCurve (hp : Physical P H) {T : ℝ} (hT : 1 ≤ T) :
    Curve (budget (opening P / 8) (tripleBudget P)) (Frame.normalize P (triple P T)) := by
  let R := along (tripleField P T)
  let S := Frame.normalize P (triple P T)
  have h : Curve (budget (opening P / 8) (tripleBudget P)) R := (tripleField_disks hp.electronPhysical.toRegulated hT).curve
  have he (s : ℝ) (hs : 0 < s) : R s = S s := tripleField_real hp (zero_lt_one.trans_le hT) hs
  have hev (s : ℝ) (hs : 0 < s) : R =ᶠ[𝓝 s] S := (lt_mem_nhds hs).mono (fun x hx => he x hx)
  have hd (s : ℝ) (hs : 0 < s) : deriv R s = deriv S s := (hev s hs).deriv_eq
  have hevd (s : ℝ) (hs : 0 < s) : deriv R =ᶠ[𝓝 s] deriv S := (lt_mem_nhds hs).mono (fun x hx => hd x hx)
  change Curve _ S
  exact ⟨h.nonneg, fun s hs => (h.smooth s hs).congr_of_eventuallyEq (hev s hs).symm,
    fun s hs => (h.twice s hs).congr_of_eventuallyEq (hevd s hs).symm,
    fun s hs => he s hs ▸ h.bound s hs, fun s hs => hd s hs ▸ h.slope s hs,
    fun s hs => (hevd s hs).deriv_eq ▸ h.second s hs⟩

end QED.FourLoop.MuonTau

end

end
