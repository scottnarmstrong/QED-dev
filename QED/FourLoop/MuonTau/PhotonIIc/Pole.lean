module

public import QED.FourLoop.MuonTau.PhotonIIc.RealHost

/-! Local disk bounds for the quadratic reading, including the cutoff masses. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Complex Metric

namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

open WickModel (Params)
open OrderNine
open KS (Physical)
open ChainProof.SetCRegDisp
open TwoLoop.UnitVPLink (photonD)

variable {P : Params} {T s : ℝ} {z : ℂ}

/-- A quadratic marked pole in electron mass units. -/
def poleField (P : Params) (T : ℝ) (z : ℂ) :=
  z ^ 2 * photon P z ^ 2 / (z + (T : ℂ))

def poleBudget (P : Params) : ℝ := 4 * factor P ^ 2 / (opening P / 2)

theorem poleField_analytic (hp : Regulated P) (hT : opening P ≤ T)
    (hs : 0 < s) (hz : Near P s z) : AnalyticAt ℂ (poleField P T) z := by
  have hh : AnalyticAt ℂ (photon P) z :=
    (analyticAt_const.div (analyticAt_id.add analyticAt_const)
      (hz.nz hp hs (opening_lo hp))).div (analyticAt_id.add analyticAt_const)
        (hz.nz hp hs (opening_hi hp))
  exact ((analyticAt_id.pow 2).mul (hh.pow 2)).div (analyticAt_id.add analyticAt_const)
    (hz.nz hp hs hT)

theorem poleField_bound (hp : Regulated P) (hT : opening P ≤ T)
    (hs : 0 < s) (hz : Near P s z) : ‖poleField P T z‖ ≤ poleBudget P / (1+s)^2 := by
  have h₀ := opening_pos hp
  have hs' : 0 < 1+s := by positivity
  rw [poleField, norm_div, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ (2*(1+s))^2 * (factor P/(1+s)^2)^2 / (opening P/2*(1+s)) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (hz.lower hp hs hT)
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hz.norm hp hs) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hz.photon_bound hp hs) 2) (by positivity) (by positivity)
    _ ≤ poleBudget P / (1+s)^2 := by
      have he : (2*(1+s))^2 * (factor P/(1+s)^2)^2 / (opening P/2*(1+s)) =
          (poleBudget P / (1+s)^2) / (1+s) := by
        unfold poleBudget
        field_simp
        ring
      rw [he]
      exact div_le_self (by unfold poleBudget; positivity) (by linarith)

theorem poleField_axis (hp : Regulated P) (T : ℝ) :
    EqOn (along (poleField P T)) (normalize P (radial P (signal P T))) (Ioi 0) := by
  intro s hs
  rw [← scale_line hp (signal P T) hs, shape_signal hp T hs, along, poleField,
    photon_eq hp hs, ← ofReal_pow, ← ofReal_pow, ← ofReal_mul, ← ofReal_add,
    ← ofReal_div, ofReal_re, vpPhotonT]
  simp only [one_pow, mul_one]
  ring

theorem poleCurve (hp : Regulated P) (hT : opening P ≤ T) :
    Curve (budget (opening P/8) (poleBudget P)) (normalize P (radial P (signal P T))) := by
  have h₀ := opening_pos hp
  have h : Disks (opening P/8) (poleBudget P) (poleField P T) :=
    ⟨by positivity, by unfold poleBudget; positivity, fun _ hs _ hz =>
      ⟨poleField_analytic hp hT hs hz, poleField_bound hp hT hs hz⟩⟩
  exact curve_congr h.curve (poleField_axis hp T)

def poleCap (P : Params) := photonK P.mγ P.Λ / (opening P * P.m ^ 2)

theorem poleEnvelope (hp : Regulated P) (hT : opening P ≤ T) :
    Envelope (radial P (signal P T)) (poleCap P) := by
  have h₀ := opening_pos hp
  have ht := h₀.trans_le hT
  have hm := hp.hm
  refine ⟨div_nonneg (photonK_nonneg _ _) (by positivity), ?_, fun x hx => ?_⟩
  · unfold radial signal simple photonD
    fun_prop
  rw [radial_signal hp T hx, Balance.single, Real.norm_of_nonneg
    (vpPhotonT_nonneg hp.hγ hp.hΛ ht hp.hm hx)]
  refine (vpPhotonT_le hp.hγ hp.hΛ ht hp.hm hx).trans ?_
  unfold poleCap
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (photonK_nonneg _ _)
    (by positivity) (mul_le_mul_of_nonneg_right hT (sq_nonneg _))) (by positivity)

theorem pole_point (hp : Regulated P) {U : ℕ → ℝ} (hT : 0 < T)
    (hl : Tendsto U atTop (𝓝 T)) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun i => radial P (signal P (U i)) x) atTop (𝓝 (radial P (signal P T) x)) := by
  simp only [radial_signal hp _ hx, Balance.single, vpPhotonT]
  have hm := hp.hm
  exact (tendsto_const_nhds.div (tendsto_const_nhds.add (hl.mul_const (P.m ^ 2)))
    (by positivity)).mul_const _

/-- The quadratic reading at every pole at or above the local disk opening.
This includes a pole at either cutoff, by taking the limit from larger masses. -/
theorem quadratic_pole (hp : Physical P) (hT : opening P ≤ T) :
    host P (radial P (signal P T)) = Cubic.host P P.mγ P.Λ T := by
  let U (i : ℕ) := T + 1 / ((i : ℝ) + 1)
  have hU (i : ℕ) : T < U i := lt_add_of_pos_right _ (by positivity)
  have hl : Tendsto U atTop (𝓝 T) := by
    simpa [U] using (tendsto_const_nhds (x := T)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (t : ℝ) : ∀ᶠ i in atTop, t ≠ U i := by
    by_cases h : t = T
    · exact .of_forall fun i => h ▸ (hU i).ne
    filter_upwards [hl.eventually (eventually_ne_nhds (Ne.symm h))] with i hi
    exact hi.symm
  have ht := (opening_pos hp.toRegulated).trans_le hT
  have hc := host_tendsto hp (poleCurve hp.toRegulated hT)
    (.of_forall fun i => poleCurve hp.toRegulated (hT.trans (hU i).le))
    (show Varies (poleCap P) atTop (fun i => radial P (signal P (U i)))
      (radial P (signal P T)) from
      ⟨.of_forall fun i => poleEnvelope hp.toRegulated (hT.trans (hU i).le),
        pole_point hp.toRegulated ht hl⟩)
  refine tendsto_nhds_unique hc
    (((Cubic.host_continuous hp.hm hp.hγ hp.hL ht).tendsto.comp hl).congr' ?_)
  filter_upwards [hn (lo P ^ 2), hn (hi P ^ 2)] with i ha hb
  exact ((SpectralLift.read_radial hp (signal P (U i))).symm.trans
    (formula_pole hp (ht.trans (hU i)) ha hb)).symm

end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

end

end
