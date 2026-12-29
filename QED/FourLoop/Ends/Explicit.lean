/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.Monotone
public import QED.FourLoop.Ends.Shift
public import QED.FourLoop.GroupV.EndLimits
public import QED.DimReg.GaussCert.FastLabel

/-!
# An explicit bound of a label that converges on the mass shell

* `le_of_shift`: **`0 ≤ F t ≤ B` for all `t ≥ 0`**, where `B` is the bound of a certificate on the
  mass shell, for the same family or for a family with shifted loop momenta.
-/

@[expose] public section

open Filter Topology Set QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.SetThree.Num (toFour toFour_dims)

namespace QED.FourLoop.Ends

/-- A power series with a bound is at most the bound. -/
theorem abs_le_of_serLe {r M h : ℝ} {F : ℝ → ℝ} (hF : SerLe r F M) (hh : |h| ≤ r) : |F h| ≤ M := by
  obtain ⟨f, h1, h2⟩ := hF
  have h3 := h2 h hh
  refine le_of_tendsto h3.abs (Eventually.of_forall fun s => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (h1 s))
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh i) (abs_nonneg _)

/-- **The bound of a certificate on the mass shell** holds for all `t ≥ 0`. The certificate `c` may
belong to a second family, whose lines are those of the label after the shift `s` of the loop
momenta. -/
theorem le_of_shift {L : ℕ} {secs secs' : List Sec} {k k' K : ℕ} {D D' : ℤ} {R κ : ℕ} {e : Lab}
    {s : List ℤ} {q Dd : ℕ} {c : FastLab Unit} (fam : Fam L secs k K D R κ)
    (hl : labOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ e = true) (he : e.b = none)
    (hs : (⟨L, -1, 0, secs'⟩ : Prob).Shell k' 0 D')
    (hN : ((⟨L, 0, -1, secs⟩ : Prob).sec k).N = ((⟨L, -1, 0, secs'⟩ : Prob).sec k').N)
    (hK' : ((⟨L, -1, 0, secs'⟩ : Prob).sec k').N + ((⟨L, -1, 0, secs'⟩ : Prob).sec k').M = K)
    (hk' : c.key / 16 ^ K = k') (hd : ∀ a < K, dgt κ a = dgt c.key a)
    (hm : moveOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) ((⟨L, -1, 0, secs'⟩ : Prob).sec k') L κ s = true)
    (hDd : 0 < Dd) (hq₀ : 0 < q) (hq : q ≤ 2 * Dd)
    (hc : plainF ⟨L, -1, 0, secs'⟩ K k' q Dd c = true) {F : ℝ → ℝ}
    (hF : ∀ t : ℝ, 0 ≤ t → IsLim ⟨L, 0, -1, secs⟩ K κ F t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ F t ∧ F t ≤ c.B := by
  obtain ⟨h1, h2⟩ := antitone_shell L secs k K D R κ e fam hl he F hF
  refine ⟨h2 t ht, (h1 (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht).trans ?_⟩
  obtain ⟨G, hG, hv⟩ := hs.serLe_packVal_plainF (by simp) hK' hDd hq hc (le_refl (1 : ℝ))
  rw [Real.one_rpow, mul_one] at hG
  have h3 := QED.FourLoop.GroupV.tendsto_fst_of_joint
    (f := fun d z => (⟨L, 0, -1, secs⟩ : Prob).packVal K d z κ)
    (sub_le_self 1 le_rfl) (hF 0 le_rfl)
  rw [sub_zero] at h3
  have h4 := packVal_shift L secs secs' k k' K D D' R κ c.key e s fam.shell hs fam.fine hN fam.hK
    hK' fam.hk hk' hd fam.rank hl he hm
  have h5 : (0 : ℝ) < 2 * q / Dd := by positivity
  have h6 : ∀ᶠ d : ℝ in toFour, |d - 4| ≤ 2 * q / Dd := by
    have h : Metric.ball (4 : ℝ) (2 * q / Dd) ∈ toFour :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ h5)
    filter_upwards [h] with d hd using (Metric.mem_ball.1 hd).le
  have h7 : ∀ᶠ d : ℝ in toFour,
      ‖(⟨L, 0, -1, secs⟩ : Prob).packVal K d 1 κ‖ ≤ c.B := by
    filter_upwards [h4, h6, toFour_dims, toFour_irr] with d hd1 hd2 hd3 hd4
    rw [hd1, hv d hd2 hd4 ((by norm_num : (0 : ℝ) < 4).trans hd3.1), Complex.norm_real]
    exact abs_le_of_serLe hG hd2
  have h8 := le_of_tendsto h3.norm h7
  rw [Complex.norm_real] at h8
  exact (le_abs_self _).trans h8

end QED.FourLoop.Ends

end
