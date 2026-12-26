/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.ResolveWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The signed square identity holds throughout the complex half-plane
-/

@[expose] public section
open Set MeasureTheory Filter Topology Complex QFT.Corner
namespace QFT.Fold.Extension
noncomputable section
variable {q : ℂ} {x A : ℝ} {f : ℝ → ℝ}

theorem from_real {F G : ℂ → ℂ} {S : Set ℂ} (hf : AnalyticOnNhd ℂ F S)
    (hg : AnalyticOnNhd ℂ G S) (hs : IsPreconnected S) (hz : (0:ℂ) ∈ S)
    (h : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), F t = G t) : EqOn F G S := by
  have ht : Tendsto ofReal (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [ofReal_zero] using
        (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact ofReal_ne_zero.mpr hx.ne'
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hs hz (ht.frequently h.frequently)

theorem folded (h : Suitable f A) (hq : q ∈ region) : two f q = one f q ^ 2 := by
  have hz : (0:ℂ) ∈ region := by simpa using real le_rfl
  refine from_real (G:=fun z => one f z ^ 2) (analytic_two h)
    (fun z hz => (analytic_one h z hz).pow 2) convex.isPreconnected hz ?_ hq
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [two_real,one_real,(square_formula h ht.le).2,ofReal_pow]

def response (q : ℂ) (x : ℝ) := (x:ℂ)^2 * frac q x
def sample (f : ℝ → ℝ) (q : ℂ) (u : ℝ × ℝ) := (weight f u:ℂ) * response q u.1

theorem spectral (h : Suitable f A) (hq : q ∈ region) :
    Integrable (sample f q) square ∧
      (∫ u, sample f q u ∂square) = one f q ^ 2 := by
  have he : sample f q = fun u => (doubled f u:ℂ) * frac q u.1 := by
    funext u
    rw [sample,doubled,response,ofReal_mul,ofReal_pow,mul_assoc]
  rw [he]
  exact ⟨estimate (double_meas h) measurable_fst (double_int h) (both.mono fun _ k => k.1) hq,
    folded h hq⟩
end
end QFT.Fold.Extension
end
