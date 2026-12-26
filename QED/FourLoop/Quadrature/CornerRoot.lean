/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerPhysical
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit half-power moment for changing the spectral mass
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

theorem one_has : Has μ (fun _ => (1:ℝ)) 1 := by
  have h := log_power (k:=0) (j:=0) [1] (by decide) (by decide)
  simpa [ev,w,weighted,div_self Mpos.ne'] using h

theorem root_weight : Has μ (fun z => W z / √z) 6 := by
  have h := ((W_integral.mul 4).sub (one_has.mul 2))
  have hd : ∀ z ∈ J, HasDerivWithinAt (fun x : ℝ => x^2) (2*z) J z := by
    intro z _
    simpa using (hasDerivAt_pow 2 z).hasDerivWithinAt (s:=J)
  have hi : InjOn (fun x : ℝ => x^2) J := by
    intro x hx y hy h
    dsimp at h
    have t := congrArg Real.sqrt h
    rwa [Real.sqrt_sq hx.1.le,Real.sqrt_sq hy.1.le] at t
  have hs : (fun x : ℝ => x^2) '' J = J := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa only [sq] using prod_mem hx hx
    · intro hz
      exact ⟨√z,⟨Real.sqrt_pos.mpr hz.1,by nlinarith [Real.sq_sqrt hz.1.le,hz.2]⟩,
        Real.sq_sqrt hz.1.le⟩
  have hn : ∀ z ∈ J, |2*z| * (W (z^2)/√(z^2)) = 4*W z - 2*1 := by
    intro z hz
    have hp := hz.1
    rw [abs_of_pos (by positivity : 0 < 2*z),Real.sqrt_sq hp.le,W,log_pow,
      abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (↑(2:ℕ))),W]
    push_cast
    field_simp
    ring
  have hv := reparam (f:=fun z => W z / √z) hd hi hs hn h.1
  exact ⟨hv.1,hv.2.1.trans (h.2.trans (by norm_num))⟩

theorem piecewise {f g h : ℝ → ℝ} {x y : ℝ} (hg : Has μ g x) (hh : Has μ h y)
    (h₀ : ∀ t ∈ J, f (chart false t) / 2 = g t)
    (h₁ : ∀ t ∈ J, f (chart true t) / 2 = h t) : Has μ f (x+y) := by
  have t₀ := sameHalf false h₀ hg.1
  have t₁ := sameHalf true h₁ hh.1
  have u₀ : Has μ ((half false).indicator f) x := ⟨t₀.1,t₀.2.1.trans hg.2⟩
  have u₁ : Has μ ((half true).indicator f) y := ⟨t₁.1,t₁.2.1.trans hh.2⟩
  refine (u₀.add u₁).of_ae ?_ rfl
  filter_upwards [inside,avoid (1/2)] with z hz hn
  rcases lt_or_gt_of_ne hn with h'|h'
  · have ha : z ∈ half false := ⟨hz.1,h'⟩
    have hb : z ∉ half true := fun ht => h'.not_ge ht.1.le
    simp [ha,hb]
  · have ha : z ∉ half false := fun ht => h'.not_ge ht.2.le
    have hb : z ∈ half true := ⟨h',hz.2⟩
    simp [ha,hb]

end
end QFT.Corner
end
