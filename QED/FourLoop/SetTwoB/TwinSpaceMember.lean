/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceGrow
public import QED.FourLoop.SetTwoB.TwinSpaceFlat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Families of integrands with a pole at equal squares and a logarithm at infinity

An integrand `f s d`, with `d = t - s`, which has at most a simple pole at `d = 0` and an expansion
with one logarithm at infinity, has a finite part which is differentiable in `s`. If its derivative
is a combination of such integrands plus the derivative of a function of `d`, then the derivative of
the finite part is the combination of the finite parts plus two boundary values.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Forms
open Diag Pilot Large
open QED.ChainPilot.Twin.Space.Inner (Part Local Counter Family)
variable {s t d s₀ : ℝ} {f g f' g' N N' : ℝ → ℝ → ℝ} {A B : ℕ → ℝ → ℝ}

/-- `f'` is the derivative of `f` along the lines `t = s + d`, and both are continuous. -/
structure Glides (f f' : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) positive
  cont' : ContinuousOn (fun z : ℝ × ℝ => f' z.1 z.2) positive
  line : ∀ s d, 0 < s → 0 < d → HasDerivAt (fun s => f s (s + d)) (f' s (s + d)) s

namespace Glides

theorem add (hf : Glides f f') (hg : Glides g g') :
    Glides (fun s t => f s t + g s t) (fun s t => f' s t + g' s t) :=
  ⟨hf.cont.add hg.cont, hf.cont'.add hg.cont', fun s d hs hd =>
    (hf.line s d hs hd).fun_add (hg.line s d hs hd)⟩

theorem mul (hf : Glides f f') (hg : Glides g g') :
    Glides (fun s t => f s t * g s t) (fun s t => f' s t * g s t + f s t * g' s t) :=
  ⟨hf.cont.mul hg.cont, (hf.cont'.mul hg.cont).add (hf.cont.mul hg.cont'), fun s d hs hd =>
    (hf.line s d hs hd).fun_mul (hg.line s d hs hd)⟩

/-- A function of `t` alone. -/
theorem second {r r' : ℝ → ℝ} (hr : ∀ t, 0 < t → HasDerivAt r (r' t) t)
    (hr' : ContinuousOn r' (Ioi 0)) : Glides (fun _ t => r t) fun _ t => r' t :=
  ⟨ContinuousOn.comp (g := r) (t := Ioi 0) (fun t ht => (hr t ht).continuousAt.continuousWithinAt)
    continuousOn_snd fun _ hz => hz.2, hr'.comp continuousOn_snd fun _ hz => hz.2,
    fun s d hs hd => (hr (s + d) (by positivity)).comp_add_const s d⟩

/-- The value at `t = s` is differentiable. -/
theorem diagonal (h : Glides f f') (hs : 0 < s) : HasDerivAt (fun s => f s s) (f' s s) s :=
  hasDerivAt_of_tendstoLocallyUniformlyOn (l := 𝓝[>] (0 : ℝ)) (g' := fun s => f' s s)
    (f' := fun d s => f' s (s + d)) (f := fun d s => f s (s + d)) isOpen_Ioi
    (line_limit h.cont') (eventually_mem_nhdsWithin.mono fun d hd s hs => h.line s d hs hd)
    (fun _ hx => (line_limit h.cont).tendsto_at hx) hs

/-- Continuity in the coordinates `s`, `d`. -/
theorem shifted {F : ℝ → ℝ → ℝ} (h : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) positive) :
    ContinuousOn (fun z : ℝ × ℝ => F z.1 (z.1 + z.2)) (Ioi 0 ×ˢ Ioi 0) :=
  h.comp (f := fun z : ℝ × ℝ => (z.1, z.1 + z.2)) (by fun_prop) fun _ hz =>
    ⟨hz.1, add_pos (mem_Ioi.mp hz.1) (mem_Ioi.mp hz.2)⟩

end Glides

/-- Near `s₀` the functions `f s d` and `f' s d` are, up to an integrable bound, the derivatives of
the counterterms `ρ s * log d` at zero and `tailVal A B s d` at infinity. -/
def Tamed (s₀ : ℝ) (f f' : ℝ → ℝ → ℝ) (ρ ρ' : ℝ → ℝ) (A B : ℕ → ℝ → ℝ) : Prop :=
  ∃ U ∈ 𝓝 s₀, (∀ s ∈ U, 0 < s) ∧ ∃ (P Q : Counter U) (C : ℝ), P.val = (fun s d => ρ s * log d) ∧
    P.ds = (fun s d => ρ' s * log d) ∧ Q.val = tailVal A B ∧ Q.ds = tailDs A B ∧
      Family U f f' P Q fun d => C * weight d

/-- Integrands with a simple pole at `t = s`. -/
theorem tamed_pole (hs₀ : 0 < s₀) (h : Glides N N') (hN : Flat N) (hN' : Flat N')
    (hg : Grow s₀ (fun s t => N s t / (t - s)) A B) :
    Tamed s₀ (fun s d => N s (s + d) / d) (fun s d => N' s (s + d) / d) (fun s => N s s)
      (fun s => N' s s) A B := by
  have e (s d : ℝ) : s + d - s = d := add_sub_cancel_left s d
  have hc₁ : ContinuousOn (fun z : ℝ × ℝ => N z.1 (z.1 + z.2) / z.2) (Ioi 0 ×ˢ Ioi 0) :=
    (Glides.shifted h.cont).div continuousOn_snd fun z hz => ne_of_gt hz.2
  have hc₂ : ContinuousOn (fun z : ℝ × ℝ => N' z.1 (z.1 + z.2) / z.2) (Ioi 0 ×ˢ Ioi 0) :=
    (Glides.shifted h.cont').div continuousOn_snd fun z hz => ne_of_gt hz.2
  have hd (s d : ℝ) (hs : 0 < s) (hd : 0 < d) :
      HasDerivAt (fun s => N s (s + d) / d) (N' s (s + d) / d) s := (h.line s d hs hd).div_const d
  obtain ⟨V, hVo, hsV, hV, dA, dB, C, hC, hfar⟩ := hg.far (f' := fun s d => N' s (s + d) / d)
    (by simpa only [e] using hd) (by simpa only [e] using hc₁) hc₂
  obtain ⟨V₁, hV₁, C₁, hC₁, n₁⟩ := hN.near s₀ hs₀
  obtain ⟨V₂, hV₂, C₂, hC₂, n₂⟩ := hN'.near s₀ hs₀
  let U := V ∩ (V₁ ∩ V₂)
  have hU : U ∈ 𝓝 s₀ := inter_mem (hVo.mem_nhds hsV) (inter_mem hV₁ hV₂)
  have hU₀ : ∀ s ∈ U, 0 < s := fun s hs => hV s hs.1
  let P : Counter U := Counter.pole (fun s => N s s) (fun s => N' s s)
    fun s hs => h.diagonal (hU₀ s hs)
  obtain ⟨Q, q₁, q₂, q₃, q₄⟩ := exists_counter hU₀ (fun s hs => dA s hs.1) fun s hs => dB s hs.1
  have near {F : ℝ → ℝ → ℝ} {D s d : ℝ} (hD : 0 ≤ D) (h : ∀ d, 0 < d → d ≤ 1 →
      |F s (s + d) - F s s| ≤ D * d) (hd : 0 < d) (h₁ : d ≤ 1) :
      |F s (s + d) / d - F s s * d⁻¹| ≤ D * (4 * weight d) := by
    rw [← div_eq_mul_inv, ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    refine (h d hd h₁).trans (mul_le_mul_of_nonneg_right ?_ hd.le)
    exact le_mul_of_one_le_right hD (weight_near hd h₁)
  refine ⟨U, hU, hU₀, P, Q, C + 4 * C₁ + 4 * C₂, rfl, rfl, q₁, q₂, ?_⟩
  have up {x E d : ℝ} (hd : 0 < d) (h : |x| ≤ E * weight d) (hE : E ≤ C + 4 * C₁ + 4 * C₂) :
      |x| ≤ (C + 4 * C₁ + 4 * C₂) * weight d :=
    h.trans (mul_le_mul_of_nonneg_right hE (weight_pos hd.le).le)
  refine ⟨fun s hs => hc₁.comp (f := fun d => (s, d)) (by fun_prop) fun d hd => ⟨hU₀ s hs, hd⟩,
    fun s hs d => hd s d (hU₀ s hs), fun s hs d h₀ h₁ => ?_, fun s hs d h₁ => ?_,
    fun s hs d h₀ h₁ => ?_, fun s hs d h₁ => ?_, weight_integrable _⟩
  · exact up (E := 4 * C₁) h₀ ((near (F := N) hC₁ (n₁ s hs.2.1).2 h₀ h₁).trans_eq (by ring))
      (by linarith)
  · rw [q₃]
    have := (hfar s hs.1 d h₁).1
    rw [e] at this
    exact up (by linarith) this (by linarith)
  · exact up (E := 4 * C₂) h₀ ((near (F := N') hC₂ (n₂ s hs.2.2).2 h₀ h₁).trans_eq (by ring))
      (by linarith)
  · rw [q₄]
    exact up (by linarith) (hfar s hs.1 d h₁).2 (by linarith)

/-- Integrands which are continuous at `t = s`. -/
theorem tamed_smooth (hs₀ : 0 < s₀) (h : Glides N N') (hg : Grow s₀ N A B) :
    Tamed s₀ (fun s d => N s (s + d)) (fun s d => N' s (s + d)) (fun _ => 0) (fun _ => 0) A B := by
  have hc₁ := Glides.shifted h.cont
  have hc₂ := Glides.shifted h.cont'
  obtain ⟨V, hVo, hsV, hV, dA, dB, C, hC, hfar⟩ := hg.far (f' := fun s d => N' s (s + d))
    (h.line) hc₁ hc₂
  obtain ⟨C₁, hC₁, n₁⟩ := Flat.bounded h.cont hs₀
  obtain ⟨C₂, hC₂, n₂⟩ := Flat.bounded h.cont' hs₀
  let U := V ∩ Icc (s₀ / 2) (2 * s₀)
  have hU : U ∈ 𝓝 s₀ := inter_mem (hVo.mem_nhds hsV) (Flat.nhd hs₀)
  have hU₀ : ∀ s ∈ U, 0 < s := fun s hs => hV s hs.1
  obtain ⟨Q, q₁, q₂, q₃, q₄⟩ := exists_counter hU₀ (fun s hs => dA s hs.1) fun s hs => dB s hs.1
  refine ⟨U, hU, hU₀, Counter.zero U, Q, C + 4 * C₁ + 4 * C₂, ?_, ?_, q₁, q₂, ?_⟩
  · funext s d; exact (zero_mul _).symm
  · funext s d; exact (zero_mul _).symm
  have up {x E d : ℝ} (hd : 0 < d) (h : |x| ≤ E * weight d) (hE : E ≤ C + 4 * C₁ + 4 * C₂) :
      |x| ≤ (C + 4 * C₁ + 4 * C₂) * weight d :=
    h.trans (mul_le_mul_of_nonneg_right hE (weight_pos hd.le).le)
  have near {x D d : ℝ} (hD : 0 ≤ D) (h : |x| ≤ D) (hd : 0 < d) (h₁ : d ≤ 1) :
      |x - 0| ≤ 4 * D * weight d := by
    rw [sub_zero]
    exact h.trans ((le_mul_of_one_le_right hD (weight_near hd h₁)).trans_eq (by ring))
  have mem {s d : ℝ} (hs : s ∈ U) (h₀ : 0 < d) (h₁ : d ≤ 1) :
      s + d ∈ Icc (s₀ / 2) (2 * s₀ + 1) := ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  refine ⟨fun s hs => hc₁.comp (f := fun d => (s, d)) (by fun_prop) fun d hd => ⟨hU₀ s hs, hd⟩,
    fun s hs d => h.line s d (hU₀ s hs), fun s hs d h₀ h₁ => ?_, fun s hs d h₁ => ?_,
    fun s hs d h₀ h₁ => ?_, fun s hs d h₁ => ?_, weight_integrable _⟩
  · exact up h₀ (near hC₁ (n₁ s hs.2 _ (mem hs h₀ h₁)) h₀ h₁) (by linarith)
  · rw [q₃]
    exact up (by linarith) (hfar s hs.1 d h₁).1 (by linarith)
  · exact up h₀ (near hC₂ (n₂ s hs.2 _ (mem hs h₀ h₁)) h₀ h₁) (by linarith)
  · rw [q₄]
    exact up (by linarith) (hfar s hs.1 d h₁).2 (by linarith)

variable {ρ ρ' : ℝ → ℝ}

/-- The finite part exists for all `s` near `s₀`. -/
theorem Tamed.exists_part (h : Tamed s₀ f f' ρ ρ' A B) :
    ∀ᶠ s in 𝓝 s₀, ∃ I, Part (f s) (fun d => ρ s * log d) (tailVal A B s) I := by
  obtain ⟨U, hU, hU₀, P, Q, C, p, -, q, -, fam⟩ := h
  filter_upwards [hU] with s hs
  exact ⟨_, by simpa only [p, q] using fam.exists_part hs⟩

theorem Tamed.isLocal (h : Tamed s₀ f f' ρ ρ' A B) : Local (f s₀) := by
  obtain ⟨U, hU, hU₀, P, Q, C, -, -, -, -, fam⟩ := h
  exact fam.isLocal (mem_of_mem_nhds hU)

/-- Another integrand with the same values. -/
theorem Tamed.transfer (h : Tamed s₀ f f' ρ ρ' A B)
    (hg : ∀ s d, 0 < s → 0 < d → g s d = f s d)
    (hg' : ∀ s d, 0 < s → 0 < d → HasDerivAt (fun s => g s d) (g' s d) s) :
    Tamed s₀ g g' ρ ρ' A B := by
  obtain ⟨U, hU, hU₀, P, Q, C, p, p', q, q', fam⟩ := h
  have e (s : ℝ) (hs : s ∈ U) (d : ℝ) (hd : 0 < d) : g' s d = f' s d :=
    (hg' s d (hU₀ s hs) hd).unique ((fam.deriv s hs d hd).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds (hU₀ s hs)] with x hx using hg x d hx hd))
  refine ⟨U, hU, hU₀, P, Q, C, p, p', q, q', ⟨fun s hs => (fam.cont s hs).congr fun d hd =>
    hg s d (hU₀ s hs) hd, fun s hs d hd => hg' s d (hU₀ s hs) hd, fun s hs d h₀ h₁ => ?_,
    fun s hs d h₁ => ?_, fun s hs d h₀ h₁ => ?_, fun s hs d h₁ => ?_, fam.bound⟩⟩
  · rw [hg s d (hU₀ s hs) h₀]; exact fam.near s hs d h₀ h₁
  · rw [hg s d (hU₀ s hs) (by linarith)]; exact fam.far s hs d h₁
  · rw [e s hs d h₀]; exact fam.near' s hs d h₀ h₁
  · rw [e s hs d (by linarith)]; exact fam.far' s hs d h₁

/-- **The derivative of a finite part.** At `s₀` let the derivative of the integrand `f k` in `s` be
the sum of `c j * f j` and of the derivative of `g` in `d`. Then the derivative of the finite part
`F k` is the sum of `c j * F j` plus the boundary values of `g` and of the counterterms. -/
theorem Tamed.deriv {ι : Type*} [Fintype ι] {f f' : ι → ℝ → ℝ → ℝ} {ρ ρ' : ι → ℝ → ℝ}
    {A B : ι → ℕ → ℝ → ℝ} (h : ∀ j, Tamed s₀ (f j) (f' j) (ρ j) (ρ' j) (A j) (B j))
    {F : ι → ℝ → ℝ} (hF : ∀ j, ∀ᶠ s in 𝓝 s₀,
      Part (f j s) (fun d => ρ j s * log d) (tailVal (A j) (B j) s) (F j s))
    (k : ι) {c : ι → ℝ} {g : ℝ → ℝ} {g₀ g₁ : ℝ}
    (hg : ∀ d, 0 < d → HasDerivAt g (f' k s₀ d - ∑ j, c j * f j s₀ d) d)
    (h₀ : Tendsto (fun d => g d - ρ' k s₀ * log d + ∑ j, c j * (ρ j s₀ * log d))
      (𝓝[>] 0) (𝓝 g₀))
    (h₁ : Tendsto (fun d => g d - tailDs (A k) (B k) s₀ d +
      ∑ j, c j * tailVal (A j) (B j) s₀ d) atTop (𝓝 g₁)) :
    HasDerivAt (F k) (∑ j, c j * F j s₀ + g₁ - g₀) s₀ := by
  obtain ⟨U, hU, hU₀, P, Q, C, p, p', q, q', fam⟩ := h k
  have key := fam.deriv_split hU (fun s hs => fam.exists_part hs) (φ := fun j => f j s₀)
    (ζ := fun j d => ρ j s₀ * log d) (κ := fun j => tailVal (A j) (B j) s₀) (c := c)
    (I := fun j => F j s₀) (g := g) (g₀ := g₀) (g₁ := g₁) (fun j => (h j).isLocal)
    (fun j => (hF j).self_of_nhds) hg (by simpa only [p'] using h₀) (by simpa only [q'] using h₁)
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [hU, hF k] with s hs hk
  exact hk.unique (by simpa only [p, q] using fam.exists_part hs)

end Forms
end
end QED.ChainPilot.Twin.Space
end
