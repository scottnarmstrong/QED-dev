/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceStart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The start values at `s = 4/3`: three pieces of a finite part

A finite part of an integral over the half line is the sum of a convergent integral near zero, an
integral over a compact interval, and a convergent integral near infinity, with the values of the
counterterms at the two cut points. For the forty forms the two outer integrals are written in the
variables `t = s + b x` and `t = T / x` with `0 < x ≤ 1`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Start
noncomputable section
open Tele (form)
open Space.Inner (Part Local part_of)

local notation "𝕀" => Set.Ioc (0 : ℝ) 1

/-- **The three pieces of a finite part**, for any two cut points. -/
theorem part_pieces {f p q m n : ℝ → ℝ} {I b B : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hp : ∀ d, 0 < d → HasDerivAt p (m d) d) (hq : ∀ d, 0 < d → HasDerivAt q (n d) d)
    (hm : ContinuousOn m (Ioi 0)) (hn : ContinuousOn n (Ioi 0))
    (h₀ : IntegrableOn (fun d => f d - m d) (Ioc 0 1))
    (h₁ : IntegrableOn (fun d => f d - n d) (Ioi 1)) (hI : Part f p q I) :
    IntegrableOn (fun d => f d - m d) (Ioc 0 b) ∧ IntegrableOn (fun d => f d - n d) (Ioi B) ∧
      I = ((∫ d in Ioc 0 b, (f d - m d)) + p b) + (∫ d in b..B, f d) +
        ((∫ d in Ioi B, (f d - n d)) - q B) := by
  obtain ⟨hf, hp'⟩ := part_of hp hq hm hn h₀ h₁
  have lm := Space.Inner.Local.of_continuousOn hm
  have ln := Space.Inner.Local.of_continuousOn hn
  have gm (a c : ℝ) (ha : 0 < a) (hc : 0 < c) := (hf a c ha hc).sub (lm a c ha hc)
  have gn (a c : ℝ) (ha : 0 < a) (hc : 0 < c) := (hf a c ha hc).sub (ln a c ha hc)
  have ftc {F F' : ℝ → ℝ} (hF : ∀ d, 0 < d → HasDerivAt F (F' d) d) (hl : Local F') {a c : ℝ}
      (ha : 0 < a) (hc : 0 < c) : ∫ d in a..c, F' d = F c - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hF x ((lt_min ha hc).trans_le hx.1)) (hl a c ha hc)
  have j₁ : IntervalIntegrable (fun d => f d - m d) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h₀
  have jb : IntervalIntegrable (fun d => f d - m d) volume 0 b := j₁.trans (gm 1 b one_pos hb)
  have kb := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp jb
  have kB : IntegrableOn (fun d => f d - n d) (Ioi B) := by
    rcases le_total 1 B with h | h
    · exact h₁.mono_set (Ioi_subset_Ioi h)
    · rw [← Ioc_union_Ioi_eq_Ioi h]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp (gn B 1 hB one_pos)).union h₁
  refine ⟨kb, kB, ?_⟩
  have e₀ := intervalIntegral.integral_add_adjacent_intervals jb (gm b 1 hb one_pos)
  have e₁ := intervalIntegral.integral_interval_add_Ioi h₁ kB
  rw [intervalIntegral.integral_sub (hf b 1 hb one_pos) (lm b 1 hb one_pos), ftc hp lm hb one_pos,
    intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le zero_le_one] at e₀
  rw [intervalIntegral.integral_sub (hf 1 B one_pos hB) (ln 1 B one_pos hB),
    ftc hq ln one_pos hB] at e₁
  have e₂ := intervalIntegral.integral_add_adjacent_intervals (hf b 1 hb one_pos)
    (hf 1 B one_pos hB)
  rw [hI.unique hp', ← e₂, ← e₁, ← e₀]
  ring

/-- The interval `(0, b]` in the variable `d = b x`. -/
theorem near_change {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (h : IntegrableOn g (Ioc 0 b)) :
    IntegrableOn (fun x => b * g (b * x)) 𝕀 ∧
      ∫ x in 𝕀, b * g (b * x) = ∫ d in Ioc 0 b, g d := by
  have him : (fun x : ℝ => b * x) '' 𝕀 = Ioc 0 b := by
    ext d
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mul_pos hb hx.1, mul_le_of_le_one_right hb.le hx.2⟩
    · intro hd
      exact ⟨d / b, ⟨div_pos hd.1 hb, (div_le_one hb).mpr hd.2⟩, by simp only; field_simp⟩
  have hd (x : ℝ) (_ : x ∈ 𝕀) : HasDerivWithinAt (fun x : ℝ => b * x) b 𝕀 x :=
    ((hasDerivAt_id' x).const_mul b).hasDerivWithinAt.congr_deriv (mul_one b)
  have hi : InjOn (fun x : ℝ => b * x) 𝕀 := fun x _ y _ h => mul_left_cancel₀ hb.ne' h
  have k₁ := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hd hi g).mp
    (by rwa [him])
  have k₂ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd hi g
  rw [him] at k₂
  simp only [abs_of_pos hb, smul_eq_mul] at k₁ k₂
  exact ⟨k₁, k₂.symm⟩

/-- The half line beyond `T - a` in the variable `d = T / x - a`. -/
theorem far_change {g : ℝ → ℝ} {a T : ℝ} (hT : 0 < T) (h : IntegrableOn g (Ioi (T - a))) :
    IntegrableOn (fun x => T / x ^ 2 * g (T / x - a)) 𝕀 ∧
      ∫ x in 𝕀, T / x ^ 2 * g (T / x - a) = ∫ d in Ioi (T - a), g d := by
  have him : (fun x : ℝ => T / x - a) '' 𝕀 = Ici (T - a) := by
    ext d
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : T ≤ T / x := (le_div_iff₀ hx.1).mpr (mul_le_of_le_one_right hT.le hx.2)
      exact sub_le_sub_right this a
    · intro hd
      have h₁ : T ≤ d + a := by linarith [mem_Ici.mp hd]
      have h₂ : 0 < d + a := hT.trans_le h₁
      refine ⟨T / (d + a), ⟨div_pos hT h₂, (div_le_one h₂).mpr h₁⟩, ?_⟩
      simp only
      field_simp
      ring
  have hd (x : ℝ) (hx : x ∈ 𝕀) :
      HasDerivWithinAt (fun x : ℝ => T / x - a) (-T / x ^ 2) 𝕀 x := by
    refine (((hasDerivAt_const x T).fun_div (hasDerivAt_id' x) hx.1.ne').sub_const
      a).hasDerivWithinAt.congr_deriv ?_
    ring
  have hi : InjOn (fun x : ℝ => T / x - a) 𝕀 := fun x hx y hy h => by
    have h₁ : T / x = T / y := sub_left_injective h
    rw [div_eq_div_iff hx.1.ne' hy.1.ne'] at h₁
    exact (mul_left_cancel₀ hT.ne' h₁).symm
  have k₁ := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hd hi g).mp
    (by rw [him]; exact h.congr_set_ae Ioi_ae_eq_Ici.symm)
  have k₂ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd hi g
  rw [him, integral_Ici_eq_integral_Ioi] at k₂
  have e (x : ℝ) : |-T / x ^ 2| = T / x ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos hT, abs_of_nonneg (sq_nonneg x)]
  simp only [e, smul_eq_mul] at k₁ k₂
  exact ⟨k₁, k₂.symm⟩

/-- **The finite part as a sum of three integrals.** Both end integrals converge absolutely. -/
theorem part_split_ends {b T : ℝ} (hb : 0 < b) (hT : base + b < T) (k : Fin 40) :
    IntegrableOn (nearRest b k) 𝕀 ∧ IntegrableOn (farRest T k) 𝕀 ∧
      Sys.part k base = ((∫ x in 𝕀, nearRest b k x) + Forms.residue k base * log b) +
        (∫ t in (base + b)..T, form k base t) + ((∫ x in 𝕀, farRest T k x) - tailAt T k) := by
  have hs := base_pos
  have hT₀ : 0 < T := by linarith
  have hB : 0 < T - base := by linarith
  obtain ⟨U, hU, hU₀, P, Q, C, p₁, -, q₁, -, fam⟩ := Forms.form_tamed base_pos k
  have hs₀ := mem_of_mem_nhds hU
  have hl : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hr : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  set f : ℝ → ℝ := fun d => form k base (base + d) with hf
  -- the derivatives of the counterterms
  have p₂ (d : ℝ) (hd : 0 < d) : P.dd base d = Forms.residue k base * d⁻¹ :=
    (P.val_d base hs₀ d hd).unique (by
      rw [p₁]; exact (hasDerivAt_log hd.ne').const_mul _)
  have hA (n : ℕ) : DifferentiableAt ℝ (fun _ : ℝ => Forms.headA k n base) base :=
    differentiableAt_const _
  have hq' (d : ℝ) (hd : 0 < d) : HasDerivAt (Large.tailVal (Forms.headA k) (Forms.headB k) base)
      (Large.tailDd (Forms.headA k) (Forms.headB k) base d) d := by
    have ht : base + d ≠ 0 := by positivity
    have h₁ : HasDerivAt (fun d => base + d) 1 d := (hasDerivAt_id' d).const_add base
    have h₂ := h₁.log ht
    refine ((((h₁.const_mul (Forms.headA k 0 base)).fun_add (h₂.const_mul
      (Forms.headA k 1 base))).fun_add (((h₁.fun_mul h₂).fun_sub h₁).const_mul
        (Forms.headB k 0 base))).fun_add (((h₂.fun_pow 2).div_const 2).const_mul
          (Forms.headB k 1 base))).congr_deriv ?_
    rw [Large.tailDd]
    field_simp
    ring
  have q₂ (d : ℝ) (hd : 0 < d) :
      Q.dd base d = Large.tailDd (Forms.headA k) (Forms.headB k) base d :=
    (Q.val_d base hs₀ d hd).unique (by rw [q₁]; exact hq' d hd)
  have i₀ : IntegrableOn (fun d => f d - P.dd base d) (Ioc 0 1) :=
    Integrable.mono' (fam.bound.mono_set hl)
      ((((fam.cont base hs₀).sub (P.dd_cont base hs₀)).mono hl).aestronglyMeasurable
        measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (.of_forall fun d hd => fam.near base hs₀ d hd.1 hd.2))
  have i₁ : IntegrableOn (fun d => f d - Q.dd base d) (Ioi 1) :=
    Integrable.mono' (fam.bound.mono_set hr)
      ((((fam.cont base hs₀).sub (Q.dd_cont base hs₀)).mono hr).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun d hd => fam.far base hs₀ d hd))
  have hI : Part f (P.val base) (Q.val base) (Sys.part k base) := by
    rw [p₁, q₁]; exact Sys.part_finite k base base_pos
  obtain ⟨n₁, n₂, e⟩ := part_pieces hb hB (P.val_d base hs₀) (Q.val_d base hs₀)
    (P.dd_cont base hs₀) (Q.dd_cont base hs₀) i₀ i₁ hI
  obtain ⟨m₁, m₂⟩ := near_change hb n₁
  obtain ⟨m₃, m₄⟩ := far_change (a := base) hT₀ n₂
  have w₁ : ∀ x ∈ 𝕀, b * (f (b * x) - P.dd base (b * x)) = nearRest b k x := fun x hx => by
    rw [p₂ _ (mul_pos hb hx.1), nearRest, hf]
    have := hx.1.ne'
    have := hb.ne'
    simp only
    field_simp
  have w₂ : ∀ x ∈ 𝕀, T / x ^ 2 * (f (T / x - base) - Q.dd base (T / x - base)) =
      farRest T k x := fun x hx => by
    have : T ≤ T / x := (le_div_iff₀ hx.1).mpr (mul_le_of_le_one_right hT₀.le hx.2)
    rw [q₂ _ (by linarith), farRest, hf, Large.tailDd]
    simp only [add_sub_cancel, mul_one]
    rfl
  refine ⟨m₁.congr_fun w₁ measurableSet_Ioc, m₃.congr_fun w₂ measurableSet_Ioc, ?_⟩
  rw [e, ← m₂, ← m₄, setIntegral_congr_fun measurableSet_Ioc w₁,
    setIntegral_congr_fun measurableSet_Ioc w₂]
  have e₁ : ∫ d in b..(T - base), f d = ∫ t in (base + b)..T, form k base t := by
    rw [hf, intervalIntegral.integral_comp_add_left (fun t => form k base t) base, add_sub_cancel]
  have e₂ : Q.val base (T - base) = tailAt T k := by
    rw [q₁, Large.tailVal, add_sub_cancel]; rfl
  rw [e₁, e₂, p₁]

end
end QED.ChainPilot.Twin.Space.Start
end
