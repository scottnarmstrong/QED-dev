/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertExtra
public import QED.FourLoop.SetThree.Num.FinStep.Vertex

/-!
# The reduction of a bare density with higher orders of the denominator

The certificate of a bare density has its common denominator only up to some power of `d - 4`.
Terms of higher order can be added to it, if the bare density has a pole of order at most 3
(`bigO_den`). The bare density is a combination of labels with polynomial coefficients, the left
side of the certificate, and each of these labels has such a pole (`bigO_bare`). `pair_den` is the
conclusion for the reduction to the integrals `cols`.
-/

@[expose] public section

open Filter Topology Asymptotics
open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.FinStep

/-- A combination of labels with polynomial coefficients has a pole of order at most `p`, if each
of the labels has. -/
theorem target_isBigO {P : Prob} {k p : ℕ} {L : Filter (ℝ × ℝ)}
    (h9 : (P.sec k).N + (P.sec k).M = 9) {ck : ℕ → Bool}
    (hck : ∀ κ, ck κ = true → P.PoleAt L p κ) {tg : List (List ℤ × Poly3)} {ks : List ℕ}
    (ht : poleTgt ck k tg ks = true)
    (hd : (fun x : ℝ × ℝ => (x.1 : ℂ) - 4) =O[L] fun _ => (1 : ℂ))
    (hT : (fun x : ℝ × ℝ => (x.2 : ℂ)) =O[L] fun _ => (1 : ℂ)) :
    (fun x : ℝ × ℝ => (tg.map fun u => u.2.eval (x.2 : ℂ) ((x.1 : ℂ) - 4) 1 *
      secVal P x.1 x.2 k (vec 9 u.1)).sum) =O[L] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p := by
  refine isBigO_listSum _ _ fun u hu => ?_
  obtain ⟨κ, e, hκ, h⟩ := poleTgt_sound ht u hu
  rw [e]
  simpa using (eval_isBigO_one hT hd (isBigO_refl _ _) u.2).mul (secVal_isBigO h9 hκ (hck κ h))

/-- The order in `d - 4` of the real part of a function with a pole of order at most `p`. -/
theorem bigO_re {f : ℝ → ℝ → ℂ} {p : ℕ} (h : ∀ T₀ : ℝ, 0 < T₀ →
    (fun x : ℝ × ℝ => f x.1 x.2) =O[toFour ×ˢ 𝓝 T₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p) :
    BigO badSet (-(p : ℤ)) fun d T => (f d T).re := by
  intro T₀ h0 h1
  obtain ⟨C, hC⟩ := (h T₀ h0).bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, (toFour_dims.prod_mk (lt_mem_nhds h0))] with x h2 h3
  have h4 : (4 : ℝ) < x.1 := h3.1.1
  have h5 : ‖(((x.1 : ℂ) - 4)⁻¹) ^ p‖ = (x.1 - 4) ^ (-(p : ℤ)) := by
    rw [norm_pow, norm_inv, zpow_neg, zpow_natCast, inv_pow]
    congr 2
    rw [show (x.1 : ℂ) - 4 = ((x.1 - 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [← h5]
  exact (Complex.abs_re_le_norm _).trans h2

/-- **The pole of a bare density**, if it is the combination `tg` of labels which pass the check
`ck`. -/
theorem bigO_bare {f : ℝ → ℝ → ℂ} {k p : ℕ} (h9 : (prob.sec k).N + (prob.sec k).M = 9)
    {ck : ℕ → Bool} (hck : ∀ T₀ : ℝ, 0 < T₀ → ∀ κ, ck κ = true →
      prob.PoleAt (toFour ×ˢ 𝓝 T₀) p κ) {tg : List (List ℤ × Poly3)} {ks : List ℕ}
    (ht : poleTgt ck k tg ks = true) (hf : ∀ d T : ℝ, 0 < d → Irr d → 0 < T →
      f d T = (tg.map fun u => u.2.eval (T : ℂ) ((d : ℂ) - 4) 1 *
        secVal prob d T k (vec 9 u.1)).sum) :
    BigO badSet (-(p : ℤ)) fun d T => (f d T).re := by
  refine bigO_re fun T₀ h0 => ?_
  have h1 : Tendsto (fun x : ℝ × ℝ => (x.1 : ℂ) - 4) (toFour ×ˢ 𝓝 T₀) (𝓝 (4 - 4)) :=
    Tendsto.sub_const (((Complex.continuous_ofReal.tendsto 4).comp
      ((tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (toFour ×ˢ 𝓝 T₀) toFour).mono_right
        toFour_nhds)).trans (by rw [Complex.ofReal_ofNat])) 4
  have h2 : Tendsto (fun x : ℝ × ℝ => (x.2 : ℂ)) (toFour ×ˢ 𝓝 T₀) (𝓝 (T₀ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto T₀).comp tendsto_snd
  refine (target_isBigO h9 (hck T₀ h0) ht (h1.isBigO_one ℂ) (h2.isBigO_one ℂ)).congr' ?_
    (Eventually.of_forall fun _ => rfl)
  filter_upwards [tendsto_fst.eventually (toFour_nhds (lt_mem_nhds zero_lt_four)),
    tendsto_snd.eventually (lt_mem_nhds h0), tendsto_fst.eventually toFour_irr_real] with x h3 h4 h5
  exact (hf x.1 x.2 h3 h5 h4).symm

/-- The pole of the right side of a certificate, from the pole of the bare density. -/
theorem bigO_right {f g : ℝ → ℝ → ℝ} {p : ℕ} (hs : Small badSet fun d T => f d T - g d T)
    (hf : BigO badSet (-(p : ℤ)) f) : BigO badSet (-(p : ℤ)) g := by
  have h1 : BigO badSet 0 fun d T => f d T - g d T := fun T₀ h0 h1 =>
    ⟨1, ((hs T₀ h0 h1).abs.eventually_lt_const (by simp : |(0 : ℝ)| < 1)).mono fun x hx => by
      simpa using hx.le⟩
  exact (hf.sub (h1.le (by omega))).congr (Near.of_forall fun _ _ _ _ => by ring)

/-- **The reduction of a bare density to the integrals `cols`** from its certificate with the terms
`q'` of higher order in the denominator. -/
theorem pair_den {W D J K : ℕ} {E : List ℕ} {B : Box} {q q' : Poly3} {v k : ℕ}
    {ms : List (List ℤ × ℕ)} {r : PRow} {f : ℝ → ℝ → ℝ}
    (H : certOk lev W D J K E B (q ++ q') v 1 k ms 1 r = true) (hL : LevHolds)
    (hs : Small badSet fun d T => f d T - (rightComb B q 1 k ms).val prob d T)
    (hf : BigO badSet (-((3 : ℕ) : ℤ)) f) (hq : q.low v = [])
    (h0 : ∀ T : ℝ, 0 < T → T ∉ badSet → (q.high v).eval T 0 1 ≠ 0)
    (hq' : q'.low (1 + v + 3) = []) :
    BigO badSet 1 fun d T => (rightComb B q 1 k ms).val prob d T - colSum r d T := by
  obtain ⟨h1, h2, h3⟩ := bigO_den (w := 1) (p := 3) (f := (rightComb B q 1 k ms).val prob)
    (BigO.zero.congr (Near.of_forall fun _ _ _ _ => (sub_self _).symm)) (bigO_right hs hf) hq h0
    hq' (by norm_num)
  exact bigO_cert H h1 le_rfl hL h2 h3

/-- As `pair_den`, with the additional terms `ex` of the coefficients of some masters. -/
theorem pair_extra {W D J K : ℕ} {E : List ℕ} {B : Box} {q q' : Poly3} {v k : ℕ}
    {ms : List (List ℤ × ℕ)} {ex : List (ℕ × Poly3)} {r : PRow} {f : ℝ → ℝ → ℝ}
    (H : certOkX lev W D J K E B (q ++ q') v 1 k ms ex 1 r = true) (hL : LevHolds)
    (hs : Small badSet fun d T => f d T - (rightComb B q 1 k ms).val prob d T)
    (hf : BigO badSet (-((3 : ℕ) : ℤ)) f) (hq : q.low v = [])
    (h0 : ∀ T : ℝ, 0 < T → T ∉ badSet → (q.high v).eval T 0 1 ≠ 0)
    (hq' : q'.low (1 + v + 3) = []) (hx : ∀ u ∈ ex, u.2.low (1 + v + 3) = [])
    (hp : Poles prob (ex.map fun u => (u.1, 3))) :
    BigO badSet 1 fun d T => (rightComb B q 1 k ms).val prob d T - colSum r d T := by
  obtain ⟨h1, h2, h3⟩ := bigO_den (w := 1) (p := 3) (f := (rightComb B q 1 k ms).val prob)
    (BigO.zero.congr (Near.of_forall fun _ _ _ _ => (sub_self _).symm)) (bigO_right hs hf) hq h0
    hq' (by norm_num)
  exact bigO_certX H h1 le_rfl hL h2 h3 hx hp

end QED.FourLoop.SetThree.Num.FinStep

end
