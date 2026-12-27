/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CtRed.Total
public import QED.FourLoop.SetThree.Num.Labelled
public import QED.FourLoop.SetThree.Num.SectorSlope

/-!
# The counterterms by master integrals near `d = 4`

The combination `ctComb` of the labels of the counterterms equals the combination `ctRed` of
fourteen labels, exactly for all irrational `d > 0` and all `T > 0` outside the zeros of the
denominators (`val_ctComb_eq`). In the limit `d → 4` the only points `T > 0` which are excluded are
`T = 2` and `T = 4` (`eventually_gen`, `near_ctComb`). There is no remainder.
`tendsto_ctVal_of_ne` states the same in the form of the bare parts of the families.
-/

@[expose] public section

open Filter Topology
open QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.CtRed

/-- The product of the values of polynomials, for real numbers. -/
noncomputable def facR (x y : ℝ) (F : List PolyXY) : ℝ := (F.map fun f => evL f x y).prod

theorem facR_ofReal (F : List PolyXY) (x y : ℝ) :
    ((facR x y F : ℝ) : ℂ) = facs (x : ℂ) (y : ℂ) F := by
  induction F with
  | nil => simp [facR]
  | cons f F ih =>
    rw [facs_cons, ← ih, evL_ofReal, ← Complex.ofReal_mul]
    rfl

/-- **The fourteen products with their coefficients in the counterterms.** -/
noncomputable def ctRed : Comb :=
  rTot.map fun u => (fun d T => evL u.2 d T / (64 * facR d T qTot), u.1)

theorem isFac_qTot : ∀ f ∈ qTot, IsFac f := by
  unfold qTot
  isFacs

theorem facR_ne_zero {d T : ℝ} (h : Gen d T) : facR d T qTot ≠ 0 := by
  have h1 := facs_ne_zero h isFac_qTot
  rw [← facR_ofReal] at h1
  exact_mod_cast h1

theorem ofReal_mul_sum {I : ℕ → ℂ} {d T c : ℝ} (R : CombL) :
    (cmb I (d : ℂ) (T : ℂ) R / (c : ℂ)).re = (R.map fun u => evL u.2 d T / c * (I u.1).re).sum := by
  induction R with
  | nil => simp [cmb]
  | cons u R ih =>
    rw [cmb_cons, add_div, Complex.add_re, ih, List.map_cons, List.sum_cons, evL_ofReal,
      mul_div_right_comm, ← Complex.ofReal_div, Complex.re_ofReal_mul]

/-- **The counterterms by master integrals**, exactly in `d` and `T`. -/
theorem ctVal_re {d T : ℝ} (h : Gen d T) : (ctVal d T).re = ctRed.val prob d T := by
  have h0 := facR_ne_zero h
  have h1 := ctVal_eq h
  rw [← facR_ofReal] at h1
  have h2 : ctVal d T = cmb (prob.value d T) (d : ℂ) (T : ℂ) rTot /
      ((64 * facR d T qTot : ℝ) : ℂ) := by
    have h3 : ((facR d T qTot : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
    rw [← h1]
    push_cast
    field_simp
  rw [h2, ofReal_mul_sum, Comb.val, ctRed, List.map_map]
  rfl

/-- **The labels of the counterterms by master integrals.** -/
theorem val_ctComb_eq {d T : ℝ} (h : Gen d T) : ctComb.val prob d T = ctRed.val prob d T := by
  rw [val_ctComb, ctVal_re h]

/-- The conditions hold for `d → 4` and `T → T₀`, if `T₀` is positive and not `2` or `4`. -/
theorem eventually_gen {l : Filter ℝ} {T₀ : ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    (ht₀ : 0 < T₀) (h0 : T₀ ≠ 2) (h1 : T₀ ≠ 4) :
    ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 T₀, Gen x.1 x.2 := by
  have e1 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 T₀, 0 < x.1 :=
    tendsto_fst.eventually (Filter.Eventually.filter_mono hl
      (lt_mem_nhds (by norm_num : (0 : ℝ) < 4)))
  have hc : Tendsto (fun x : ℝ × ℝ => (x.1 - 4) * (x.2 - 2)) (l ×ˢ 𝓝 T₀) (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ × ℝ => (x.1 - 4) * (x.2 - 2)) (𝓝 4 ×ˢ 𝓝 T₀)
        (𝓝 ((4 - 4) * (T₀ - 2))) :=
      (tendsto_fst.sub_const 4).mul (tendsto_snd.sub_const 2)
    rw [sub_self, zero_mul] at h2
    exact h2.mono_left (prod_mono hl le_rfl)
  filter_upwards [e1, tendsto_fst.eventually hi, tendsto_snd.eventually (lt_mem_nhds ht₀),
    tendsto_snd.eventually (isOpen_ne.mem_nhds h0), tendsto_snd.eventually (isOpen_ne.mem_nhds h1),
    hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))] with x a b c e f g
  exact ⟨a, b, c, e, f, g.ne⟩

/-- **The counterterms in master integrals for `d → 4`**, with the excluded points of `T₀`. The
difference is not only small but zero near the limit. -/
theorem tendsto_ctVal_of_ne {l : Filter ℝ} {T₀ : ℝ} (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < T₀) (h0 : T₀ ≠ 2) (h1 : T₀ ≠ 4) :
    Tendsto (fun x : ℝ × ℝ => ctVal x.1 x.2 -
      (rTot.map fun u => evL u.2 (x.1 : ℂ) (x.2 : ℂ) * prob.value x.1 x.2 u.1).sum /
        (64 * facs (x.1 : ℂ) (x.2 : ℂ) qTot)) (l ×ˢ 𝓝 T₀) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gen hl hi ht₀ h0 h1] with x hx
  have h2 := facs_ne_zero hx isFac_qTot
  have h3 : (rTot.map fun u => evL u.2 (x.1 : ℂ) (x.2 : ℂ) * prob.value x.1 x.2 u.1).sum =
      facs (x.1 : ℂ) (x.2 : ℂ) qTot * (64 * ctVal x.1 x.2) := (ctVal_eq hx).symm
  rw [h3]
  field_simp
  simp

/-- **The labels of the counterterms by master integrals**, in the form of the reduction data. -/
theorem near_ctComb {S : Finset ℝ} (h2 : (2 : ℝ) ∈ S) (h4 : (4 : ℝ) ∈ S) :
    Near S fun d T => ctComb.val prob d T = ctRed.val prob d T := fun _ h0 hS =>
  (eventually_gen (l := toFour) nhdsWithin_le_nhds (toFour_dims.mono fun _ h => irr_of_dims h) h0
    (fun h => hS (h ▸ h2)) fun h => hS (h ▸ h4)).mono fun _ h => val_ctComb_eq h

end QED.FourLoop.SetThree.Num.CtRed
