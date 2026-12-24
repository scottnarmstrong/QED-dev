/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetDil
public import QED.DimReg.FacetCone
import QED.DimReg.ThreeLoopFaceConv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Schwinger densities have values

Let `G = U + Φ`, where `U` and `Φ` are homogeneous of degrees `l` and `l + 1`. The rows of `G`
continue also the Schwinger density `∏ xᵢ ^ (nᵢ - 1) U ^ (-d/2) exp (-Φ/U)`.

* `Split.exists_hasVal`: for positive labels and irrational `d` it has a value;
* `Split.hasVal_lp`: if `s = (l + 1) d/2 - Σ n > 0`, the value of the Lee–Pomeransky integrand is
  `Γ(s)/Γ(d/2)` times this value;
* `Split.hasVal_schw`: hence the value is `Γ(d/2)/Γ(s) F.Jline n d 0`.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.LineCont

variable {N : ℕ}

/-- **The split `G = U + Φ` by degree.** All fields are finite checks. -/
structure FacetFamily.Split (F : FacetFamily N) where
  /-- The degree of `U`. -/
  l : ℕ
  /-- The first Symanzik polynomial. -/
  U : NPoly
  /-- The second Symanzik polynomial. -/
  Φ : NPoly
  perm : F.G.Perm (U ++ Φ)
  Lp_eq : F.Lp = l + 1
  ne_nil : U ≠ []
  degU : ∀ t ∈ U, ∑ i : Fin N, t.1.getD i 0 = l
  degΦ : ∀ t ∈ Φ, ∑ i : Fin N, t.1.getD i 0 = l + 1
  degRow : rowOf N (fun j => bif Nat.beq j N then (F.Lp : ℤ) else -1) ∈ F.U

namespace FacetFamily.Split

variable {F : FacetFamily N} (S : F.Split)

/-- The factor `U ^ (-d/2) exp (-Φ/U)`. -/
noncomputable def psi (d : ℝ) (x : Fin N → ℝ) : ℝ :=
  S.U.eval x ^ (-(d / 2)) * Real.exp (-(S.Φ.eval x / S.U.eval x))

/-- **The Schwinger density** `∏ xᵢ ^ (nᵢ - 1) U ^ (-d/2) exp (-Φ/U)`. -/
noncomputable def schw (n : Fin N → ℤ) (d : ℝ) (x : Fin N → ℝ) : ℂ :=
  (((∏ i, x i ^ (n i - 1)) * S.U.eval x ^ (-(d / 2)) *
    Real.exp (-(S.Φ.eval x / S.U.eval x)) : ℝ) : ℂ)

/-- The slack of the degree row, `L_p d/2 - Σ n`. -/
noncomputable def s (_ : F.Split) (n : Fin N → ℤ) (d : ℝ) : ℝ :=
  F.Lp * (d / 2) - ∑ i, (n i : ℝ)

theorem schw_eq (n : Fin N → ℤ) (d : ℝ) : S.schw n d = monFn n (S.psi d) := by
  funext x
  simp only [schw, monFn, psi, mul_assoc]

theorem mem_G_of_U {t : List ℕ × ℕ} (h : t ∈ S.U) : t ∈ F.G :=
  S.perm.mem_iff.2 (List.mem_append_left _ h)

theorem mem_G_of_Φ {t : List ℕ × ℕ} (h : t ∈ S.Φ) : t ∈ F.G :=
  S.perm.mem_iff.2 (List.mem_append_right _ h)

theorem eval_G (x : Fin N → ℝ) : F.g x = S.U.eval x + S.Φ.eval x := by
  simp only [FacetFamily.g, NPoly.eval, (S.perm.map _).sum_eq, List.map_append, List.sum_append]

theorem mono_pos (a : List ℕ) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) : 0 < mono a x :=
  Finset.prod_pos fun i _ => pow_pos (mem_orth.1 hx i) _

theorem U_pos {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) : 0 < S.U.eval x := by
  refine List.sum_pos _ (fun y hy => ?_) (by simpa using S.ne_nil)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  exact mul_pos (Nat.cast_pos.2 (F.coeff_pos t (S.mem_G_of_U ht))) (mono_pos t.1 hx)

theorem Φ_nonneg {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) : 0 ≤ S.Φ.eval x := by
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hy
  exact mul_nonneg (Nat.cast_nonneg _) (mono_pos t.1 hx).le

theorem continuousOn_psi (d : ℝ) : ContinuousOn (S.psi d) (orth (Fin N)) := by
  have hU := (ThreeLoop.continuous_npolyEval (N := N) S.U).continuousOn (s := orth (Fin N))
  have hΦ := (ThreeLoop.continuous_npolyEval (N := N) S.Φ).continuousOn (s := orth (Fin N))
  exact (hU.rpow_const fun x hx => Or.inl (S.U_pos hx).ne').mul
    (hΦ.div hU fun x hx => (S.U_pos hx).ne').neg.rexp

/-- The factor along a row. -/
theorem psi_rowPt (u : List ℤ) (d : ℝ) {t : ℝ} (ht : 0 < t) {x : Fin N → ℝ}
    (hx : x ∈ orth (Fin N)) :
    t ^ (-((u.getD N 0 : ℝ) * (d / 2))) * S.psi d (rowPt N u t x) =
      (t ^ u.getD N 0 * S.U.eval (rowPt N u t x)) ^ (-(d / 2)) *
        Real.exp (-(t ^ u.getD N 0 * S.Φ.eval (rowPt N u t x) /
          (t ^ u.getD N 0 * S.U.eval (rowPt N u t x)))) := by
  rw [Real.mul_rpow (zpow_pos ht _).le (S.U_pos (rowPt_mem ht hx)).le, ← Real.rpow_intCast,
    ← Real.rpow_mul ht.le, mul_neg, mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht _).ne', psi,
    mul_assoc]

/-! ### The row of all ones -/

/-- The row `(1, …, 1; -l)`. -/
def oneRow : List ℤ := rowOf N fun j => bif Nat.beq j N then -(S.l : ℤ) else 1

theorem oneRow_getD (i : Fin N) : S.oneRow.getD i 0 = 1 := by
  have h := getD_rowOf (N := N) (fun j => bif Nat.beq j N then -(S.l : ℤ) else 1) i.castSucc
  simpa [oneRow, Nat.beq_eq, i.2.ne] using h

theorem oneRow_getD_last : S.oneRow.getD N 0 = -(S.l : ℤ) := by
  have h := getD_rowOf (N := N) (fun j => bif Nat.beq j N then -(S.l : ℤ) else 1) (Fin.last N)
  simpa [oneRow] using h

theorem eval_oneRow (P : NPoly) (k : ℕ) (hP : ∀ t ∈ P, ∑ i : Fin N, t.1.getD i 0 = S.l + k)
    {t : ℝ} (ht : 0 < t) (x : Fin N → ℝ) :
    t ^ S.oneRow.getD N 0 * P.eval (rowPt N S.oneRow t x) = t ^ k * P.eval x := by
  simp only [NPoly.eval, ← List.sum_map_mul_left, mul_left_comm _ (_ : ℝ) (mono _ _),
    mono_rowPt S.oneRow ht]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  have h : rowNat N S.oneRow s.1 = k := by
    have h1 : (∑ i : Fin N, (s.1.getD i 0 : ℤ)) = S.l + k := by exact_mod_cast hP s hs
    simp only [rowNat, oneRow_getD, oneRow_getD_last, one_mul, h1]
    ring
  rw [h, zpow_natCast, mul_left_comm]

/-- The weight of Lemma S. -/
noncomputable def wt (s u : ℝ) : ℝ := u ^ (s - 1) * Real.exp (-u)

/-- The dilations with all weights one. -/
theorem wt_dil_schw (n : Fin N → ℤ) (d : ℝ) {t : ℝ} (ht : 0 < t) {x : Fin N → ℝ}
    (hx : x ∈ orth (Fin N)) :
    (wt (S.s n d) t : ℂ) * dil (fun i : Fin N => S.oneRow.getD i 0) t (monFn n (S.psi d)) x =
      (((∏ i, x i ^ (n i - 1)) * S.U.eval x ^ (-(d / 2)) * (t ^ (d / 2 - 1) *
        Real.exp (-((1 + S.Φ.eval x / S.U.eval x) * t))) : ℝ) : ℂ) := by
  have h1 := dil_monFn S.oneRow n d (S.psi d) ht x
  rw [S.psi_rowPt _ d ht hx, S.eval_oneRow S.U 0 S.degU ht, S.eval_oneRow S.Φ 1 S.degΦ ht] at h1
  have h2 : wt (S.s n d) t = Real.exp (-t) * t ^ (d / 2 - 1) * t ^ (-slackR S.oneRow n d) := by
    rw [mul_assoc, ← Real.rpow_add ht, wt, mul_comm]
    congr 2
    simp only [s, slackR, S.Lp_eq, oneRow_getD, oneRow_getD_last]
    push_cast
    simp only [one_mul]
    ring
  rw [h2, Complex.ofReal_mul, mul_assoc, h1, ← Complex.ofReal_mul, Complex.ofReal_inj]
  have h3 : Real.exp (-((1 + S.Φ.eval x / S.U.eval x) * t)) =
      Real.exp (-t) * Real.exp (-(t ^ 1 * S.Φ.eval x / (t ^ 0 * S.U.eval x))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h3, pow_zero, one_mul]
  ring

theorem integrable_wt {K b : ℝ} (hK : 0 < K) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (K - 1) * Real.exp (-(b * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := K - 1) (p := 1) (by linarith) one_pos hb
  simpa only [Real.rpow_one, neg_mul] using h

theorem one_add_pos {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    0 < 1 + S.Φ.eval x / S.U.eval x := by
  have := div_nonneg (S.Φ_nonneg hx) (S.U_pos hx).le
  linarith

theorem integrableOn_wt_dil (n : Fin N → ℤ) {d : ℝ} (hd : 0 < d) {x : Fin N → ℝ}
    (hx : x ∈ orth (Fin N)) : IntegrableOn (fun t => (wt (S.s n d) t : ℂ) *
      dil (fun i : Fin N => S.oneRow.getD i 0) t (monFn n (S.psi d)) x) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrable_wt (half_pos hd) (S.one_add_pos hx)).const_mul _).ofReal
    (fun _ ht => (S.wt_dil_schw n d ht hx).symm) measurableSet_Ioi

/-- The integral over the dilations gives the Lee–Pomeransky integrand. -/
theorem integral_wt_real (n : Fin N → ℤ) {d : ℝ} (hd : 0 < d) {x : Fin N → ℝ}
    (hx : x ∈ orth (Fin N)) :
    ∫ t in Ioi 0, (∏ i, x i ^ (n i - 1)) * S.U.eval x ^ (-(d / 2)) * (t ^ (d / 2 - 1) *
        Real.exp (-((1 + S.Φ.eval x / S.U.eval x) * t))) =
      Real.Gamma (d / 2) * ((∏ i, x i ^ (n i - 1)) * F.g x ^ (-(d / 2))) := by
  have hU := S.U_pos hx
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hd) (S.one_add_pos hx),
    S.eval_G, one_div, Real.inv_rpow (S.one_add_pos hx).le, ← Real.rpow_neg (S.one_add_pos hx).le,
    show S.U.eval x + S.Φ.eval x = S.U.eval x * (1 + S.Φ.eval x / S.U.eval x) by field_simp,
    Real.mul_rpow hU.le (S.one_add_pos hx).le]
  ring

/-! ### Lemma S -/

theorem integral_wt_dil (n : Fin N → ℤ) {d : ℝ} (hd : 0 < d) {x : Fin N → ℝ}
    (hx : x ∈ orth (Fin N)) :
    ∫ t in Ioi 0, (wt (S.s n d) t : ℂ) *
        dil (fun i : Fin N => S.oneRow.getD i 0) t (monFn n (S.psi d)) x =
      (Real.Gamma (d / 2) : ℂ) * lpIntegrand F.g (fun i => (n i : ℂ)) d x := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => S.wt_dil_schw n d ht hx,
    integral_complex_ofReal, S.integral_wt_real n hd hx, F.lpIntegrand_eq_monFn n d hx, monFn,
    Complex.ofReal_mul]

/-- **Lemma S**, for one label. -/
theorem hasVal_lp {n : Fin N → ℤ} {d : ℝ} (hd : 0 < d) (hs : 0 < S.s n d) {v : ℂ}
    (h : HasVal (S.schw n d) v) : HasVal (lpIntegrand F.g (fun i => (n i : ℂ)) d)
      (Real.Gamma (S.s n d) / Real.Gamma (d / 2) * v) := by
  rw [schw_eq] at h
  have h1 : IntegrableOn (wt (S.s n d)) (Ioi 0) :=
    (integrable_wt hs one_pos).congr_fun (fun t _ => by simp only [wt, one_mul]) measurableSet_Ioi
  have h2 := (hasVal_avg _ h1 (continuousOn_monFn n (S.continuousOn_psi d))
    (fun x hx => S.integrableOn_wt_dil n hd hx) h).congr fun x hx => S.integral_wt_dil n hd hx
  have h3 : ∫ u in Ioi 0, wt (S.s n d) u = Real.Gamma (S.s n d) := by
    rw [Real.Gamma_eq_integral hs]
    simp only [wt, mul_comm]
  have hΓ : (Real.Gamma (d / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (half_pos hd)).ne'
  rw [h3] at h2
  convert h2.const_mul (Real.Gamma (d / 2) : ℂ)⁻¹ using 1
  · funext x
    rw [inv_mul_cancel_left₀ hΓ]
  · ring

/-! ### Membership -/

/-- The base case: if the Lee–Pomeransky integral converges, so does the Schwinger integral. -/
theorem integrableOn_schw {n : Fin N → ℤ} {d : ℝ} (hd : 0 < d)
    (h : LPConvergent F.g (fun i => (n i : ℂ)) d) :
    IntegrableOn (monFn n (S.psi d)) (orth (Fin N)) := by
  let μ : Fin N → ℤ := fun i => S.oneRow.getD i 0
  have hc := continuousOn_monFn n (S.continuousOn_psi d)
  have hm : AEStronglyMeasurable (fun p : ℝ × (Fin N → ℝ) => (wt (S.s n d) p.1 : ℂ) *
      dil μ p.1 (monFn n (S.psi d)) p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (orth (Fin N)))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ (continuousOn_dil_prod μ hc))
      (measurableSet_Ioi.prod measurableSet_orth)
    exact Complex.continuous_ofReal.comp_continuousOn ((continuousOn_fst.rpow_const
      fun p hp => Or.inl (mem_prod.1 hp).1.out.ne').mul continuousOn_fst.neg.rexp)
  have hF := (integrable_prod_iff' hm).2 ⟨?_, ?_⟩
  · have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot :=
      ae_neBot.2 (by simp [Measure.restrict_eq_zero])
    have h1 := (hF.prod_right_ae.and (ae_restrict_mem measurableSet_Ioi)).exists
    obtain ⟨t, h2, ht⟩ := h1
    have hw : (wt (S.s n d) t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).ne'
    have h3 := integrableOn_dil μ (inv_pos.2 ht) (h2.const_mul (wt (S.s n d) t : ℂ)⁻¹)
    convert h3 using 1
    funext x
    simp only [dil, inv_mul_cancel_left₀ hw]
    have ht0 : t ≠ 0 := ht.out.ne'
    rw [← mul_assoc, Complex.ofReal_inv, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _
      (Complex.ofReal_ne_zero.2 ht0)), one_mul]
    congr 1
    funext i
    rw [inv_zpow, mul_inv_cancel_left₀ (zpow_ne_zero _ ht0)]
  · filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
    exact S.integrableOn_wt_dil n hd hx
  · refine (h.norm.const_mul (Real.Gamma (d / 2))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
    have hp : 0 < ∏ i, x i ^ (n i - 1) := Finset.prod_pos fun i _ => zpow_pos (mem_orth.1 hx i) _
    rw [F.lpIntegrand_eq_monFn n d hx, monFn, Complex.norm_real, Real.norm_of_nonneg
      (mul_pos hp (Real.rpow_pos_of_pos (F.g_pos hx) _)).le, ← S.integral_wt_real n hd hx]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h1 := S.wt_dil_schw n d ht hx
    simp only [μ, h1, Complex.norm_real]
    exact (Real.norm_of_nonneg (mul_nonneg (mul_pos hp (Real.rpow_pos_of_pos (S.U_pos hx) _)).le
      (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).le)).symm

/-- The hypotheses on a label and a dimension for the continuation along the word `L`. -/
structure Good (F : FacetFamily N) (L : List (List ℤ)) (n : Fin N → ℤ) (d : ℝ) : Prop where
  pos : ∀ i, 1 ≤ n i
  nonRes : F.NonRes (fun i => (n i : ℂ)) d
  slack : ∀ u ∈ F.U, 0 < slackR u n d + L.count u

theorem slackR_shift (u : List ℤ) (n : Fin N → ℤ) (d : ℝ) (a : List ℕ) :
    slackR u (shiftZ n a) (d + 2) = slackR u n d + rowNat N u a := by
  simp only [slackR, shiftZ, rowNat, expFn, Int.cast_add, mul_add, Finset.sum_add_distrib,
    Int.cast_sum, Int.cast_mul]
  push_cast
  ring

theorem Good.shift {u : List ℤ} {L : List (List ℤ)} {n : Fin N → ℤ} {d : ℝ}
    (h : Good F (u :: L) n d) {t : List ℕ × ℕ} (ht : t ∈ F.G) :
    Good F (u :: L) (shiftZ n t.1) (d + 2) ∧
      (rowNat N u t.1 ≠ 0 → Good F L (shiftZ n t.1) (d + 2)) := by
  have h1 : ∀ i, 1 ≤ shiftZ n t.1 i := fun i =>
    (h.pos i).trans (le_add_of_nonneg_right (Int.natCast_nonneg _))
  have h2 : F.NonRes (fun i => (shiftZ n t.1 i : ℂ)) ((d + 2 : ℝ) : ℂ) := by
    simpa only [natShift_cast, Complex.ofReal_add, Complex.ofReal_ofNat] using h.nonRes.shift ht
  refine ⟨⟨h1, h2, fun w hw => ?_⟩, fun h0 => ⟨h1, h2, fun w hw => ?_⟩⟩ <;>
  · have h3 := h.slack w hw
    have h4 := F.valid w hw t ht
    have h5 : (0 : ℝ) ≤ rowNat N w t.1 := by exact_mod_cast h4
    rw [slackR_shift]
    first
    | linarith
    | by_cases he : u = w
      · subst he
        have h6 : (1 : ℝ) ≤ rowNat N u t.1 := by exact_mod_cast (by omega : 1 ≤ rowNat N u t.1)
        rw [List.count_cons_self] at h3
        push_cast at h3
        linarith
      · rw [List.count_cons_of_ne he] at h3
        linarith

theorem psi_add_two (d : ℝ) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    S.psi (d + 2) x = S.psi d x / S.U.eval x := by
  rw [psi, psi, show -((d + 2) / 2) = -(d / 2) - 1 by ring, Real.rpow_sub_one (S.U_pos hx).ne']
  ring

/-- The logarithmic derivative of `psi` along the row `u`. -/
noncomputable def psi' (u : List ℤ) (d : ℝ) (x : Fin N → ℝ) : ℝ :=
  -(d / 2) * (rowSum N u S.U x * S.psi (d + 2) x) - rowSum N u S.Φ x * S.psi (d + 2) x +
    S.Φ.eval x * (rowSum N u S.U x * S.psi (d + 2 + 2) x)

end FacetFamily.Split

end QED.DimReg.LineCont
