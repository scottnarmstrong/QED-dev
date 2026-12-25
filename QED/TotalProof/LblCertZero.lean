/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblCertEval
import QED.TotalProof.LblRedEval
import QED.TotalProof.LblCertCheckX
import QED.TotalProof.LblCertCheckA
import QED.TotalProof.LblCertCheckO
import Mathlib.Tactic.FieldSimp

/-!
# The three combinations integrate to zero

* `integral_divE`: the divergence of a polynomial field over `D²` integrates to zero over the
  triangle when the flux through each edge is odd under the reflection of the edge;
* `certZero`: the statement `CertZero`.
-/

public section

open MeasureTheory Set
open QED.ChainProof.SetDModel

namespace QED.TotalProof.Lbl

namespace Cert

open CertExpr

variable {r₁ r₂ h : ℝ}

/-- The denominator is at least one on the closed triangle. -/
private theorem one_le_den (h₁ : 0 < r₁) (h₂ : 0 < r₂) (h₃ : 0 < r₁ + r₂ - 2 * h) {u w : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u + w ≤ 1) : 1 ≤ denA (r₁ + r₂ - 2 * h) r₁ r₂ u w := by
  have hz : 0 ≤ 1 - u - w := by linarith
  unfold denA
  have a1 := mul_nonneg h₃.le (mul_nonneg hu hw)
  have a2 := mul_nonneg h₁.le (mul_nonneg hu hz)
  have a3 := mul_nonneg h₂.le (mul_nonneg hw hz)
  linarith

/-- The numerator as a function of the two Feynman variables. -/
private noncomputable def num (V : DomPoly) (r₁ r₂ h u w : ℝ) : ℝ :=
  polyEv V (certPt r₁ r₂ h u w)

private theorem continuous_num (V : DomPoly) (r₁ r₂ h : ℝ) :
    Continuous fun p : ℝ × ℝ => num V r₁ r₂ h p.1 p.2 := by
  have hc : Continuous fun p : ℝ × ℝ => certPt r₁ r₂ h p.1 p.2 := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp [certPt] <;> fun_prop
  unfold num
  induction V with
  | nil => simpa only [polyEv_nil] using continuous_const
  | cons s V ih =>
    simp only [polyEv_cons, monoEv]
    exact (continuous_const.mul (continuous_finsetProd _ fun k _ =>
      ((continuous_apply k).comp hc).pow _)).add ih

private theorem continuous_denA (r₁ r₂ r₃ : ℝ) :
    Continuous fun p : ℝ × ℝ => denA r₃ r₁ r₂ p.1 p.2 := by
  unfold denA; fun_prop

private theorem polyDer_getD {k : ℕ} {p : DomPoly} (hp : (polyDer k p).isSome = true) :
    polyDer k p = some ((polyDer k p).getD []) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hp
  simp [hq]

private theorem hasDerivAt_num_x {V : DomPoly} (hV : (polyDer 6 V).isSome = true) (u w : ℝ) :
    HasDerivAt (fun u => num V r₁ r₂ h u w) (num ((polyDer 6 V).getD []) r₁ r₂ h u w) u := by
  have k := hasDerivAt_polyEv 6 (certPt r₁ r₂ h u w) u V _ (polyDer_getD hV)
  have e (t : ℝ) : Function.update (certPt r₁ r₂ h u w) 6 t = certPt r₁ r₂ h t w := by
    funext j
    fin_cases j <;> simp [certPt, Function.update]
  simp only [e] at k
  exact k

private theorem hasDerivAt_num_y {V : DomPoly} (hV : (polyDer 7 V).isSome = true) (u w : ℝ) :
    HasDerivAt (fun w => num V r₁ r₂ h u w) (num ((polyDer 7 V).getD []) r₁ r₂ h u w) w := by
  have k := hasDerivAt_polyEv 7 (certPt r₁ r₂ h u w) w V _ (polyDer_getD hV)
  have e (t : ℝ) : Function.update (certPt r₁ r₂ h u w) 7 t = certPt r₁ r₂ h u t := by
    funext j
    fin_cases j <;> simp [certPt, Function.update]
  simp only [e] at k
  exact k

private theorem ev_edge (a b : CertExpr) (V : DomPoly) (u w : ℝ) :
    ev (certPt r₁ r₂ h u w) (subst (edgeVar a b) V) =
      num V r₁ r₂ h (ev (certPt r₁ r₂ h u w) a) (ev (certPt r₁ r₂ h u w) b) := by
  rw [ev_subst, num]
  congr 1
  funext k
  fin_cases k <;> simp [edgeVar, certPt] <;> simp [ev]

/-- An integrand that is odd under the reflection of the interval has integral zero. -/
private theorem integral_odd {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, f t + f (1 - t) = 0) :
    ∫ t in (0 : ℝ)..1, f t = 0 := by
  have k := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) f 1
  simp only [sub_zero, sub_self] at k
  have e : ∫ t in (0 : ℝ)..1, f (1 - t) = ∫ t in (0 : ℝ)..1, -f t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    linarith [hf t ht]
  rw [intervalIntegral.integral_neg] at e
  linarith

/-- The derivative of `V / D²` in one variable, as a quotient by `D³`. -/
private theorem hasDerivAt_quot {V V' D D' : ℝ → ℝ} {t : ℝ} (hV : HasDerivAt V (V' t) t)
    (hD : HasDerivAt D (D' t) t) (h0 : D t ≠ 0) :
    HasDerivAt (fun t => V t / D t ^ 2) ((D t * V' t - 2 * (D' t * V t)) / D t ^ 3) t := by
  refine (hV.div (hD.pow 2) (pow_ne_zero 2 h0)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  push_cast
  ring

theorem integral_divE {Vx Vy : DomPoly} (hx : (polyDer 6 Vx).isSome = true)
    (hy : (polyDer 7 Vy).isSome = true) (hfx : isZero (fluxX Vx) = true)
    (hfy : isZero (fluxY Vy) = true) (hfz : isZero (fluxZ Vx Vy) = true)
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (h₃ : 0 < r₁ + r₂ - 2 * h) :
    ∫ p in tri, ev (certPt r₁ r₂ h p.1 p.2) (divE Vx Vy) /
      denA (r₁ + r₂ - 2 * h) r₁ r₂ p.1 p.2 ^ 3 = 0 := by
  set r₃ := r₁ + r₂ - 2 * h with hr₃
  set D : ℝ → ℝ → ℝ := fun u w => denA r₃ r₁ r₂ u w with hDdef
  set Dx : ℝ → ℝ → ℝ := fun u w => r₃ * w + r₁ * (1 - 2 * u - w) - r₂ * w with hDx
  set Dy : ℝ → ℝ → ℝ := fun u w => r₃ * u - r₁ * u + r₂ * (1 - u - 2 * w) with hDy
  have hpos {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u + w ≤ 1) : D u w ≠ 0 :=
    (zero_lt_one.trans_le (one_le_den h₁ h₂ h₃ hu hw huw)).ne'
  have hdx (u w : ℝ) : HasDerivAt (fun u => D u w) (Dx u w) u := by
    have k := ((((hasDerivAt_id u).mul_const (r₃ * w)).const_add 1).add
      ((hasDerivAt_id u).mul (((hasDerivAt_id u).const_sub (1 - w)).const_mul r₁))).add
        (((hasDerivAt_id u).const_sub (1 - w)).const_mul (r₂ * w))
    refine (k.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · simp only [hDx, id]; ring
    · simp only [hDdef, denA, id, Pi.add_apply, Pi.mul_apply]; ring
  have hdy (u w : ℝ) : HasDerivAt (fun w => D u w) (Dy u w) w := by
    have k := ((((hasDerivAt_id w).mul_const (r₃ * u)).const_add 1).add
      ((hasDerivAt_id w).mul (((hasDerivAt_id w).const_sub (1 - u)).const_mul r₂))).add
        (((hasDerivAt_id w).const_sub (1 - u)).const_mul (r₁ * u))
    refine (k.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · simp only [hDy, id]; ring
    · simp only [hDdef, denA, id, Pi.add_apply, Pi.mul_apply]; ring
  set X : ℝ → ℝ → ℝ := num Vx r₁ r₂ h with hX
  set Y : ℝ → ℝ → ℝ := num Vy r₁ r₂ h with hY
  set X' : ℝ → ℝ → ℝ := num ((polyDer 6 Vx).getD []) r₁ r₂ h with hX'
  set Y' : ℝ → ℝ → ℝ := num ((polyDer 7 Vy).getD []) r₁ r₂ h with hY'
  have cD : Continuous fun p : ℝ × ℝ => D p.1 p.2 := continuous_denA r₁ r₂ r₃
  have cX : Continuous fun p : ℝ × ℝ => X p.1 p.2 := continuous_num _ _ _ _
  have cY : Continuous fun p : ℝ × ℝ => Y p.1 p.2 := continuous_num _ _ _ _
  have cX' : Continuous fun p : ℝ × ℝ => X' p.1 p.2 := continuous_num _ _ _ _
  have cY' : Continuous fun p : ℝ × ℝ => Y' p.1 p.2 := continuous_num _ _ _ _
  have cDx : Continuous fun p : ℝ × ℝ => Dx p.1 p.2 := by simp only [hDx]; fun_prop
  have cDy : Continuous fun p : ℝ × ℝ => Dy p.1 p.2 := by simp only [hDy]; fun_prop
  -- the two parts of the divergence
  set A : ℝ → ℝ → ℝ := fun u w => (D u w * X' u w - 2 * (Dx u w * X u w)) / D u w ^ 3 with hA
  set B : ℝ → ℝ → ℝ := fun u w => (D u w * Y' u w - 2 * (Dy u w * Y u w)) / D u w ^ 3 with hB
  have sub : tri ⊆ feynTri := fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have iA : IntegrableOn (fun p : ℝ × ℝ => A p.1 p.2) tri := by
    refine (ContinuousOn.integrableOn_compact isCompact_feynTri ?_).mono_set sub
    exact ((cD.mul cX').sub (continuous_const.mul (cDx.mul cX))).continuousOn.div
      (cD.pow 3).continuousOn fun p hp => pow_ne_zero 3 (hpos hp.1 hp.2.1 hp.2.2)
  have iB : IntegrableOn (fun p : ℝ × ℝ => B p.1 p.2) tri := by
    refine (ContinuousOn.integrableOn_compact isCompact_feynTri ?_).mono_set sub
    exact ((cD.mul cY').sub (continuous_const.mul (cDy.mul cY))).continuousOn.div
      (cD.pow 3).continuousOn fun p hp => pow_ne_zero 3 (hpos hp.1 hp.2.1 hp.2.2)
  have e : ∀ p : ℝ × ℝ, ev (certPt r₁ r₂ h p.1 p.2) (divE Vx Vy) /
      denA r₃ r₁ r₂ p.1 p.2 ^ 3 = A p.1 p.2 + B p.1 p.2 := by
    intro p
    simp only [divE, derE, thirdExpr, ev_sub', ev_add', ev_mul', ev_int, ev_data, ev_den, ev_s₁,
      ev_s₂, ev_g, ev_x, ev_y]
    simp only [hA, hB, hX, hY, hX', hY', num, hDx, hDy, hDdef, hr₃]
    push_cast
    ring
  simp only [e]
  rw [integral_add iA iB]
  have tA := setIntegral_tri_dx (V := fun u w => X u w / D u w ^ 2) (V' := A)
    (fun w hw => (cX.comp (continuous_id.prodMk continuous_const)).continuousOn.div
      ((cD.comp (continuous_id.prodMk continuous_const)).pow 2).continuousOn
        fun u hu => pow_ne_zero 2 (hpos hu.1 hw.1.le (show u + w ≤ 1 by linarith [hu.2])))
    (fun w hw u hu => hasDerivAt_quot (V' := fun u => X' u w) (D' := fun u => Dx u w)
      (hasDerivAt_num_x hx u w) (hdx u w)
      (hpos hu.1.le hw.1.le (by linarith [hu.2]))) iA
  have tB := setIntegral_tri_dy (V := fun u w => Y u w / D u w ^ 2) (V' := B)
    (fun u hu => (cY.comp (continuous_const.prodMk continuous_id)).continuousOn.div
      ((cD.comp (continuous_const.prodMk continuous_id)).pow 2).continuousOn
        fun w hw => pow_ne_zero 2 (hpos hu.1.le hw.1 (show u + w ≤ 1 by linarith [hw.2])))
    (fun u hu w hw => hasDerivAt_quot (V' := fun w => Y' u w) (D' := fun w => Dy u w)
      (hasDerivAt_num_y hy u w) (hdy u w)
      (hpos hu.1.le hw.1.le (by linarith [hw.2]))) iB
  rw [tA, tB]
  -- the edges
  have ii {V : ℝ → ℝ → ℝ} (cV : Continuous fun p : ℝ × ℝ => V p.1 p.2) {a b : ℝ → ℝ}
      (ca : Continuous a) (cb : Continuous b)
      (hab : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a t ∧ 0 ≤ b t ∧ a t + b t ≤ 1) :
      IntervalIntegrable (fun t => V (a t) (b t) / D (a t) (b t) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have c1 : Continuous fun t => V (a t) (b t) := cV.comp (ca.prodMk cb)
    have c2 : Continuous fun t => D (a t) (b t) := cD.comp (ca.prodMk cb)
    exact ContinuousOn.div c1.continuousOn (c2.pow 2).continuousOn fun t ht =>
      pow_ne_zero 2 (hpos (hab t ht).1 (hab t ht).2.1 (hab t ht).2.2)
  have i1 := ii cX (a := fun t => 1 - t) (b := fun t => t) (by fun_prop) (by fun_prop)
    fun t ht => ⟨by linarith [ht.2], ht.1, by linarith⟩
  have i2 := ii cX (a := fun _ => 0) (b := fun t => t) (by fun_prop) (by fun_prop)
    fun t ht => ⟨le_rfl, ht.1, by linarith [ht.2]⟩
  have i3 := ii cY (a := fun t => t) (b := fun t => 1 - t) (by fun_prop) (by fun_prop)
    fun t ht => ⟨ht.1, by linarith [ht.2], by linarith⟩
  have i4 := ii cY (a := fun t => t) (b := fun _ => 0) (by fun_prop) (by fun_prop)
    fun t ht => ⟨ht.1, le_rfl, by linarith [ht.2]⟩
  rw [← intervalIntegral.integral_add (i1.sub i2) (i3.sub i4)]
  refine integral_odd fun t _ => ?_
  have f1 : X 0 t + X 0 (1 - t) = 0 := by
    have k := ev_eq_zero hfx (certPt r₁ r₂ h 0 t)
    simpa only [fluxX, ev_add', ev_edge, ev_sub', ev_int, ev_y, Int.cast_zero, Int.cast_one]
      using k
  have f2 : Y t 0 + Y (1 - t) 0 = 0 := by
    have k := ev_eq_zero hfy (certPt r₁ r₂ h t 0)
    simpa only [fluxY, ev_add', ev_edge, ev_sub', ev_int, ev_x, Int.cast_zero, Int.cast_one]
      using k
  have f3 : (X t (1 - t) + Y t (1 - t)) + (X (1 - t) t + Y (1 - t) t) = 0 := by
    have k := ev_eq_zero hfz (certPt r₁ r₂ h t 0)
    simpa only [fluxZ, ev_add', ev_edge, ev_sub', ev_int, ev_x, Int.cast_one] using k
  have d1 : D 0 (1 - t) = D 0 t := by simp only [hDdef, denA]; ring
  have d2 : D (1 - t) 0 = D t 0 := by simp only [hDdef, denA]; ring
  have d3 : D (1 - t) t = D t (1 - t) := by simp only [hDdef, denA]; ring
  simp only [sub_sub_cancel, d1, d2, d3]
  linear_combination (D t (1 - t) ^ 2)⁻¹ * f3 - (D 0 t ^ 2)⁻¹ * f1 - (D t 0 ^ 2)⁻¹ * f2

/-- One certificate gives one of the three statements. -/
private theorem pairZero_of {f f' : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {c c' : ℝ → ℝ → ℝ → Fin 12 → ℝ}
    {e : CertExpr} {Vx Vy : DomPoly} {a b : ℤ} (ha : a ≠ 0)
    (he : ∀ r₁ r₂ h u w : ℝ, r₁ ≠ 0 → r₂ ≠ 0 → r₁ + r₂ - 2 * h ≠ 0 →
      denA (r₁ + r₂ - 2 * h) r₁ r₂ u w ≠ 0 → ev (certPt r₁ r₂ h u w) e =
        16 * r₁ ^ 2 * r₂ ^ 2 * denA (r₁ + r₂ - 2 * h) r₁ r₂ u w ^ 3 *
          ((f r₁ r₂ h u w - stdSum c r₁ r₂ h u w) + (f' r₂ r₁ h w u - stdSum c' r₂ r₁ h w u)))
    (hc : isZero (int a * e - int b * divE Vx Vy) = true)
    (hx : (polyDer 6 Vx).isSome = true) (hy : (polyDer 7 Vy).isSome = true)
    (hfx : isZero (fluxX Vx) = true) (hfy : isZero (fluxY Vy) = true)
    (hfz : isZero (fluxZ Vx Vy) = true) : PairZero f f' c c' := by
  intro r₁ r₂ h h₁ h₂ h₃
  have k := integral_divE hx hy hfx hfy hfz h₁ h₂ h₃
  have m : MeasurableSet tri := measurableSet_tri
  have q : ∀ p ∈ tri, (f r₁ r₂ h p.1 p.2 - stdSum c r₁ r₂ h p.1 p.2) +
      (f' r₂ r₁ h p.2 p.1 - stdSum c' r₂ r₁ h p.2 p.1) =
        b / (a * (16 * r₁ ^ 2 * r₂ ^ 2)) * (ev (certPt r₁ r₂ h p.1 p.2) (divE Vx Vy) /
          denA (r₁ + r₂ - 2 * h) r₁ r₂ p.1 p.2 ^ 3) := by
    intro p hp
    have hD : denA (r₁ + r₂ - 2 * h) r₁ r₂ p.1 p.2 ≠ 0 :=
      (zero_lt_one.trans_le (one_le_den h₁ h₂ h₃ hp.1.le hp.2.1.le hp.2.2.le)).ne'
    have z := ev_eq_zero hc (certPt r₁ r₂ h p.1 p.2)
    rw [ev_sub', ev_mul', ev_mul', ev_int, ev_int, he r₁ r₂ h p.1 p.2 h₁.ne' h₂.ne' h₃.ne' hD] at z
    have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.2 ha
    have n1 := h₁.ne'
    have n2 := h₂.ne'
    field_simp
    linear_combination z
  rw [setIntegral_congr_fun m q, integral_const_mul, k, mul_zero]

end Cert

open Cert in
/-- The three certificates. -/
theorem certZero : CertZero :=
  ⟨pairZero_of (a := 2) (b := 16384) (by norm_num)
      (fun _ _ _ _ _ h₁ h₂ h₃ hD => ev_pairX h₁ h₂ h₃ hD)
      check_pairX check_derXx check_derXy check_fluxXX check_fluxYX check_fluxZX,
    pairZero_of (a := 4) (b := 2048) (by norm_num)
      (fun _ _ _ _ _ h₁ h₂ h₃ hD => ev_pairA h₁ h₂ h₃ hD)
      check_pairA check_derAx check_derAy check_fluxXA check_fluxYA check_fluxZA,
    pairZero_of (a := 2) (b := 4096) (by norm_num)
      (fun _ _ _ _ _ h₁ h₂ h₃ hD => ev_pairO h₁ h₂ h₃ hD)
      check_pairO check_derOx check_derOy check_fluxXO check_fluxYO check_fluxZO⟩

end QED.TotalProof.Lbl

end
