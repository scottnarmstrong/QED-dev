/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jCBlock
public import QED.ThreeLoopE.SetEF3jCCert
public import QED.ThreeLoopE.SetEF3jDom
public import QED.ThreeLoopE.SetEJ2aSoft
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The letter `C` of f3j is the eikonal factor times `a₂`

`integral_letC`: at fixed photon parameters `a₀, a, b`, the integral over the electron parameters
of the soft term `C` of the density of f3j is `-32 (d - 1) (d - 2) eikFix d a₀` times the integral
of the bare term of `a₂` in the family f2b at the photon parameters `a, b`.

The term is a product: of a function of the soft line `3`, whose integral is `eikFix` by one
integration by parts, and of the rainbow block of the lines `4, 5`, to which the certificate `cert`
applies.
-/

public section

open MeasureTheory Set Real Filter QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.SetEF3j.LetC

open Engine Engine.CPoly Engine.Rainbow OneFix J2aFix

/-! ### Values of the numerators -/

theorem eval_dP (c : List ℤ) (w : ℕ → ℝ) : (dP c).eval w = Poly.eval (2 * w 0) c := by
  have h : ∀ (c : List ℤ) (n : ℕ), CPoly.eval ((c.zipIdx n).map fun t =>
      ([t.2], Int.mul t.1 (2 ^ t.2))) w = (2 * w 0) ^ n * Poly.eval (2 * w 0) c := by
    intro c
    induction c with
    | nil => intro n; simp
    | cons z c ih =>
      intro n
      rw [List.zipIdx_cons, List.map_cons, CPoly.eval_cons, ih, Poly.eval_cons]
      simp only [Mono.eval, Int.mul_def, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      ring
  have h0 := h c 0
  rwa [pow_zero, one_mul] at h0

theorem eval_ofReal (d : ℝ) (c : Poly) : Poly.eval (d : ℂ) c = (Poly.eval d c : ℝ) := by
  induction c with
  | nil => simp
  | cons z c ih => simp [ih]

theorem evC_ofReal (d : ℝ) (c : Poly) : ThmR.evC c (d : ℂ) = (Poly.eval d c : ℝ) := by
  induction c with
  | nil => simp [ThmR.evC]
  | cons z c ih => simp [ThmR.evC, ih]

theorem eval_const (z : ℤ) (w : ℕ → ℝ) : CPoly.eval [([], z)] w = z := by simp [Mono.eval]

theorem eval_pow (P : CPoly) (w : ℕ → ℝ) : ∀ n, (Rainbow.pow P n).eval w = P.eval w ^ n
  | 0 => by simp [Rainbow.pow, Mono.eval]
  | n + 1 => by rw [Rainbow.pow, CPoly.eval_mul, eval_pow P w n, pow_succ']

variable {d a₀ a b : ℝ}

theorem eval_yP (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    yP.eval (fun j => at' d a b j x) = yF a b (x 0) (x 1) := by
  have hB : b + x 1 ≠ 0 := (add_pos hb (mem_orth.1 hx 1)).ne'
  have eb : b * xF b (x 1) = x 1 * (1 - x 1 * uF b (x 1)) := by unfold xF uF; field_simp; ring
  simp only [yP, CPoly.eval_cons, CPoly.eval_nil, Mono.eval, at', yF, eb]
  push_cast; ring

/-- The value of a label in the variables of the rainbow block. -/
@[expose] noncomputable def lv (u v x y : ℝ) : List ℤ → ℝ
  | [i, j, _, k, _, l] => u ^ i.toNat * v ^ j.toNat * x ^ k.toNat * y ^ l.toNat
  | _ => 0

theorem eval_lab (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) (c : List ℤ)
    (i j k l : ℕ) : (lab c i j k l).eval (fun j => at' d a b j x) = Poly.eval d c *
      (uF b (x 1) ^ i * vF a b (x 0) (x 1) ^ j * xF b (x 1) ^ k * yF a b (x 0) (x 1) ^ l) := by
  rw [lab, CPoly.eval_mulT, CPoly.eval_mul, eval_dP, eval_pow, eval_yP hb hx,
    show 2 * at' d a b 0 x = d by simp [at']; ring]
  simp only [Mono.eval, at', xF, mul_pow, Nat.add_eq, pow_add]
  push_cast; ring

theorem eval_lift (P : CPoly) (x : Fin 2 → ℝ) : (lift P).eval (fun j => at' d a b j x) =
    x 0 ^ 2 * x 1 * P.eval fun j => at' d a b j x := by
  rw [lift, CPoly.eval_mulT]; simp [Mono.eval, at']

/-- A combination of labels in the variables of the rainbow block, with the powers `p ^ 2 q`. -/
@[expose] def labsP (l : LinComb) : CPoly := lift <| CPoly.sum <| l.map fun t => match t.1 with
  | [i, j, _, a, _, b] => lab t.2 i.toNat j.toNat a.toNat b.toNat
  | _ => []

theorem eval_labsP (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) (l : LinComb) :
    (labsP l).eval (fun j => at' d a b j x) = x 0 ^ 2 * x 1 *
      LinComb.eval (lv (uF b (x 1)) (vF a b (x 0) (x 1)) (xF b (x 1)) (yF a b (x 0) (x 1))) d
        l := by
  rw [labsP, eval_lift, CPoly.eval_sum, List.map_map]
  congr 1
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih, LinComb.eval_cons]
    congr 1
    obtain ⟨t, c⟩ := t
    simp only [Function.comp_apply]
    split
    · exact eval_lab hb hx _ _ _ _ _
    · rename_i h
      rw [CPoly.eval_nil, lv, mul_zero]
      exact h

theorem eval_dataP (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    dataP.eval (fun j => at' d a b j x) = x 0 ^ 2 * x 1 *
      LinComb.eval (lv (uF b (x 1)) (vF a b (x 0) (x 1)) (xF b (x 1)) (yF a b (x 0) (x 1))) d
        (jpK jpN) := eval_labsP hb hx _

/-! ### The numerator of the soft term as a product -/

/-- The labels have no `w` and no `z`, and no negative exponents. -/
@[expose] def Shape (l : LinComb) : Prop := (l.all fun t => match t.1 with
    | [i, j, k, a, c, b] => Int.ble' 0 i && Int.ble' 0 j && intIsZero k && Int.ble' 0 a &&
        intIsZero c && Int.ble' 0 b
    | _ => false) = true

/-- The labels of the inner factor have no `w` and no `z`, and no negative exponents. -/
theorem shape : Shape (jpK jpN) := by unfold Shape; decide +kernel

theorem jpJ_lab {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    {s t : List ℤ} (hs : s.length = 6) (ht : t.length = 6) :
    jpJ σ τ α (jpLab s t) = jpJ σ τ α s * jpJ σ τ α t := by
  match s, hs, t, ht with
  | [i, j, k, a, c, b], _, [i', j', k', a', c', b'], _ =>
    have hV := (jdV_pos h).ne'
    have hW := (jdW_pos h hσ).ne'
    have hB := (jdB_pos h hσ).ne'
    have hT := (jdT_pos h hσ hτ).ne'
    have hC := (jdC_pos h hσ hτ).ne'
    have h5 := (h 5).ne'
    simp only [jpLab, jpJ, jdMon, Int.add_def, zpow_zero, mul_one]
    rw [zpow_add₀ (inv_ne_zero hV), zpow_add₀ (inv_ne_zero hW), zpow_add₀ (inv_ne_zero hT),
      zpow_add₀ (div_ne_zero h5 hV), zpow_add₀ (div_ne_zero hB hW), zpow_add₀ (div_ne_zero hC hT)]
    push_cast; ring

/-- The value of a product of numerators, for all shifts `σ, τ ≥ 0`. -/
theorem jpEv_mul' {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    {m l : LinComb} (hm : ∀ t ∈ m, t.1.length = 6) (hl : ∀ t ∈ l, t.1.length = 6) (d : ℂ) :
    jpEv d σ τ α (jpMul m l) = jpEv d σ τ α m * jpEv d σ τ α l := by
  have h1 : ∀ t : List ℤ × Poly, t.1.length = 6 → LinComb.eval (jpJ σ τ α) d (jpShift t l) =
      Poly.eval d t.2 * jpJ σ τ α t.1 * LinComb.eval (jpJ σ τ α) d l := fun t ht => by
    unfold jpShift
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.map_cons, LinComb.eval_cons, LinComb.eval_cons,
        ih fun t ht => hl t (List.mem_cons_of_mem _ ht),
        jpJ_lab h hσ hτ ht (hl s List.mem_cons_self), Poly.eval_mul]
      ring
  unfold jpEv jpMul
  rw [LinComb.eval_sumTree, List.map_map]
  induction m with
  | nil => simp
  | cons t m ih =>
    rw [List.map_cons, List.sum_cons, ih fun t ht => hm t (List.mem_cons_of_mem _ ht),
      LinComb.eval_cons, Function.comp_apply, h1 t (hm t List.mem_cons_self), add_mul]

theorem jpEv_mul {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) {m l : LinComb}
    (hm : ∀ t ∈ m, t.1.length = 6) (hl : ∀ t ∈ l, t.1.length = 6) (d : ℂ) :
    jpEv d 1 0 α (jpMul m l) = jpEv d 1 0 α m * jpEv d 1 0 α l :=
  jpEv_mul' h zero_le_one le_rfl hm hl d

/-- All parameters of f3j, from the photon and the electron parameters. -/
@[expose] def par (a₀ a b : ℝ) (y : Fin 3 → ℝ) : Fin 6 → ℝ := ![a₀, a, b, y 0, y 1, y 2]

theorem par_pos (ha₀ : 0 < a₀) (ha : 0 < a) (hb : 0 < b) {y : Fin 3 → ℝ}
    (hy : y ∈ orth (Fin 3)) (i : Fin 6) : 0 < par a₀ a b y i := by
  have h := mem_orth.1 hy
  fin_cases i
  exacts [ha₀, ha, hb, h 0, h 1, h 2]

/-- The parameters of the rainbow block. -/
@[expose] def inn (y : Fin 3 → ℝ) : Fin 2 → ℝ := ![y 1, y 2]

theorem inn_mem {y : Fin 3 → ℝ} (hy : y ∈ orth (Fin 3)) : inn y ∈ orth (Fin 2) :=
  mem_orth.2 fun i => by fin_cases i; exacts [mem_orth.1 hy 1, mem_orth.1 hy 2]

/-- The block variables of f3j are those of the rainbow block. -/
theorem blk_eq (hb : 0 < b) {y : Fin 3 → ℝ} (hy : y ∈ orth (Fin 3)) :
    (jV (par a₀ a b y))⁻¹ = uF b (y 2) ∧ (jdW 1 (par a₀ a b y))⁻¹ = vF a b (y 1) (y 2) ∧
    par a₀ a b y 5 / jV (par a₀ a b y) = xF b (y 2) ∧
    jdB 1 (par a₀ a b y) / jdW 1 (par a₀ a b y) = yF a b (y 1) (y 2) ∧
    jV (par a₀ a b y) * jdW 1 (par a₀ a b y) = sym a b (y 1) (y 2) := by
  have h2 := mem_orth.1 hy 2
  have hB : b + y 2 ≠ 0 := (add_pos hb h2).ne'
  have e1 : jdB 1 (par a₀ a b y) = y 1 + b * xF b (y 2) := by
    simp only [jdB, jdDel, jV, par, xF, uF]; simp [div_eq_mul_inv, mul_assoc]
  have e2 : jdW 1 (par a₀ a b y) = a + y 1 + b * xF b (y 2) := by
    rw [jdW, e1, ← add_assoc]; rfl
  refine ⟨rfl, by rw [e2, vF], rfl, by rw [e1, e2, yF, vF, div_eq_mul_inv], ?_⟩
  rw [e2, xF, uF, sym]
  change (b + y 2) * _ = _
  field_simp

theorem jpEv_L (hb : 0 < b) {y : Fin 3 → ℝ} (hy : y ∈ orth (Fin 3)) {l : LinComb}
    (hs : Shape l) : jpEv d 1 0 (par a₀ a b y) l = (LinComb.eval (lv (uF b (y 2))
      (vF a b (y 1) (y 2)) (xF b (y 2)) (yF a b (y 1) (y 2))) d l : ℝ) := by
  obtain ⟨e1, e2, e3, e4, -⟩ := blk_eq (a := a) (a₀ := a₀) hb hy
  rw [Shape, List.all_eq_true] at hs
  unfold jpEv
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [LinComb.eval_cons, LinComb.eval_cons, ih fun t ht => hs t (List.mem_cons_of_mem _ ht)]
    have h := hs t List.mem_cons_self
    obtain ⟨t, c⟩ := t
    push_cast
    rw [eval_ofReal]
    congr 2
    simp only at h
    split at h
    · rename_i i j k m n l'
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hi, hj⟩, hk⟩, hm⟩, hn⟩, hl⟩ := h
      obtain rfl := eq_zero_of_intIsZero hk
      obtain rfl := eq_zero_of_intIsZero hn
      have z (i : ℤ) (h : Int.ble' 0 i = true) (r : ℝ) : r ^ i = r ^ i.toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.ble'_eq_true _ _ ▸ h)]
      simp only [jpJ, jdMon, zpow_zero, mul_one, lv, e1, e2, e3, e4, z i hi, z j hj, z m hm,
        z l' hl]
    · cases h

theorem jpEv_K (hb : 0 < b) {y : Fin 3 → ℝ} (hy : y ∈ orth (Fin 3)) :
    jpEv d 1 0 (par a₀ a b y) (jpK jpN) = (LinComb.eval (lv (uF b (y 2)) (vF a b (y 1) (y 2))
      (xF b (y 2)) (yF a b (y 1) (y 2))) d (jpK jpN) : ℝ) := jpEv_L hb hy shape

/-- The soft factor of the numerator, for a line with share `z` and `w = 1 / T`. -/
theorem jpEv_E {α : Fin 6 → ℝ} : jpEv d 1 0 α jpE = (4 * (α 3 / (α 0 + α 3)) -
    2 * (α 3 / (α 0 + α 3)) ^ 2 + d * (α 0 + α 3)⁻¹ : ℝ) := by
  simp [jpEv, jpE, jpJ, jdMon, jdT, jdC, zpow_ofNat]; ring

/-! ### The soft line -/

/-- The function of the soft line. -/
@[expose] noncomputable def soft (d a f : ℝ) : ℝ :=
  f ^ 2 * (4 * (f / (a + f)) - 2 * (f / (a + f)) ^ 2 + d * (a + f)⁻¹) / 4 * oneW d a f

theorem integral_soft (hd : 0 < d) (ha : 0 < a) :
    IntegrableOn (soft d a) (Ioi 0) ∧ ∫ f in Ioi 0, soft d a f = eikFix d a := by
  have t2 : Tame fun f => f ^ 2 / 2 := by
    simpa only [div_eq_mul_inv] using (Tame.id.pow 2).mul (Tame.const 2⁻¹)
  have tS : Tame fun f => f ^ 2 * (4 * (f / (a + f)) - 2 * (f / (a + f)) ^ 2 +
      d * (a + f)⁻¹) / 4 := by
    simpa only [div_eq_mul_inv] using ((Tame.id.pow 2).mul ((((Tame.const 4).mul
      (Tame.div ha)).sub ((Tame.const 2).mul ((Tame.div ha).pow 2))).add
        ((Tame.const d).mul (Tame.inv ha)))).mul (Tame.const 4⁻¹)
  have iS : IntegrableOn (soft d a) (Ioi 0) := tS.integrableOn hd ha
  have iE := Tame.id.integrableOn hd ha
  refine ⟨iS, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun f => f ^ 2 / 2 * oneW d a f) (f' := fun f => f * oneW d a f - soft d a f)
    ((t2.1.mul (continuousOn_oneW d ha)) 0 self_mem_Ici) (fun f hf => ?_) (iE.sub iS)
    (t2.tendsto hd ha)
  · rw [integral_sub iE iS] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      sub_zero] at h
    exact (sub_eq_zero.1 h).symm
  · refine (((hasDerivAt_pow 2 f).div_const 2).fun_mul
      (hasDerivAt_oneW d (add_pos ha hf))).congr_deriv ?_
    simp only [soft]; push_cast; ring

/-! ### The two integrands -/

/-- The bare term of `a₂` in the family f2b, with the powers of the parameters. -/
@[expose] noncomputable def bareA2 (d : ℂ) (α : Fin 4 → ℝ) : ℂ :=
  (α 2 : ℂ) ^ 2 * α 3 * ThmR.A2b.data.tval (ThmR.A2b.data.tm 0) d (ThmR.ext α)

theorem jTerm_C (ha₀ : 0 < a₀) (ha : 0 < a) (hb : 0 < b) {y : Fin 3 → ℝ}
    (hy : y ∈ orth (Fin 3)) : jTerm .C d (par a₀ a b y) = (-(d - 1) * (d - 2) *
      (soft d a₀ (y 0) * (dataP.eval (fun j => at' d a b j (inn y)) * wt d a b (inn y))) : ℝ) := by
  have hp := par_pos ha₀ ha hb hy
  have h0 := mem_orth.1 hy 0
  have h1 := mem_orth.1 hy 1
  have h2 := mem_orth.1 hy 2
  obtain ⟨-, e2, e3, e4, e5⟩ := blk_eq (a := a) (a₀ := a₀) hb hy
  have hS := sym_pos ha hb h1 h2
  have hT : 0 < a₀ + y 0 := add_pos ha₀ h0
  have eT : jdT 1 0 (par a₀ a b y) = a₀ + y 0 := by simp [jdT, jdC, par]
  have eU : jForU .C (par a₀ a b y) = sym a b (y 1) (y 2) * (a₀ + y 0) := by
    change jV _ * jdW 1 _ * jdT 1 0 _ = _
    rw [e5, eT]
  have eE : jForE .C (par a₀ a b y) = phi a b (y 1) (y 2) + y 0 ^ 2 / (a₀ + y 0) := by
    have hB : b + y 2 ≠ 0 := (add_pos hb h2).ne'
    have hW := (jdW_pos (s := 1) hp zero_le_one).ne'
    have e6 : jdB 1 (par a₀ a b y) = y 1 + b * xF b (y 2) := by
      simp only [jdB, jdDel, jV, par, xF, uF]; simp [div_eq_mul_inv, mul_assoc]
    change jdPhi 1 0 _ = _
    rw [jdPhi, eT, sq (jdB 1 _), mul_div_assoc, e4, e6, phi]
    simp only [jdC, jV, par, xF, uF]
    simp
    field_simp
    ring
  have hl : ∀ t ∈ jpK jpN, t.1.length = 6 := fun t ht => by
    have h := List.all_eq_true.1 (show Shape _ from shape) t ht
    split at h
    · rename_i e; rw [e]; rfl
    · cases h
  have hn : jNumer .C = jpMul jpE (jpK jpN) := rfl
  have hP : (∏ i, (par a₀ a b y i : ℂ) ^ (jNu i - 1)) = (y 0 ^ 2 * (y 1 ^ 2 * y 2) : ℝ) := by
    simp [Fin.prod_univ_succ, par, jNu]
  have hs : jScale .C (d : ℂ) = 1 / 4 := by simp [jScale, JForest.hasC, JForest.hasA]
  rw [jTerm, hP, hs, hn, show jParS .C = 1 from rfl, show jParT .C = 0 from rfl,
    jpEv_mul hp (by decide) hl, jpEv_K hb hy, jpEv_E, eU, eE,
    show (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (mul_pos hS hT).le, mul_rpow hS.le hT.le, neg_add, Real.exp_add,
    eval_dataP hb (inn_mem hy)]
  simp only [inn, wt, soft, oneW, par, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

theorem ex_val (f : ℕ → ℂ) {m : List (ℕ × ℕ)} (h : ∀ p ∈ m, p.1 < 4) :
    (m.map fun p => f p.1 ^ p.2).prod = f 3 ^ ex m 3 * f 1 ^ ex m 1 * f 2 ^ ex m 2 *
      f 0 ^ ex m 0 := by
  induction m with
  | nil => simp [ex]
  | cons p m ih =>
    have hp := h p List.mem_cons_self
    rw [List.map_cons, List.prod_cons, ih fun p hp => h p (List.mem_cons_of_mem _ hp)]
    obtain ⟨j, k⟩ := p
    simp only at hp
    interval_cases j <;> simp [ex, pow_add] <;> ring

theorem bareA2_eq (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    bareA2 d ![a, b, x 0, x 1] =
      (valueP.eval (fun j => at' d a b j x) * wt d a b x : ℝ) := by
  have h0 := mem_orth.1 hx 0
  have h1 := mem_orth.1 hx 1
  have hS := sym_pos ha hb h0 h1
  have hB : b + x 1 ≠ 0 := (add_pos hb h1).ne'
  have hX : ∀ m ∈ (ThmR.A2b.data.tm 0).num, ∀ p ∈ m.2, p.1 < 4 := by decide +kernel
  set z := ThmR.ext ![a, b, x 0, x 1]
  have hU : ThmR.ev (ThmR.A2b.data.p 0) z = (sym a b (x 0) (x 1) : ℝ) := by
    simp [ThmR.ev, ThmR.evM, ThmR.Data.p, ThmR.A2b.data, ThmR.A2b.polys, ThmR.ext, z, sym]; ring
  have hV : ThmR.ev (ThmR.A2b.data.p 2) z = (b + x 1 : ℝ) := by
    simp [ThmR.ev, ThmR.evM, ThmR.Data.p, ThmR.A2b.data, ThmR.A2b.polys, ThmR.ext, z]; ring
  have hF : ThmR.ev (ThmR.A2b.data.p 1) z =
      ((x 0 + x 1) * (x 0 * (b + x 1) + b * x 1) + a * x 1 ^ 2 : ℝ) := by
    simp [ThmR.ev, ThmR.evM, ThmR.Data.p, ThmR.A2b.data, ThmR.A2b.polys, ThmR.ext, z]; ring
  have a0 : ThmR.ev (ThmR.A2b.data.at 0).1 z / ThmR.ev (ThmR.A2b.data.p (ThmR.A2b.data.at 0).2) z =
      (yF a b (x 0) (x 1) : ℝ) := by
    rw [yF_eq hb h1, show (ThmR.A2b.data.at 0).2 = 0 from rfl, hU]
    simp [ThmR.ev, ThmR.evM, ThmR.Data.at, ThmR.A2b.data, ThmR.A2b.atms, ThmR.ext, z]; ring
  have a1 : ThmR.ev (ThmR.A2b.data.at 1).1 z / ThmR.ev (ThmR.A2b.data.p (ThmR.A2b.data.at 1).2) z =
      (vF a b (x 0) (x 1) : ℝ) := by
    rw [vF_eq hb h1, show (ThmR.A2b.data.at 1).2 = 0 from rfl, hU]
    simp [ThmR.ev, ThmR.evM, ThmR.Data.at, ThmR.A2b.data, ThmR.A2b.atms, ThmR.ext, z]; ring
  have a2 : ThmR.ev (ThmR.A2b.data.at 2).1 z / ThmR.ev (ThmR.A2b.data.p (ThmR.A2b.data.at 2).2) z =
      (xF b (x 1) : ℝ) := by
    rw [xF, uF, show (ThmR.A2b.data.at 2).2 = 2 from rfl, hV]
    simp [ThmR.ev, ThmR.evM, ThmR.Data.at, ThmR.A2b.data, ThmR.A2b.atms, ThmR.ext, z,
      div_eq_mul_inv]
  have a3 : ThmR.ev (ThmR.A2b.data.at 3).1 z / ThmR.ev (ThmR.A2b.data.p (ThmR.A2b.data.at 3).2) z =
      (uF b (x 1) : ℝ) := by
    rw [uF, show (ThmR.A2b.data.at 3).2 = 2 from rfl, hV]
    simp [ThmR.ev, ThmR.evM, ThmR.Data.at, ThmR.A2b.data, ThmR.A2b.atms, ThmR.ext, z]
  have hN : ((ThmR.A2b.data.tm 0).num.map fun m => ThmR.evC m.1 (d : ℂ) *
      ThmR.A2b.data.evA m.2 z).sum = ((CPoly.sum ((ThmR.A2b.data.tm 0).num.map fun t =>
        lab t.1 (ex t.2 3) (ex t.2 1) (ex t.2 2) (ex t.2 0))).eval
          (fun j => at' d a b j x) : ℝ) := by
    rw [CPoly.eval_sum, List.map_map]
    generalize (ThmR.A2b.data.tm 0).num = l at hX ⊢
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        ih fun m hm => hX m (List.mem_cons_of_mem _ hm), Complex.ofReal_add]
      congr 1
      rw [Function.comp_apply, eval_lab hb hx, evC_ofReal, ThmR.Data.evA,
        ex_val (fun j => ThmR.ev (ThmR.A2b.data.at j).1 z /
          ThmR.ev (ThmR.A2b.data.p (ThmR.A2b.data.at j).2) z) (hX m List.mem_cons_self),
        a0, a1, a2, a3]
      push_cast; ring
  have hE : ((ThmR.A2b.data.tm 0).ex.map fun e => ThmR.ev (ThmR.A2b.data.p e.1) z /
      ThmR.ev (ThmR.A2b.data.p e.2) z).sum = (phi a b (x 0) (x 1) : ℝ) := by
    rw [show (ThmR.A2b.data.tm 0).ex = [(1, 0)] from rfl, phi_eq ha hb h0 h1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hU, hF]
    push_cast; ring
  rw [bareA2, ThmR.Data.tval, hN, hE, show (ThmR.A2b.data.tm 0).u = 0 from rfl, hU,
    show (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hS.le, valueP, eval_lift, wt]
  simp only [Matrix.cons_val]
  push_cast
  ring

/-! ### The integral -/

/-- A certificate whose constant is the integer `k`. -/
theorem val_of_check {T : Table} {C : LetterCert} {k : ℤ} {D V : CPoly} (hD : C.data = D)
    (hV : C.value = V) (h : C.check T = true)
    (hn : C.kNum = [([], k)]) (hk : C.kDen = [([], 1)]) (S : Block T) :
    IntegrableOn (fun x => D.eval (S.pt x) * S.w x) (orth (Fin T.n)) ∧
      S.val D = k * S.val V := by
  subst hD hV
  have hx₀ : (fun _ => 1 : Fin T.n → ℝ) ∈ orth (Fin T.n) := mem_orth.2 fun _ => one_pos
  have h1 := LetterCert.sound T C S h _ hx₀ (by
    rw [hk, eval_const]; exact Int.cast_ne_zero.2 one_ne_zero)
  simpa only [hn, hk, eval_const, Int.cast_one, div_one] using h1

/-- What the certificate says about every block with the table of the rainbow block. -/
theorem val_dataP (S : Block table) :
    IntegrableOn (fun x => dataP.eval (S.pt x) * S.w x) (orth (Fin 2)) ∧
      S.val dataP = (32 : ℤ) * S.val valueP :=
  val_of_check (C := cert) (by rw [cert]) (by rw [cert]) cert_check (by rw [cert]) (by rw [cert]) S

/-- A product of a function of the first parameter and a function of the two others. -/
theorem integral_split12 {F : ℝ → ℝ} {H : (Fin 2 → ℝ) → ℝ} (hF : IntegrableOn F (Ioi 0))
    (hH : IntegrableOn H (orth (Fin 2))) :
    IntegrableOn (fun y => F (y 0) * H (inn y)) (orth (Fin 3)) ∧
      ∫ y in orth (Fin 3), F (y 0) * H (inn y) =
        (∫ f in Ioi 0, F f) * ∫ x in orth (Fin 2), H x := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have e1 (y : Fin 3 → ℝ) : e y = (y 0, inn y) :=
    Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
  have hp : orth (Fin 3) = e ⁻¹' (Ioi 0 ×ˢ orth (Fin 2)) := by
    ext y
    rw [mem_preimage, e1, mem_prod, mem_orth, mem_orth, Fin.forall_fin_succ]
    simp [inn, Fin.forall_fin_succ]
  have hi : IntegrableOn (fun z : ℝ × (Fin 2 → ℝ) => F z.1 * H z.2) (Ioi 0 ×ˢ orth (Fin 2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hF hH
  have h1 : (fun y : Fin 3 → ℝ => F (y 0) * H (inn y)) = (fun z => F z.1 * H z.2) ∘ e :=
    funext fun y => by rw [Function.comp_apply, e1]
  refine ⟨?_, ?_⟩
  · rw [h1, hp]; exact (he.integrableOn_comp_preimage e.measurableEmbedding).2 hi
  · rw [← setIntegral_prod_mul, ← Measure.volume_eq_prod, h1, hp,
      ← he.setIntegral_preimage_emb e.measurableEmbedding]
    rfl

/-- **The letter `C` of f3j is the eikonal factor times the bare term of `a₂`**, at fixed photon
parameters: `a₀` of the soft photon, `a, b` of the family f2b. -/
theorem integral_letC (hd : 0 < d) (ha₀ : 0 < a₀) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : Fin 3 → ℝ => jTerm .C d ![a₀, a, b, y 0, y 1, y 2]) (orth (Fin 3)) ∧
    IntegrableOn (fun x : Fin 2 → ℝ => bareA2 d ![a, b, x 0, x 1]) (orth (Fin 2)) ∧
      ∫ y in orth (Fin 3), jTerm .C d ![a₀, a, b, y 0, y 1, y 2] =
        -32 * (d - 1) * (d - 2) * eikFix d a₀ *
          ∫ x in orth (Fin 2), bareA2 d ![a, b, x 0, x 1] := by
  set S := block hd.le ha hb
  obtain ⟨i1, e2⟩ := val_dataP S
  obtain ⟨i3, e3⟩ := integral_soft hd ha₀
  obtain ⟨i4, e4⟩ := integral_split12 i3 i1
  have hC : ∀ y ∈ orth (Fin 3), jTerm .C d ![a₀, a, b, y 0, y 1, y 2] = _ :=
    fun y hy => jTerm_C ha₀ ha hb hy
  have hA : ∀ x ∈ orth (Fin 2), bareA2 d ![a, b, x 0, x 1] = _ :=
    fun x hx => bareA2_eq ha hb hx
  refine ⟨?_, ?_, ?_⟩
  · exact IntegrableOn.congr_fun (i4.const_mul (-(d - 1) * (d - 2))).ofReal
      (fun y hy => (hC y hy).symm) measurableSet_orth
  · exact IntegrableOn.congr_fun (S.integrable valueP).ofReal (fun x hx => (hA x hx).symm)
      measurableSet_orth
  · rw [setIntegral_congr_fun measurableSet_orth hC, setIntegral_congr_fun measurableSet_orth hA,
      integral_complex_ofReal, integral_complex_ofReal, integral_const_mul]
    change ((_ * ∫ y in orth (Fin 3), soft d a₀ (y 0) *
      (dataP.eval (S.pt (inn y)) * S.w (inn y)) : ℝ) : ℂ) = _ * ((S.val valueP : ℝ) : ℂ)
    rw [e4, e3, show (∫ x in orth (Fin 2), dataP.eval (S.pt x) * S.w x) = S.val dataP from rfl,
      e2]
    push_cast
    ring

end QED.ThreeLoopE.SetEF3j.LetC
