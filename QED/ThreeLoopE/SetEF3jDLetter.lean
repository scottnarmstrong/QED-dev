/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jCLetter
public import QED.ThreeLoopE.SetEF3jSharpDefs
public import QED.ThreeLoopE.SetEOneWard
import QED.ThreeLoopE.SetESplitFubini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The letters `D` and `AD` of f3j at fixed photon parameters

The numerator `jpD` is the product of `jpH`, a function of the line `5`, and `jpE34`, a function of
the lines `3, 4`; the shift of the line `4` is absent. So both terms are a one-loop integral with
the photon `2` times the massive rainbow block of the lines `3, 4` with the photons `0, 1`.

* `val_E34`: the block. Two integrations by parts reduce it to `16` times the scalar integral
  `scal`.
* `integral_letD`: the value of `D`.
* `integral_letAD`: `AD` vanishes, because its one-loop integral does.
-/

public section

open MeasureTheory Set Real Filter QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.SetEF3j.LetD

open Engine Engine.CPoly Engine.Rainbow OneFix J2aFix OneBlock LetC

variable {d a₀ a b : ℝ}

/-! ### The certificate of the block -/

/-- The labels `v ^ j w ^ k y ^ b z ^ c` in the names of the rainbow block of the lines `3, 4`. -/
@[expose] def rel (l : LinComb) : LinComb := l.map fun t => match t.1 with
  | [_, j, k, _, c, b] => ([j, k, 0, b, 0, c], t.2)
  | _ => t

/-- The labels have no `u` and no `x`, and no negative exponents. -/
@[expose] def ShapeD (l : LinComb) : Prop := (l.all fun t => match t.1 with
    | [i, j, k, a, c, b] => intIsZero i && Int.ble' 0 j && Int.ble' 0 k && intIsZero a &&
        Int.ble' 0 c && Int.ble' 0 b
    | _ => false) = true

theorem shapeD : ShapeD jpE34 := by unfold ShapeD; decide +kernel

/-- The numerator of the block, with the powers `p ^ 2 q ^ 2`. -/
@[expose] def dataD : CPoly := mulT ([0, 0, 1], 1) (labsP (rel jpE34))

/-- The certificate: `dataD` is `16 p q` up to two integrations by parts. -/
@[expose] def cert : LetterCert where
  data := dataD
  kNum := [([], 16)]
  kDen := [([], 1)]
  value := [([0, 1, 1], 1)]
  prim := [(0, [([0, 1, 1], -8)]),
    (1, [([0, 2, 2, 0, 1], -8), ([0, 2, 3, 0, 2], 4), ([0, 2, 3, 1, 1], 8),
      ([0, 2, 4, 1, 2], -8), ([0, 2, 5, 2, 2], 4), ([0, 3, 1, 0, 1], -8), ([0, 3, 2, 0, 2], 8),
      ([0, 3, 3, 1, 2], -8), ([0, 4, 1, 0, 2], 4), ([1, 2, 1, 0, 1], -4)])]
  mult := []

theorem cert_check : cert.check table = true := by decide +kernel

/-- The scalar integral of the massive rainbow with both electron lines doubled. -/
@[expose] noncomputable def scal (d a b : ℝ) : ℝ :=
  ∫ x in orth (Fin 2), x 0 * x 1 * wt d a b x

theorem val_E34 (hd : 0 < d) (ha₀ : 0 < a₀) (ha : 0 < a) :
    IntegrableOn (fun x : Fin 2 → ℝ => dataD.eval (fun j => at' d a₀ a j x) * wt d a₀ a x)
      (orth (Fin 2)) ∧
    ∫ x in orth (Fin 2), dataD.eval (fun j => at' d a₀ a j x) * wt d a₀ a x =
      16 * scal d a₀ a := by
  obtain ⟨i, e⟩ := val_of_check (C := cert) (k := 16) rfl rfl cert_check rfl rfl
    (block hd.le ha₀ ha)
  refine ⟨i, e.trans ?_⟩
  rw [scal, Block.val]
  push_cast
  refine congrArg _ (integral_congr_ae (.of_forall fun (x : Fin 2 → ℝ) => ?_))
  have h : cert.value.eval ((block hd.le ha₀ ha).pt x) = x 0 * x 1 := by
    change CPoly.eval [([0, 1, 1], 1)] (fun j => at' d a₀ a j x) = _
    simp [Mono.eval, at']
  exact congrArg (· * _) h

/-! ### The one-loop factors -/

/-- The value of `jpH`. -/
@[expose] noncomputable def hN (d u x : ℝ) : ℝ :=
  u * (4 * (d - 2) - (d ^ 2 - 4) * x) + (2 * d - 4) * x ^ 3 - 8 * x

local macro "tame" h:term : tactic => `(tactic| repeat' first
  | exact Tame.inv $h | exact Tame.div $h | exact Tame.id | exact Tame.const _
  | apply Tame.pow | apply Tame.mul | apply Tame.sub | apply Tame.add)

theorem integral_H (hd : 0 < d) (hb : 0 < b) :
    IntegrableOn (fun s => s * hN d (b + s)⁻¹ (s / (b + s)) * oneW d b s) (Ioi 0) ∧
    ∫ s in Ioi 0, s * hN d (b + s)⁻¹ (s / (b + s)) * oneW d b s = -2 * fFix d b := by
  have tH : Tame fun s => s * hN d (b + s)⁻¹ (s / (b + s)) := by unfold hN; tame hb
  have tF : Tame fun s => s * (4 * (s / (b + s)) - 2 * (d - 2) * (s / (b + s)) ^ 2) := by
    tame hb
  have tG : Tame fun s => 2 * (d - 2) * s ^ 2 * (b + s)⁻¹ := by tame hb
  refine ⟨tH.integrableOn hd hb, ?_⟩
  have h := integral_primitive hd hb tG (tH.add ((Tame.const 2).mul tF)) fun s hs => by
    have hV : b + s ≠ 0 := (add_pos hb hs).ne'
    refine ⟨_, (((hasDerivAt_pow 2 s).const_mul (2 * (d - 2))).fun_mul
      (((hasDerivAt_id' s).const_add b).fun_inv hV)), ?_⟩
    simp only [hN]
    field_simp
    push_cast
    ring
  rw [integral_comb hd hb tH tF] at h
  rw [fFix]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    neg_zero] at h
  linarith

/-- The value of the part of `jpH` of degree one in `u`. -/
@[expose] noncomputable def hU (d u x : ℝ) : ℝ := u * (4 * (d - 2) + -(d ^ 2 - 4) * x)

theorem integral_HU (hd : 2 < d) (hb : 0 < b) :
    IntegrableOn (fun s => s * hU d (b + s)⁻¹ (s / (b + s)) * (b + s) ^ (-(d / 2))) (Ioi 0) ∧
    ∫ s in Ioi 0, s * hU d (b + s)⁻¹ (s / (b + s)) * (b + s) ^ (-(d / 2)) = 0 := by
  obtain ⟨i, e⟩ := integral_sharp hd hb (4 * (d - 2)) (-(d ^ 2 - 4))
  refine ⟨i, e.trans ?_⟩
  have h1 : d - 2 ≠ 0 := by linarith
  have h2 : d + 2 ≠ 0 := by linarith
  have h3 : d ≠ 0 := by linarith
  field_simp
  ring

/-! ### Fubini -/

/-- The parameters of the lines `3, 4`. -/
@[expose] def out (y : Fin 3 → ℝ) : Fin 2 → ℝ := ![y 0, y 1]

theorem out_mem {y : Fin 3 → ℝ} (hy : y ∈ orth (Fin 3)) : out y ∈ orth (Fin 2) :=
  mem_orth.2 fun i => by fin_cases i; exacts [mem_orth.1 hy 0, mem_orth.1 hy 1]

/-- A product of a function of the last parameter and a function of the two others. -/
theorem integral_split21 {F : ℝ → ℝ} {H : (Fin 2 → ℝ) → ℝ} (hF : IntegrableOn F (Ioi 0))
    (hH : IntegrableOn H (orth (Fin 2))) :
    IntegrableOn (fun y => F (y 2) * H (out y)) (orth (Fin 3)) ∧
      ∫ y in orth (Fin 3), F (y 2) * H (out y) =
        (∫ f in Ioi 0, F f) * ∫ x in orth (Fin 2), H x := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have e1 (y : Fin 3 → ℝ) : e y = (y 2, out y) :=
    Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
  have hp : orth (Fin 3) = e ⁻¹' (Ioi 0 ×ˢ orth (Fin 2)) := by
    ext y
    rw [mem_preimage, e1, mem_prod, mem_orth, mem_orth, Fin.forall_fin_succ]
    simp [out, Fin.forall_fin_succ]
    tauto
  have hi : IntegrableOn (fun z : ℝ × (Fin 2 → ℝ) => F z.1 * H z.2) (Ioi 0 ×ˢ orth (Fin 2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hF hH
  have h1 : (fun y : Fin 3 → ℝ => F (y 2) * H (out y)) = (fun z => F z.1 * H z.2) ∘ e :=
    funext fun y => by rw [Function.comp_apply, e1]
  refine ⟨?_, ?_⟩
  · rw [h1, hp]; exact (he.integrableOn_comp_preimage e.measurableEmbedding).2 hi
  · rw [← setIntegral_prod_mul, ← Measure.volume_eq_prod, h1, hp,
      ← he.setIntegral_preimage_emb e.measurableEmbedding]
    rfl

/-! ### The integrands -/

/-- The block variables of the lines `1, 3, 4, 0` without the shift of the line `4`. -/
theorem blk_eq0 (ha : 0 < a) {y : Fin 3 → ℝ} (hy : y ∈ orth (Fin 3)) :
    (jdW 0 (par a₀ a b y))⁻¹ = uF a (y 1) ∧ (jdT 0 1 (par a₀ a b y))⁻¹ = vF a₀ a (y 0) (y 1) ∧
    jdB 0 (par a₀ a b y) / jdW 0 (par a₀ a b y) = xF a (y 1) ∧
    jdC 0 1 (par a₀ a b y) / jdT 0 1 (par a₀ a b y) = yF a₀ a (y 0) (y 1) ∧
    jdW 0 (par a₀ a b y) * jdT 0 1 (par a₀ a b y) = sym a₀ a (y 0) (y 1) := by
  have h1 := mem_orth.1 hy 1
  have hB : a + y 1 ≠ 0 := (add_pos ha h1).ne'
  have e1 : jdB 0 (par a₀ a b y) = y 1 := by simp [jdB, par]
  have e2 : jdW 0 (par a₀ a b y) = a + y 1 := by rw [jdW, e1]; rfl
  have e3 : jdC 0 1 (par a₀ a b y) = y 0 + a * xF a (y 1) := by
    rw [jdC, e1, e2, one_mul, mul_div_assoc, xF, uF, div_eq_mul_inv]; rfl
  have e4 : jdT 0 1 (par a₀ a b y) = a₀ + y 0 + a * xF a (y 1) := by
    rw [jdT, e3, ← add_assoc]; rfl
  refine ⟨by rw [e2, uF], by rw [e4, vF], by rw [e1, e2, xF, uF, div_eq_mul_inv],
    by rw [e3, e4, yF, vF, div_eq_mul_inv], ?_⟩
  rw [e2, e4, xF, uF, sym]
  field_simp

/-- The exponent of the lines `3, 4`. -/
theorem exp_eq0 (ha : 0 < a) {y : Fin 3 → ℝ} (hy : y ∈ orth (Fin 3)) :
    jdB 0 (par a₀ a b y) ^ 2 / jdW 0 (par a₀ a b y) +
      jdC 0 1 (par a₀ a b y) ^ 2 / jdT 0 1 (par a₀ a b y) = phi a₀ a (y 0) (y 1) := by
  obtain ⟨-, -, e3, e4, -⟩ := blk_eq0 (a₀ := a₀) (b := b) ha hy
  have h0 := mem_orth.1 hy 0
  have h1 := mem_orth.1 hy 1
  have hB : a + y 1 ≠ 0 := (add_pos ha h1).ne'
  have e1 : jdB 0 (par a₀ a b y) = y 1 := by simp [jdB, par]
  have e5 : jdC 0 1 (par a₀ a b y) = y 0 + a * xF a (y 1) := by
    rw [jdC, e1, jdW, e1, one_mul, mul_div_assoc, xF, uF, div_eq_mul_inv]; rfl
  rw [sq (jdB 0 _), sq (jdC 0 1 _), mul_div_assoc, mul_div_assoc, e3, e4, e1, e5, phi, xF, uF]
  field_simp
  ring

theorem jpEv_D (ha : 0 < a) {y : Fin 3 → ℝ} (hy : y ∈ orth (Fin 3)) {l : LinComb}
    (hs : ShapeD l) : jpEv d 0 1 (par a₀ a b y) l = (LinComb.eval (lv (uF a (y 1))
      (vF a₀ a (y 0) (y 1)) (xF a (y 1)) (yF a₀ a (y 0) (y 1))) d (rel l) : ℝ) := by
  obtain ⟨e1, e2, e3, e4, -⟩ := blk_eq0 (a₀ := a₀) (b := b) ha hy
  rw [ShapeD, List.all_eq_true] at hs
  unfold jpEv rel
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, LinComb.eval_cons, LinComb.eval_cons,
      ih fun t ht => hs t (List.mem_cons_of_mem _ ht)]
    have h := hs t List.mem_cons_self
    obtain ⟨t, c⟩ := t
    push_cast
    simp only at h
    split at h
    · rename_i i j k m n l'
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hi, hj⟩, hk⟩, hm⟩, hn⟩, hl⟩ := h
      obtain rfl := eq_zero_of_intIsZero hi
      obtain rfl := eq_zero_of_intIsZero hm
      have z (i : ℤ) (h : Int.ble' 0 i = true) (r : ℝ) : r ^ i = r ^ i.toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.ble'_eq_true _ _ ▸ h)]
      simp only
      rw [eval_ofReal]
      congr 2
      simp only [jpJ, jdMon, zpow_zero, mul_one, one_mul, lv, e1, e2, e3, e4, z j hj, z k hk,
        z n hn, z l' hl]
    · cases h

theorem eval_dataD (ha : 0 < a) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    dataD.eval (fun j => at' d a₀ a j x) = x 0 ^ 2 * x 1 ^ 2 *
      LinComb.eval (lv (uF a (x 1)) (vF a₀ a (x 0) (x 1)) (xF a (x 1)) (yF a₀ a (x 0) (x 1))) d
        (rel jpE34) := by
  rw [dataD, CPoly.eval_mulT, eval_labsP ha hx]
  simp [Mono.eval, at']
  ring

theorem len_D : ∀ t ∈ jpE34, t.1.length = 6 := fun t ht => by
  have h := List.all_eq_true.1 (show ShapeD _ from shapeD) t ht
  split at h
  · rename_i e; rw [e]; rfl
  · cases h

theorem jpEv_H {α : Fin 6 → ℝ} :
    jpEv d 0 1 α jpH = (hN d (jV α)⁻¹ (α 5 / jV α) : ℝ) := by
  simp [jpEv, jpH, jpJ, jdMon, zpow_ofNat, hN]; ring

theorem jpEv_HU {α : Fin 6 → ℝ} :
    jpEv d 0 1 α (jpU jpH) = (hU d (jV α)⁻¹ (α 5 / jV α) : ℝ) := by
  have : jpU jpH = [([1, 0, 0, 0, 0, 0], [-8, 4]), ([1, 0, 0, 1, 0, 0], [4, 0, -1])] := by
    decide +kernel
  rw [this]
  simp [jpEv, jpJ, jdMon, zpow_ofNat, hU]; ring

theorem jpEv_smul {z : ℂ} {σ τ : ℝ} {α : Fin 6 → ℝ} (c : Poly) (l : LinComb) :
    jpEv z σ τ α (LinComb.smul c l) = Poly.eval z c * jpEv z σ τ α l := LinComb.eval_smul _ _ _ _

theorem prod_eq (y : Fin 3 → ℝ) : (∏ i, (par a₀ a b y i : ℂ) ^ (jNu i - 1)) =
    (y 0 ^ 2 * (y 1 ^ 2 * y 2) : ℝ) := by
  simp [Fin.prod_univ_succ, par, jNu]

theorem jsTerm_D (ha₀ : 0 < a₀) (ha : 0 < a) (hb : 0 < b) {y : Fin 3 → ℝ}
    (hy : y ∈ orth (Fin 3)) : jsTerm .D d (par a₀ a b y) =
      (-(d - 1) * (d - 2) * 16 * (y 2 * hN d (b + y 2)⁻¹ (y 2 / (b + y 2)) * oneW d b (y 2) *
        (dataD.eval (fun j => at' d a₀ a j (out y)) * wt d a₀ a (out y))) : ℝ) := by
  have hp := par_pos ha₀ ha hb hy
  have hV : 0 < b + y 2 := add_pos hb (mem_orth.1 hy 2)
  have hS := sym_pos ha₀ ha (mem_orth.1 hy 0) (mem_orth.1 hy 1)
  have eV : jV (par a₀ a b y) = b + y 2 := rfl
  have eU : jForU .D (par a₀ a b y) = (b + y 2) * sym a₀ a (y 0) (y 1) := by
    rw [← (blk_eq0 (a₀ := a₀) (b := b) ha hy).2.2.2.2, ← eV, ← mul_assoc]; rfl
  have eE : jsE true true 0 1 (par a₀ a b y) = y 2 ^ 2 / (b + y 2) + phi a₀ a (y 0) (y 1) := by
    rw [← exp_eq0 (b := b) ha hy, ← add_assoc]; rfl
  have hN' : jsNum .D (d : ℂ) (par a₀ a b y) = 1 *
      ((Real.exp (-jsE true true 0 1 (par a₀ a b y)) : ℂ) *
        jpEv d 0 1 (par a₀ a b y) (LinComb.smul [16] (jpMul jpH jpE34))) := rfl
  rw [jsTerm, prod_eq, hN', jpEv_smul, jpEv_mul' hp le_rfl zero_le_one (by decide) len_D,
    jpEv_D ha hy shapeD, jpEv_H, eU, eE, eV,
    show (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (mul_pos hV hS).le, mul_rpow hV.le hS.le, neg_add, Real.exp_add,
    eval_dataD ha (out_mem hy)]
  simp only [out, wt, oneW, par, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Poly.eval_cons, Poly.eval_nil]
  push_cast
  ring

theorem jsPh_AD : jsPh .AD = LinComb.smul [32] (jpMul (jpU jpH) jpE34) := by decide +kernel

theorem jsTerm_AD (ha₀ : 0 < a₀) (ha : 0 < a) (hb : 0 < b) {y : Fin 3 → ℝ}
    (hy : y ∈ orth (Fin 3)) : jsTerm .AD d (par a₀ a b y) =
      (-(d - 1) * (d - 2) * 16 * Real.exp (-b) *
        (y 2 * hU d (b + y 2)⁻¹ (y 2 / (b + y 2)) * (b + y 2) ^ (-(d / 2)) *
        (dataD.eval (fun j => at' d a₀ a j (out y)) * wt d a₀ a (out y))) : ℝ) := by
  have hp := par_pos ha₀ ha hb hy
  have hV : 0 < b + y 2 := add_pos hb (mem_orth.1 hy 2)
  have hS := sym_pos ha₀ ha (mem_orth.1 hy 0) (mem_orth.1 hy 1)
  have eV : jV (par a₀ a b y) = b + y 2 := rfl
  have eU : jForU .AD (par a₀ a b y) = (b + y 2) * sym a₀ a (y 0) (y 1) := by
    rw [← (blk_eq0 (a₀ := a₀) (b := b) ha hy).2.2.2.2, ← eV, ← mul_assoc]; rfl
  have eE : jsE false true 0 1 (par a₀ a b y) = b + phi a₀ a (y 0) (y 1) := by
    rw [← exp_eq0 (b := b) ha hy, ← add_assoc]; rfl
  have hN' : jsNum .AD (d : ℂ) (par a₀ a b y) = 1 * (1 / 2 *
      ((Real.exp (-jsE true true 0 1 (par a₀ a b y)) : ℂ) * jpEv d 0 1 (par a₀ a b y) (jsOs .AD) +
      (Real.exp (-jsE false true 0 1 (par a₀ a b y)) : ℂ) *
        jpEv d 0 1 (par a₀ a b y) (jsPh .AD))) := rfl
  have h0 : jsOs .AD = [] := by decide +kernel
  rw [jsTerm, prod_eq, hN', h0, jsPh_AD]
  have h1 : jpEv d 0 1 (par a₀ a b y) [] = 0 := rfl
  rw [h1, jpEv_smul, jpEv_mul' hp le_rfl zero_le_one (by decide +kernel) len_D,
    jpEv_D ha hy shapeD, jpEv_HU,
    eU, eE, eV, show (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (mul_pos hV hS).le, mul_rpow hV.le hS.le, neg_add, Real.exp_add,
    eval_dataD ha (out_mem hy)]
  simp only [out, wt, par, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Poly.eval_cons, Poly.eval_nil]
  push_cast
  ring

/-! ### The integrals -/

/-- **The letter `D` of f3j** at fixed photon parameters. -/
theorem integral_letD (hd : 0 < d) (ha₀ : 0 < a₀) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : Fin 3 → ℝ => jsTerm .D d ![a₀, a, b, y 0, y 1, y 2]) (orth (Fin 3)) ∧
    ∫ y in orth (Fin 3), jsTerm .D d ![a₀, a, b, y 0, y 1, y 2] =
      (512 * (d - 1) * (d - 2) * (fFix d b * scal d a₀ a) : ℝ) := by
  obtain ⟨i1, e1⟩ := val_E34 hd ha₀ ha
  obtain ⟨i2, e2⟩ := integral_H hd hb
  obtain ⟨i, e⟩ := integral_split21 i2 i1
  have hC : ∀ y ∈ orth (Fin 3), jsTerm .D d ![a₀, a, b, y 0, y 1, y 2] = _ :=
    fun y hy => jsTerm_D ha₀ ha hb hy
  refine ⟨IntegrableOn.congr_fun (i.const_mul _).ofReal (fun y hy => (hC y hy).symm)
    measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth hC, integral_complex_ofReal, integral_const_mul,
    e, e1, e2]
  congr 1
  ring

/-- **The letter `AD` of f3j vanishes** at fixed photon parameters. -/
theorem integral_letAD (hd : 2 < d) (ha₀ : 0 < a₀) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : Fin 3 → ℝ => jsTerm .AD d ![a₀, a, b, y 0, y 1, y 2])
      (orth (Fin 3)) ∧
    ∫ y in orth (Fin 3), jsTerm .AD d ![a₀, a, b, y 0, y 1, y 2] = 0 := by
  obtain ⟨i1, -⟩ := val_E34 (by linarith : 0 < d) ha₀ ha
  obtain ⟨i2, e2⟩ := integral_HU hd hb
  obtain ⟨i, e⟩ := integral_split21 i2 i1
  have hC : ∀ y ∈ orth (Fin 3), jsTerm .AD d ![a₀, a, b, y 0, y 1, y 2] = _ :=
    fun y hy => jsTerm_AD ha₀ ha hb hy
  refine ⟨IntegrableOn.congr_fun (i.const_mul _).ofReal (fun y hy => (hC y hy).symm)
    measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth hC, integral_complex_ofReal, integral_const_mul,
    e, e2, zero_mul, mul_zero, Complex.ofReal_zero]

end QED.ThreeLoopE.SetEF3j.LetD
