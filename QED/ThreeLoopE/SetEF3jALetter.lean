/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jARow
public import QED.ThreeLoopE.SetEMassBlock
import QED.ThreeLoopE.SetEF3jPCLetter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The letter `A` of f3j at fixed photon parameters

`integral_letA`: the term of the forest `A` has two rows.

* On-shell row: the one-loop mass function `m1Fix` of the photon `2` times the integral of `jMN`
  over the massive two-loop block of the photons `0, 1`.
* Photon-damped row: `b ^ (1 - d / 2) * exp (-b)` for the photon `2` times the integral of the bare
  term of `a₂` in the family f2b.
-/

public section

open MeasureTheory Set Real Filter QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.SetEF3j.LetA

open Engine Engine.CPoly Engine.Rainbow OneFix J2aFix OneBlock LetC LetD

variable {d a₀ a b : ℝ}

/-! ### The massive block in the variables of the rainbow -/

/-- The momenta of the lines `3, 4`. -/
@[expose] def qA : List (ℤ × ℤ) := [(1, 0), (1, 1)]

theorem loopS_eq (ha₀ : 0 < a₀) (ha : 0 < a) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    loopS (vtxU qA) (vtxV qA) a₀ a x 0 = yF a₀ a (x 0) (x 1) ∧
    loopS (vtxU qA) (vtxV qA) a₀ a x 1 = xF a (x 1) * (1 - yF a₀ a (x 0) (x 1)) := by
  obtain ⟨r0, r1, r2⟩ := LetPC.loopR_eq ha₀ ha hx
  have h1 := mem_orth.1 hx 1
  have hB : a + x 1 ≠ 0 := (add_pos ha h1).ne'
  have hT : a₀ + x 0 + a * (x 1 * (a + x 1)⁻¹) ≠ 0 := by
    have := mem_orth.1 hx 0
    positivity
  have s0 : ∑ i : Fin 2, x i * vtxU qA i = x 0 + x 1 := by simp [vtxU, qA, Fin.sum_univ_succ]
  have s1 : ∑ i : Fin 2, x i * vtxV qA i = x 1 := by simp [vtxV, qA, Fin.sum_univ_succ]
  constructor
  · refine (congrArg₂ (· + ·) (congrArg₂ (· * ·) r0 s0) (congrArg₂ (· * ·) r1 s1)).trans ?_
    simp only [yF, vF, xF, uF]
    field_simp
    ring
  · refine (congrArg₂ (· + ·) (congrArg₂ (· * ·) r1 s0) (congrArg₂ (· * ·) r2 s1)).trans ?_
    simp only [yF, vF, xF, uF]
    field_simp
    ring

/-- The weight of the massive block is that of the rainbow block. -/
theorem massTwoW_eq (ha₀ : 0 < a₀) (ha : 0 < a) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    massTwoW qA a₀ a (d / 2) x = wt d a₀ a x := by
  obtain ⟨e0, e1⟩ := loopS_eq ha₀ ha hx
  have s0 : ∑ i : Fin 2, x i * vtxU qA i = x 0 + x 1 := by simp [vtxU, qA, Fin.sum_univ_succ]
  have s1 : ∑ i : Fin 2, x i * vtxV qA i = x 1 := by simp [vtxV, qA, Fin.sum_univ_succ]
  have hF : loopF (vtxU qA) (vtxV qA) a₀ a x = phi a₀ a (x 0) (x 1) :=
    congrArg₂ (· + ·) (congrArg₂ (· * ·) s0 e0) (congrArg₂ (· * ·) s1 e1)
  exact congrArg₂ (fun z w : ℝ => z ^ (-(d / 2)) * Real.exp (-w)) (LetPC.loopU_eq x) hF

/-- The atoms of the massive block that occur in `jMN`. -/
theorem atoms_eq (ha₀ : 0 < a₀) (ha : 0 < a) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) (s : ℝ) :
    mtAtom qA a₀ a s 0 x = x 0 ∧ mtAtom qA a₀ a s 1 x = x 1 ∧
    mtAtom qA a₀ a s 4 x = vF a₀ a (x 0) (x 1) ∧
    mtAtom qA a₀ a s 5 x = uF a (x 1) + (x 1) ^ 2 * uF a (x 1) ^ 2 * vF a₀ a (x 0) (x 1) ∧
    mtAtom qA a₀ a s 6 x = xF a (x 1) * (1 - yF a₀ a (x 0) (x 1)) ∧
    mtAtom qA a₀ a s 7 x = yF a₀ a (x 0) (x 1) ∧
    mtAtom qA a₀ a s 8 x = -(x 1 * uF a (x 1) * vF a₀ a (x 0) (x 1)) ∧
    mtAtom qA a₀ a s 9 x = s := by
  obtain ⟨r0, r1, r2⟩ := LetPC.loopR_eq ha₀ ha hx
  obtain ⟨e0, e1⟩ := loopS_eq ha₀ ha hx
  have h (i : ℕ) := mtAtom_add (q := qA) (a := a₀) (b := a) (s := s) i x
  exact ⟨mtAtom_x (q := qA) ⟨0, by decide⟩ x, mtAtom_x (q := qA) ⟨1, by decide⟩ x,
    (h 2).trans r0, (h 3).trans r2, (h 4).trans e1, (h 5).trans e0, (h 6).trans r1, h 7⟩

/-- `yP` is the mean of the outer line. -/
theorem eval_yP' (ha : 0 < a) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    yP.eval (fun j => at' d a₀ a j x) = yF a₀ a (x 0) (x 1) := by
  have hB : a + x 1 ≠ 0 := (add_pos ha (mem_orth.1 hx 1)).ne'
  simp only [yP, eval_cons, eval_nil, Mono.eval, at', yF, xF, uF]
  field_simp
  push_cast
  ring

theorem eval_jMN (ha₀ : 0 < a₀) (ha : 0 < a) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    jMN.eval (fun i => mtAtom qA a₀ a (d / 2) i x) =
      (d - 1) * (d - 2) / 2 * (dat jsDel).eval fun j => at' d a₀ a j x := by
  have h := eval_eq_zero_of_allZero jMN_ok fun j => at' d a₀ a j x
  rw [eval_sub, CPoly.eval_subst, CPoly.eval_mul, sub_eq_zero] at h
  have hc : cM.eval (fun j => at' d a₀ a j x) = (d - 1) * (d - 2) / 2 := by
    simp [cM, Mono.eval, at']; ring
  rw [← hc, ← h]
  obtain ⟨k0, k1, k4, k5, k6, k7, k8, k9⟩ := atoms_eq ha₀ ha hx (d / 2)
  have hy := eval_yP' (d := d) (a₀ := a₀) ha hx
  refine CPoly.eval_of_usesOnly jMN_uses fun i hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [k0]; simp [toRb, at', Mono.eval]
  · rw [k1]; simp [toRb, at', Mono.eval]
  · rw [k4]; simp [toRb, at', Mono.eval]
  · rw [k5]; simp [toRb, at', Mono.eval, mul_assoc]
  · rw [k6]
    simp only [toRb, eval_mul, eval_sub, hy]
    simp [xP, at', Mono.eval, xF]
  · rw [k7]; exact hy.symm
  · rw [k8]; simp [toRb, at', Mono.eval, mul_assoc]
  · rw [k9]; simp [toRb, at', Mono.eval]

theorem eval_dat (ha : 0 < a) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) (l : LinComb) :
    (dat l).eval (fun j => at' d a₀ a j x) = x 0 ^ 2 * x 1 ^ 2 *
      LinComb.eval (lv (uF a (x 1)) (vF a₀ a (x 0) (x 1)) (xF a (x 1)) (yF a₀ a (x 0) (x 1))) d
        (rel l) := by
  rw [dat, CPoly.eval_mulT, eval_labsP ha hx]
  simp [Mono.eval, at']
  ring

/-! ### The one-loop factors -/

/-- The value of `rhoF`. -/
@[expose] noncomputable def rN (d u x : ℝ) : ℝ :=
  8 * x + (4 * d - 12) * x ^ 2 + (4 - 2 * d) * x ^ 3 + u * (4 + (d ^ 2 - 4) * x)

local macro "tame" h:term : tactic => `(tactic| repeat' first
  | exact Tame.inv $h | exact Tame.div $h | exact Tame.id | exact Tame.const _
  | apply Tame.pow | apply Tame.mul | apply Tame.sub | apply Tame.add)

theorem integral_R (hd : 0 < d) (hb : 0 < b) :
    IntegrableOn (fun s => s * rN d (b + s)⁻¹ (s / (b + s)) * oneW d b s) (Ioi 0) ∧
    ∫ s in Ioi 0, s * rN d (b + s)⁻¹ (s / (b + s)) * oneW d b s = m1Fix d b := by
  have tR : Tame fun s => s * rN d (b + s)⁻¹ (s / (b + s)) := by unfold rN; tame hb
  have tF : Tame fun s => s * ((2 * d - 2) * (b + s)⁻¹ + 4 * (s / (b + s)) -
    2 * (s / (b + s)) ^ 2) := by tame hb
  have tG : Tame fun s => -2 * (d - 2) * s ^ 2 * (b + s)⁻¹ := by tame hb
  refine ⟨tR.integrableOn hd hb, ?_⟩
  have h := integral_primitive hd hb tG (tR.add ((Tame.const (-2)).mul tF)) fun s hs => by
    have hV : b + s ≠ 0 := (add_pos hb hs).ne'
    refine ⟨_, (((hasDerivAt_pow 2 s).const_mul (-2 * (d - 2))).fun_mul
      (((hasDerivAt_id' s).const_add b).fun_inv hV)), ?_⟩
    simp only [rN]
    field_simp
    push_cast
    ring
  rw [integral_comb hd hb tR tF, integral_m_two hd hb] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    neg_zero] at h
  linarith

/-- The two integrals of the photon-damped row. -/
theorem integral_ph (hd : 2 < d) (hb : 0 < b) (p q : ℝ) :
    IntegrableOn (fun s => s * ((b + s)⁻¹ * (p + q * (s / (b + s)))) * (b + s) ^ (-(d / 2)))
      (Ioi 0) ∧
    ∫ s in Ioi 0, s * ((b + s)⁻¹ * (p + q * (s / (b + s)))) * (b + s) ^ (-(d / 2)) =
      4 / ((d + 2) * d * (d - 2)) * ((d + 2) * p + 4 * q) * shFix d b := by
  obtain ⟨i, e⟩ := integral_sharp hd hb p q
  refine ⟨i, e.trans ?_⟩
  have h1 : d - 2 ≠ 0 := by linarith
  have h2 : d + 2 ≠ 0 := by linarith
  have h3 : d ≠ 0 := by linarith
  rw [shFix]
  field_simp
  ring

/-! ### The integrand -/

theorem jpEv_R {α : Fin 6 → ℝ} :
    jpEv d 0 1 α rhoF = (rN d (jV α)⁻¹ (α 5 / jV α) : ℝ) := by
  simp [jpEv, rhoF, jpJ, jdMon, zpow_ofNat, rN]; ring

theorem len_of {l : LinComb} (h : ShapeD l) : ∀ t ∈ l, t.1.length = 6 := fun t ht => by
  have h := List.all_eq_true.1 h t ht
  split at h
  · rename_i e; rw [e]; rfl
  · cases h

/-- The values of the numerators `N₀, N₁, Δ` over the block of the lines `3, 4`. -/
@[expose] noncomputable def bl (l : LinComb) (d a₀ a : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (dat l).eval (fun j => at' d a₀ a j x) * wt d a₀ a x

theorem bl_eq (ha : 0 < a) {y : Fin 3 → ℝ} (hy : y ∈ orth (Fin 3)) {l : LinComb}
    (h : ShapeD l) : ((y 0 ^ 2 * y 1 ^ 2 : ℝ) : ℂ) * jpEv d 0 1 (par a₀ a b y) l *
      (wt d a₀ a (out y) : ℝ) = (bl l d a₀ a (out y) : ℝ) := by
  rw [jpEv_D ha hy h, bl, eval_dat ha (out_mem hy)]
  simp only [out, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

theorem jsTerm_A (ha₀ : 0 < a₀) (ha : 0 < a) (hb : 0 < b) {y : Fin 3 → ℝ}
    (hy : y ∈ orth (Fin 3)) : jsTerm .A d (par a₀ a b y) =
      (-(d - 1) * (d - 2) / 2 * (y 2 * rN d (b + y 2)⁻¹ (y 2 / (b + y 2)) * oneW d b (y 2) *
          bl jsDel d a₀ a (out y) + Real.exp (-b) *
        (y 2 * ((b + y 2)⁻¹ * (1 + 0 * (y 2 / (b + y 2)))) * (b + y 2) ^ (-(d / 2)) *
            bl ph0 d a₀ a (out y) +
          y 2 * ((b + y 2)⁻¹ * (0 + 1 * (y 2 / (b + y 2)))) * (b + y 2) ^ (-(d / 2)) *
            bl ph1 d a₀ a (out y))) : ℝ) := by
  have hp := par_pos ha₀ ha hb hy
  have hV : 0 < b + y 2 := add_pos hb (mem_orth.1 hy 2)
  have hS := sym_pos ha₀ ha (mem_orth.1 hy 0) (mem_orth.1 hy 1)
  have eV : jV (par a₀ a b y) = b + y 2 := rfl
  have eU : jForU .A (par a₀ a b y) = (b + y 2) * sym a₀ a (y 0) (y 1) := by
    rw [← (blk_eq0 (a₀ := a₀) (b := b) ha hy).2.2.2.2, ← eV, ← mul_assoc]; rfl
  have eE : jsE true true 0 1 (par a₀ a b y) = y 2 ^ 2 / (b + y 2) + phi a₀ a (y 0) (y 1) := by
    rw [← exp_eq0 (b := b) ha hy, ← add_assoc]; rfl
  have eE' : jsE false true 0 1 (par a₀ a b y) = b + phi a₀ a (y 0) (y 1) := by
    rw [← exp_eq0 (b := b) ha hy, ← add_assoc]; rfl
  have hN : jsNum .A (d : ℂ) (par a₀ a b y) = 1 * (1 / 2 *
      ((Real.exp (-jsE true true 0 1 (par a₀ a b y)) : ℂ) * jpEv d 0 1 (par a₀ a b y) (jsOs .A) +
      (Real.exp (-jsE false true 0 1 (par a₀ a b y)) : ℂ) *
        jpEv d 0 1 (par a₀ a b y) (jsPh .A))) := rfl
  have hadd (l m : LinComb) : jpEv d 0 1 (par a₀ a b y) (LinComb.add l m) =
      jpEv d 0 1 (par a₀ a b y) l + jpEv d 0 1 (par a₀ a b y) m := LinComb.eval_add _ _ _ _
  have u0 : jpEv d 0 1 (par a₀ a b y) [([1, 0, 0, 0, 0, 0], [1])] = ((b + y 2)⁻¹ : ℝ) := by
    simp [jpEv, jpJ, jdMon, eV]
  have u1 : jpEv d 0 1 (par a₀ a b y) [([1, 0, 0, 1, 0, 0], [1])] =
      ((b + y 2)⁻¹ * (y 2 / (b + y 2)) : ℝ) := by
    simp only [jpEv, LinComb.eval_cons, LinComb.eval_nil, jpJ, jdMon, eV]
    simp [par]
  have l0 := len_of shapePh0
  have l1 := len_of shapePh1
  rw [jsTerm, LetD.prod_eq, hN, jsOs_A, jsPh_A, hadd,
    jpEv_mul' hp le_rfl zero_le_one (by decide) (len_of shapeDel),
    jpEv_mul' hp le_rfl zero_le_one (by decide) l0,
    jpEv_mul' hp le_rfl zero_le_one (by decide) l1, jpEv_R, u0, u1, eU, eE, eE', eV,
    show (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (mul_pos hV hS).le, mul_rpow hV.le hS.le, neg_add, neg_add,
    Real.exp_add, Real.exp_add]
  have b0 := bl_eq (d := d) (a₀ := a₀) (b := b) ha hy shapeDel
  have b1 := bl_eq (d := d) (a₀ := a₀) (b := b) ha hy shapePh0
  have b2 := bl_eq (d := d) (a₀ := a₀) (b := b) ha hy shapePh1
  have hw : wt d a₀ a (out y) = sym a₀ a (y 0) (y 1) ^ (-(d / 2)) *
      Real.exp (-phi a₀ a (y 0) (y 1)) := rfl
  have h5 : par a₀ a b y 5 = y 2 := rfl
  rw [hw] at b0 b1 b2
  rw [h5]
  simp only [Complex.ofReal_mul, Complex.ofReal_add] at b0 b1 b2 ⊢
  rw [← b0, ← b1, ← b2, oneW]
  push_cast
  ring

/-! ### The integral -/

/-- The value of `rel l` through the labels of `l`. -/
theorem eval_rel (u v x y : ℝ) (l : LinComb) : LinComb.eval (lv u v x y) d (rel l) =
    LinComb.eval (fun t => LinComb.eval (lv u v x y) d (rel [(t, [1])])) d l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [LinComb.eval_cons, ← ih]
    obtain ⟨t, c⟩ := t
    simp only [rel, List.map_cons, List.map_nil, LinComb.eval_cons, LinComb.eval_nil]
    split <;> simp

/-- The division `phH_ok` for the values over the block. -/
theorem bl_phH (ha : 0 < a) {x : Fin 2 → ℝ} (hx : x ∈ orth (Fin 2)) :
    (d + 2) * bl ph0 d a₀ a x + 4 * bl ph1 d a₀ a x =
      (d + 2) * (d - 2) ^ 2 * bl phH d a₀ a x := by
  simp only [bl, eval_dat ha hx]
  rw [eval_rel _ _ _ _ ph0, eval_rel _ _ _ _ ph1, eval_rel _ _ _ _ phH]
  set J := fun t => LinComb.eval (lv (uF a (x 1)) (vF a₀ a (x 0) (x 1)) (xF a (x 1))
    (yF a₀ a (x 0) (x 1))) d (rel [(t, [1])])
  have h := congrArg (LinComb.eval J d) phH_ok
  rw [LinComb.eval_add, LinComb.eval_add, LinComb.eval_smul, LinComb.eval_smul,
    LinComb.eval_smul, LinComb.eval_nil] at h
  simp only [Poly.eval_cons, Poly.eval_nil] at h
  push_cast at h
  linear_combination (x 0 ^ 2 * x 1 ^ 2 * wt d a₀ a x) * h

/-- The photon-damped row after the integration over the line `5`. -/
theorem val_ph (hd : 0 < d) (ha₀ : 0 < a₀) (ha : 0 < a) :
    (d + 2) * (∫ x in orth (Fin 2), bl ph0 d a₀ a x) + 4 * ∫ x in orth (Fin 2), bl ph1 d a₀ a x =
      8 * (d + 2) * (d - 2) ^ 2 * (block hd.le ha₀ ha).val valueP := by
  set S := block hd.le ha₀ ha
  have h1 : ∫ x in orth (Fin 2), bl phH d a₀ a x = (8 : ℤ) * S.val valueP :=
    (val_of_check (C := cert) (D := dat phH) (V := valueP) (k := 8) (by rw [cert]) (by rw [cert])
      cert_check (by rw [cert]) (by rw [cert]) S).2
  have i0 : IntegrableOn (bl ph0 d a₀ a) (orth (Fin 2)) := S.integrable (dat ph0)
  have i1 : IntegrableOn (bl ph1 d a₀ a) (orth (Fin 2)) := S.integrable (dat ph1)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i0.const_mul _) (i1.const_mul _),
    setIntegral_congr_fun measurableSet_orth fun x hx => bl_phH ha hx, integral_const_mul, h1]
  push_cast
  ring

/-- **The letter `A` of f3j** at fixed photon parameters. -/
theorem integral_letA (hd : 2 < d) (ha₀ : 0 < a₀) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : Fin 3 → ℝ => jsTerm .A d ![a₀, a, b, y 0, y 1, y 2]) (orth (Fin 3)) ∧
    ∫ y in orth (Fin 3), jsTerm .A d ![a₀, a, b, y 0, y 1, y 2] =
      -((m1Fix d b * ∫ x in orth (Fin 2), jMN.eval (fun i => mtAtom qA a₀ a (d / 2) i x) *
          massTwoW qA a₀ a (d / 2) x : ℝ) : ℂ) -
        16 * (d - 1) * (d - 2) ^ 2 / d * (shFix d b * Real.exp (-b) : ℝ) *
          ∫ x in orth (Fin 2), bareA2 d ![a₀, a, x 0, x 1] := by
  have hd0 : 0 < d := by linarith
  have h2 : d - 2 ≠ 0 := by linarith
  have h3 : d + 2 ≠ 0 := by linarith
  set S := block hd0.le ha₀ ha
  have iB (l : LinComb) : IntegrableOn (bl l d a₀ a) (orth (Fin 2)) := S.integrable (dat l)
  obtain ⟨i1, e1⟩ := integral_R hd0 hb
  obtain ⟨i2, e2⟩ := integral_ph hd hb 1 0
  obtain ⟨i3, e3⟩ := integral_ph hd hb 0 1
  obtain ⟨j1, f1⟩ := integral_split21 i1 (iB jsDel)
  obtain ⟨j2, f2⟩ := integral_split21 i2 (iB ph0)
  obtain ⟨j3, f3⟩ := integral_split21 i3 (iB ph1)
  have hC : ∀ y ∈ orth (Fin 3), jsTerm .A d ![a₀, a, b, y 0, y 1, y 2] = _ :=
    fun y hy => jsTerm_A ha₀ ha hb hy
  have hM : ∫ x in orth (Fin 2), jMN.eval (fun i => mtAtom qA a₀ a (d / 2) i x) *
      massTwoW qA a₀ a (d / 2) x = (d - 1) * (d - 2) / 2 * ∫ x in orth (Fin 2),
        bl jsDel d a₀ a x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_orth fun x hx => ?_
    simp only [bl]
    rw [eval_jMN ha₀ ha hx, massTwoW_eq ha₀ ha hx]
    ring
  have hA : ∫ x in orth (Fin 2), bareA2 d ![a₀, a, x 0, x 1] = ((S.val valueP : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_orth fun x hx => bareA2_eq ha₀ ha hx,
      integral_complex_ofReal]
    rfl
  have hJ := val_ph hd0 ha₀ ha
  refine ⟨IntegrableOn.congr_fun ((j1.add ((j2.add j3).const_mul _)).const_mul _).ofReal
    (fun y hy => (hC y hy).symm) measurableSet_orth, ?_⟩
  have hs := (integral_add j1 ((j2.add j3).const_mul (Real.exp (-b)))).trans (congrArg _
    ((integral_const_mul _ _).trans (congrArg (Real.exp (-b) * ·) (integral_add j2 j3))))
  rw [f1, f2, f3, e1, e2, e3] at hs
  rw [setIntegral_congr_fun measurableSet_orth hC, integral_complex_ofReal, integral_const_mul,
    hM, hA]
  refine (congrArg (fun r : ℝ => ((-(d - 1) * (d - 2) / 2 * r : ℝ) : ℂ)) hs).trans ?_
  have key : 4 / ((d + 2) * d * (d - 2)) * ((d + 2) * 1 + 4 * 0) * shFix d b *
      (∫ x in orth (Fin 2), bl ph0 d a₀ a x) +
      4 / ((d + 2) * d * (d - 2)) * ((d + 2) * 0 + 4 * 1) * shFix d b *
      (∫ x in orth (Fin 2), bl ph1 d a₀ a x) =
      32 * (d - 2) / d * shFix d b * S.val valueP := by
    have : 4 / ((d + 2) * d * (d - 2)) * shFix d b * (8 * (d + 2) * (d - 2) ^ 2 *
        S.val valueP) = 32 * (d - 2) / d * shFix d b * S.val valueP := by
      field_simp
      ring
    rw [← this, ← hJ]
    ring
  simp only [key]
  push_cast
  ring

end QED.ThreeLoopE.SetEF3j.LetA
