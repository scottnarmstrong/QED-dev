/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELowY2
public import QED.FourLoop.SetOneD.InnerFubini
import all QED.ChainProof.SetELowY2
import QED.ThreeLoopE.SetEY2bFix
import Mathlib.Tactic.FieldSimp

/-!
# The tables of the two-loop mass counterterm below four dimensions

The tables `Y2a`, `Y2b` of the two-loop self-energy, integrated over the electron parameters, are
sums of one term for each letter. In `SetELowY2.lean` this is proved for `4 < d < 5`. Here it is
proved for `2 < d`, since the start values need dimensions below four. The letters `1`, `2`, `4`,
`5` are products of functions of one photon parameter. The letter `3` remains an integral.

* `valA_below`, `valB_below`: the two tables, wherever their densities are integrable.
-/

public section

open MeasureTheory Set Real
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.OneFix QED.ThreeLoopE.OneBlock
open QED.ChainProof.SetECrossMaj QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom
open QED.FourLoop.QuenchedLoop.Electron (merged merged_weight)

namespace QED.FourLoop.QuenchedLoop.Num

/-! ### Products with a sum of two lines -/

theorem orth_eq (n : ℕ) : orth (Fin n) = posT n := Set.ext fun _ => mem_orth

private theorem merged_last (β : Fin 3 → ℝ) : merged (q := 2) 2 1 β = ![β 0, β 1 + β 2] := by
  funext i
  fin_cases i <;> simp [merged]
  rfl

private theorem merged_first (β : Fin 3 → ℝ) : merged (q := 2) 1 0 β = ![β 0 + β 1, β 2] := by
  funext i
  fin_cases i <;> simp [merged]

/-- A product of a function of one line and a function of the sum of the two other lines. -/
theorem integral_pair {g h : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hh : IntegrableOn (fun w => w * h w) (Ioi 0)) :
    (IntegrableOn (fun x : Fin 3 → ℝ => g (x 0) * h (x 1 + x 2)) (orth (Fin 3)) ∧
      ∫ x in orth (Fin 3), g (x 0) * h (x 1 + x 2) =
        (∫ f in Ioi 0, g f) * ∫ w in Ioi 0, w * h w) ∧
    IntegrableOn (fun x : Fin 3 → ℝ => g (x 2) * h (x 0 + x 1)) (orth (Fin 3)) ∧
      ∫ x in orth (Fin 3), g (x 2) * h (x 0 + x 1) =
        (∫ f in Ioi 0, g f) * ∫ w in Ioi 0, w * h w := by
  constructor
  · obtain ⟨i, e⟩ := Y2bFix.integral_prod hg hh (F := fun y => _) fun _ _ => rfl
    rw [integral_complex_ofReal, Complex.ofReal_inj] at e
    have i' : IntegrableOn (fun β : Fin 2 → ℝ => β 1 * (g (β 0) * h (β 1))) (posT 2) := by
      rw [← orth_eq]
      refine (Integrable.re i).congr (.of_forall fun y => ?_)
      simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
      ring
    have k := merged_weight (f := fun β : Fin 2 → ℝ => g (β 0) * h (β 1)) (j := 1) i' 2
    rw [← orth_eq, ← orth_eq] at k
    simp only [merged_last] at k
    refine ⟨k.1, k.2.trans (Eq.trans ?_ e)⟩
    exact integral_congr_ae (.of_forall fun y => by ring)
  · obtain ⟨i, e⟩ := Y2bFix.integral_prod hh hg (F := fun y => _) fun _ _ => rfl
    rw [integral_complex_ofReal, Complex.ofReal_inj] at e
    have i' : IntegrableOn (fun β : Fin 2 → ℝ => β 0 * (g (β 1) * h (β 0))) (posT 2) := by
      rw [← orth_eq]
      refine (Integrable.re i).congr (.of_forall fun y => ?_)
      simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
      ring
    have k := merged_weight (f := fun β : Fin 2 → ℝ => g (β 1) * h (β 0)) (j := 0) i' 1
    rw [← orth_eq, ← orth_eq] at k
    simp only [merged_first] at k
    refine ⟨k.1, k.2.trans (Eq.trans ?_ (e.trans (mul_comm _ _)))⟩
    exact integral_congr_ae (.of_forall fun y => by ring)

/-! ### One line -/

variable {d a b : ℝ}

/-- The line with the mass, up to the factor `m1Fix`. -/
private noncomputable def heavy (d a f : ℝ) : ℝ := (2 + (d - 2) * (f / (a + f))) * oneW d a f

/-- The sum of two lines of a block without mass. -/
private noncomputable def light (d b w : ℝ) : ℝ := (b + w)⁻¹ * (b + w) ^ (-(d / 2))

/-- The line of a block without mass. -/
private noncomputable def bare (d a f : ℝ) : ℝ :=
  (2 + (d - 2) * (f / (a + f))) * (a + f) ^ (-(d / 2))

private theorem heavy_int (hd : 2 < d) (ha : 0 < a) :
    IntegrableOn (heavy d a) (Ioi 0) ∧ ∫ f in Ioi 0, heavy d a f = m1Fix d a / 2 := by
  have t : Tame fun f => 2 + (d - 2) * (f / (a + f)) :=
    (Tame.const 2).add ((Tame.const _).mul (Tame.div ha))
  refine ⟨t.integrableOn (by linarith) ha, ?_⟩
  rw [m1Fix_eq (by linarith) ha]
  simp only [heavy]
  ring

private theorem light_int (hd : 2 < d) (hb : 0 < b) :
    IntegrableOn (fun w => w * light d b w) (Ioi 0) ∧
      ∫ w in Ioi 0, w * light d b w = 4 / (d * (d - 2)) * b ^ (1 - d / 2) := by
  obtain ⟨i, e⟩ := integral_sharp hd hb 1 0
  have h (w : ℝ) : w * ((b + w)⁻¹ * (1 + 0 * (w / (b + w)))) * (b + w) ^ (-(d / 2)) =
      w * light d b w := by rw [light]; ring
  simp only [h] at i e
  exact ⟨i, e.trans (by ring)⟩

private theorem bare_int (hd : 2 < d) (ha : 0 < a) :
    IntegrableOn (bare d a) (Ioi 0) ∧
      ∫ f in Ioi 0, bare d a f = 8 * (d - 1) / (d * (d - 2)) * a ^ (1 - d / 2) := by
  obtain ⟨i0, e0⟩ := integral_shift (s := d / 2) (by linarith) ha
  obtain ⟨i1, e1⟩ := integral_shift (s := d / 2 + 1) (by linarith) ha
  have h : EqOn (bare d a) (fun f => d * (a + f) ^ (-(d / 2)) -
      (d - 2) * a * (a + f) ^ (-(d / 2 + 1))) (Ioi 0) := fun f hf => by
    have h0 : 0 < a + f := add_pos ha hf
    simp only [bare, neg_add, rpow_add h0, rpow_neg_one]
    field_simp
    ring
  refine ⟨IntegrableOn.congr_fun ((i0.const_mul _).sub (i1.const_mul _)) h.symm
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_sub (i0.const_mul _) (i1.const_mul _),
    integral_const_mul, integral_const_mul, e0, e1,
    show 1 - (d / 2 + 1) = 1 - d / 2 + -1 by ring, rpow_add ha, rpow_neg_one,
    show d / 2 + 1 - 1 = d / 2 by ring, show d / 2 - 1 = (d - 2) / 2 by ring]
  have : d - 2 ≠ 0 := by linarith
  have : d ≠ 0 := by linarith
  field_simp
  ring

/-! ### The letters of `Y2a` -/

private theorem append3 (y : Fin 3 → ℝ) :
    (Fin.append ![a, b] y : Fin 5 → ℝ) = ![a, b, y 0, y 1, y 2] := by
  funext i; fin_cases i <;> rfl

/-- A letter with the first Symanzik polynomial `U`, the numerator `N` and the exponent `E`. -/
private theorem letter_eqA {X : ThmR.Term} {α : Fin 5 → ℝ} {U N E : ℝ} (h0 : 0 < U)
    (hU : ThmR.ev (ThmR.Y2a.data.p X.u) (ThmR.ext α) = U)
    (hN : (X.num.map fun m => ThmR.evC m.1 (d : ℂ) * ThmR.Y2a.data.evA m.2 (ThmR.ext α)).sum = N)
    (hE : (X.ex.map fun e => ThmR.ev (ThmR.Y2a.data.p e.1) (ThmR.ext α) /
      ThmR.ev (ThmR.Y2a.data.p e.2) (ThmR.ext α)).sum = E) :
    ThmR.Y2a.data.letter X d α = (N * U ^ (-(d / 2)) * exp (-E) : ℝ) := by
  have h1 : (∏ i : Fin 5, (α i : ℂ) ^ (ThmR.Y2a.data.nu.getD i 0 - 1)) = 1 := by
    simp [Fin.prod_univ_succ, ThmR.Y2a.data]
  rw [ThmR.Data.letter, h1, one_mul, ThmR.Data.tval, hN, hE, hU,
    show (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow h0.le]
  push_cast
  ring

/-- Evaluates the polynomials of a letter. -/
local macro "evs" : tactic => `(tactic| simp [ThmR.Y2a.data, ThmR.Y2a.polys, ThmR.Y2a.atms,
  ThmR.Y2a.term1, ThmR.Y2a.term2, ThmR.Y2a.term4, ThmR.Y2a.term5, ThmR.Data.tm, ThmR.Data.evA,
  ThmR.Data.at, ThmR.Data.p, ThmR.ev, ThmR.evM, ThmR.evC, ThmR.ext, heavy, light, bare])

private theorem a1 {x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) : ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 1) d ![a, b, x, y, z] =
      ((2 * (d - 2) ^ 2 * exp (-b)) * (heavy d a x * light d b (y + z)) : ℝ) := by
  have h1 : 0 < a + x := add_pos ha hx
  have h2 : 0 < b + (y + z) := by positivity
  rw [letter_eqA (U := (a + x) * (b + (y + z))) (N := 2 * (d - 2) ^ 2 *
    ((2 + (d - 2) * (x / (a + x))) * (b + (y + z))⁻¹)) (E := b + x ^ 2 / (a + x))
    (mul_pos h1 h2) (by evs; ring) (by
      evs
      rw [show (z : ℂ) + (y + b) = b + (y + z) by ring, show (x : ℂ) + a = a + x by ring]
      ring) (by evs; ring), heavy, light, oneW, mul_rpow h1.le h2.le, neg_add, exp_add]
  congr 1
  ring

private theorem a2 {x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) : ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 2) d ![a, b, x, y, z] =
      ((2 * (d - 2) ^ 2 * exp (-a)) * (heavy d b z * light d a (x + y)) : ℝ) := by
  have h1 : 0 < b + z := add_pos hb hz
  have h2 : 0 < a + (x + y) := by positivity
  rw [letter_eqA (U := (b + z) * (a + (x + y))) (N := 2 * (d - 2) ^ 2 *
    ((2 + (d - 2) * (z / (b + z))) * (a + (x + y))⁻¹)) (E := a + z ^ 2 / (b + z))
    (mul_pos h1 h2) (by evs; ring) (by
      evs
      rw [show (y : ℂ) + (x + a) = a + (x + y) by ring, show (z : ℂ) + b = b + z by ring]
      ring) (by evs; ring), heavy, light, oneW, mul_rpow h1.le h2.le, neg_add, exp_add]
  congr 1
  ring

private theorem a4 {x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) : ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 4) d ![a, b, x, y, z] =
      ((-2 * (d - 2) ^ 2 * (exp (-a) * exp (-b))) * (bare d a x * light d b (y + z)) : ℝ) := by
  have h1 : 0 < a + x := add_pos ha hx
  have h2 : 0 < b + (y + z) := by positivity
  rw [letter_eqA (U := (a + x) * (b + (y + z))) (N := -2 * (d - 2) ^ 2 *
    ((2 + (d - 2) * (x / (a + x))) * (b + (y + z))⁻¹)) (E := a + b)
    (mul_pos h1 h2) (by evs; ring) (by
      evs
      rw [show (z : ℂ) + (y + b) = b + (y + z) by ring, show (x : ℂ) + a = a + x by ring]
      ring) (by evs; ring), bare, light, mul_rpow h1.le h2.le, neg_add, exp_add]
  congr 1
  ring

private theorem a5 {x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) : ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 5) d ![a, b, x, y, z] =
      ((-2 * (d - 2) ^ 2 * (exp (-a) * exp (-b))) * (bare d b z * light d a (x + y)) : ℝ) := by
  have h1 : 0 < b + z := add_pos hb hz
  have h2 : 0 < a + (x + y) := by positivity
  rw [letter_eqA (U := (b + z) * (a + (x + y))) (N := -2 * (d - 2) ^ 2 *
    ((2 + (d - 2) * (z / (b + z))) * (a + (x + y))⁻¹)) (E := a + b)
    (mul_pos h1 h2) (by evs; ring) (by
      evs
      rw [show (y : ℂ) + (x + a) = a + (x + y) by ring, show (z : ℂ) + b = b + z by ring]
      ring) (by evs; ring), bare, light, mul_rpow h1.le h2.le, neg_add, exp_add]
  congr 1
  ring

/-- From the letter as a multiple of a real function to its integral. -/
private theorem to_integral {n : ℕ} {F : (Fin n → ℝ) → ℂ} {G : (Fin n → ℝ) → ℝ} {c r v : ℝ}
    (h : IntegrableOn G (orth (Fin n)) ∧ ∫ x in orth (Fin n), G x = r)
    (e : ∀ x ∈ orth (Fin n), F x = ((c * G x : ℝ) : ℂ)) (hv : c * r = v) :
    IntegrableOn F (orth (Fin n)) ∧ ∫ x in orth (Fin n), F x = (v : ℂ) := by
  refine ⟨IntegrableOn.congr_fun (Integrable.ofReal (h.1.const_mul c)) (fun x hx => (e x hx).symm)
    measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth e, integral_complex_ofReal, integral_const_mul, h.2,
    hv]

/-- The integral of a letter of `Y2a` over the electrons. -/
private noncomputable abbrev intA (k : ℕ) (d a b : ℝ) : ℂ :=
  ∫ y in orth (Fin 3), ThmR.Y2a.data.letter (ThmR.Y2a.data.tm k) d (Fin.append ![a, b] y)

/-- The letter is integrable over the electrons. -/
private abbrev hasA (k : ℕ) (d a b : ℝ) : Prop :=
  IntegrableOn (fun y : Fin 3 → ℝ =>
    ThmR.Y2a.data.letter (ThmR.Y2a.data.tm k) d (Fin.append ![a, b] y)) (orth (Fin 3))

private theorem intA1 (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) : hasA 1 d a b ∧
    intA 1 d a b = ((4 * (d - 2) / d * (m1Fix d a * expSh d b) : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := heavy_int hd ha
  obtain ⟨j, f⟩ := light_int hd hb
  refine to_integral (integral_pair i j).1 (c := 2 * (d - 2) ^ 2 * exp (-b)) (fun y hy => ?_) ?_
  · have hy := mem_orth.1 hy
    rw [append3, a1 ha hb (hy 0) (hy 1) (hy 2)]
  · rw [e, f, expSh, shFix]
    have : d - 2 ≠ 0 := by linarith
    have : d ≠ 0 := by linarith
    field_simp

private theorem intA2 (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) : hasA 2 d a b ∧
    intA 2 d a b = ((4 * (d - 2) / d * (expSh d a * m1Fix d b) : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := heavy_int hd hb
  obtain ⟨j, f⟩ := light_int hd ha
  refine to_integral (integral_pair i j).2 (c := 2 * (d - 2) ^ 2 * exp (-a)) (fun y hy => ?_) ?_
  · have hy := mem_orth.1 hy
    rw [append3, a2 ha hb (hy 0) (hy 1) (hy 2)]
  · rw [e, f, expSh, shFix]
    have : d - 2 ≠ 0 := by linarith
    have : d ≠ 0 := by linarith
    field_simp

private theorem intA4 (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) : hasA 4 d a b ∧
    intA 4 d a b = ((-64 * (d - 1) / d ^ 2 * (expSh d a * expSh d b) : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := bare_int hd ha
  obtain ⟨j, f⟩ := light_int hd hb
  refine to_integral (integral_pair i j).1 (c := -2 * (d - 2) ^ 2 * (exp (-a) * exp (-b)))
    (fun y hy => ?_) ?_
  · have hy := mem_orth.1 hy
    rw [append3, a4 ha hb (hy 0) (hy 1) (hy 2)]
  · rw [e, f, expSh, shFix, expSh, shFix]
    have : d - 2 ≠ 0 := by linarith
    have : d ≠ 0 := by linarith
    field_simp
    ring

private theorem intA5 (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) : hasA 5 d a b ∧
    intA 5 d a b = ((-64 * (d - 1) / d ^ 2 * (expSh d a * expSh d b) : ℝ) : ℂ) := by
  obtain ⟨i, e⟩ := bare_int hd hb
  obtain ⟨j, f⟩ := light_int hd ha
  refine to_integral (integral_pair i j).2 (c := -2 * (d - 2) ^ 2 * (exp (-a) * exp (-b)))
    (fun y hy => ?_) ?_
  · have hy := mem_orth.1 hy
    rw [append3, a5 ha hb (hy 0) (hy 1) (hy 2)]
  · rw [e, f, expSh, shFix, expSh, shFix]
    have : d - 2 ≠ 0 := by linarith
    have : d ≠ 0 := by linarith
    field_simp
    ring

/-! ### The two tables -/

/-- The unsubtracted letter of `Y2a`. -/
private theorem intA0 (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) : hasA 0 d a b ∧
    intA 0 d a b = -2 * ctTwoA 1 (SetECert.f2aS0Target ++ ctF2aS0Rem) d a b := by
  have e2 (y : Fin 3 → ℝ) : ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 0) d (Fin.append ![a, b] y) =
      ThmR.Y2a.data.tval (ThmR.Y2a.data.tm 0) d (ThmR.ext ![a, b, y 0, y 1, y 2]) := by
    rw [append3, ThmR.Data.letter]
    simp [Fin.prod_univ_succ, ThmR.Y2a.data]
  simp only [hasA, intA, e2]
  refine ⟨?_, CtLow.intY d ha hb⟩
  have h : IntegrableOn _ (orth (Fin 3)) := (integrable_term (q := 3) (by decide)
    (L := ctLine2a) (e := ctExt2a) (by decide)
    (fun i => (([1, 1, 0, 1, 1, 1] : List ℤ).getD i 0 - 1).toNat)
    (ctNum ctLine2a ctExt2a [1, 1, 0, 1, 1, 1] (ctPad2 (SetECert.f2aS0Target ++ ctF2aS0Rem)))
    (d := (d : ℂ)) (by simp; linarith) (mem3 ha hb)).const_mul (-2)
  refine h.congr_fun (fun y hy => ?_) measurableSet_orth
  have hy := mem_orth.1 hy
  have h3 := CtLow.ctY (α := ![a, b, y 0, y 1, y 2]) (fun i => by
    fin_cases i <;> [exact ha; exact hb; exact hy 0; exact hy 1; exact hy 2]) d
  have h2 : (Fin.append ![a, b, 1] y : Fin (3 + 3) → ℝ) =
      ![a, b, 1, y 0, y 1, y 2] := by funext i; fin_cases i <;> rfl
  simp only [h2]
  exact h3.symm

/-- **The table `Y2a` integrated over the electrons**, for `2 < d`, where the density
converges. -/
theorem valA_below (hd : 2 < d) (ha : 0 < a) (hb : 0 < b)
    (h : IntegrableOn (fun y : Fin 3 → ℝ => ThmR.Y2a.data.dens d (Fin.append ![a, b] y))
      (orth _)) :
    ∫ y in orth (Fin 3), ThmR.Y2a.data.dens d (Fin.append ![a, b] y) =
      -2 * ctTwoA 1 (SetECert.f2aS0Target ++ ctF2aS0Rem) d a b +
        ((4 * (d - 2) / d * (m1Fix d a * expSh d b + expSh d a * m1Fix d b) -
          128 * (d - 1) / d ^ 2 * (expSh d a * expSh d b) : ℝ) : ℂ) +
        ∫ y in orth (Fin 3), ThmR.Y2a.data.letter (ThmR.Y2a.data.tm 3) d
          (Fin.append ![a, b] y) := by
  obtain ⟨i0, e0⟩ := intA0 (d := d) (by linarith) ha hb
  obtain ⟨i1, e1⟩ := intA1 hd ha hb
  obtain ⟨i2, e2⟩ := intA2 hd ha hb
  obtain ⟨i4, e4⟩ := intA4 hd ha hb
  obtain ⟨i5, e5⟩ := intA5 hd ha hb
  have ht : ThmR.Y2a.data.terms = [ThmR.Y2a.data.tm 0, ThmR.Y2a.data.tm 1, ThmR.Y2a.data.tm 2,
    ThmR.Y2a.data.tm 3, ThmR.Y2a.data.tm 4, ThmR.Y2a.data.tm 5] := rfl
  have i3 := integrableOn_letter_of (X := ThmR.Y2a.data.tm 3) (l := [ThmR.Y2a.data.tm 0,
    ThmR.Y2a.data.tm 1, ThmR.Y2a.data.tm 2, ThmR.Y2a.data.tm 4, ThmR.Y2a.data.tm 5])
    (by rw [ht]; exact List.perm_middle (l₁ := [_, _, _])) h (by
      simp only [List.forall_mem_cons]
      exact ⟨i0, i1, i2, i4, i5, by simp⟩)
  have k := partInt_dens ThmR.Y2a.data (d : ℂ) ![a, b] (q := 3) (by
    rw [ht]
    simp only [List.forall_mem_cons]
    exact ⟨i0, i1, i2, i3, i4, i5, by simp⟩)
  rw [partInt, ht] at k
  simp only [intA] at e0 e1 e2 e4 e5
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e0, e1, e2, e4, e5] at k
  rw [k]
  push_cast
  ring

private theorem letterB (k : ℕ) (y : Fin 2 → ℝ) :
    ThmR.Y2b.data.letter (ThmR.Y2b.data.tm k) d (Fin.append ![a, b] y) =
      Y2bFix.trm k d ![a, b, y 0, y 1] := by
  have e1 : (Fin.append ![a, b] y : Fin 4 → ℝ) = ![a, b, y 0, y 1] := by
    funext i; fin_cases i <;> rfl
  rw [e1, ThmR.Data.letter, Y2bFix.trm]
  simp [Fin.prod_univ_succ, ThmR.Y2b.data, ThmR.Data.tm]

/-- The unsubtracted letter of `Y2b` is integrable. -/
private theorem intB0 (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y => Y2bFix.trm 0 d ![a, b, y 0, y 1]) (orth (Fin 2)) := by
  have h : IntegrableOn _ (orth (Fin 2)) := (integrable_term (q := 2) (by decide)
    (L := ctLine2b) (e := ctExt2b) (by decide)
    (fun i => (([1, 1, 0, 2, 2] : List ℤ).getD i 0 - 1).toNat)
    (ctNum ctLine2b ctExt2b [1, 1, 0, 2, 2] (ctPad2 (SetECert.f2bS0Target ++
      F2bBare.s0Completion)))
    (d := (d : ℂ)) (by simp; linarith) (mem3 ha hb)).const_mul (-2)
  refine h.congr_fun (fun y hy => ?_) measurableSet_orth
  have hy := mem_orth.1 hy
  have h3 := CtLowY.ctYB (α := ![a, b, y 0, y 1]) (fun i => by
    fin_cases i <;> [exact ha; exact hb; exact hy 0; exact hy 1]) d
  have h2 : (Fin.append ![a, b, 1] y : Fin (3 + 2) → ℝ) =
      CtLowB.par ![a, b, y 0, y 1] := by funext i; fin_cases i <;> rfl
  simp only [h2]
  exact h3.symm

/-- **The table `Y2b` integrated over the electrons**, for `2 < d`. -/
theorem valB_below (hd : 2 < d) (ha : 0 < a) (hb : 0 < b) :
    ∫ y in orth (Fin 2), ThmR.Y2b.data.dens d (Fin.append ![a, b] y) =
      -2 * ctTwoB 2 1 (SetECert.f2bS0Target ++ F2bBare.s0Completion) d a b +
        ((s1Fix d a * m1Fix d b - 4 * (d - 2) / d * (m1Fix d a * expSh d b) -
          4 * d / (d - 2) * (expSh d a * m1Fix d b) +
          64 * (d - 1) / d ^ 2 * (expSh d a * expSh d b) : ℝ) : ℂ) +
        ∫ y in orth (Fin 2), Y2bFix.trm 3 d ![a, b, y 0, y 1] := by
  have i0 := intB0 (by linarith : 0 < d) ha hb
  have e0 := CtLowY.intYB (by linarith : 0 ≤ d) ha hb
  obtain ⟨i1, e1⟩ := Y2bFix.trm1 (by linarith : 0 < d) ha hb
  obtain ⟨i2, e2⟩ := Y2bFix.trm2 hd ha hb
  have i3 := Y2bFix.integrableOn_trm3 hd ha hb
  obtain ⟨i4, e4⟩ := Y2bFix.trm4 hd ha hb
  obtain ⟨i5, e5⟩ := Y2bFix.trm5 hd ha hb
  have ht : ThmR.Y2b.data.terms = [ThmR.Y2b.data.tm 0, ThmR.Y2b.data.tm 1, ThmR.Y2b.data.tm 2,
    ThmR.Y2b.data.tm 3, ThmR.Y2b.data.tm 4, ThmR.Y2b.data.tm 5] := rfl
  have k := partInt_dens ThmR.Y2b.data (d : ℂ) ![a, b] (q := 2) (by
    rw [ht]
    simp only [List.forall_mem_cons, letterB]
    exact ⟨i0, i1, i2, i3, i4, i5, by simp⟩)
  rw [partInt, ht] at k
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, letterB, e0, e1, e2, e4,
    e5] at k
  rw [k]
  simp only [expSh, shFix]
  push_cast
  ring

end QED.FourLoop.QuenchedLoop.Num

end
