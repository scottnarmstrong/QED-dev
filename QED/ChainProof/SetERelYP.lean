/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterRel
public import QED.ThreeLoopE.SetESelfEY2a
import Mathlib.Tactic.FieldSimp

/-!
# The letters `P` of `y₂` in the functions `W` and `M`

`lowInt_y2a`, `lowInt_y2b`: the electron integrals of the terms `P` of `ThmR.Y2a.data` and
`ThmR.Y2b.data` are `2 / d` times `W + d M` of the crossed and of the rainbow block, for each order
of the photons. The numerators are tied to the certificates `y2aPCert`, `y2bPCert` by the kernel
checks `y2aP_clr`, `y2bP_clr`; their values are `y2aP_value`, `y2bP_value`. `relYP` is `RelYP`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj

/-! ### Integrability of single polynomials -/

theorem crW_check : (liftCert (vtxTable j2aPq) crW []).check (vtxTable j2aPq) = true := by
  decide +kernel

theorem crM_check : (liftCert (vtxTable j2aPq) crM []).check (vtxTable j2aPq) = true := by
  decide +kernel

theorem rbW_check : (liftCert (vtxTable j2bPq) rbW []).check (vtxTable j2bPq) = true := by
  decide +kernel

theorem rbM_check : (liftCert (vtxTable j2bPq) rbM []).check (vtxTable j2bPq) = true := by
  decide +kernel

/-- A polynomial whose trivial certificate passes is integrable against `loopU ^ (-s)`. -/
theorem integrableOn_of_check {q : List (ℤ × ℤ)} (hq : VtxConv q) {V : CPoly}
    (h : (liftCert (vtxTable q) V []).check (vtxTable q) = true) {a b s : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hs : 2 < s) :
    IntegrableOn (fun x => V.eval (fun i => vtxAtom q a b s i x) *
      loopU (vtxU q) (vtxV q) a b x ^ (-s)) (orth (Fin q.length)) :=
  (vtxValue_of hq h rfl rfl a b s ha hb hs).1

/-! ### The values of the certificates -/

theorem eval_y2aPCert_value (v : ℕ → ℝ) :
    y2aPCert.value.eval v = -2 * crW.eval v - 4 * v 0 * crM.eval v := by
  simp [y2aPCert, liftsCert, CPoly.eval_sum, CPoly.eval_smul, CPoly.eval_mul,
    Mono.eval_cons, Mono.eval_nil]
  ring

theorem eval_y2bPCert_value (v : ℕ → ℝ) :
    y2bPCert.value.eval v = -2 * rbW.eval v - 4 * v 0 * rbM.eval v := by
  simp [y2bPCert, liftsCert, CPoly.eval_sum, CPoly.eval_smul, CPoly.eval_mul,
    Mono.eval_cons, Mono.eval_nil]
  ring

/-- The integral of `-2 W - 2 d M` on a block. -/
theorem int_WM {q : List (ℤ × ℤ)} (hq : VtxConv q) {W M : CPoly}
    (hW : (liftCert (vtxTable q) W []).check (vtxTable q) = true)
    (hM : (liftCert (vtxTable q) M []).check (vtxTable q) = true) {a b d : ℝ} (ha : 0 < a)
    (hb : 0 < b) (h4 : 4 < d) :
    ∫ x in orth (Fin q.length), (-2 * W.eval (fun i => vtxAtom q a b (d / 2) i x) -
        4 * (d / 2) * M.eval (fun i => vtxAtom q a b (d / 2) i x)) *
          loopU (vtxU q) (vtxV q) a b x ^ (-(d / 2)) =
      -2 * vtxVal q W d a b - 2 * d * vtxVal q M d a b := by
  have hs : 2 < d / 2 := by linarith
  have iW := (integrableOn_of_check hq hW ha hb hs).const_mul (-2)
  have iM := (integrableOn_of_check hq hM ha hb hs).const_mul (-(2 * d))
  rw [vtxVal, vtxVal, ← integral_const_mul, ← integral_const_mul, sub_eq_add_neg,
    ← integral_neg, ← integral_add iW (by simpa using iM.neg)]
  refine setIntegral_congr_fun measurableSet_orth fun x _ => ?_
  ring

/-! ### The terms `P` of `y₂` -/

theorem y2a_ex : y2aX.ex = [(13, 4)] := rfl

theorem y2a_P13 : ThmR.Y2a.data.p 13 = [([0, 1, 0, 0, 0], 1), ([1, 0, 0, 0, 0], 1)] := by
  decide +kernel

theorem y2a_P4 : ThmR.Y2a.data.p 4 = [([0, 0, 0, 0, 0], 1)] := by decide +kernel

theorem y2b_ex : y2bX.ex = [(9, 8)] := rfl

theorem y2b_P9 : ThmR.Y2b.data.p 9 = [([0, 1, 0, 0], 1), ([1, 0, 0, 0], 1)] := by
  decide +kernel

theorem y2b_P8 : ThmR.Y2b.data.p 8 = [([0, 0, 0, 0], 1)] := by decide +kernel

/-- **The term `P` of `y₂` f2a**, pointwise. -/
theorem y2a_letter {d : ℝ} (hd : d ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : Fin 3 → ℝ}
    (hz : ∀ i, 0 < z i) :
    ThmR.Y2a.data.letter y2aX d (Fin.append ![a, b] z) =
      ((-(1 / d) * y2aPCert.data.eval (fun i => vtxAtom j2aPq a b (d / 2) i z) *
        loopU (vtxU j2aPq) (vtxV j2aPq) a b z ^ (-(d / 2)) * Real.exp (-(a + b)) : ℝ) : ℂ) := by
  have hU := loopU_pos (u := vtxU j2aPq) (v := vtxV j2aPq) ha hb hz
  have hN := y2aP_num d a b z ha hb hz
  have hS : (y2aX.num.map fun m => ThmR.evC m.1 (d : ℂ) *
      ThmR.Y2a.data.evA m.2 (ThmR.ext (Fin.append ![a, b] z))).sum =
        -((y2aPCert.data.eval (fun i => vtxAtom j2aPq a b (d / 2) i z) : ℝ) : ℂ) / d := by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    rw [← hN]; field_simp
  have hex : (y2aX.ex.map fun e => ThmR.ev (ThmR.Y2a.data.p e.1)
      (ThmR.ext (Fin.append ![a, b] z)) / ThmR.ev (ThmR.Y2a.data.p e.2)
        (ThmR.ext (Fin.append ![a, b] z))).sum = ((a + b : ℝ) : ℂ) := by
    rw [y2a_ex]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [y2a_P13, y2a_P4, ev_ext₅ (by decide) a b d z, ev_ext₅ (by decide) a b d z]
    simp [CPoly.eval, Mono.eval_cons, Mono.eval_nil, y2aPt]
    ring
  have hnu : (∏ i : Fin 5, ((Fin.append ![a, b] z i : ℝ) : ℂ) ^
      (ThmR.Y2a.data.nu.getD i 0 - 1)) = 1 := by
    simp [Fin.prod_univ_five, ThmR.Y2a.data]
  rw [ThmR.Data.letter, hnu, ThmR.Data.tval, hS, y2aP_U d, hex, one_mul]
  rw [show ((loopU (vtxU j2aPq) (vtxV j2aPq) a b z : ℝ) : ℂ) ^ (-(d : ℂ) / 2) =
      ((loopU (vtxU j2aPq) (vtxV j2aPq) a b z ^ (-(d / 2)) : ℝ) : ℂ) by
    rw [Complex.ofReal_cpow hU.le]; push_cast; ring_nf]
  rw [show Complex.exp (-((a + b : ℝ) : ℂ)) = ((Real.exp (-(a + b)) : ℝ) : ℂ) by
    push_cast; rfl]
  push_cast
  ring

/-- **The term `P` of `y₂` f2b**, pointwise. -/
theorem y2b_letter {d : ℝ} (hd : d ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : Fin 2 → ℝ}
    (hz : ∀ i, 0 < z i) :
    ThmR.Y2b.data.letter y2bX d (Fin.append ![a, b] z) =
      ((-(1 / d) * y2bPCert.data.eval (fun i => vtxAtom j2bPq a b (d / 2) i z) *
        loopU (vtxU j2bPq) (vtxV j2bPq) a b z ^ (-(d / 2)) * Real.exp (-(a + b)) : ℝ) : ℂ) := by
  have hU := loopU_pos (u := vtxU j2bPq) (v := vtxV j2bPq) ha hb hz
  have hN := y2bP_num d a b z ha hb hz
  have hex : (y2bX.ex.map fun e => ThmR.ev (ThmR.Y2b.data.p e.1)
      (ThmR.ext (Fin.append ![a, b] z)) / ThmR.ev (ThmR.Y2b.data.p e.2)
        (ThmR.ext (Fin.append ![a, b] z))).sum = ((a + b : ℝ) : ℂ) := by
    rw [y2b_ex]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [y2b_P9, y2b_P8, ev_ext (by decide) a b d z, ev_ext (by decide) a b d z]
    simp [CPoly.eval, Mono.eval_cons, Mono.eval_nil, y2bPt]
    ring
  have hnu : (∏ i : Fin 4, ((Fin.append ![a, b] z i : ℝ) : ℂ) ^
      (ThmR.Y2b.data.nu.getD i 0 - 1)) = (z 0 : ℂ) * z 1 := by
    simp [Fin.prod_univ_four, ThmR.Y2b.data, Fin.append, Fin.addCases]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [ThmR.Data.letter, hnu, ThmR.Data.tval, y2bP_U d, hex]
  rw [show ((loopU (vtxU j2bPq) (vtxV j2bPq) a b z : ℝ) : ℂ) ^ (-(d : ℂ) / 2) =
      ((loopU (vtxU j2bPq) (vtxV j2bPq) a b z ^ (-(d / 2)) : ℝ) : ℂ) by
    rw [Complex.ofReal_cpow hU.le]; push_cast; ring_nf]
  rw [show Complex.exp (-((a + b : ℝ) : ℂ)) = ((Real.exp (-(a + b)) : ℝ) : ℂ) by
    push_cast; rfl]
  push_cast
  rw [← hN]
  field_simp

/-! ### The electron integrals -/

theorem vtxAtom_zero (q : List (ℤ × ℤ)) (a b s : ℝ) (x : Fin q.length → ℝ) :
    vtxAtom q a b s 0 x = s := rfl

theorem vtxDamp_ofReal (q : List (ℤ × ℤ)) (V : CPoly) (d a b : ℝ) :
    vtxDamp q V d a b = ((Real.exp (-(a + b)) * vtxVal q V d a b : ℝ) : ℂ) := by
  simp [vtxDamp]

/-- **The letter `P` of `y₂` f2a**: `2 / d (W + d M)` of the crossed block. -/
theorem lowInt_y2a {d : ℝ} (h4 : 4 < d) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lowInt 3 ThmR.Y2a.data 3 d ![x, y] =
      2 / d * (vtxDamp j2aPq crW d x y + d * vtxDamp j2aPq crM d x y) := by
  have hd : d ≠ 0 := by linarith
  have hs : 2 < d / 2 := by linarith
  change ∫ z in orth (Fin 3), ThmR.Y2a.data.letter y2aX d (Fin.append ![x, y] z) = _
  rw [setIntegral_congr_fun measurableSet_orth fun z hz => y2a_letter hd hx hy (mem_orth.1 hz),
    integral_complex_ofReal]
  have e : ∀ z : Fin 3 → ℝ, -(1 / d) * y2aPCert.data.eval (fun i => vtxAtom j2aPq x y (d / 2) i z) *
      loopU (vtxU j2aPq) (vtxV j2aPq) x y z ^ (-(d / 2)) * Real.exp (-(x + y)) =
        (-(1 / d) * Real.exp (-(x + y))) * (y2aPCert.data.eval
          (fun i => vtxAtom j2aPq x y (d / 2) i z) * loopU (vtxU j2aPq) (vtxV j2aPq) x y z ^
            (-(d / 2))) := fun z => by ring
  simp_rw [e]
  have hv : ∫ z in orth (Fin 3), y2aPCert.data.eval (fun i => vtxAtom j2aPq x y (d / 2) i z) *
      loopU (vtxU j2aPq) (vtxV j2aPq) x y z ^ (-(d / 2)) =
        -2 * vtxVal j2aPq crW d x y - 2 * d * vtxVal j2aPq crM d x y := by
    have h1 := (y2aP_value x y (d / 2) hx hy hs).2
    simp_rw [eval_y2aPCert_value, vtxAtom_zero] at h1
    rw [int_WM j2aPq_conv crW_check crM_check hx hy h4, Int.cast_one, one_mul] at h1
    exact h1
  rw [integral_const_mul, hv, vtxDamp_ofReal, vtxDamp_ofReal]
  push_cast
  field_simp
  ring

/-- **The letter `P` of `y₂` f2b**: `2 / d (W + d M)` of the rainbow block. -/
theorem lowInt_y2b {d : ℝ} (h4 : 4 < d) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lowInt 2 ThmR.Y2b.data 3 d ![x, y] =
      2 / d * (vtxDamp j2bPq rbW d x y + d * vtxDamp j2bPq rbM d x y) := by
  have hd : d ≠ 0 := by linarith
  have hs : 2 < d / 2 := by linarith
  change ∫ z in orth (Fin 2), ThmR.Y2b.data.letter y2bX d (Fin.append ![x, y] z) = _
  rw [setIntegral_congr_fun measurableSet_orth fun z hz => y2b_letter hd hx hy (mem_orth.1 hz),
    integral_complex_ofReal]
  have e : ∀ z : Fin 2 → ℝ, -(1 / d) * y2bPCert.data.eval (fun i => vtxAtom j2bPq x y (d / 2) i z) *
      loopU (vtxU j2bPq) (vtxV j2bPq) x y z ^ (-(d / 2)) * Real.exp (-(x + y)) =
        (-(1 / d) * Real.exp (-(x + y))) * (y2bPCert.data.eval
          (fun i => vtxAtom j2bPq x y (d / 2) i z) * loopU (vtxU j2bPq) (vtxV j2bPq) x y z ^
            (-(d / 2))) := fun z => by ring
  simp_rw [e]
  have hv : ∫ z in orth (Fin 2), y2bPCert.data.eval (fun i => vtxAtom j2bPq x y (d / 2) i z) *
      loopU (vtxU j2bPq) (vtxV j2bPq) x y z ^ (-(d / 2)) =
        -2 * vtxVal j2bPq rbW d x y - 2 * d * vtxVal j2bPq rbM d x y := by
    have h1 := (y2bP_value x y (d / 2) hx hy hs).2
    simp_rw [eval_y2bPCert_value, vtxAtom_zero] at h1
    rw [int_WM j2bPq_conv rbW_check rbM_check hx hy h4, Int.cast_one, one_mul] at h1
    exact h1
  rw [integral_const_mul, hv, vtxDamp_ofReal, vtxDamp_ofReal]
  push_cast
  field_simp
  ring

/-- **`RelYP`**: the letters `P` of `y₂` in `W` and `M`, for each order of the photons, hence in
the mean. -/
theorem relYP : RelYP := by
  intro d h4 _ x y hx hy
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (by linarith : d ≠ 0)
  simp only [lowYP]
  rw [lowInt_y2a h4 hx hy, lowInt_y2b h4 hx hy, lowInt_y2a h4 hy hx, lowInt_y2b h4 hy hx]
  field_simp
  ring

end QED.ChainProof.SetECrossMaj
