/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3hT1Chk
public import QED.ChainProof.SetELetterMass
import QED.ChainProof.SetECrossDeduce
import QED.ThreeLoopE.SetESplitEval
import QED.ThreeLoopE.SetESplitFubini
import all QED.ThreeLoopE.SetESplitSound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The term `1` of the data of f3h

The term has a massive one-loop block with the photon `2` and an outer block with the photons `0`,
`1`. The outer block is the massive two-loop block with the momenta `(1, 0)`, `(1, 1)`, but its
numerator contains also `1 / (b + y)`, the denominator of the inner vertex.

* `hM`, `hD`: the two functions of the outer block, integrals over its two electron parameters.
* `letter_1`: the term is `m1Fix` times `hM` plus `fFix` times `hD`.

The numerator has rank two in the atoms (`t1_num` in `SetELetF3hT1Chk`).
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.OneLetter
open QED.ChainProof.SetECrossDom QED.ThreeLoopE.OneBlock QED.ThreeLoopE.OneFix

namespace QED.ChainProof.SetECrossMaj.F3h

/-- The atoms of the outer block: `1 / (b + y)` and those of the massive two-loop block. -/
noncomputable def nestAt (d a b : ℝ) (x : Fin 2 → ℝ) : ℕ → ℝ
  | 0 => (b + x 1)⁻¹
  | i + 1 => mtAtom t1q a b (d / 2) i x

/-- The value of the numerator `N` on the outer block. -/
noncomputable def nestVal (N : CPoly) (d a b : ℝ) : ℝ :=
  ∫ x in orth (Fin 2), N.eval (nestAt d a b x) * massTwoW t1q a b (d / 2) x

/-- **The outer function of the term `1` that belongs to `m1Fix`.** -/
noncomputable def hM (d a b : ℝ) : ℝ :=
  (d - 2) / 8 * nestVal (t1G0 ++ CPoly.mul [([], -8), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 8)] t1G1)
    d a b

/-- **The outer function of the term `1` that belongs to `fFix`.** -/
noncomputable def hD (d a b : ℝ) : ℝ :=
  (d - 2) / 4 * nestVal (CPoly.smul (-1) t1G0 ++ CPoly.smul 4 t1G1) d a b

/-- The function as a factor of `LVal`. -/
noncomputable def cx₂ (f : ℝ → ℝ → ℝ → ℝ) (d : ℂ) (a b : ℝ) : ℂ := (f d.re a b : ℂ)

/-! ### The inner block -/

theorem t1P0_red : combOk (massTab 1) massBasis₁ [[], [], [([], 1)], [], [([], -1)]]
    t1P0 [([], 2)] [(0, [([], -2)])] [] = true := by decide +kernel

theorem t1P0_val {d b : ℝ} (h4 : 4 < d) (hb : 0 < b) :
    oneVal true 1 d b t1P0 = 1 / 4 * m1Fix d b - 1 / 2 * fFix d b := by
  have hK : CPoly.eval [([], 2)] (cst d b) = (2 : ℝ) := by letter_val
  rw [mass_one h4 hb t1P0_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

theorem t1P1_red : combOk (massTab 1) massBasis₁
    [[], [], [([], -4), ([1], 4)], [], [([], 2)]] t1P1 [([], 1)]
    [(0, [([], 8), ([0, 0, 1, 1], -4), ([1], -8), ([1, 0, 1, 1], 12), ([2, 0, 1, 1], -8)])]
    [] = true := by decide +kernel

theorem t1P1_val {d b : ℝ} (h4 : 4 < d) (hb : 0 < b) :
    oneVal true 1 d b t1P1 = (d - 2) * m1Fix d b + 2 * fFix d b := by
  have hK : CPoly.eval [([], 1)] (cst d b) = (1 : ℝ) := by letter_val
  rw [mass_one h4 hb t1P1_red (by rw [hK]; exact (by norm_num)), hK]
  letter_val

/-! ### The outer block -/

section Outer

variable {d a b : ℝ}

theorem loopU_t1 (x : Fin 2 → ℝ) : loopU (vtxU t1q) (vtxV t1q) a b x =
    (a + x 0) * (b + x 1) + b * x 1 := by
  change (a + ∑ i : Fin 2, x i * vtxU t1q i ^ 2) * (b + ∑ i : Fin 2, x i * vtxV t1q i ^ 2) -
    (∑ i : Fin 2, x i * (vtxU t1q i * vtxV t1q i)) ^ 2 = _
  simp [Fin.sum_univ_two, vtxU, vtxV, t1q]
  ring

theorem loopR_t1 (x : Fin 2 → ℝ) : loopR (vtxU t1q) (vtxV t1q) a b x 0 =
    (b + x 1) / ((a + x 0) * (b + x 1) + b * x 1) := by
  rw [← loopU_t1]
  change (b + ∑ i : Fin 2, x i * vtxV t1q i ^ 2) / _ = _
  simp [Fin.sum_univ_two, vtxV, t1q]

theorem loopS_t1 (x : Fin 2 → ℝ) : loopS (vtxU t1q) (vtxV t1q) a b x 0 =
    (x 0 * (b + x 1) + b * x 1) / ((a + x 0) * (b + x 1) + b * x 1) := by
  rw [← loopU_t1]
  change (b + ∑ i : Fin 2, x i * vtxV t1q i ^ 2) / _ * ∑ i : Fin 2, x i * vtxU t1q i +
    -(∑ i : Fin 2, x i * (vtxU t1q i * vtxV t1q i)) / _ * ∑ i : Fin 2, x i * vtxV t1q i = _
  simp [Fin.sum_univ_two, vtxU, vtxV, t1q]
  ring

theorem loopF_t1 (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ} (hx : ∀ i, 0 < x i) :
    loopF (vtxU t1q) (vtxV t1q) a b x = (x 0 * (b + x 1) + b * x 1) ^ 2 /
      (((a + x 0) * (b + x 1) + b * x 1) * (b + x 1)) + x 1 ^ 2 / (b + x 1) := by
  have h0 := hx 0
  have h1 := hx 1
  have hU : (a + x 0) * (b + x 1) + b * x 1 ≠ 0 := by positivity
  have hV : b + x 1 ≠ 0 := by positivity
  change (∑ i : Fin 2, x i * vtxU t1q i) * loopS (vtxU t1q) (vtxV t1q) a b x 0 +
    (∑ i : Fin 2, x i * vtxV t1q i) *
      (-(∑ i : Fin 2, x i * (vtxU t1q i * vtxV t1q i)) / loopU (vtxU t1q) (vtxV t1q) a b x *
        ∑ i : Fin 2, x i * vtxU t1q i + (a + ∑ i : Fin 2, x i * vtxU t1q i ^ 2) /
          loopU (vtxU t1q) (vtxV t1q) a b x * ∑ i : Fin 2, x i * vtxV t1q i) = _
  rw [loopS_t1, loopU_t1]
  simp only [Fin.sum_univ_two, vtxU, vtxV, t1q, List.getD_cons_zero, List.getD_cons_succ,
    Fin.val_zero, Fin.val_one, Int.cast_one, Int.cast_zero]
  field_simp
  ring

/-- **Convergence**: every polynomial in the atoms is integrable against the weight. -/
theorem integrableOn_nest (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (N : CPoly) :
    IntegrableOn (fun x => N.eval (nestAt d a b x) * massTwoW t1q a b (d / 2) x)
      (orth (Fin 2)) := by
  have hq : ∀ k ∈ t1q, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2 := massOK_iff (by decide)
  -- the bounded factor `(b + y) ^ (-e)` of each monomial
  have hm (t : Mono × ℤ) : IntegrableOn (fun x : Fin 2 → ℝ =>
      (t.2 : ℝ) * t.1.eval (nestAt d a b x) * massTwoW t1q a b (d / 2) x) (orth (Fin 2)) := by
    obtain ⟨m, c⟩ := t
    have hc (e : ℕ) (m : Mono) : IntegrableOn (fun x : Fin 2 → ℝ => (b + x 1)⁻¹ ^ e *
        (CPoly.eval [(m, c)] (fun j => mtAtom t1q a b (d / 2) j x) *
          massTwoW t1q a b (d / 2) x)) (orth (Fin 2)) := by
      refine (integrableOn_massTwo ha hb (by linarith) hq [(m, c)]).bdd_mul (c := b⁻¹ ^ e)
        (ContinuousOn.aestronglyMeasurable ?_ measurableSet_orth) ?_
      · refine ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_) e
        have := mem_orth.1 hx 1
        positivity
      · filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
        have h1 := mem_orth.1 hx 1
        rw [norm_pow, norm_inv, Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hb (by linarith)) e
    cases m with
    | nil =>
      refine (hc 0 []).congr_fun (fun x _ => ?_) measurableSet_orth
      simp [CPoly.eval_eq_sum, Mono.eval_nil]
    | cons e m =>
      refine (hc e m).congr_fun (fun x _ => ?_) measurableSet_orth
      simp only [CPoly.eval_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Mono.eval_cons, nestAt]
      ring
  induction N with
  | nil => simp [CPoly.eval_nil]
  | cons t N ih =>
    refine ((hm t).add ih).congr_fun (fun x _ => ?_) measurableSet_orth
    simp only [Pi.add_apply, CPoly.eval_eq_sum, List.map_cons, List.sum_cons]
    ring

/-- A combination of two numerators. -/
theorem nestVal_comb (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) {N P Q : CPoly} {c e : ℝ}
    (h : ∀ x, N.eval (nestAt d a b x) =
      c * P.eval (nestAt d a b x) + e * Q.eval (nestAt d a b x)) :
    nestVal N d a b = c * nestVal P d a b + e * nestVal Q d a b := by
  simp only [nestVal]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_nest hd ha hb P).const_mul _)
      ((integrableOn_nest hd ha hb Q).const_mul _)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [h]
  ring

theorem hM_eq (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) : hM d a b =
    (d - 2) / 8 * (nestVal t1G0 d a b + 4 * (d - 2) * nestVal t1G1 d a b) := by
  rw [hM, nestVal_comb hd ha hb (c := 1) (e := 4 * (d - 2)) (P := t1G0) (Q := t1G1) fun x => ?_,
    one_mul]
  have h9 : nestAt d a b x 10 = d / 2 := mtAtom_add (q := t1q) (a := a) (b := b) 7 x
  rw [CPoly.eval_append, CPoly.eval_mul]
  simp only [CPoly.eval_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Mono.eval_cons, Mono.eval_nil, h9]
  push_cast
  ring

theorem hD_eq (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) : hD d a b =
    (d - 2) / 4 * (-1 * nestVal t1G0 d a b + 4 * nestVal t1G1 d a b) := by
  rw [hD, nestVal_comb hd ha hb (c := -1) (e := 4) (P := t1G0) (Q := t1G1) fun x => ?_]
  rw [CPoly.eval_append, CPoly.eval_smul, CPoly.eval_smul]
  push_cast
  ring

end Outer

/-! ### The term at a point -/

/-- The inner factor. -/
noncomputable def t1In (P : CPoly) (d b : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  (P.eval fun j => massAt d b j x) * massW d b x

/-- The outer factor. -/
noncomputable def t1Out (N : CPoly) (d a b : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  N.eval (nestAt d a b x) * massTwoW t1q a b (d / 2) x

theorem eval_t1n (v : ℕ → ℝ) : t1n.eval v = v 3 * (v 1 + v 4) + v 1 * v 4 := by
  simp only [t1n, CPoly.eval_add, CPoly.eval_mul, CPoly.eval_var]

theorem eval_t1u (v : ℕ → ℝ) : t1u.eval v = (v 0 + v 3) * (v 1 + v 4) + v 1 * v 4 := by
  simp only [t1u, CPoly.eval_add, CPoly.eval_mul, CPoly.eval_var]

theorem t1_pt (d : ℝ) {a y : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (hy : ∀ i, 0 < y i) :
    SetEF3h.R.data.letter t1X d (Fin.append a y) =
      ((t1In t1P0 d (a 2) (fun _ => y 2) * t1Out t1G0 d (a 0) (a 1) ![y 0, y 1] +
        t1In t1P1 d (a 2) (fun _ => y 2) * t1Out t1G1 d (a 0) (a 1) ![y 0, y 1] : ℝ) : ℂ) := by
  set v : ℕ → ℝ := Split.par (C := t1C) a y with hvd
  have v0 : v 0 = a 0 := rfl
  have v1 : v 1 = a 1 := rfl
  have v2 : v 2 = a 2 := rfl
  have v3 : v 3 = y 0 := rfl
  have v4 : v 4 = y 1 := rfl
  have v5 : v 5 = y 2 := rfl
  have a0 := ha 0
  have a1 := ha 1
  have a2 := ha 2
  have y0 := hy 0
  have y1 := hy 1
  have y2 := hy 2
  set σ := symVal t1C.N t1C.fs (d / 2) v with hσ
  have s0 : σ 0 = d / 2 := symVal_lt _ _ _ _ (by decide)
  have s3 : σ 3 = a 2 := symVal_lt _ _ _ _ (by decide)
  have s4 : σ 4 = y 0 := symVal_lt _ _ _ _ (by decide)
  have s5 : σ 5 = y 1 := symVal_lt _ _ _ _ (by decide)
  have s6 : σ 6 = y 2 := symVal_lt _ _ _ _ (by decide)
  have hs := t1_syms
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨hs0, hs3⟩, hsU⟩ := hs
  have s7 : σ 7 = (a 2 + y 2)⁻¹ := by
    refine (symVal_sym t1C.N t1C.fs (d / 2) v (b := 0) (j := 0) (by decide) (by decide)).trans ?_
    change CPoly.one.eval v / CPoly.eval [([0, 0, 1], 1), ([0, 0, 0, 0, 0, 1], 1)] v = _
    rw [CPoly.eval_one]
    simp [CPoly.eval_eq_sum, Mono.eval_cons, Mono.eval_nil, v2, v5]
  have s13 : σ 13 = (a 1 + y 1)⁻¹ := by
    refine (symVal_sym t1C.N t1C.fs (d / 2) v (b := 2) (j := 0) (by decide) (by decide)).trans ?_
    change CPoly.one.eval v / CPoly.eval [([0, 1], 1), ([0, 0, 0, 0, 1], 1)] v = _
    rw [CPoly.eval_one]
    simp [CPoly.eval_eq_sum, Mono.eval_cons, Mono.eval_nil, v1, v4]
  have s8 : σ 8 = (a 1 + y 1) / ((a 0 + y 0) * (a 1 + y 1) + a 1 * y 1) := by
    refine (symVal_sym t1C.N t1C.fs (d / 2) v (b := 1) (j := 0) (by decide) (by decide)).trans ?_
    rw [CPoly.eval_of_eqv hs0, CPoly.eval_of_eqv hsU, eval_t1u, CPoly.eval_add, CPoly.eval_var,
      CPoly.eval_var, v0, v1, v3, v4]
  have s11 : σ 11 = (y 0 * (a 1 + y 1) + a 1 * y 1) /
      ((a 0 + y 0) * (a 1 + y 1) + a 1 * y 1) := by
    refine (symVal_sym t1C.N t1C.fs (d / 2) v (b := 1) (j := 3) (by decide) (by decide)).trans ?_
    rw [CPoly.eval_of_eqv hs3, CPoly.eval_of_eqv hsU, eval_t1u, eval_t1n, v0, v1, v3, v4]
  -- the numerators
  have hu := t1_uses
  simp only [Bool.and_eq_true] at hu
  obtain ⟨⟨⟨u0, u1⟩, u2⟩, u3⟩ := hu
  have eI {P : CPoly} (h : P.usesOnly [0, 2, 3] = true) : (CPoly.rawSubst t1I P).eval σ =
      P.eval fun j => massAt d (a 2) j (fun _ : Fin 1 => y 2) := by
    rw [CPoly.eval_rawSubst]
    refine CPoly.eval_of_usesOnly h fun k hk => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (CPoly.eval_var 0 σ).trans s0
    · exact (CPoly.eval_var 7 σ).trans (s7.trans (by simp [massAt, vol]))
    · exact (CPoly.eval_var 6 σ).trans (s6.trans (by simp [massAt, line]))
  have eO {P : CPoly} (h : P.usesOnly [0, 1, 2, 5, 8, 10] = true) :
      (CPoly.rawSubst t1O P).eval σ = P.eval (nestAt d (a 0) (a 1) ![y 0, y 1]) := by
    rw [CPoly.eval_rawSubst]
    refine CPoly.eval_of_usesOnly h fun k hk => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (CPoly.eval_var 13 σ).trans s13
    · exact (CPoly.eval_var 4 σ).trans s4
    · exact (CPoly.eval_var 5 σ).trans s5
    · exact (CPoly.eval_var 8 σ).trans (s8.trans (loopR_t1 ![y 0, y 1]).symm)
    · exact (CPoly.eval_var 11 σ).trans (s11.trans (loopS_t1 ![y 0, y 1]).symm)
    · exact (CPoly.eval_var 0 σ).trans s0
  have eN := Split.eval_numL (C := t1C) t1_reps d v
  rw [← hσ, CPoly.eval_of_eqvCode t1_num, CPoly.eval_append, CPoly.eval_rawMul,
    CPoly.eval_rawMul, eI u0, eI u1, eO u2, eO u3] at eN
  -- the weight
  have hp := t1_polys
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨⟨pU, p6⟩, p7⟩, p18⟩, p16⟩, p19⟩, p17⟩ := hp
  have eU : CPoly.eval (SetEF3h.R.data.p t1X.u) v =
      ((a 0 + y 0) * (a 1 + y 1) + a 1 * y 1) * (a 2 + y 2) := by
    rw [CPoly.eval_of_eqv pU, CPoly.eval_mul, eval_t1u, CPoly.eval_add, CPoly.eval_var,
      CPoly.eval_var, v0, v1, v2, v3, v4, v5]
  have eE : (t1X.ex.map fun e => ThmR.ev (SetEF3h.R.data.p e.1) (fun i => (v i : ℂ)) /
      ThmR.ev (SetEF3h.R.data.p e.2) fun i => (v i : ℂ)).sum =
      ((loopF (vtxU t1q) (vtxV t1q) (a 0) (a 1) ![y 0, y 1] + y 2 ^ 2 / (a 2 + y 2) : ℝ) : ℂ) := by
    rw [loopF_t1 a0 a1 (by intro i; fin_cases i; exacts [y0, y1]), t1_ex]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, CPoly.ev_ofReal,
      CPoly.eval_of_eqv p6, CPoly.eval_of_eqv p7, CPoly.eval_of_eqv p18, CPoly.eval_of_eqv p16,
      CPoly.eval_of_eqv p19, CPoly.eval_of_eqv p17, CPoly.eval_mul, CPoly.eval_add,
      CPoly.eval_var, eval_t1n, eval_t1u, v0, v1, v2, v3, v4, v5, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    push_cast
    ring
  have eP : ∏ i : Fin (3 + 3), ((Fin.append a y i : ℝ) : ℂ) ^ (SetEF3h.R.data.nu.getD i 0 - 1) =
      ∏ i : Fin t1C.N, (v i : ℂ) ^ (SetEF3h.R.data.nu.getD i 0 - 1) :=
    Finset.prod_congr rfl fun i _ => by
      have e : v i = Fin.append a y i := by fin_cases i <;> rfl
      rw [e]
  have eX : ThmR.ext (Fin.append a y) = fun i => ((v i : ℝ) : ℂ) :=
    Split.ext_append (C := t1C) a y
  have hU : 0 < (a 0 + y 0) * (a 1 + y 1) + a 1 * y 1 := by positivity
  have h2 : 0 < a 2 + y 2 := by positivity
  rw [ThmR.Data.letter, ThmR.Data.tval, eX, eP, eE, CPoly.ev_ofReal, ← mul_assoc, ← mul_assoc,
    ← eN, eU, show (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  refine congrArg _ ?_
  have w1 : massW d (a 2) (fun _ : Fin 1 => y 2) =
      (a 2 + y 2) ^ (-(d / 2)) * Real.exp (-(y 2 ^ 2 / (a 2 + y 2))) := by simp [massW, vol]
  have w2 : massTwoW t1q (a 0) (a 1) (d / 2) ![y 0, y 1] =
      ((a 0 + y 0) * (a 1 + y 1) + a 1 * y 1) ^ (-(d / 2)) *
        Real.exp (-loopF (vtxU t1q) (vtxV t1q) (a 0) (a 1) ![y 0, y 1]) :=
    congrArg (fun u : ℝ => u ^ (-(d / 2)) * _) (loopU_t1 ![y 0, y 1])
  rw [t1In, t1In, t1Out, t1Out, w1, w2, Real.mul_rpow hU.le h2.le, neg_add,
    Real.exp_add]
  ring

/-! ### The integral -/

/-- The two blocks of electron lines. -/
def t1E : (Σ b : Fin 2, Fin (![1, 2] b)) ≃ Fin 3 where
  toFun := fun ⟨b, j⟩ => match b, j with
    | 0, _ => 2
    | 1, j => ⟨j.1, by have := j.2; change _ < 2 at this; omega⟩
  invFun i := ![⟨1, (0 : Fin 2)⟩, ⟨1, (1 : Fin 2)⟩, ⟨0, (0 : Fin 1)⟩] i
  left_inv := by decide
  right_inv := by decide

theorem fubini_t1 {f : (Fin 1 → ℝ) → ℝ} {g : (Fin 2 → ℝ) → ℝ} (hf : IntegrableOn f (orth (Fin 1)))
    (hg : IntegrableOn g (orth (Fin 2))) :
    IntegrableOn (fun y : Fin 3 → ℝ => f (fun _ => y 2) * g ![y 0, y 1]) (orth (Fin 3)) ∧
      ∫ y in orth (Fin 3), f (fun _ => y 2) * g ![y 0, y 1] =
        (∫ x in orth (Fin 1), f x) * ∫ x in orth (Fin 2), g x := by
  have h := integral_blocks t1E (g := fun b => match b with | 0 => f | 1 => g) fun b =>
    match b with | 0 => hf | 1 => hg
  have e : ∀ y : Fin 3 → ℝ, (fun j : Fin 2 => y (t1E ⟨1, j⟩)) = ![y 0, y 1] := fun y => by
    funext j; fin_cases j <;> rfl
  simp only [Fin.prod_univ_two] at h
  exact ⟨h.1.congr_fun (fun y _ => congrArg (f (fun _ => y 2) * g ·) (e y)) measurableSet_orth,
    (setIntegral_congr_fun measurableSet_orth fun y _ =>
      congrArg (f (fun _ => y 2) * g ·) (e y).symm).trans h.2⟩

/-- **The electron integral of the term `1`** at positive photon parameters. -/
theorem t1_int {d : ℝ} (h4 : 4 < d) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y => dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data 1 d
      (Fin.append a y)) (orth (Fin 3)) ∧
    eInt (q := 3) (dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data 1 d) a =
      ((m1Fix d (a 2) * hM d (a 0) (a 1) + fFix d (a 2) * hD d (a 0) (a 1) : ℝ) : ℂ) := by
  have hd : 0 < d := by linarith
  have hi (P : CPoly) : IntegrableOn (t1In P d (a 2)) (orth (Fin 1)) :=
    (massBlock (d := d) (b := a 2) 1 hd.le (ha 2)).integrable P
  have ho (N : CPoly) := integrableOn_nest hd (ha 0) (ha 1) N
  obtain ⟨i0, e0⟩ := fubini_t1 (hi t1P0) (ho t1G0)
  obtain ⟨i1, e1⟩ := fubini_t1 (hi t1P1) (ho t1G1)
  have hG : ∀ y ∈ orth (Fin 3), dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data 1 (d : ℂ)
      (Fin.append a y) = (((d - 2) / 2 * (t1In t1P0 d (a 2) (fun _ => y 2) *
        t1Out t1G0 d (a 0) (a 1) ![y 0, y 1] + t1In t1P1 d (a 2) (fun _ => y 2) *
          t1Out t1G1 d (a 0) (a 1) ![y 0, y 1]) : ℝ) : ℂ) := fun y hy => by
    refine (congrArg _ (t1_pt d ha (mem_orth.1 hy))).trans ?_
    push_cast
    ring
  refine ⟨IntegrableOn.congr_fun ((i0.add i1).const_mul ((d - 2) / 2)).ofReal
    (fun y hy => (hG y hy).symm) measurableSet_orth, ?_⟩
  rw [eInt, setIntegral_congr_fun measurableSet_orth hG, integral_complex_ofReal,
    integral_const_mul]
  refine congrArg _ ((congrArg _ ((integral_add i0 i1).trans (congrArg₂ _ e0 e1))).trans ?_)
  change (d - 2) / 2 * (oneVal true 1 d (a 2) t1P0 * nestVal t1G0 d (a 0) (a 1) +
    oneVal true 1 d (a 2) t1P1 * nestVal t1G1 d (a 0) (a 1)) = _
  rw [t1P0_val h4 (ha 2), t1P1_val h4 (ha 2), hM_eq hd (ha 0) (ha 1), hD_eq hd (ha 0) (ha 1)]
  ring

/-- **The term `1` of the data of f3h.** -/
theorem letter_1 : LetterEq (q := 3) (dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data 1)
    [.two (fun _ => 1) (cx m1Fix) (cx₂ hM), .two (fun _ => 1) (cx fFix) (cx₂ hD)] := by
  refine ⟨phAll_of fun d h4 _ a ha => (t1_int h4 ha).1, phAll_of fun d h4 _ a ha => ?_⟩
  rw [← photonSym_comp (lsum _ d) a rot]
  refine photonSym_congr fun s => (t1_int h4 fun i => ha _).2.trans ?_
  simp [lsum, LVal.val, cx, cx₂, rot]

end QED.ChainProof.SetECrossMaj.F3h
