/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESelfE
public import QED.ThreeLoopE.SetELetterClear
public import QED.ThreeLoopE.SetEThmRY2b
import Mathlib.Tactic.FieldSimp

/-!
# The letter `P` of `y₂` f2b is the certificate `y2bPCert`

The numerator of the term `P` (number `3`) of `ThmR.Y2b.data` contains the atoms `a₄ / (a₁ + a₄)`
and `1 / (a₁ + a₄)`, which are not polynomials in the atoms of the rainbow block. After
multiplication with `U³ (a₁ + a₄)³ 2⁶` the identity `d a₃ a₄ · P = y2bPCert.data` is one of
polynomials, checked by the kernel (`y2bP_clr`, with a control). `y2bP_num` is the identity of
the values at positive parameters and real `d`, in the complex numbers of `ThmR`; `y2bP_U` says
that the polynomial `U` of the term is `loopU` of the block. With `y2bP_value` this gives the
integral of the letter over the electron parameters.
-/

@[expose] public section

open QED.ThreeLoopE.Engine.Clear

namespace QED.ThreeLoopE.Engine

open CPoly

/-- `U` of the rainbow block in the parameters `a₀, a₁, a₃, a₄` (variables `0, …, 3`). -/
def rbU : CPoly := norm [([1, 1], 1), ([1, 0, 0, 1], 1), ([0, 1, 1], 1), ([0, 0, 1, 1], 1),
  ([0, 1, 0, 1], 1)]

/-- The denominators of the atoms of `vtxTable j2bPq`: `U` and `2`. -/
def rbDen : List CPoly := [rbU, [([], 2)]]

/-- The atoms of `vtxTable j2bPq` as fractions: `d / 2` (with `d` the variable `4`), `R`, then
`x_k (R q_k)_s`. -/
def rbTab : Tab := [(clrVar 4, 1), (norm [([0, 1], 1), ([0, 0, 0, 1], 1)], 0),
  ([([0, 0, 0, 1], -1)], 0), (norm [([1], 1), ([0, 0, 1], 1), ([0, 0, 0, 1], 1)], 0),
  (norm [([0, 1, 1], 1), ([0, 0, 1, 1], 1)], 0), ([([0, 0, 1, 1], -1)], 0),
  ([([0, 1, 0, 1], 1)], 0), (norm [([1, 0, 0, 1], 1), ([0, 0, 1, 1], 1)], 0)]

/-- The term `P` of `y₂` f2b. -/
def y2bX : ThmR.Term := ThmR.Y2b.data.terms.getD 3 ⟨0, [], []⟩

/-- **The kernel check**: `-d a₃ a₄ · P = y2bPCert.data`, cleared of `U³ (a₁ + a₄)³` and `U³ 2⁶`. -/
theorem y2bP_clr : clrCheck ThmR.Y2b.data.P ThmR.Y2b.data.atoms [0, 6] [3, 0, 0, 0, 0, 0, 3]
    y2bX.num rbDen rbTab [0, 1] [3, 6] (cpToNum y2bPCert.data) 4 [([0, 0, 1, 1, 1], -1)] =
      true := by
  decide +kernel

/-- Control: with `+d a₃ a₄` the check fails. -/
theorem y2bP_clr_control : clrCheck ThmR.Y2b.data.P ThmR.Y2b.data.atoms [0, 6]
    [3, 0, 0, 0, 0, 0, 3] y2bX.num rbDen rbTab [0, 1] [3, 6] (cpToNum y2bPCert.data) 4
      [([0, 0, 1, 1, 1], 1)] = false := by
  decide +kernel

/-- The data use only the parameters, and `P₀ = U`, `P₆ = a₁ + a₄`. -/
theorem y2b_data_ok : ((ThmR.Y2b.data.P.all fun P => usesOnly P [0, 1, 2, 3]) &&
    (ThmR.Y2b.data.atoms.all fun A => usesOnly A.1 [0, 1, 2, 3]) &&
    allZero (sub (norm (ThmR.Y2b.data.P.getD 0 [])) rbU) &&
    allZero (sub (norm (ThmR.Y2b.data.P.getD 6 [])) (norm [([0, 1], 1), ([0, 0, 0, 1], 1)])) &&
    usesOnly y2bPCert.data [0, 1, 2, 3, 4, 5, 6, 7] && y2bX.u == 0) = true := by
  decide +kernel

/-! ### Values -/

/-- The point: the parameters `a₀, a₁, a₃, a₄`, then `d`. -/
noncomputable def y2bPt (a b d : ℝ) (y : Fin 2 → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then a else if i = 1 then b else if i = 2 then y 0 else if i = 3 then y 1 else
    if i = 4 then d else 1

theorem usesOnly_getD {L : List CPoly} (h : (L.all fun P => usesOnly P [0, 1, 2, 3]) = true)
    (k : ℕ) : usesOnly (L.getD k []) [0, 1, 2, 3] = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : L[k]? with
  | none => rfl
  | some P => exact List.all_eq_true.1 h P (List.mem_of_getElem? hk)

theorem ev_ext {p : CPoly} (hp : usesOnly p [0, 1, 2, 3] = true) (a b d : ℝ) (y : Fin 2 → ℝ) :
    ThmR.ev p (ThmR.ext (Fin.append ![a, b] y)) = ((p.eval (y2bPt a b d y) : ℝ) : ℂ) := by
  have e : ThmR.ext (Fin.append ![a, b] y) = fun i => ((if h : i < 4 then
      Fin.append ![a, b] y ⟨i, h⟩ else 1 : ℝ) : ℂ) := by
    funext i; unfold ThmR.ext; split_ifs <;> simp
  rw [e, ThmR.ev_ofReal]
  congr 1
  refine eval_of_usesOnly hp fun i hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp [y2bPt, Fin.append, Fin.addCases]

theorem data_ok : (ThmR.Y2b.data.P.all fun P => usesOnly P [0, 1, 2, 3]) = true ∧
    (ThmR.Y2b.data.atoms.all fun A => usesOnly A.1 [0, 1, 2, 3]) = true ∧
    allZero (sub (norm (ThmR.Y2b.data.P.getD 0 [])) rbU) = true ∧
    allZero (sub (norm (ThmR.Y2b.data.P.getD 6 [])) (norm [([0, 1], 1), ([0, 0, 0, 1], 1)])) =
      true ∧ usesOnly y2bPCert.data [0, 1, 2, 3, 4, 5, 6, 7] = true ∧ y2bX.u = 0 := by
  have h := y2b_data_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem rb_loop00 (a : ℝ) (y : Fin 2 → ℝ) : loop00 (vtxU j2bPq) a y = a + y 0 + y 1 := by
  show a + ∑ i : Fin 2, y i * vtxU j2bPq i ^ 2 = _
  simp [Fin.sum_univ_two, vtxU, j2bPq]
  ring

theorem rb_loop01 (y : Fin 2 → ℝ) : loop01 (vtxU j2bPq) (vtxV j2bPq) y = y 1 := by
  show ∑ i : Fin 2, y i * (vtxU j2bPq i * vtxV j2bPq i) = _
  simp [Fin.sum_univ_two, vtxU, vtxV, j2bPq]

theorem rb_loop11 (b : ℝ) (y : Fin 2 → ℝ) : loop11 (vtxV j2bPq) b y = b + y 1 := by
  show b + ∑ i : Fin 2, y i * vtxV j2bPq i ^ 2 = _
  simp [Fin.sum_univ_two, vtxV, j2bPq]

theorem rb_loop00' (a : ℝ) (y : Fin 2 → ℝ) :
    loop00 (vtxU ([(1, 0), (1, 1)] : List (ℤ × ℤ))) a y = a + y 0 + y 1 := rb_loop00 a y

theorem rb_loop01' (y : Fin 2 → ℝ) :
    loop01 (vtxU ([(1, 0), (1, 1)] : List (ℤ × ℤ))) (vtxV [(1, 0), (1, 1)]) y = y 1 :=
  rb_loop01 y

theorem rb_loop11' (b : ℝ) (y : Fin 2 → ℝ) :
    loop11 (vtxV ([(1, 0), (1, 1)] : List (ℤ × ℤ))) b y = b + y 1 := rb_loop11 b y

theorem eval_rbU (a b d : ℝ) (y : Fin 2 → ℝ) :
    rbU.eval (y2bPt a b d y) = loopU (vtxU j2bPq) (vtxV j2bPq) a b y := by
  simp [rbU, eval_norm, Mono.eval_cons, Mono.eval_nil, y2bPt, loopU, rb_loop00, rb_loop01,
    rb_loop11]
  ring

theorem eval_of_eqvZero {P Q : CPoly} (h : allZero (sub (norm P) Q) = true) (v : ℕ → ℝ) :
    P.eval v = Q.eval v := by
  have e := eval_eq_zero_of_allZero h v
  rw [eval_sub, eval_norm] at e
  linarith

/-- The atoms of `rbTab` are those of `vtxAtom`. -/
theorem rbTab_atom (a b d : ℝ) (y : Fin 2 → ℝ) (hU : loopU (vtxU j2bPq) (vtxV j2bPq) a b y ≠ 0)
    {i : ℕ} (hi : i ∈ [0, 1, 2, 3, 4, 5, 6, 7]) :
    (rbTab.getD i ([], 0)).1.eval (y2bPt a b d y) /
        (rbDen.getD (rbTab.getD i ([], 0)).2 []).eval (y2bPt a b d y) =
      vtxAtom j2bPq a b (d / 2) i y := by
  have hU' := hU
  rw [← eval_rbU a b d y] at hU'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rbTab, rbDen, List.getD_cons_succ, List.getD_cons_zero] at hU' ⊢
    rw [← eval_rbU a b d y] at hU
    simp [vtxAtom, loopR, loopRq, rb_loop00', rb_loop01', rb_loop11', vtxU, vtxV, j2bPq,
      eval_norm, clrVar, Mono.eval_cons, Mono.eval_nil, y2bPt,
      eval_rbU] at hU ⊢
    try field_simp
    try ring

/-- **The numerator of `P` of `y₂` f2b** at positive parameters and real `d`:
`-d a₃ a₄ · P = y2bPCert.data`, at the atoms of the rainbow block. -/
theorem y2bP_num (d a b : ℝ) (y : Fin 2 → ℝ) (ha : 0 < a) (hb : 0 < b) (hy : ∀ i, 0 < y i) :
    -(d : ℂ) * ((y 0 : ℂ) * y 1) * (y2bX.num.map fun m => ThmR.evC m.1 (d : ℂ) *
        ThmR.Y2b.data.evA m.2 (ThmR.ext (Fin.append ![a, b] y))).sum =
      ((y2bPCert.data.eval (fun i => vtxAtom j2bPq a b (d / 2) i y) : ℝ) : ℂ) := by
  obtain ⟨hP, hA, h0, h6, hG, -⟩ := data_ok
  set v := y2bPt a b d y with hv
  have hU := loopU_pos (u := vtxU j2bPq) (v := vtxV j2bPq) ha hb hy
  have hd : v 4 = d := by simp [hv, y2bPt]
  have e1 : (y2bX.num.map fun m => ThmR.evC m.1 (d : ℂ) *
      ThmR.Y2b.data.evA m.2 (ThmR.ext (Fin.append ![a, b] y))).sum =
        ((evN ThmR.Y2b.data.P ThmR.Y2b.data.atoms 4 y2bX.num v : ℝ) : ℂ) := by
    rw [← ThmR.num_ofReal, hd]
    congr 1
  have hP1 : ∀ k ∈ [0, 6], CPoly.eval (ThmR.Y2b.data.P.getD k []) v ≠ 0 := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · rw [eval_of_eqvZero h0, hv, eval_rbU]; exact hU.ne'
    · rw [eval_of_eqvZero h6]
      simp [eval_norm, Mono.eval_cons, Mono.eval_nil, hv, y2bPt]
      linarith [hy 1]
  have hP2 : ∀ k ∈ [0, 1], (rbDen.getD k []).eval v ≠ 0 := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · simp only [rbDen, List.getD_cons_zero]; rw [hv, eval_rbU]; exact hU.ne'
    · simp [rbDen, Mono.eval_nil]
  have e2 := clrCheck_sound y2bP_clr v hP1 hP2
  rw [evN_cpToNum] at e2
  have e3 : y2bPCert.data.eval (fun i => (rbTab.getD i ([], 0)).1.eval v /
      (rbDen.getD (rbTab.getD i ([], 0)).2 []).eval v) =
        y2bPCert.data.eval (fun i => vtxAtom j2bPq a b (d / 2) i y) :=
    eval_of_usesOnly hG fun i hi => rbTab_atom a b d y hU.ne' hi
  have hpre : CPoly.eval [([0, 0, 1, 1, 1], -1)] v = -(d * (y 0 * y 1)) := by
    simp [hv, y2bPt, Mono.eval_cons, Mono.eval_nil]
    ring
  rw [e1, ← e3, ← e2, hpre]
  push_cast
  ring

/-- The polynomial `U` of the term `P` is `loopU` of the rainbow block. -/
theorem y2bP_U (d a b : ℝ) (y : Fin 2 → ℝ) :
    ThmR.ev (ThmR.Y2b.data.p y2bX.u) (ThmR.ext (Fin.append ![a, b] y)) =
      ((loopU (vtxU j2bPq) (vtxV j2bPq) a b y : ℝ) : ℂ) := by
  obtain ⟨hP, -, h0, -, -, hu⟩ := data_ok
  rw [hu, ThmR.Data.p, ev_ext (usesOnly_getD hP 0) a b d y, eval_of_eqvZero h0, eval_rbU]

end QED.ThreeLoopE.Engine
