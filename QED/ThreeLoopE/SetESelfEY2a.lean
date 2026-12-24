/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESelfEY2b
public import QED.ThreeLoopE.SetEThmRY2a
import Mathlib.Tactic.FieldSimp

/-!
# The letter `P` of `y₂` f2a is the certificate `y2aPCert`

The numerator of the term `P` (number `3`) of `ThmR.Y2a.data` has atoms with the denominator `U`;
one of them, `(a₂ a₄ + a₂ a₃ + a₁ a₃ + a₁ a₂) / U`, is not a polynomial in the atoms of the crossed
block. After multiplication with `U²` and `U² 2⁴` the identity `-d · P = y2aPCert.data` is one of
polynomials, checked by the kernel (`y2aP_clr`, with a control). `y2aP_num` is the identity of the
values at positive parameters and real `d`; `y2aP_U` says that the polynomial `U` of the term is
`loopU` of the block.
-/

@[expose] public section

open QED.ThreeLoopE.Engine.Clear

namespace QED.ThreeLoopE.Engine

open CPoly

/-- `U` of the crossed block in the parameters `a₀, …, a₄` (variables `0, …, 4`). -/
def crU : CPoly := norm [([1, 1], 1), ([1, 0, 0, 1], 1), ([1, 0, 0, 0, 1], 1), ([0, 1, 1], 1),
  ([0, 1, 0, 1], 1), ([0, 0, 1, 1], 1), ([0, 0, 1, 0, 1], 1), ([0, 0, 0, 1, 1], 1)]

/-- The denominators of the atoms of `vtxTable j2aPq`: `U` and `2`. -/
def crDen : List CPoly := [crU, [([], 2)]]

/-- The atoms of `vtxTable j2aPq` as fractions: `d / 2` (with `d` the variable `5`), `R`, then
`x_k (R q_k)_s`. -/
def crTab : Tab := [(clrVar 5, 1),
  (norm [([0, 1], 1), ([0, 0, 0, 1], 1), ([0, 0, 0, 0, 1], 1)], 0), ([([0, 0, 0, 1], -1)], 0),
  (norm [([1], 1), ([0, 0, 1], 1), ([0, 0, 0, 1], 1)], 0),
  (norm [([0, 1, 1], 1), ([0, 0, 1, 1], 1), ([0, 0, 1, 0, 1], 1)], 0), ([([0, 0, 1, 1], -1)], 0),
  (norm [([0, 1, 0, 1], 1), ([0, 0, 0, 1, 1], 1)], 0),
  (norm [([1, 0, 0, 1], 1), ([0, 0, 1, 1], 1)], 0), ([([0, 0, 0, 1, 1], -1)], 0),
  (norm [([1, 0, 0, 0, 1], 1), ([0, 0, 1, 0, 1], 1), ([0, 0, 0, 1, 1], 1)], 0)]

/-- The term `P` of `y₂` f2a. -/
def y2aX : ThmR.Term := ThmR.Y2a.data.terms.getD 3 ⟨0, [], []⟩

/-- **The kernel check**: `-d · P = y2aPCert.data`, cleared of `U²` and `U² 2⁴`. -/
theorem y2aP_clr : clrCheck ThmR.Y2a.data.P ThmR.Y2a.data.atoms [0] [2] y2aX.num crDen crTab
    [0, 1] [2, 4] (cpToNum y2aPCert.data) 5 [([0, 0, 0, 0, 0, 1], -1)] = true := by
  decide +kernel

/-- Control: with `+d` the check fails. -/
theorem y2aP_clr_control : clrCheck ThmR.Y2a.data.P ThmR.Y2a.data.atoms [0] [2] y2aX.num crDen
    crTab [0, 1] [2, 4] (cpToNum y2aPCert.data) 5 [([0, 0, 0, 0, 0, 1], 1)] = false := by
  decide +kernel

/-- The data use only the parameters, and `P₀ = U`. -/
theorem y2a_data_ok : ((ThmR.Y2a.data.P.all fun P => usesOnly P [0, 1, 2, 3, 4]) &&
    (ThmR.Y2a.data.atoms.all fun A => usesOnly A.1 [0, 1, 2, 3, 4]) &&
    allZero (sub (norm (ThmR.Y2a.data.P.getD 0 [])) crU) &&
    usesOnly y2aPCert.data [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] && y2aX.u == 0) = true := by
  decide +kernel

/-! ### Values -/

/-- The point: the parameters `a₀, …, a₄`, then `d`. -/
noncomputable def y2aPt (a b d : ℝ) (y : Fin 3 → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then a else if i = 1 then b else if i = 2 then y 0 else if i = 3 then y 1 else
    if i = 4 then y 2 else if i = 5 then d else 1

theorem usesOnly_getD₅ {L : List CPoly}
    (h : (L.all fun P => usesOnly P [0, 1, 2, 3, 4]) = true) (k : ℕ) :
    usesOnly (L.getD k []) [0, 1, 2, 3, 4] = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : L[k]? with
  | none => rfl
  | some P => exact List.all_eq_true.1 h P (List.mem_of_getElem? hk)

theorem ev_ext₅ {p : CPoly} (hp : usesOnly p [0, 1, 2, 3, 4] = true) (a b d : ℝ)
    (y : Fin 3 → ℝ) :
    ThmR.ev p (ThmR.ext (Fin.append ![a, b] y)) = ((p.eval (y2aPt a b d y) : ℝ) : ℂ) := by
  have e : ThmR.ext (Fin.append ![a, b] y) = fun i => ((if h : i < 5 then
      Fin.append ![a, b] y ⟨i, h⟩ else 1 : ℝ) : ℂ) := by
    funext i; unfold ThmR.ext; split_ifs <;> simp
  rw [e, ThmR.ev_ofReal]
  congr 1
  refine eval_of_usesOnly hp fun i hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [y2aPt, Fin.append, Fin.addCases]

theorem y2a_ok : (ThmR.Y2a.data.P.all fun P => usesOnly P [0, 1, 2, 3, 4]) = true ∧
    (ThmR.Y2a.data.atoms.all fun A => usesOnly A.1 [0, 1, 2, 3, 4]) = true ∧
    allZero (sub (norm (ThmR.Y2a.data.P.getD 0 [])) crU) = true ∧
    usesOnly y2aPCert.data [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = true ∧ y2aX.u = 0 := by
  have h := y2a_data_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem cr_loop00 (a : ℝ) (y : Fin 3 → ℝ) :
    loop00 (vtxU ([(1, 0), (1, 1), (0, 1)] : List (ℤ × ℤ))) a y = a + y 0 + y 1 := by
  show a + ∑ i : Fin 3, y i * vtxU j2aPq i ^ 2 = _
  simp [Fin.sum_univ_three, vtxU, j2aPq]
  ring

theorem cr_loop01 (y : Fin 3 → ℝ) :
    loop01 (vtxU ([(1, 0), (1, 1), (0, 1)] : List (ℤ × ℤ))) (vtxV [(1, 0), (1, 1), (0, 1)]) y =
      y 1 := by
  show ∑ i : Fin 3, y i * (vtxU j2aPq i * vtxV j2aPq i) = _
  simp [Fin.sum_univ_three, vtxU, vtxV, j2aPq]

theorem cr_loop11 (b : ℝ) (y : Fin 3 → ℝ) :
    loop11 (vtxV ([(1, 0), (1, 1), (0, 1)] : List (ℤ × ℤ))) b y = b + y 1 + y 2 := by
  show b + ∑ i : Fin 3, y i * vtxV j2aPq i ^ 2 = _
  simp [Fin.sum_univ_three, vtxV, j2aPq]
  ring

theorem eval_crU (a b d : ℝ) (y : Fin 3 → ℝ) :
    crU.eval (y2aPt a b d y) = loopU (vtxU j2aPq) (vtxV j2aPq) a b y := by
  simp [crU, eval_norm, Mono.eval_cons, Mono.eval_nil, y2aPt, loopU, j2aPq, cr_loop00, cr_loop01,
    cr_loop11]
  ring

/-- The atoms of `crTab` are those of `vtxAtom`. -/
theorem crTab_atom (a b d : ℝ) (y : Fin 3 → ℝ) (hU : loopU (vtxU j2aPq) (vtxV j2aPq) a b y ≠ 0)
    {i : ℕ} (hi : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) :
    (crTab.getD i ([], 0)).1.eval (y2aPt a b d y) /
        (crDen.getD (crTab.getD i ([], 0)).2 []).eval (y2aPt a b d y) =
      vtxAtom j2aPq a b (d / 2) i y := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [crTab, crDen, List.getD_cons_succ, List.getD_cons_zero]
    rw [← eval_crU a b d y] at hU
    simp [vtxAtom, loopR, loopRq, cr_loop00, cr_loop01, cr_loop11, vtxU, vtxV, j2aPq,
      eval_norm, clrVar, Mono.eval_cons, Mono.eval_nil, y2aPt, eval_crU] at hU ⊢
    try field_simp
    try ring

/-- **The numerator of `P` of `y₂` f2a** at positive parameters and real `d`:
`-d · P = y2aPCert.data`, at the atoms of the crossed block. -/
theorem y2aP_num (d a b : ℝ) (y : Fin 3 → ℝ) (ha : 0 < a) (hb : 0 < b) (hy : ∀ i, 0 < y i) :
    -(d : ℂ) * (y2aX.num.map fun m => ThmR.evC m.1 (d : ℂ) *
        ThmR.Y2a.data.evA m.2 (ThmR.ext (Fin.append ![a, b] y))).sum =
      ((y2aPCert.data.eval (fun i => vtxAtom j2aPq a b (d / 2) i y) : ℝ) : ℂ) := by
  obtain ⟨hP, hA, h0, hG, -⟩ := y2a_ok
  set v := y2aPt a b d y with hv
  have hU := loopU_pos (u := vtxU j2aPq) (v := vtxV j2aPq) ha hb hy
  have hd : v 5 = d := by simp [hv, y2aPt]
  have e1 : (y2aX.num.map fun m => ThmR.evC m.1 (d : ℂ) *
      ThmR.Y2a.data.evA m.2 (ThmR.ext (Fin.append ![a, b] y))).sum =
        ((evN ThmR.Y2a.data.P ThmR.Y2a.data.atoms 5 y2aX.num v : ℝ) : ℂ) := by
    rw [← ThmR.num_ofReal, hd]
    congr 1
  have hP1 : ∀ k ∈ [0], CPoly.eval (ThmR.Y2a.data.P.getD k []) v ≠ 0 := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    rw [eval_of_eqvZero h0, hv, eval_crU]; exact hU.ne'
  have hP2 : ∀ k ∈ [0, 1], (crDen.getD k []).eval v ≠ 0 := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · simp only [crDen, List.getD_cons_zero]; rw [hv, eval_crU]; exact hU.ne'
    · simp [crDen, Mono.eval_nil]
  have e2 := clrCheck_sound y2aP_clr v hP1 hP2
  rw [evN_cpToNum] at e2
  have e3 : y2aPCert.data.eval (fun i => (crTab.getD i ([], 0)).1.eval v /
      (crDen.getD (crTab.getD i ([], 0)).2 []).eval v) =
        y2aPCert.data.eval (fun i => vtxAtom j2aPq a b (d / 2) i y) :=
    eval_of_usesOnly hG fun i hi => crTab_atom a b d y hU.ne' hi
  have hpre : CPoly.eval [([0, 0, 0, 0, 0, 1], -1)] v = -d := by
    simp [hv, y2aPt, Mono.eval_cons, Mono.eval_nil]
  rw [e1, ← e3, ← e2, hpre]
  push_cast
  ring

/-- The polynomial `U` of the term `P` is `loopU` of the crossed block. -/
theorem y2aP_U (d a b : ℝ) (y : Fin 3 → ℝ) :
    ThmR.ev (ThmR.Y2a.data.p y2aX.u) (ThmR.ext (Fin.append ![a, b] y)) =
      ((loopU (vtxU j2aPq) (vtxV j2aPq) a b y : ℝ) : ℂ) := by
  obtain ⟨hP, -, h0, -, hu⟩ := y2a_ok
  rw [hu, ThmR.Data.p, ev_ext₅ (usesOnly_getD₅ hP 0) a b d y, eval_of_eqvZero h0, eval_crU]

end QED.ThreeLoopE.Engine
