/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceTables
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The derivatives of the forty finite parts

For each of the forty relations the divergent parts of the two boundary functions cancel, and the
constant parts give the listed boundary terms. This is checked by integer arithmetic. The finite
parts of the forty forms therefore satisfy a linear system of differential equations.
-/

@[expose] public section

open Real Set
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Ends
open Forms
open Tele (Comb Coef Frac)
variable {s : ℝ}

/-- A list over the fourteen functions, as a list over sixteen functions. -/
def lift (l : List (Fin 14 × Coef)) : Comb :=
  l.map fun r => (r.1.castLE (by norm_num), r.2.frac)

/-- The fourteen functions, and two zeros. -/
def wide (s : ℝ) (i : Fin 16) : ℝ := if h : i.val < 14 then edges ⟨i.val, h⟩ s else 0

/-- One term of a certificate at `t = s`. -/
def startComb (m : Fin 12) (c : Fin 16) (i : Fin 4) : Comb :=
  if m = 10 then (if i = 1 then lift (jetTab c 0) else if i = 3 then lift (jetTab c 1) else []) else
    if m = 11 then lift (jetTab c i) else
      if i = 3 then Comb.times (powTab m).frac (lift (wholeTab c)) else []

/-- One term of a certificate at infinity. -/
def endCoef (m : Fin 12) (c : Fin 16) (i : Fin 5) : Coef :=
  if m = 0 then endOneTab c i else if m = 1 then endTimesTab c i else
    if m = 2 then (if c = 4 then ![c₁, c₀, c₀, c₀, ⟨[-1], 1, ![0, 0, 0, 0, 0, 0]⟩] i else
      ![c₀, c₀, c₀, c₀, c₁] i) else
        if m = 5 ∨ m = 11 then c₀ else endPoleTab c i

/-- A certificate at `t = s`. -/
def startCombs (i : Fin 4) : List (Fin 16 × Fin 12 × Coef) → Comb
  | [] => []
  | r :: l => Comb.times r.2.2.frac (startComb r.2.1 r.1 i) ++ startCombs i l

/-- A certificate at infinity. -/
def endCombs (i : Fin 5) : List (Fin 16 × Fin 12 × Coef) → Comb
  | [] => []
  | r :: l => (0, r.2.2.frac.mul (endCoef r.2.1 r.1 i).frac) :: endCombs i l

/-- The residue of a form. -/
def resComb (k : Fin 40) : Comb :=
  if (Tele.shape k).2 = 10 then lift (wholeTab (Tele.shape k).1) else []

/-- The derivative of the residue. -/
def resCombD (k : Fin 40) : Comb :=
  if (Tele.shape k).2 = 10 then lift (wholeTabD (Tele.shape k).1) else []

/-- The residues in a row of the matrix. -/
def resCombs : List (Fin 40 × Coef) → Comb
  | [] => []
  | r :: l => Comb.times r.2.frac (resComb r.1) ++ resCombs l

/-- The counterterms at infinity in a row of the matrix. -/
def countCombs (i : Fin 5) : List (Fin 40 × Coef) → Comb
  | [] => []
  | r :: l => (0, r.2.frac.mul (countTab r.1 i).frac) :: countCombs i l

/-- Minus one. -/
def minus : Frac := (c₁.frac).neg

/-- The boundary function of relation `k` at `t = s`. -/
def startAll (k : Fin 40) (i : Fin 4) : Comb :=
  startCombs i (Tele.certs k) ++ (startComb (Tele.shape k).2 (Tele.shape k).1 i ++
    if i = 2 then resCombs (Tele.row k) ++ Comb.times minus (resCombD k) else [])

/-- The boundary function of relation `k` at infinity. -/
def endAll (k : Fin 40) (i : Fin 5) : Comb :=
  endCombs i (Tele.certs k) ++ ((0, (endCoef (Tele.shape k).2 (Tele.shape k).1 i).frac) ::
    (0, (countTabD k i).frac.neg) :: countCombs i (Tele.row k))

/-- The eight conditions on relation `k`. -/
def balance (k : Fin 40) : List Comb :=
  [startAll k 0, startAll k 1, startAll k 2, endAll k 0, endAll k 1, endAll k 2, endAll k 3,
    endAll k 4 ++ Comb.times minus (startAll k 3 ++ lift (boundRow k))]

/-! ### Values -/

local notation "⟪" l "⟫" => Comb.val (Tele.root s) (s + 1) (wide s) l

theorem lift_val : ∀ l, ⟪lift l⟫ = boundVal s l
  | [] => rfl
  | r :: l => by
    have ih := lift_val l
    have e : wide s (r.1.castLE (by norm_num)) = edges r.1 s := by
      simp [wide]
    unfold lift at ih ⊢
    simp only [List.map, Comb.val, ih, boundVal, Tele.coef_val, e]

theorem wide_zero : wide s 0 = 1 := by simp [wide, edges]

theorem minus_val (x y : ℝ) : minus.val x y = -1 := by
  rw [minus, Frac.val_neg, Tele.coef_val]
  simp [c₁, Coef.val, Rows.val₁]

theorem startComb_val (hs : 0 < s) (m : Fin 12) (c : Fin 16) (h : startOk m c = true)
    (i : Fin 4) : ⟪startComb m c i⟫ = startTerm m c s i := by
  by_cases h₁ : m = 10
  · subst h₁
    have hc : poled c = true := by simpa [startOk] using h
    simp only [startComb, startTerm, ite_true]
    fin_cases i
    · rfl
    · exact (lift_val _).trans (jet_tab hs c hc 0)
    · rfl
    · exact (lift_val _).trans (jet_tab hs c hc 1)
  by_cases h₂ : m = 11
  · subst h₂
    have hc : poled c = true := by simpa [startOk] using h
    simp only [startComb, startTerm, h₁, ite_true, ite_false]
    exact (lift_val _).trans (jet_tab hs c hc i)
  · have hm : m < 10 := by omega
    simp only [startComb, startTerm, h₁, h₂, ite_false]
    fin_cases i
    · rfl
    · rfl
    · rfl
    · refine (Comb.val_times _ _).trans ?_
      rw [lift_val, whole_tab hs, Tele.coef_val, pow_tab hs m hm]
      rfl

theorem endCoef_val (hs : 0 < s) (m : Fin 12) (c : Fin 16) (i : Fin 5) :
    (endCoef m c i).val (Tele.root s) = endTerm m c s i := by
  have z : c₀.val (Tele.root s) = 0 := by simp [c₀, Coef.val, Rows.val₁]
  have o : c₁.val (Tele.root s) = 1 := by simp [c₁, Coef.val, Rows.val₁]
  have n : (⟨[-1], 1, ![0, 0, 0, 0, 0, 0]⟩ : Coef).val (Tele.root s) = -1 := by
    simp [Coef.val, Rows.val₁]
  unfold endCoef endTerm
  split_ifs
  · exact end_one_tab hs c i
  · exact end_times_tab hs c i
  · fin_cases i
    exacts [o, z, z, z, n]
  · fin_cases i
    exacts [z, z, z, z, o]
  · exact z
  · exact end_pole_tab hs c i

theorem startCombs_val (hs : 0 < s) (i : Fin 4) : ∀ l : List (Fin 16 × Fin 12 × Coef),
    (∀ r ∈ l, startOk r.2.1 r.1 = true) → ⟪startCombs i l⟫ =
      total (Tele.root s) (fun m c => startTerm m c s) l i
  | [], _ => rfl
  | r :: l, h => by
    simp only [startCombs, Comb.val_append, Comb.val_times, Tele.coef_val, total, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, startComb_val hs _ _ (h r (by simp)),
      startCombs_val hs i l fun q hq => h q (by simp [hq])]

theorem endCombs_val (hs : 0 < s) (i : Fin 5) : ∀ l : List (Fin 16 × Fin 12 × Coef),
    ⟪endCombs i l⟫ = total (Tele.root s) (fun m c => endTerm m c s) l i
  | [] => rfl
  | r :: l => by
    simp only [endCombs, Comb.val, Frac.val_mul, Tele.coef_val, total, Pi.add_apply, wide_zero,
      Pi.smul_apply, smul_eq_mul, endCoef_val hs, endCombs_val hs i l, mul_one]

theorem resComb_val (hs : 0 < s) (k : Fin 40) : ⟪resComb k⟫ = residue k s := by
  unfold resComb residue
  split_ifs
  · exact (lift_val _).trans (whole_tab hs _)
  · rfl

theorem resCombD_val (hs : 0 < s) (k : Fin 40) : ⟪resCombD k⟫ = residueD k s := by
  have h : ∀ k, (Tele.shape k).2 = 10 → poled (Tele.shape k).1 = true := by decide
  unfold resCombD residueD
  split_ifs with hk
  · exact (lift_val _).trans (whole_tabD hs _ (h k hk))
  · rfl

theorem resCombs_val (hs : 0 < s) : ∀ l : List (Fin 40 × Coef), ⟪resCombs l⟫ =
    rowTotal (Tele.root s) (fun j _ => residue j s) l (0 : Fin 1)
  | [] => rfl
  | r :: l => by
    simp only [resCombs, Comb.val_append, Comb.val_times, Tele.coef_val, rowTotal, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, resComb_val hs, resCombs_val hs l]

theorem countCombs_val (hs : 0 < s) (i : Fin 5) : ∀ l : List (Fin 40 × Coef),
    ⟪countCombs i l⟫ = rowTotal (Tele.root s) (fun j => countVal j s) l i
  | [] => rfl
  | r :: l => by
    simp only [countCombs, Comb.val, Frac.val_mul, Tele.coef_val, rowTotal, Pi.add_apply,
      wide_zero, Pi.smul_apply, smul_eq_mul, count_tab hs, countCombs_val hs i l, mul_one]

theorem startAll_val (hs : 0 < s) (k : Fin 40) (i : Fin 4) : ⟪startAll k i⟫ = startSum k s i := by
  have h₁ : ∀ k, ∀ r ∈ Tele.certs k, startOk r.2.1 r.1 = true := by decide +kernel
  have h₂ : ∀ k, startOk (Tele.shape k).2 (Tele.shape k).1 = true := by decide
  have e : ⟪if i = 2 then resCombs (Tele.row k) ++ Comb.times minus (resCombD k) else []⟫ =
      (![0, 0, rowTotal (Tele.root s) (fun j _ => residue j s) (Tele.row k) (0 : Fin 1) -
        residueD k s, 0] : Fin 4 → ℝ) i := by
    fin_cases i
    · rfl
    · rfl
    · refine (Comb.val_append _ _).trans ?_
      rw [resCombs_val hs, Comb.val_times, resCombD_val hs, minus_val]
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      ring
    · rfl
  rw [startAll, Comb.val_append, Comb.val_append, startCombs_val hs i _ (h₁ k),
    startComb_val hs _ _ (h₂ k), e, startSum]
  simp only [Pi.add_apply]
  ring

theorem endAll_val (hs : 0 < s) (k : Fin 40) (i : Fin 5) : ⟪endAll k i⟫ = endSum k s i := by
  rw [endAll, Comb.val_append, endCombs_val hs]
  simp only [Comb.val, countCombs_val hs, Frac.val_neg, Tele.coef_val, endCoef_val hs,
    count_tabD hs, wide_zero, endSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### The check -/

/-- The test for relation `k`. -/
def passes (k : Fin 40) : Bool := (balance k).all Comb.zero

theorem passes0 : passes 0 = true := by decide +kernel
theorem passes1 : passes 1 = true := by decide +kernel
theorem passes2 : passes 2 = true := by decide +kernel
theorem passes3 : passes 3 = true := by decide +kernel
theorem passes4 : passes 4 = true := by decide +kernel
theorem passes5 : passes 5 = true := by decide +kernel
theorem passes6 : passes 6 = true := by decide +kernel
theorem passes7 : passes 7 = true := by decide +kernel
theorem passes8 : passes 8 = true := by decide +kernel
theorem passes9 : passes 9 = true := by decide +kernel
theorem passes10 : passes 10 = true := by decide +kernel
theorem passes11 : passes 11 = true := by decide +kernel
theorem passes12 : passes 12 = true := by decide +kernel
theorem passes13 : passes 13 = true := by decide +kernel
theorem passes14 : passes 14 = true := by decide +kernel
theorem passes15 : passes 15 = true := by decide +kernel
theorem passes16 : passes 16 = true := by decide +kernel
theorem passes17 : passes 17 = true := by decide +kernel
theorem passes18 : passes 18 = true := by decide +kernel
theorem passes19 : passes 19 = true := by decide +kernel
theorem passes20 : passes 20 = true := by decide +kernel
theorem passes21 : passes 21 = true := by decide +kernel
theorem passes22 : passes 22 = true := by decide +kernel
theorem passes23 : passes 23 = true := by decide +kernel
theorem passes24 : passes 24 = true := by decide +kernel
theorem passes25 : passes 25 = true := by decide +kernel
theorem passes26 : passes 26 = true := by decide +kernel
theorem passes27 : passes 27 = true := by decide +kernel
theorem passes28 : passes 28 = true := by decide +kernel
theorem passes29 : passes 29 = true := by decide +kernel
theorem passes30 : passes 30 = true := by decide +kernel
theorem passes31 : passes 31 = true := by decide +kernel
theorem passes32 : passes 32 = true := by decide +kernel
theorem passes33 : passes 33 = true := by decide +kernel
theorem passes34 : passes 34 = true := by decide +kernel
theorem passes35 : passes 35 = true := by decide +kernel
theorem passes36 : passes 36 = true := by decide +kernel
theorem passes37 : passes 37 = true := by decide +kernel
theorem passes38 : passes 38 = true := by decide +kernel
theorem passes39 : passes 39 = true := by decide +kernel

/-- All forty relations pass the test. -/
theorem passes_all (k : Fin 40) : passes k = true := by
  fin_cases k
  exacts [passes0, passes1, passes2, passes3, passes4, passes5, passes6, passes7, passes8,
    passes9, passes10, passes11, passes12, passes13, passes14, passes15, passes16, passes17,
    passes18, passes19, passes20, passes21, passes22, passes23, passes24, passes25, passes26,
    passes27, passes28, passes29, passes30, passes31, passes32, passes33, passes34, passes35,
    passes36, passes37, passes38, passes39]

theorem balanced (hs : 0 < s) (k : Fin 40) : Balanced k s := by
  have h := passes_all k
  have g := Tele.good hs (lt_add_one s)
  simp only [passes, balance, List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at h
  obtain ⟨a₀, a₁, a₂, b₀, b₁, b₂, b₃, c⟩ := h
  have v {l : Comb} (hl : l.zero = true) : ⟪l⟫ = 0 := Comb.val_zero g hl
  refine ⟨(startAll_val hs k 0).symm.trans (v a₀), (startAll_val hs k 1).symm.trans (v a₁),
    (startAll_val hs k 2).symm.trans (v a₂), (endAll_val hs k 0).symm.trans (v b₀),
    (endAll_val hs k 1).symm.trans (v b₁), (endAll_val hs k 2).symm.trans (v b₂),
    (endAll_val hs k 3).symm.trans (v b₃), ?_⟩
  have w := v c
  rw [Comb.val_append, Comb.val_times, Comb.val_append, minus_val, startAll_val hs, endAll_val hs,
    lift_val] at w
  rw [boundary]
  linarith

/-- **The system for the forty finite parts.** The derivative of the finite part of form `k` is the
combination of the finite parts with the matrix of the relations, plus the boundary term. -/
theorem finite_system (hs : 0 < s) {F : Fin 40 → ℝ → ℝ}
    (hF : ∀ j s, 0 < s → Finite j s (F j s)) (k : Fin 40) :
    HasDerivAt (F k) (∑ j, Tele.matrix k j s * F j s + boundary k s) s :=
  (balanced hs k).deriv hs hF

end Ends
end
end QED.ChainPilot.Twin.Space
end
