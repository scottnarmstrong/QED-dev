/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineValues
public import QED.FourLoop.LoopD.ValueMove
public import QED.DimReg.FracSub
public import QED.DimReg.FracDiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(d): Ward identities for the closed loop in values

The closed loop is read from the photon `2`. The lines are `l` plus the incoming momenta of some of
the photons `0, 1, 3`; the photons are bits of a number below `8`.

* `chain`, `lineO`, `shell_order`: the lines for each of the six orders of the photons `0, 1, 3`;
* `Code`, `toWord`, `V`: closed loops as lists of letters and lines, and their values. The value is
  taken with the lines of an order that contains the lines of the loop, and `V_eq` shows that each
  such order gives the same value;
* `ward_first`, `ward_last`: a vertex with the momentum of the photon `0` or `3` is the difference
  of two loops without this vertex;
* `sum_insC`: the insertions of a letter in all lines have the value zero.
-/

@[expose] public section

open Matrix Set QED.DimReg QED.DimReg.FormalTrace QED.DimReg.Frac QED.DimReg.GaussCert
open QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopB
open QED.FourLoop.LoopC (Mom countF_site one_idx one_vec)

namespace QED.FourLoop.LoopD

/-! ### The lines -/

/-- The lines of the loop: `l` and incoming momenta `-k₀`, `k₀ - k₁`, `k₂` of the photons
`0, 1, 3`, which are the bits `1, 2, 4`. -/
def lin : Fin 8 → Mom := ![![0, 0, 0, 1, 0], ![-1, 0, 0, 1, 0], ![1, -1, 0, 1, 0],
  ![0, -1, 0, 1, 0], ![0, 0, 1, 1, 0], ![-1, 0, 1, 1, 0], ![1, -1, 1, 1, 0], ![0, -1, 1, 1, 0]]

/-- The lines of the six orders. -/
def chain : Fin 6 → Fin 4 → Fin 8 := ![![0, 1, 3, 7], ![0, 1, 5, 7], ![0, 2, 3, 7],
  ![0, 2, 6, 7], ![0, 4, 5, 7], ![0, 4, 6, 7]]

/-- The lines for one order: photons, electrons, loop. -/
def rowO (s : Fin 6) (i : Fin 11) : Mom :=
  if h : i.val < 7 then ![k 0, k 1 - k 0, k 2 - k 1, k 2, LoopC.ext + k 0, LoopC.ext + k 1,
    LoopC.ext + k 2] ⟨i, h⟩ else lin (chain s ⟨i - 7, by omega⟩)

/-- The lines as vectors. -/
def lineO (s : Fin 6) (i : Fin 11) (a : Fin 5) : ℝ := rowO s i a

/-- The constants of the lines. -/
def massO (i : Fin 11) : ℝ := if i < 4 then 0 else 1

/-- The lines for one order as a sector. -/
def secO (s : Fin 6) : Sec :=
  ⟨11, 0, (List.finRange 11).map fun i =>
    ⟨if i < 4 then 0 else 1, 0, List.ofFn (rowO s i), List.ofFn (rowO s i)⟩⟩

/-- The six orders. -/
def probO : Prob := ⟨4, -1, 0, (List.finRange 6).map secO⟩

theorem shellO : ∀ s : Fin 6, probO.Shell s 0 1
  | 0 => Prob.shell_of_check (b := [0, 1, 3, 7]) (by decide +kernel)
  | 1 => Prob.shell_of_check (b := [0, 1, 3, 7]) (by decide +kernel)
  | 2 => Prob.shell_of_check (b := [0, 1, 3, 7]) (by decide +kernel)
  | 3 => Prob.shell_of_check (b := [0, 1, 3, 7]) (by decide +kernel)
  | 4 => Prob.shell_of_check (b := [0, 1, 3, 7]) (by decide +kernel)
  | 5 => Prob.shell_of_check (b := [0, 1, 3, 7]) (by decide +kernel)

theorem var_row : ∀ (s : Fin 6) (i : Fin 11) (a : Fin 5),
    ((secO s).var i).u.getD a 0 = rowO s i a ∧ ((secO s).var i).a = (if i < 4 then 0 else 1) ∧
      ((secO s).var i).b = 0 := by decide +kernel

/-- **The conditions for values** hold for each order. -/
theorem shell_order (s : Fin 6) : Shell (lineO s) massO := by
  have h0 : lineO s = fun i : Fin 11 => ((secO s).var i).vec 4 := by
    funext i a
    change _ = ((((secO s).var i).u.getD a 0 : ℤ) : ℝ)
    rw [(var_row s i a).1, lineO]
  have h1 : massO = fun i : Fin 11 => (((secO s).var i).a : ℝ) + ((secO s).var i).b * 1 := by
    funext i
    rw [(var_row s i 0).2.1, (var_row s i 0).2.2, massO]
    split_ifs <;> simp
  have h := shellO s
  rw [h0, h1]
  fin_cases s <;>
    exact ⟨h.shell.onShell zero_le_one, h.signs_of (by simp), h.base⟩

/-! ### Two orders -/

/-- The common lines of two orders. -/
def common (s t : Fin 6) : Finset (Fin 11) := Finset.univ.filter fun i =>
  i.val < 7 ∨ ∃ j, chain t j = chain s (Fin.ofNat 4 (i.val - 7))

/-- The number of a common line in the other order. -/
def other (s t : Fin 6) (i : Fin 11) : Fin 11 := if i.val < 7 then i else
  if chain t 1 = chain s (Fin.ofNat 4 (i.val - 7)) then 8 else
    if chain t 2 = chain s (Fin.ofNat 4 (i.val - 7)) then 9 else i

theorem common_inj : ∀ s t : Fin 6, ∀ i ∈ common s t, ∀ j ∈ common s t,
    other s t i = other s t j → i = j := by decide +kernel

theorem common_row : ∀ s t : Fin 6, ∀ i ∈ common s t,
    (∀ a, rowO t (other s t i) a = rowO s i a) ∧ ((other s t i < 4) ↔ i < 4) := by decide +kernel

theorem common_base : ∀ s t : Fin 6, ∀ a, (![0, 1, 3, 7] : Fin 4 → Fin 11) a ∈ common s t := by
  decide +kernel

theorem base_order (s : Fin 6) : IsBase (loopPart (L := 4) (lineO s)) ![0, 1, 3, 7] := by
  have h : ∀ (s : Fin 6) (a b : Fin 4), rowO s ((![0, 1, 3, 7] : Fin 4 → Fin 11) a) b.castSucc =
      (![![1, 0, 0, 0], ![-1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] : Fin 4 → Fin 4 → ℤ)
        a b := by decide
  have h2 : (of fun k => loopPart (L := 4) (lineO s) ((![0, 1, 3, 7] : Fin 4 → Fin 11) k)) =
      !![1, 0, 0, 0; -1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    ext a b
    change ((rowO s ((![0, 1, 3, 7] : Fin 4 → Fin 11) a) b.castSucc : ℤ) : ℝ) = _
    rw [h]
    fin_cases a <;> fin_cases b <;> simp
  rw [IsBase, h2]
  simp [det_succ_row_zero, Fin.sum_univ_succ]

variable {d : ℝ} (hd : Irr d) (hd0 : 0 < d)

include hd hd0 in
/-- **Two orders give the same value** to a function of their common lines. -/
theorem value_orders (s t : Fin 6) {y : Fld 4} (hy : y ∈ reg (lineO s) massO (common s t)) :
    value (lineO t) massO d y = value (lineO s) massO d y :=
  value_common (shell_order s) (shell_order t) hd hd0 _ (other s t) (common_inj s t)
    (fun i hi => funext fun a => by rw [lineO, lineO, (common_row s t i hi).1])
    (fun i hi => by rw [massO, massO]; simp only [(common_row s t i hi).2])
    ⟨_, common_base s t, base_order s⟩ hy

/-! ### Closed loops -/

/-- A closed loop: letters, each with the line after it. The letters `0, 1, 2, 3` are those of the
photons, `4` and `5` are the momenta `k₀` and `k₂`. -/
abbrev Code := List (Fin 6 × Fin 8)

/-- The letters of a loop. -/
def lett (σ : ℕ → Letter Mom) : Fin 6 → Letter Mom :=
  ![σ 0, σ 1, σ 2, σ 3, .vec (k 0), .vec (k 2)]

/-- The word of a loop. -/
def toWord (σ : ℕ → Letter Mom) : Code → List (Factor Mom)
  | [] => []
  | t :: w => .site (lett σ t.1) :: .prop (lin t.2) :: toWord σ w

theorem toWord_append (σ : ℕ → Letter Mom) (a b : Code) :
    toWord σ (a ++ b) = toWord σ a ++ toWord σ b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [toWord, ih]

/-- The lines of the loop belong to the order. -/
def In (s : Fin 6) (w : Code) : Prop := ∀ t ∈ w, ∃ i, chain s i = t.2

instance (s : Fin 6) (w : Code) : Decidable (In s w) :=
  inferInstanceAs (Decidable (∀ t ∈ w, ∃ i, chain s i = t.2))

/-- An order that contains the lines of the loop, if there is one. -/
def orderOf (w : Code) : Fin 6 := ((List.finRange 6).find? fun s => decide (In s w)).getD 0

theorem in_orderOf {s : Fin 6} {w : Code} (h : In s w) : In (orderOf w) w := by
  rw [orderOf]
  rcases e : (List.finRange 6).find? fun s => decide (In s w) with _ | t
  · exact absurd (decide_eq_true h) (by simpa using List.find?_eq_none.1 e s (List.mem_finRange s))
  · exact of_decide_eq_true (by simpa using List.find?_some e)

/-- **The value of a loop** with the function `x` of the other lines. -/
noncomputable def V (d : ℝ) (x : Fld 4) (σ : ℕ → Letter Mom) (w : Code) : ℂ :=
  value (lineO (orderOf w)) massO d (x * wordQ d 1 (toWord σ w))

/-- The functions of the photons and of the open line. -/
noncomputable abbrev Out : Subalgebra ℝ (Fld 4) := Free (lineO 0) massO 3

theorem line_order (s : Fin 6) (i : Fin 11) : Frac.line (lineO s) massO i =
    dotV (rowO s i) (rowO s i) + algebraMap ℝ (Fld 4) (massO i) := by
  rw [line_eq, dotV]
  simp only [lineO, map_mul, map_intCast]

theorem rowO_low : ∀ (s : Fin 6) (i : Fin 11), rowO s i 3 = 0 → i.val < 7 ∧
    ∀ a, rowO s i a = rowO 0 i a := by decide +kernel

theorem rowO_free : ∀ i : Fin 11, i.val < 7 → rowO 0 i 3 = 0 := by decide +kernel

theorem line_low (s : Fin 6) {i : Fin 11} (h : rowO 0 i 3 = 0) :
    Frac.line (lineO s) massO i = Frac.line (lineO 0) massO i := by
  have h1 : rowO s i = rowO 0 i := by
    have : i.val < 7 := (rowO_low 0 i h).1
    rw [rowO, rowO, dite_eq_left this, dite_eq_left this]
  rw [line_order, line_order, h1]

theorem out_free (s : Fin 6) {x : Fld 4} (hx : x ∈ Out) : x ∈ Free (lineO s) massO 3 := by
  refine Algebra.adjoin_le ?_ hx
  rintro y (⟨a, b, ha, hb, rfl⟩ | ⟨i, hi, rfl⟩)
  · exact Algebra.subset_adjoin (.inl ⟨a, b, ha, hb, rfl⟩)
  · have h : rowO 0 i 3 = 0 := Int.cast_eq_zero.1 hi
    refine Algebra.subset_adjoin (.inr ⟨i, ?_, by rw [line_low s h]⟩)
    have : rowO s i = rowO 0 i := by
      have : i.val < 7 := (rowO_low 0 i h).1
      rw [rowO, rowO, dite_eq_left this, dite_eq_left this]
    change ((rowO s i 3 : ℤ) : ℝ) = 0
    rw [this, h, Int.cast_zero]

theorem out_reg (s t : Fin 6) {x : Fld 4} (hx : x ∈ Out) :
    x ∈ reg (lineO s) massO (common s t) := by
  refine Algebra.adjoin_le ?_ (out_free s hx)
  rintro y (⟨a, b, -, -, rfl⟩ | ⟨i, hi, rfl⟩)
  · exact dot_mem _ _
  · have h : rowO s i 3 = 0 := Int.cast_eq_zero.1 hi
    exact line_inv_mem (shell_order s).on
      (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl (rowO_low s i h).1⟩))

theorem lineV_lin (s : Fin 6) (j : Fin 4) :
    lineV 1 (lin (chain s j)) = Frac.line (lineO s) massO (Fin.natAdd 7 j) := by
  have h : ∀ (s : Fin 6) (j : Fin 4) (a : Fin 5), rowO s (Fin.natAdd 7 j) a = lin (chain s j) a ∧
      ¬(Fin.natAdd 7 j : Fin 11) < 4 := by decide +kernel
  rw [line_order, show rowO s (Fin.natAdd 7 j) = _ from funext fun a => (h s j a).1, massO,
    ite_eq_right (h s j 0).2, lineV]
  simp

theorem lineV_ne (m : Fin 8) : lineV 1 (lin m) ≠ 0 := by
  obtain ⟨s, j, h⟩ : ∃ s j, chain s j = m := by revert m; decide
  rw [← h, lineV_lin]
  exact line_ne_zero (shell_order s).on _

theorem prop_toWord {σ : ℕ → Letter Mom} {v : Mom} : ∀ {w : Code}, .prop v ∈ toWord σ w →
    ∃ t ∈ w, v = lin t.2
  | [], h => by simp [toWord] at h
  | t :: w, h => by
    simp only [toWord, List.mem_cons, reduceCtorEq, Factor.prop.injEq, false_or] at h
    rcases h with rfl | h
    · exact ⟨t, by simp, rfl⟩
    · obtain ⟨t', h1, h2⟩ := prop_toWord h
      exact ⟨t', by simp [h1], h2⟩

theorem wordQ_common {s t : Fin 6} {σ : ℕ → Letter Mom} {w : Code} (h : In s w) (h' : In t w) :
    wordQ d 1 (toWord σ w) ∈ reg (lineO s) massO (common s t) := by
  refine wordQ_reg fun v hv => ?_
  obtain ⟨c, hc, rfl⟩ := prop_toWord hv
  obtain ⟨j, hj⟩ := h c hc
  obtain ⟨j', hj'⟩ := h' c hc
  rw [← hj, lineV_lin]
  have h1 : ∀ j : Fin 4, Fin.ofNat 4 ((Fin.natAdd 7 j : Fin 11).val - 7) = j := by decide
  have h2 : (Fin.natAdd 7 j : Fin 11) ∈ common s t := by
    simp only [common, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨j', by rw [hj', ← hj, h1]⟩
  exact line_inv_mem (shell_order s).on (Finset.mem_coe.2 h2)

variable {x : Fld 4} (hx : x ∈ Out) {σ : ℕ → Letter Mom}

include hd hd0 hx

/-- **The value of a loop does not depend on the order** that contains its lines. -/
theorem V_eq {s : Fin 6} {w : Code} (h : In s w) :
    V d x σ w = value (lineO s) massO d (x * wordQ d 1 (toWord σ w)) :=
  value_orders hd hd0 s (orderOf w) (Subalgebra.mul_mem _ (out_reg s _ hx)
    (wordQ_common h (in_orderOf h)))

/-- **A vertex with the momentum of the photon `0`.** -/
theorem ward_first {s : Fin 6} {a b : Code} {y : Fin 6} {m n : Fin 8}
    (h : In s (a ++ (y, m) :: (4, n) :: b)) (hm : lin m - lin n = k 0)
    (hp : PairedF (toWord σ (a ++ (y, m) :: b))) :
    V d x σ (a ++ (y, m) :: (4, n) :: b) = V d x σ (a ++ (y, n) :: b) -
      V d x σ (a ++ (y, m) :: b) := by
  have h1 : In s (a ++ (y, m) :: b) := fun t ht => h t (by simp at ht ⊢; tauto)
  have h2 : In s (a ++ (y, n) :: b) := fun t ht => by
    simp only [List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    · exact h t (by simp [ht])
    · exact h (4, n) (by simp)
    · exact h t (by simp [ht])
  rw [V_eq hd hd0 hx h, V_eq hd hd0 hx h1, V_eq hd hd0 hx h2, ← map_sub, ← mul_sub]
  have e := wordQ_resolvent (d := d) (lineV_ne m) (lineV_ne n)
    (a := toWord σ a ++ [.site (lett σ y)]) (c := toWord σ b) (by
      rw [toWord_append] at hp
      exact fun q => by simpa [toWord, countF_append, countF_site] using hp q)
  rw [hm] at e
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  simp only [toWord_append, toWord, show lett σ 4 = .vec (k 0) from rfl]
  refine congrArg _ (congrArg _ ?_)
  linear_combination e

/-- **A vertex with the momentum of the photon `3`.** -/
theorem ward_last {s : Fin 6} {a b : Code} {y : Fin 6} {m n : Fin 8}
    (h : In s (a ++ (y, m) :: (5, n) :: b)) (hm : lin n - lin m = k 2)
    (hp : PairedF (toWord σ (a ++ (y, m) :: b))) :
    V d x σ (a ++ (y, m) :: (5, n) :: b) = V d x σ (a ++ (y, m) :: b) -
      V d x σ (a ++ (y, n) :: b) := by
  have h1 : In s (a ++ (y, m) :: b) := fun t ht => h t (by simp at ht ⊢; tauto)
  have h2 : In s (a ++ (y, n) :: b) := fun t ht => by
    simp only [List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    · exact h t (by simp [ht])
    · exact h (5, n) (by simp)
    · exact h t (by simp [ht])
  rw [V_eq hd hd0 hx h, V_eq hd hd0 hx h1, V_eq hd hd0 hx h2, ← map_sub, ← mul_sub]
  have e := wordQ_resolvent' (d := d) (lineV_ne n) (lineV_ne m)
    (a := toWord σ a ++ [.site (lett σ y)]) (c := toWord σ b) (by
      rw [toWord_append] at hp
      exact fun q => by simpa [toWord, countF_append, countF_site] using hp q)
  rw [hm] at e
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  simp only [toWord_append, toWord, show lett σ 5 = .vec (k 2) from rfl]
  refine congrArg _ (congrArg _ ?_)
  linear_combination e

omit hd hd0 hx in
/-- The insertions of a letter in all lines of a loop. -/
def insC (z : Fin 6) : Code → List Code
  | [] => []
  | t :: w => (t :: (z, t.2) :: w) :: (insC z w).map (t :: ·)

omit hd hd0 hx in
theorem inserts_toWord (z : Fin 6) (f : List (Factor Mom) → Fld 4) : ∀ w : Code,
    ((inserts (lett σ z) (toWord σ w)).map fun t =>
      ((t.1 (Fin.castSucc (3 : Fin 4)) : ℤ) : Fld 4) * f t.2).sum =
        ((insC z w).map fun c => f (toWord σ c)).sum
  | [] => rfl
  | t :: w => by
    have h1 : ∀ m : Fin 8, lin m (Fin.castSucc (3 : Fin 4)) = 1 := by decide
    have ih := inserts_toWord z (fun s => f (.site (lett σ t.1) :: .prop (lin t.2) :: s)) w
    simp only [toWord, inserts, insC, List.map_cons, List.map_map, List.sum_cons,
      Function.comp_def, h1, Int.cast_one, one_mul]
    rw [ih]

omit hd0 in
/-- **The insertions of a letter in all lines have the value zero.** -/
theorem sum_insC (hσ : ∀ i v, lett σ i = .vec v → v 3 = 0) {s : Fin 6} {w : Code} (h : In s w)
    (hd0 : 0 < d) (z : Fin 6) (hp : PairedF (.site (lett σ z) :: toWord σ w)) :
    ((insC z w).map (V d x σ)).sum = 0 := by
  have hv : ∀ (w : Code) (v : Mom), .site (.vec v) ∈ toWord σ w → v 3 = 0 := by
    intro w v
    induction w with
    | nil => intro h; simp [toWord] at h
    | cons t w ih =>
      intro h
      simp only [toWord, List.mem_cons, Factor.site.injEq, reduceCtorEq, false_or] at h
      rcases h with h | h
      · exact hσ t.1 v h.symm
      · exact ih h
  have hi : ∀ c ∈ insC z w, In s c := by
    clear hp
    induction w with
    | nil => intro c hc; simp [insC] at hc
    | cons t w ih =>
      intro c hc
      simp only [insC, List.mem_cons, List.mem_map] at hc
      have ht := h t (by simp)
      have hw : In s w := fun r hr => h r (by simp [hr])
      rcases hc with rfl | ⟨c, hc, rfl⟩
      · intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        exacts [ht, ht, hw r hr]
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        exacts [ht, ih hw c hc r hr]
  have e := value_inserts (shell_order s) hd 3 (out_free s hx) (M := 1) (lett σ z) (toWord σ w)
    hp (hσ z) (hv w) fun v hv => by
      obtain ⟨c, hc, rfl⟩ := prop_toWord hv
      obtain ⟨j, hj⟩ := h c hc
      rw [← hj, lineV_lin]
      exact line_inv_mem (shell_order s).on (mem_univ _)
  rw [inserts_toWord z (wordQ d 1) w, ← List.sum_map_mul_left, map_list_sum, List.map_map] at e
  rw [← e]
  exact congrArg List.sum (List.map_congr_left fun c hc => V_eq hd hd0 hx (hi c hc))

end QED.FourLoop.LoopD

end
