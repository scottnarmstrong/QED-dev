/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.TableFast
public import QED.FourLoop.Ends.Constant
public import QED.FourLoop.Ends.FarGrow
@@if squares@@
public import QED.FourLoop.Ends.Minors
public import QED.FourLoop.Ends.SquareFar
public import QED.FourLoop.Ends.IndexCover
@@else@@
public import QED.FourLoop.Ends.Minors
@@fi@@
public import @@NS@@.EndFunctions

/-!
# From the checks of the labels to the numbered functions of @@NAME@@

A row of a table has the number of a function and the data of one check. The rows are checked in
other files; here each check gives a statement on `fnL i`, the limit of the label for `d → 4` as a
function of `t = 1 - z`.

* `ShellFn`: the limit exists up to the mass shell, with the rate `t ^ (1 / 4)`;
* `EdgeFn`: the limit exists for `t > 0`, and is at most `t ^ (-1 / 16)` near `t = 0`;
* `FarFn`: the function is at most `t ^ (-q / 16)` at infinity, with `q = fnRate i`;
* `shellFn_of_row`, `edgeFn_of_row`, `farFn_of_plain`, `farFn_of_num`, `farFn_of_prod`,
  `farFn_of_grow`, `const_of_row`: **the conclusions from the checks**.
-/

@[expose] public section

open Filter Topology Set QED.DimReg QED.DimReg.LineCone QED.DimReg.GaussCert QED.FourLoop.Ends
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (toFour)

namespace @@NS@@

/-! ### The functions -/

/-- The limit of the label of the function `i` for `d → 4`, at `z = 1 - t`. -/
noncomputable def fnL (i : ℕ) (t : ℝ) : ℝ :=
  limUnder toFour fun d => (probAll.packVal 14 d (1 - t) (fnKey i)).re

/-- The function `fnT i` is the limit of the label times the factor `half i`. -/
theorem fnT_eq_mul (i : ℕ) (t : ℝ) : fnT i t = half i * fnL i t := rfl

/-- A limit of the label is the value of `fnL`. -/
theorem fnL_eq {i : ℕ} {t : ℝ} (ht : 0 ≤ t) {F : ℝ → ℝ} (h : IsLim probAll 14 (fnKey i) F t) :
    fnL i t = F t := by
  have h1 := tendsto_fst_of_joint (f := fun d z => probAll.packVal 14 d z (fnKey i))
    (sub_le_self 1 ht) h
  exact ((Complex.continuous_re.tendsto _).comp h1).limUnder_eq

/-- If the label has a limit, then `fnL` is this limit. -/
theorem isLim_fnL {i : ℕ} {t : ℝ} (ht : 0 ≤ t) {F : ℝ → ℝ}
    (h : IsLim probAll 14 (fnKey i) F t) : IsLim probAll 14 (fnKey i) (fnL i) t := by
  unfold IsLim at h ⊢
  rwa [fnL_eq ht h]

/-- The family of a function. -/
def fnSec (i : ℕ) : Sec := probAll.sec (fnKey i / 16 ^ 14)

/-- The table of ranks of the family of a function. -/
def fnRank (i : ℕ) : ℕ := rankTable (hostOf (fnKey i / 16 ^ 14))

@@if squares@@
@@else@@
/-- The families satisfy the hypotheses of the theorems on the ends. -/
theorem fam_probAll (k : Fin @@NFAM@@) {κ : ℕ} (hκ : κ / 16 ^ 14 = k) :
    Fam 4 (hosts ++ endHosts) k 14 1 (rankTable (hostOf k)) κ := by
  refine ⟨shellAll k, b_probAll k, fun d z hd hz => ?_, ?_, hκ, rankTable_ok k⟩
  · rcases hz.lt_or_eq with hz | rfl
    · exact fineAll hd hz k
    · exact fineAll_one hd k
  · exact (by decide : ∀ k : Fin @@NFAM@@, (probAll.sec k).N + (probAll.sec k).M = 14) k

@@fi@@
/-- The family of a function satisfies the hypotheses of the theorems on the ends. -/
theorem fam_fn {i : ℕ} (hi : i < @@NF@@) :
    Fam 4 (hosts ++ endHosts) (fnKey i / 16 ^ 14) 14 1 (fnRank i) (fnKey i) :=
  fam_probAll ⟨_, fnKey_lt i hi⟩ rfl

/-- The sums of the check of the signs for lines without external momentum. -/
theorem sums_noExt (L : ℕ) : ∀ (l : List LineCone.Row) (pre : List (List ℤ)),
    (∀ r ∈ l, r.p = 0 ∧ 0 ≤ r.a ∧ (r.s = true → 0 < r.a)) →
      (sums L pre l).2.1 = 0 ∧ 0 ≤ (sums L pre l).1 ∧
        ((sums L pre l).2.2 = true → 0 < (sums L pre l).1)
  | [], _, _ => by simp [sums]
  | r :: l, pre, h => by
    obtain ⟨h1, h2, h3⟩ := sums_noExt L l (pre ++ [r.k]) fun r hr =>
      h r (List.mem_cons_of_mem _ hr)
    obtain ⟨h4, h5, h6⟩ := h r List.mem_cons_self
    simp only [sums, h4, h1, zero_mul, sub_zero, true_and]
    set d := LineCone.detL L (pre ++ l.map LineCone.Row.k)
    have h7 : 0 ≤ r.a * (d * d) := mul_nonneg h5 (mul_self_nonneg d)
    refine ⟨add_nonneg h7 h2, fun h8 => ?_⟩
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', isZ_eq, decide_eq_false_iff_not] at h8
    rcases h8 with ⟨h8, h9⟩ | h8
    · exact add_pos_of_pos_of_nonneg (mul_pos (h6 h8) (mul_self_pos.2 h9)) h2
    · exact add_pos_of_nonneg_of_pos h7 (h3 h8)

/-- **The check of the signs holds for lines without external momentum.** -/
theorem checkAll_noExt {L : ℕ} {D : ℤ} : ∀ (l pre : List LineCone.Row) (n : ℕ),
    (∀ r ∈ pre ++ l, r.p = 0 ∧ 0 ≤ r.a ∧ (r.s = true → 0 < r.a)) → checkAll L D pre n l = true
  | l, pre, 0, h => by
    obtain ⟨h1, h2, h3⟩ := sums_noExt L pre [] fun r hr => h r (List.mem_append_left _ hr)
    rw [checkAll, checkOne]
    simp only [h1, mul_zero, sub_zero]
    cases h4 : (sums L [] pre).2.2
    · simpa using h2
    · simpa using h3 h4
  | [], _, _ + 1, _ => rfl
  | r :: l, pre, n + 1, h => by
    rw [checkAll, Bool.and_eq_true]
    exact ⟨checkAll_noExt l (pre ++ [r]) n fun x hx => h x (by simpa using hx),
      checkAll_noExt l pre (n + 1) fun x hx => h x (by
        rw [List.mem_append] at hx ⊢
        exact hx.imp_right (List.mem_cons_of_mem _))⟩

/-- The families without external momentum on the mass shell. -/
def probStripped : Prob := ⟨4, -1, 0, (hosts ++ endHosts).map (noExt 4)⟩

/-- The conditions on the lines of the families without external momentum. -/
theorem stripped_lines : ∀ k : Fin @@NFAM@@, ∀ i : Fin (probStripped.sec k).N,
    ((probStripped.sec k).tab 4 0 1 i).p = 0 ∧ 0 ≤ ((probStripped.sec k).tab 4 0 1 i).a ∧
      (((probStripped.sec k).tab 4 0 1 i).s = true →
        0 < ((probStripped.sec k).tab 4 0 1 i).a) := by
  decide +kernel

/-- The parts of the check of the families without external momentum other than the signs. -/
theorem stripped_parts : ∀ k : Fin @@NFAM@@,
    (((List.range (probStripped.sec k).N).all fun i => ((probStripped.sec k).var i).onShell 4) &&
      (([0, 1, 2, 3].all fun i => decide (i < (probStripped.sec k).N)) &&
        !isZ (LineCone.detL 4 ([0, 1, 2, 3].map fun i =>
          (((probStripped.sec k).var i).row 4 0 1).k)))) = true := by
  decide +kernel

/-- The families without external momentum satisfy the conditions on the mass shell. -/
theorem shellStripped (k : Fin @@NFAM@@) :
    (⟨4, -1, 0, (hosts ++ endHosts).map (noExt 4)⟩ : Prob).Shell k 0 1 := by
  refine Prob.shell_of_check (P := probStripped) (b := [0, 1, 2, 3]) ?_
  have h := stripped_parts k
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have h4 : checkAll 4 1 [] (4 + 1) (List.ofFn ((probStripped.sec k).tab 4 0 1)) = true := by
    refine checkAll_noExt _ _ _ fun r hr => ?_
    rw [List.nil_append, List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr
    exact stripped_lines k i
  simp only [Prob.shellOk, Bool.and_eq_true]
  exact ⟨rfl, rfl, rfl, rfl, h.1, rfl, h.2.1, h.2.2, h4⟩

/-! ### The operator `t d/dt` on equal functions -/

/-- Functions that agree on an open set have the same derivatives there. -/
theorem theta_eqOn {F G : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (h : EqOn F G s) (n : ℕ) :
    EqOn (theta^[n] F) (theta^[n] G) s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro t ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', theta, theta,
      (ih.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq]

/-! ### The behaviour at both ends -/

/-- The function `i` converges on the mass shell and has the rate `t ^ (1 / 4)` there. -/
structure ShellFn (i : ℕ) : Prop where
@@if squares@@
  lab : ∃ e : Lab, labOk (fnSec i) 4 (fnRank i) (fnKey i) e = true ∨
    squareOk (fnSec i) 4 (fnRank i) (fnKey i) e = true
@@else@@
  lab : ∃ e : Lab, labOk (fnSec i) 4 (fnRank i) (fnKey i) e = true
@@fi@@
  lim : ∀ t : ℝ, 0 ≤ t → IsLim probAll 14 (fnKey i) (fnL i) t
  analytic : AnalyticOnNhd ℝ (fnL i) (Ioi 0)
  zero : ∃ C, ∀ t ∈ Ioo (0 : ℝ) 1, |fnL i t - fnL i 0| ≤ C * t ^ (1 / 4 : ℝ)
  theta : ∀ n : ℕ, n ≠ 0 → ∃ C, ∀ t ∈ Ioo (0 : ℝ) 1, |theta^[n] (fnL i) t| ≤ C * t ^ (1 / 4 : ℝ)

/-- The function `i` is at most `t ^ (-1 / 16)` near `t = 0`. -/
structure EdgeFn (i : ℕ) : Prop where
  edge : ∃ (den : ℕ) (es : List (ℕ × ℕ)), edgeOk (fnSec i) 4 (fnRank i) (fnKey i) den es = true
  lim : ∀ t : ℝ, 0 < t → IsLim probAll 14 (fnKey i) (fnL i) t
  analytic : AnalyticOnNhd ℝ (fnL i) (Ioi 0)
  theta : ∀ n : ℕ, ∃ C, ∀ t ∈ Ioo (0 : ℝ) 1,
    |theta^[n] (fnL i) t| ≤ C * t ^ (-(1 / 16) : ℝ)

/-- The function `i` is at most `t ^ (-q / 16)` at infinity with all derivatives, `q = fnRate i`. -/
def FarFn (i : ℕ) : Prop :=
  ∀ n : ℕ, ∃ C, ∀ t : ℝ, 8 < t → |theta^[n] (fnL i) t| ≤ C * t ^ (-(fnRate i : ℝ) / 16)

/-- A function that is the limit for all `t > 0` is `fnL` there. -/
theorem eqOn_fnL {i : ℕ} {F : ℝ → ℝ} (h : ∀ t : ℝ, 0 < t → IsLim probAll 14 (fnKey i) F t) :
    EqOn (fnL i) F (Ioi 0) := fun t ht => fnL_eq (mem_Ioi.1 ht).le (h t ht)

/-! ### The rows -/

/-- The check of a row for the mass shell. -/
def shellRow (r : ℕ × Lab × Flat) : Bool :=
  Nat.blt r.1 @@NF@@ && Nat.blt 0 r.2.1.up && Nat.beq (4 * r.2.1.up) r.2.1.den &&
    labR (fnSec r.1) 4 (fnRank r.1) (fnKey r.1) r.2.1 r.2.2

@@if squares@@
/-- **The behaviour on the mass shell** from the check of a row. -/
theorem shellFn_of_row {r : ℕ × Lab × Flat} (h : shellRow r = true) : ShellFn r.1 := by
  simp only [shellRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := h
  have f := fam_fn hi
  obtain ⟨F, hF, ha, h0, hn⟩ := exists_shell_rate 4 (hosts ++ endHosts) _ 14 1 _ _ r.2.1 f.shell f.b
    f.fine f.hK f.hk f.rank (labOk_of_labR h3) h1 (by omega)
  have hp : ((r.2.1.up : ℝ) / r.2.1.den) = 1 / 4 := by
    have h4 : (0 : ℝ) < r.2.1.up := by exact_mod_cast h1
    rw [← h2]
    push_cast
    field_simp
  rw [hp] at h0 hn
  have he : EqOn (fnL r.1) F (Ioi 0) := eqOn_fnL fun t ht => hF t ht.le
  refine ⟨⟨_, .inl (labOk_of_labR h3)⟩, fun t ht => isLim_fnL ht (hF t ht),
    ha.congr isOpen_Ioi he.symm, ?_, fun n h5 => ?_⟩
  · obtain ⟨C, hC⟩ := h0
    refine ⟨C, fun t ht => ?_⟩
    rw [he (mem_Ioi.2 ht.1), fnL_eq le_rfl (hF 0 le_rfl)]
    exact hC t ht
  · obtain ⟨C, hC⟩ := hn n h5
    refine ⟨C, fun t ht => ?_⟩
    rw [theta_eqOn isOpen_Ioi he n (mem_Ioi.2 ht.1)]
    exact hC t ht

/-- The check of a row for the mass shell, for a function with a squared numerator. -/
def squareRow (r : ℕ × Lab × Flat) : Bool :=
  Nat.blt r.1 @@NF@@ && Nat.blt 0 r.2.1.up && Nat.beq (4 * r.2.1.up) r.2.1.den &&
    squareR (fnSec r.1) 4 (fnRank r.1) (fnKey r.1) r.2.1 r.2.2

/-- **The behaviour on the mass shell** from the check of a row with a squared numerator. -/
theorem shellFn_of_square {r : ℕ × Lab × Flat} (h : squareRow r = true) : ShellFn r.1 := by
  simp only [squareRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := h
  have f := fam_fn hi
  obtain ⟨F, hF, ha, h0, hn⟩ := exists_shell_rate_square 4 (hosts ++ endHosts) _ 14 1 _ _ r.2.1 f
    (squareOk_of_squareR h3) h1 (by omega)
  have hp : ((r.2.1.up : ℝ) / r.2.1.den) = 1 / 4 := by
    have h4 : (0 : ℝ) < r.2.1.up := by exact_mod_cast h1
    rw [← h2]
    push_cast
    field_simp
  rw [hp] at h0 hn
  have he : EqOn (fnL r.1) F (Ioi 0) := eqOn_fnL fun t ht => hF t ht.le
  refine ⟨⟨_, .inr (squareOk_of_squareR h3)⟩, fun t ht => isLim_fnL ht (hF t ht),
    ha.congr isOpen_Ioi he.symm, ?_, fun n h5 => ?_⟩
  · obtain ⟨C, hC⟩ := h0
    refine ⟨C, fun t ht => ?_⟩
    rw [he (mem_Ioi.2 ht.1), fnL_eq le_rfl (hF 0 le_rfl)]
    exact hC t ht
  · obtain ⟨C, hC⟩ := hn n h5
    refine ⟨C, fun t ht => ?_⟩
    rw [theta_eqOn isOpen_Ioi he n (mem_Ioi.2 ht.1)]
    exact hC t ht

@@else@@
/-- **The behaviour on the mass shell** from the check of a row. -/
theorem shellFn_of_row {r : ℕ × Lab × Flat} (h : shellRow r = true) : ShellFn r.1 := by
  simp only [shellRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := h
  have f := fam_fn hi
  obtain ⟨F, hF, ha, h0, hn⟩ := exists_shell_rate 4 (hosts ++ endHosts) _ 14 1 _ _ r.2.1 f.shell f.b
    f.fine f.hK f.hk f.rank (labOk_of_labR h3) h1 (by omega)
  have hp : ((r.2.1.up : ℝ) / r.2.1.den) = 1 / 4 := by
    have h4 : (0 : ℝ) < r.2.1.up := by exact_mod_cast h1
    rw [← h2]
    push_cast
    field_simp
  rw [hp] at h0 hn
  have he : EqOn (fnL r.1) F (Ioi 0) := eqOn_fnL fun t ht => hF t ht.le
  refine ⟨⟨_, labOk_of_labR h3⟩, fun t ht => isLim_fnL ht (hF t ht),
    ha.congr isOpen_Ioi he.symm, ?_, fun n h5 => ?_⟩
  · obtain ⟨C, hC⟩ := h0
    refine ⟨C, fun t ht => ?_⟩
    rw [he (mem_Ioi.2 ht.1), fnL_eq le_rfl (hF 0 le_rfl)]
    exact hC t ht
  · obtain ⟨C, hC⟩ := hn n h5
    refine ⟨C, fun t ht => ?_⟩
    rw [theta_eqOn isOpen_Ioi he n (mem_Ioi.2 ht.1)]
    exact hC t ht

@@fi@@
/-- The check of a row for a function that does not converge on the mass shell. -/
def edgeRow (r : ℕ × ℕ × List (ℕ × ℕ) × Flat) : Bool :=
  Nat.blt r.1 @@NF@@ && Nat.blt 0 r.2.1 && Nat.beq (16 * (r.2.2.1.map Prod.fst).sum) r.2.1 &&
    edgeR (fnSec r.1) 4 (fnRank r.1) (fnKey r.1) r.2.1 r.2.2.1 r.2.2.2

/-- **The behaviour near the mass shell** from the check of a row. -/
theorem edgeFn_of_row {r : ℕ × ℕ × List (ℕ × ℕ) × Flat} (h : edgeRow r = true) : EdgeFn r.1 := by
  simp only [edgeRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := h
  have f := fam_fn hi
  obtain ⟨F, hF, ha, hn⟩ := exists_edge_rate 4 (hosts ++ endHosts) _ 14 1 _ _ r.2.1 r.2.2.1 f.shell
    f.b f.fine f.hK f.hk f.rank (edgeOk_of_edgeR h3)
  have hp : -(((r.2.2.1.map Prod.fst).sum : ℕ) : ℝ) / r.2.1 = -(1 / 16) := by
    have h4 : (0 : ℝ) < r.2.1 := by exact_mod_cast h1
    have h5 : (16 : ℝ) * ((r.2.2.1.map Prod.fst).sum : ℕ) = r.2.1 := by exact_mod_cast h2
    rw [div_eq_iff h4.ne', ← h5]
    ring
  have he : EqOn (fnL r.1) F (Ioi 0) := eqOn_fnL hF
  refine ⟨⟨_, _, edgeOk_of_edgeR h3⟩, fun t ht => isLim_fnL ht.le (hF t ht),
    ha.congr isOpen_Ioi he.symm, fun n => ?_⟩
  obtain ⟨C, hC⟩ := hn n
  refine ⟨C, fun t ht => ?_⟩
  rw [theta_eqOn isOpen_Ioi he n (mem_Ioi.2 ht.1), ← hp]
  exact hC t ht

/-- The functions that have a limit at every point `t > 0`. -/
def HasLim (i : ℕ) : Prop := ∀ t : ℝ, 0 < t → IsLim probAll 14 (fnKey i) (fnL i) t

/-- The rate of a row is the rate of the function. -/
theorem rate_eq {i q den : ℕ} (hd : 0 < den) (h : (16 * q : ℤ) = fnRate i * den) :
    -((q : ℝ) / den) = -(fnRate i : ℝ) / 16 := by
  have h1 : (0 : ℝ) < den := by exact_mod_cast hd
  have h2 : (16 : ℝ) * q = fnRate i * den := by exact_mod_cast h
  field_simp
  linarith

/-- A bound of a limit at infinity is a bound of the function. -/
theorem farFn_of_far {i q den : ℕ} (hd : 0 < den) (h : (16 * q : ℤ) = fnRate i * den)
    (hl : HasLim i) (hf : Far probAll 14 (fnKey i) q den) : FarFn i := fun n => by
  rw [← rate_eq hd h]
  exact hf _ hl n

/-- A list of circuits with weights. -/
abbrev Circs := List (ℕ × List (ℕ × ℤ))

/-- The check of the first entries of a row for infinity: number, denominator, weight. -/
def farHead (i den q : ℕ) : Bool :=
  Nat.blt i @@NF@@ && Nat.blt 0 den && decide ((16 * q : ℤ) = fnRate i * den)

/-- Circuits in natural numbers: the coefficient `c` is stored as `c + 4`. -/
abbrev NatCircs := List (ℕ × List (ℕ × ℕ))

/-- The circuits with their coefficients. -/
def NatCircs.toCircs (cs : NatCircs) : Circs :=
  cs.map fun e => (e.1, e.2.map fun a => (a.1, Int.subNatNat a.2 4))

/-- The check of a row at infinity without a numerator. -/
def plainRow (r : ℕ × ℕ × ℕ × NatCircs × Flat) : Bool :=
  farHead r.1 r.2.1 r.2.2.1 &&
    plainR (fnSec r.1) 4 (fnRank r.1) (fnKey r.1) r.2.1 r.2.2.1 r.2.2.2.1.toCircs r.2.2.2.2

/-- **The behaviour at infinity** from the check of a row without a numerator. -/
theorem farFn_of_plain {r : ℕ × ℕ × ℕ × NatCircs × Flat} (h : plainRow r = true)
    (hl : HasLim r.1) : FarFn r.1 := by
  simp only [plainRow, farHead, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := h
  have f := fam_fn hi
  exact farFn_of_far h1 h2 hl ((far_rate 4 (hosts ++ endHosts) _ 14 1 _ _ _ _ f.shell
    (shellStripped ⟨_, fnKey_lt _ hi⟩) f.b f.fine f.hK f.hk f.rank).1 _ (farPlain_of_plainR h3))

/-- A row at infinity with a numerator whose circuits contain no external momentum. -/
structure NumRow where
  /-- the number of the function -/
  i : ℕ
  /-- the denominator of the weights -/
  den : ℕ
  /-- the weight of the external momentum -/
  q : ℕ
  /-- the place of the numerator -/
  b : ℕ
  /-- the circuits for the external momentum -/
  cr : Circs
  /-- the circuits for the first form -/
  cv : Circs
  /-- the circuits for the second form -/
  cw : Circs
  /-- the evaluated data -/
  e : Flat

/-- The check of a row at infinity with a numerator. The constants are zero. -/
def numRow (r : NumRow) : Bool :=
  farHead r.i r.den r.q && numR (fnSec r.i) 4 (fnRank r.i) (fnKey r.i) r.den r.q r.b 0 0
    r.cr r.cv r.cw [] [] [] r.e r.e r.e r.e

/-- **The behaviour at infinity** from the check of a row with a numerator. -/
theorem farFn_of_num {r : NumRow} (h : numRow r = true) (hl : HasLim r.i) : FarFn r.i := by
  simp only [numRow, farHead, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := h
  have f := fam_fn hi
  exact farFn_of_far h1 h2 hl ((far_rate 4 (hosts ++ endHosts) _ 14 1 _ _ _ _ f.shell
    (shellStripped ⟨_, fnKey_lt _ hi⟩) f.b f.fine f.hK f.hk f.rank).2.1 _ _ _ _ _ _ _ _ _
      (farNum_of_numR h3))

@@if squares@@
/-- The check of a row at infinity with a squared numerator. -/
def farSquareRow (r : NumRow) : Bool :=
  farHead r.i r.den r.q &&
    farSquareR (fnSec r.i) 4 (fnRank r.i) (fnKey r.i) r.den r.q r.b r.cr r.cv r.cw r.e

/-- **The behaviour at infinity** from the check of a row with a squared numerator. -/
theorem farFn_of_square {r : NumRow} (h : farSquareRow r = true) (hl : HasLim r.i) :
    FarFn r.i := by
  simp only [farSquareRow, farHead, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := h
  exact farFn_of_far h1 h2 hl (far_rate_square 4 (hosts ++ endHosts) _ 14 1 _ _ _ _ _ _ _ _
    (fam_fn hi) (shellStripped ⟨_, fnKey_lt _ hi⟩) (farSquare_of_farSquareR h3))

/-- A row at infinity for a numerator that contains the line `j`. -/
@@else@@
/-- A row at infinity for a numerator that contains the line `j`. -/
@@fi@@
structure ProdRow extends NumRow where
  /-- the line in the numerator -/
  j : ℕ
  /-- the weight of the line -/
  s : ℕ
  /-- the factor of the line -/
  c : ℤ
  /-- the constant of the first form -/
  u : ℤ
  /-- the constant of the second form -/
  v : ℤ
  /-- the circuits for the product -/
  c1 : Circs
  /-- the evaluated data for the product -/
  e1 : Flat

/-- The check of a row at infinity for a numerator that contains a line. -/
def prodRow (r : ProdRow) : Bool :=
  farHead r.i r.den r.q && (minorsOk (fnSec r.i) 4 ((fnSec r.i).var r.j).u &&
    minorsOk (fnSec r.i) 4 ((fnSec r.i).var r.b).v) &&
    prodR (fnSec r.i) 4 (fnRank r.i) (fnKey r.i) r.den r.q r.b r.j r.s r.c r.u r.v
      r.cr r.cv r.cw r.c1 r.e r.e1

/-- **The behaviour at infinity** from the check of a row with a product. -/
theorem farFn_of_prod {r : ProdRow} (h : prodRow r = true) (hl : HasLim r.i) : FarFn r.i := by
  simp only [prodRow, farHead, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hi, h1⟩, h2⟩, h4, h5⟩, h3⟩ := h
  have f := fam_fn hi
  refine farFn_of_far h1 h2 hl ((far_rate 4 (hosts ++ endHosts) _ 14 1 _ _ _ _ f.shell
    (shellStripped ⟨_, fnKey_lt _ hi⟩) f.b f.fine f.hK f.hk f.rank).2.2 _ _ _ _ _ _ _ _ _ _
      (fun s w hw => ?_) (farProd_of_prodR h3))
  rw [List.mem_cons, List.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact minors_le_one probAll _ _ h4 s
  · exact minors_le_one probAll _ ⟨0, 0, _, []⟩ h5 s

/-- A row at infinity with a numerator and slow growth. -/
structure GrowRow where
  /-- the number of the function -/
  i : ℕ
  /-- the denominator of the weights -/
  den : ℕ
  /-- the growth -/
  g : ℕ
  /-- the place of the numerator -/
  b : ℕ
  /-- the constant of the first form -/
  u : ℤ
  /-- the constant of the second form -/
  v : ℤ
  /-- the circuits for the first form -/
  cv : Circs
  /-- the circuits for the second form -/
  cw : Circs
  /-- the circuits for both constants -/
  c1 : Circs
  /-- the circuits for the first constant -/
  c2 : Circs
  /-- the circuits for the second constant -/
  c3 : Circs
  /-- the evaluated data for the two forms -/
  e : Flat
  /-- the evaluated data for both constants -/
  e1 : Flat
  /-- the evaluated data for the first constant -/
  e2 : Flat
  /-- the evaluated data for the second constant -/
  e3 : Flat

/-- The check of a row at infinity with slow growth, with evaluated data. -/
def growR (S : Sec) (R κ : ℕ) (r : GrowRow) : Bool :=
  farLines S 4 κ (some r.b) && Nat.beq (2 * wtL r.cv) r.den && Nat.beq (2 * wtL r.cw) r.den &&
  farCirc S 4 (S.var r.b).u r.u r.cv && farCirc S 4 (S.var r.b).v r.v r.cw &&
  farCirc S 4 [] 1 (r.c1 ++ r.c2 ++ r.c3) && farR S 4 R κ r.den (r.cv ++ r.cw) r.e &&
  (Nat.beq (wtL r.c1 + r.g) r.den && farR S 4 R κ r.den r.c1 r.e1) &&
  (Nat.beq (2 * wtL r.c2 + 2 * r.g) r.den && farR S 4 R κ r.den (r.c2 ++ r.cw) r.e2) &&
  (Nat.beq (2 * wtL r.c3 + 2 * r.g) r.den && farR S 4 R κ r.den (r.c3 ++ r.cv) r.e3)

/-- The check of a row gives the check of a label with slow growth. -/
theorem farGrow_of_growR {S : Sec} {R κ : ℕ} {r : GrowRow} (h : growR S R κ r = true) :
    farGrow S 4 R κ r.den r.g r.b r.u r.v r.cv r.cw r.c1 r.c2 r.c3 = true := by
  rw [growR] at h
  rw [farGrow]
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩, h7, h8⟩ := h
  exact ⟨⟨⟨⟨h1, farOk_of_farR h2⟩, h3, farOk_of_farR h4⟩, h5, farOk_of_farR h6⟩, h7,
    farOk_of_farR h8⟩

/-- The check of a row at infinity with slow growth. -/
def growRow (r : GrowRow) : Bool :=
  Nat.blt r.i @@NF@@ && Nat.blt 0 r.den && decide ((-(16 * r.g : ℤ)) = fnRate r.i * r.den) &&
    growR (fnSec r.i) (fnRank r.i) (fnKey r.i) r

/-- **The behaviour at infinity** from the check of a row with slow growth. -/
theorem farFn_of_grow {r : GrowRow} (h : growRow r = true) (hl : HasLim r.i) : FarFn r.i := by
  simp only [growRow, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := h
  have f := fam_fn hi
  have hp : (r.g : ℝ) / r.den = -(fnRate r.i : ℝ) / 16 := by
    have h4 : (0 : ℝ) < r.den := by exact_mod_cast h1
    have h5 : -((16 : ℝ) * r.g) = fnRate r.i * r.den := by exact_mod_cast h2
    field_simp
    linarith
  intro n
  rw [← hp]
  exact far_grow_rate 4 (hosts ++ endHosts) _ 14 1 _ _ _ _ _ _ _ _ _ _ _ _ f.shell
    (shellStripped ⟨_, fnKey_lt _ hi⟩) f.b f.fine f.hK f.hk f.rank (farGrow_of_growR h3) _ hl n

/-- The check that a function without a numerator is constant: the shift of the loop momenta. -/
def constRow (c : List ℤ) (r : ℕ × Lab × Flat) : Bool :=
  shellRow r && r.2.1.b.isNone && shiftOk (fnSec r.1) 4 (fnKey r.1) c

/-- **A function that passes the check is constant.** -/
theorem const_of_row {c : List ℤ} {r : ℕ × Lab × Flat} (h : constRow c r = true) {t : ℝ}
    (ht : 0 ≤ t) : fnL r.1 t = fnL r.1 0 := by
  simp only [constRow, shellRow, Bool.and_eq_true, Nat.blt_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨hi, -⟩, -⟩, h3⟩, hb⟩, hs⟩ := h
  obtain ⟨A, hA⟩ := exists_const_of_shift 4 (hosts ++ endHosts) _ 14 1 _ _ r.2.1 c (fam_fn hi)
    (labOk_of_labR h3) hb hs
  rw [fnL_eq ht (hA t ht), fnL_eq le_rfl (hA 0 le_rfl)]

end @@NS@@
