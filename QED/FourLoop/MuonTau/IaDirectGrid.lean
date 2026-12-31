module

public import QED.FourLoop.MuonTau.DirectBubble
public import QED.FourLoop.MuonTau.IaRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Certified direct evaluation of the real I(a) trapezoid sums -/

@[expose] public section

open QED.Numerics Finset

namespace QED.FourLoop.MuonTau

/-- Outward enclosures of `x`, `1-x`, and `x²/(1-x)` on the outer grid. -/
def gridPhoton (j : ℤ) : GridInterval × GridInterval × GridInterval :=
  let E := gridExp j
  let X := E / (1 + E)
  (X, 1 / (1 + E), E * X)

theorem gridPhoton_mem (j : ℤ) :
    let x := logistic ((j : ℝ) / 11)
    x ∈ (gridPhoton j).1 ∧ 1 - x ∈ (gridPhoton j).2.1 ∧
      x ^ 2 / (1 - x) ∈ (gridPhoton j).2.2 := by
  let p := (j : ℝ) / 11
  have hE := gridExp_mem j
  have hD := Interval.mem_add Interval.mem_one hE
  have hX : logistic p ∈ (gridPhoton j).1 := Interval.mem_div hE hD
  have hW : 1 - logistic p ∈ (gridPhoton j).2.1 := by
    rw [logistic_one_sub]
    exact Interval.mem_div Interval.mem_one hD
  have heq : logistic p ^ 2 / (1 - logistic p) = Real.exp p * logistic p := by
    rw [logistic_one_sub]
    unfold logistic
    field_simp
  exact ⟨hX, hW, heq ▸ Interval.mem_mul hE hX⟩

/-- Enclosure of a one-loop insertion at one outer node. -/
def gridInsertion (y : ℚ) (j : ℤ) : GridInterval :=
  directBubble ((Interval.ofRat y).sq * (gridPhoton j).2.2)

theorem gridInsertion_mem {y : ℚ} (hy : 0 < y) (j : ℤ) :
    bubble (y : ℝ) (logistic ((j : ℝ) / 11)) ∈ gridInsertion y j := by
  have h := (gridPhoton_mem j).2.2
  have hx := logistic_mem ((j : ℝ) / 11)
  have h0 : 0 < logistic ((j : ℝ) / 11) := hx.1
  have hw : 0 < 1 - logistic ((j : ℝ) / 11) := by linarith [hx.2]
  have hy0 : 0 < (y : ℝ) := by exact_mod_cast hy
  exact directBubble_mem (Interval.mem_mul (Interval.mem_sq (Interval.mem_ofRat y)) h) (by positivity)

/-- The factored single-species summand, evaluated with intervals. -/
def gridIaSingle (y : ℚ) (j : ℤ) : GridInterval :=
  let (x,w,_) := gridPhoton j
  let p := gridInsertion 1 j
  let m := gridInsertion y j
  (1 / 11) * x * w * w * m * (3 * p * p + 3 * p * m + m * m)

/-- The factored mixed summand, evaluated with intervals. -/
def gridIaMixed (y z : ℚ) (j : ℤ) : GridInterval :=
  let (x,w,_) := gridPhoton j
  let p := gridInsertion 1 j
  let m := gridInsertion y j
  let t := gridInsertion z j
  (1 / 11) * 3 * x * w * w * m * t * (2 * p + m + t)

/-- The exact single-species summand. -/
noncomputable def singleIaNode (y : ℝ) (j : ℤ) : ℝ :=
  3 * tripleNode 1 1 y j + 3 * tripleNode 1 y y j + tripleNode y y y j

/-- The exact mixed summand. -/
noncomputable def mixedIaNode (y z : ℝ) (j : ℤ) : ℝ :=
  6 * tripleNode 1 y z j + 3 * tripleNode y y z j + 3 * tripleNode y z z j

theorem gridIaSingle_mem {y : ℚ} (hy : 0 < y) (j : ℤ) : singleIaNode (y : ℝ) j ∈ gridIaSingle y j := by
  obtain ⟨hx, hw, hs⟩ := gridPhoton_mem j
  have hp := gridInsertion_mem (y := 1) (by norm_num) j
  have hm := gridInsertion_mem hy j
  norm_num at hp
  let p := bubble 1 (logistic ((j : ℝ) / 11))
  let m := bubble (y : ℝ) (logistic ((j : ℝ) / 11))
  let x := logistic ((j : ℝ) / 11)
  let w := 1 - x
  have hf : (1 / 11) * x * w * w * m * (3 * p * p + 3 * p * m + m * m) ∈ gridIaSingle y j := by
    unfold gridIaSingle
    dsimp only
    interval_mem
  convert hf using 1
  unfold singleIaNode tripleNode p m x w
  dsimp only
  ring

theorem gridIaMixed_mem {y z : ℚ} (hy : 0 < y) (hz : 0 < z) (j : ℤ) :
    mixedIaNode (y : ℝ) (z : ℝ) j ∈ gridIaMixed y z j := by
  obtain ⟨hx, hw, hs⟩ := gridPhoton_mem j
  have hp := gridInsertion_mem (y := 1) (by norm_num) j
  have hm := gridInsertion_mem hy j
  have ht := gridInsertion_mem hz j
  norm_num at hp
  let p := bubble 1 (logistic ((j : ℝ) / 11))
  let m := bubble (y : ℝ) (logistic ((j : ℝ) / 11))
  let t := bubble (z : ℝ) (logistic ((j : ℝ) / 11))
  let x := logistic ((j : ℝ) / 11)
  let w := 1 - x
  have hf : (1 / 11) * 3 * x * w * w * m * t * (2 * p + m + t) ∈ gridIaMixed y z j := by
    unfold gridIaMixed
    dsimp only
    interval_mem
  convert hf using 1
  unfold mixedIaNode tripleNode p m t x w
  dsimp only
  ring

/-- Consecutive summands are added in short blocks for evaluation in the kernel. -/
def gridBlock (f : ℤ → GridInterval) (j : ℤ) : ℕ → GridInterval
  | 0 => 0
  | n + 1 => gridBlock f j n + f (j + n)

theorem gridBlock_mem {f : ℤ → GridInterval} {g : ℤ → ℝ} (h : ∀ j, g j ∈ f j)
    (j : ℤ) (n : ℕ) : (∑ i ∈ range n, g (j + i)) ∈ gridBlock f j n := by
  induction n with
  | zero => simpa [gridBlock] using (Interval.mem_zero (S := gridScale))
  | succ n ih => rw [sum_range_succ]; exact Interval.mem_add ih (h _)

/-- Sum consecutive 16-point blocks of the finite rule. -/
def gridBlocks (f : ℤ → GridInterval) (j : ℤ) : ℕ → GridInterval
  | 0 => 0
  | n + 1 => gridBlocks f j n + gridBlock f (j + (16 * n : ℕ)) 16

theorem gridBlocks_mem {f : ℤ → GridInterval} {g : ℤ → ℝ} (h : ∀ j, g j ∈ f j)
    (j : ℤ) (n : ℕ) : (∑ i ∈ range (16 * n), g (j + i)) ∈ gridBlocks f j n := by
  induction n with
  | zero => simpa [gridBlocks] using (Interval.mem_zero (S := gridScale))
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add]
    have hh := gridBlock_mem h (j + (16 * n : ℕ)) 16
    simp only [Nat.cast_add, add_assoc] at hh ⊢
    exact Interval.mem_add ih hh

/-- The complete grid from -638 to 748, inclusive. -/
def gridWhole (f : ℤ → GridInterval) : GridInterval := gridBlocks f (-638) 86 + gridBlock f 738 11

theorem gridWhole_mem {f : ℤ → GridInterval} {g : ℤ → ℝ} (h : ∀ j, g j ∈ f j) :
    (∑ j ∈ Icc (-638 : ℤ) 748, g j) ∈ gridWhole f := by
  let e : ℕ ↪ ℤ := ⟨fun i => (i : ℤ) - 638, fun a b hab => by change (a : ℤ) - 638 = (b : ℤ) - 638 at hab; omega⟩
  have he : Icc (-638 : ℤ) 748 = (range 1387).map e := by
    ext j
    rw [mem_Icc, mem_map]
    constructor
    · intro hj
      refine ⟨(j + 638).toNat, mem_range.2 (by omega), ?_⟩
      change ((j + 638).toNat : ℤ) - 638 = j
      omega
    · rintro ⟨i, hi, rfl⟩
      have hi' := mem_range.mp hi
      change -638 ≤ (i : ℤ) - 638 ∧ (i : ℤ) - 638 ≤ 748
      omega
  rw [he, sum_map]
  have h1 := gridBlocks_mem h (-638) 86
  have h2 := gridBlock_mem h 738 11
  have hh := Interval.mem_add h1 h2
  change (∑ i ∈ range 1387, g (e i)) ∈ gridWhole f
  rw [show (1387 : ℕ) = 16 * 86 + 11 by decide, sum_range_add]
  unfold gridWhole
  have hA : (∑ i ∈ range (16 * 86), g (e i)) = ∑ i ∈ range (16 * 86), g (-638 + i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change g (((i : ℤ) - 638)) = g (-638 + i)
    congr 1
  have hB : (∑ i ∈ range 11, g (e (16 * 86 + i))) = ∑ i ∈ range 11, g (738 + i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have e0 : (((16 * 86 + i : ℕ) : ℤ) - 638) = 738 + (i : ℤ) := by push_cast; norm_num; ring
    change g (((16 * 86 + i : ℕ) : ℤ) - 638) = g (738 + i)
    rw [e0]
  rw [hA, hB]
  exact hh

/-- Membership of the real single-species finite rule in its directly evaluated interval. -/
theorem singleIaGrid_mem {y : ℚ} (hy : 0 < y) : singleIaGrid (y : ℝ) ∈ gridWhole (gridIaSingle y) := by
  have h := gridWhole_mem (gridIaSingle_mem hy)
  rw [singleIaGrid, tripleGrid, tripleGrid, tripleGrid, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact h

/-- Membership of the mixed finite rule in its directly evaluated interval. -/
theorem mixedIaGrid_mem {y z : ℚ} (hy : 0 < y) (hz : 0 < z) :
    mixedIaGrid (y : ℝ) (z : ℝ) ∈ gridWhole (gridIaMixed y z) := by
  have h := gridWhole_mem (gridIaMixed_mem hy hz)
  rw [mixedIaGrid, tripleGrid, tripleGrid, tripleGrid, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact h

end QED.FourLoop.MuonTau
end
