module

public import QED.FourLoop.MuonTau.IbGrid

/-! # Block-wise integration of the checked outer quadrature nodes -/

@[expose] public section

open QED.Numerics Finset Set

namespace QED.FourLoop.MuonTau

/-- Whether all nodes in a block have certified data. -/
def ibValidList : List IbNodeData → Prop
  | [] => True
  | d::ds => d.Valid ∧ ibValidList ds

/-- Add the computed interval summands in a block. -/
def ibBlock (high : Bool) (c : IbColumn) : List IbNodeData → GridInterval
  | [] => 0
  | d::ds => ibIntervalNode high c d + ibBlock high c ds

theorem ibBlock_mem {ds : List IbNodeData} (h : ibValidList ds) (high : Bool) (c : IbColumn) :
    (ds.map (fun d => ibRealNode high c d.j)).sum ∈ ibBlock high c ds := by
  induction ds with
  | nil => exact Interval.mem_zero
  | cons d ds ih =>
    have hh : d.Valid ∧ ibValidList ds := h
    exact Interval.mem_add (ibIntervalNode_mem hh.1 high c) (ih hh.2)

/-- An interval block encloses the sum over its verified consecutive indices. -/
theorem ibBlockRange_mem {ds : List IbNodeData} (h : ibValidList ds) {j : ℤ}
    (hj : ds.map IbNodeData.j = (List.range ds.length).map (fun n : ℕ => j+n))
    (high : Bool) (c : IbColumn) :
    (∑ i ∈ range ds.length, ibRealNode high c (j+i)) ∈ ibBlock high c ds := by
  have hh := ibBlock_mem h high c
  rw [show (ds.map (fun d => ibRealNode high c d.j)) =
      (ds.map IbNodeData.j).map (ibRealNode high c) by rw [List.map_map]; rfl,
    hj,List.map_map] at hh
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hh
  exact hh

/-- The total number of outer nodes in a list of consecutive blocks. -/
def ibBlocksLength : List (List IbNodeData) → ℕ
  | [] => 0
  | d::ds => d.length + ibBlocksLength ds

/-- Consecutive checked nodes starting at the specified integer. -/
def ibBlocksValid (j : ℤ) : List (List IbNodeData) → Prop
  | [] => True
  | d::ds => ibValidList d ∧
    d.map IbNodeData.j = (List.range d.length).map (fun n : ℕ => j+n) ∧
    ibBlocksValid (j+d.length) ds

/-- Add the interval sums for consecutive blocks. -/
def ibBlocks (high : Bool) (c : IbColumn) : List (List IbNodeData) → GridInterval
  | [] => 0
  | d::ds => ibBlock high c d + ibBlocks high c ds

theorem ibBlocks_mem {ds : List (List IbNodeData)} {j : ℤ} (h : ibBlocksValid j ds)
    (high : Bool) (c : IbColumn) :
    (∑ i ∈ range (ibBlocksLength ds), ibRealNode high c (j+i)) ∈ ibBlocks high c ds := by
  induction ds generalizing j with
  | nil => simpa [ibBlocksLength, ibBlocks] using (Interval.mem_zero (S := gridScale))
  | cons d ds ih =>
    have hh : ibValidList d ∧ d.map IbNodeData.j = (List.range d.length).map (fun n : ℕ => j+n) ∧
      ibBlocksValid (j+d.length) ds := h
    have h1 := ibBlockRange_mem hh.1 hh.2.1 high c
    have h2 := ih hh.2.2
    simp only [ibBlocksLength, ibBlocks, sum_range_add, Nat.cast_add, ← add_assoc]
    exact Interval.mem_add h1 h2

/-- The exact real outer sum over the approved grid. -/
noncomputable def ibRealGrid (high : Bool) (c : IbColumn) : ℝ :=
  ∑ j ∈ Icc (-638 : ℤ) 748, ibRealNode high c j

theorem ibGrid_mem {ds : List (List IbNodeData)} (h : ibBlocksValid (-638) ds)
    (hlen : ibBlocksLength ds = 1387) (high : Bool) (c : IbColumn) :
    ibRealGrid high c ∈ ibBlocks high c ds := by
  have hh := ibBlocks_mem h high c
  rw [hlen] at hh
  let e : ℕ ↪ ℤ := ⟨fun i => -638+(i:ℤ), fun a b h => by change -638+(a:ℤ) = -638+(b:ℤ) at h; omega⟩
  have he : Finset.Icc (-638 : ℤ) 748 = (range 1387).map e := by
    ext j
    rw [Finset.mem_Icc,mem_map]
    constructor
    · intro hj
      refine ⟨(j+638).toNat,mem_range.2 (by omega),?_⟩
      change -638+((j+638).toNat:ℤ) = j
      omega
    · rintro ⟨i, hi, rfl⟩
      have hi' := mem_range.mp hi
      change -638 ≤ -638+(i:ℤ) ∧ -638+(i:ℤ) ≤ 748
      omega
  unfold ibRealGrid
  rw [he,sum_map]
  exact hh

/-- The exact real sum for each column agrees with the corresponding trapezoid rule. -/
theorem ibRealGrid_eq (high : Bool) (c : IbColumn) :
    ibRealGrid high c =
      match c with
      | .muon => singleIbGrid (muCorner high)
      | .tau => singleIbGrid (tauCorner high)
      | .mixed => mixedIbGrid (muCorner high) (tauCorner high) := by
  cases c <;> simp only [ibRealGrid,ibRealNode,singleIbGrid,mixedIbGrid,pairGrid,sum_add_distrib, ← mul_sum]

end QED.FourLoop.MuonTau
end
