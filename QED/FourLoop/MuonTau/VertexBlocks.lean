module

public import QED.FourLoop.MuonTau.VertexTable

/-! # Block-wise integration of the checked outer quadrature nodes -/

@[expose] public section

open QED.Numerics Finset Set

namespace QED.FourLoop.MuonTau

/-- Whether all nodes in a block have certified data. -/
def vertexValidList : List VertexNodeData → Prop
  | [] => True
  | d::ds => d.Valid ∧ vertexValidList ds

/-- Add the computed interval summands in a block. -/
def vertexBlock (high : Bool) (c : VertexColumn) : List VertexNodeData → GridInterval
  | [] => 0
  | d::ds => vertexIntervalNode high c d + vertexBlock high c ds

theorem vertexBlock_mem {ds : List VertexNodeData} (h : vertexValidList ds) (high : Bool) (c : VertexColumn) :
    (ds.map (fun d => vertexRealNode high c d.d.j)).sum ∈ vertexBlock high c ds := by
  induction ds with
  | nil => exact Interval.mem_zero
  | cons d ds ih =>
    have hh : d.Valid ∧ vertexValidList ds := h
    exact Interval.mem_add (vertexIntervalNode_mem hh.1 high c) (ih hh.2)

/-- An interval block encloses the sum over its verified consecutive indices. -/
theorem vertexBlockRange_mem {ds : List VertexNodeData} (h : vertexValidList ds) {j : ℤ}
    (hj : ds.map (fun d => d.d.j) = (List.range ds.length).map (fun n : ℕ => j+n))
    (high : Bool) (c : VertexColumn) :
    (∑ i ∈ range ds.length, vertexRealNode high c (j+i)) ∈ vertexBlock high c ds := by
  have hh := vertexBlock_mem h high c
  rw [show (ds.map (fun d => vertexRealNode high c d.d.j)) =
      (ds.map (fun d => d.d.j)).map (vertexRealNode high c) by rw [List.map_map]; rfl,
    hj,List.map_map] at hh
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hh
  exact hh

/-- The total number of outer nodes in a list of consecutive blocks. -/
def vertexBlocksLength : List (List VertexNodeData) → ℕ
  | [] => 0
  | d::ds => d.length + vertexBlocksLength ds

/-- Consecutive checked nodes starting at the specified integer. -/
def vertexBlocksValid (j : ℤ) : List (List VertexNodeData) → Prop
  | [] => True
  | d::ds => vertexValidList d ∧
    d.map (fun d => d.d.j) = (List.range d.length).map (fun n : ℕ => j+n) ∧
    vertexBlocksValid (j+d.length) ds

/-- Add the interval sums for consecutive blocks. -/
def vertexBlocks (high : Bool) (c : VertexColumn) : List (List VertexNodeData) → GridInterval
  | [] => 0
  | d::ds => vertexBlock high c d + vertexBlocks high c ds

theorem vertexBlocks_mem {ds : List (List VertexNodeData)} {j : ℤ} (h : vertexBlocksValid j ds)
    (high : Bool) (c : VertexColumn) :
    (∑ i ∈ range (vertexBlocksLength ds), vertexRealNode high c (j+i)) ∈ vertexBlocks high c ds := by
  induction ds generalizing j with
  | nil => simpa [vertexBlocksLength, vertexBlocks] using (Interval.mem_zero (S := gridScale))
  | cons d ds ih =>
    have hh : vertexValidList d ∧ d.map (fun d => d.d.j) = (List.range d.length).map (fun n : ℕ => j+n) ∧
      vertexBlocksValid (j+d.length) ds := h
    have h1 := vertexBlockRange_mem hh.1 hh.2.1 high c
    have h2 := ih hh.2.2
    simp only [vertexBlocksLength, vertexBlocks, sum_range_add, Nat.cast_add, ← add_assoc]
    exact Interval.mem_add h1 h2

/-- The exact real outer sum over the approved grid. -/
noncomputable def vertexRealGrid (high : Bool) (c : VertexColumn) : ℝ :=
  ∑ j ∈ Icc (-638 : ℤ) 748, vertexRealNode high c j

theorem vertexGrid_mem {ds : List (List VertexNodeData)} (h : vertexBlocksValid (-638) ds)
    (hlen : vertexBlocksLength ds = 1387) (high : Bool) (c : VertexColumn) :
    vertexRealGrid high c ∈ vertexBlocks high c ds := by
  have hh := vertexBlocks_mem h high c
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
  unfold vertexRealGrid
  rw [he,sum_map]
  exact hh

end QED.FourLoop.MuonTau
end
