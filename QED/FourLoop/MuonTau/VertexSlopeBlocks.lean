module

public import QED.FourLoop.MuonTau.VertexSlopeGrid

/-! # Accumulating certified signed finite-difference intervals -/

@[expose] public section

open QED.Numerics Finset Set

namespace QED.FourLoop.MuonTau

/-- Add the computed interval summands in a block. -/
def slopeBlock (kind : SlopeKind) (mu : Bool) : List VertexNodeData → GridInterval
  | [] => 0
  | d::ds => slopeIntervalNode kind mu d + slopeBlock kind mu ds

theorem slopeBlock_mem {ds : List VertexNodeData} (h : vertexValidList ds) (kind : SlopeKind) (mu : Bool) {a b other : ℝ}
    (ha : (massCorner mu false:ℝ) ≤ a) (hab : a < b) (hb : b ≤ (massCorner mu true:ℝ))
    (ho : other ∈ Icc (massCorner (!mu) false:ℝ) (massCorner (!mu) true:ℝ)) :
    (ds.map (fun d => slopeRealNode kind mu a b other d.d.j)).sum ∈ slopeBlock kind mu ds := by
  induction ds with
  | nil => exact Interval.mem_zero
  | cons d ds ih =>
    have hh : d.Valid ∧ vertexValidList ds := h
    exact Interval.mem_add (slopeIntervalNode_mem hh.1 kind mu ha hab hb ho) (ih hh.2)

/-- An interval block encloses the sum over its verified consecutive indices. -/
theorem slopeBlockRange_mem {ds : List VertexNodeData} (h : vertexValidList ds) {j : ℤ}
    (hj : ds.map (fun d => d.d.j) = (List.range ds.length).map (fun n : ℕ => j+n))
    (kind : SlopeKind) (mu : Bool) {a b other : ℝ}
    (ha : (massCorner mu false:ℝ) ≤ a) (hab : a < b) (hb : b ≤ (massCorner mu true:ℝ))
    (ho : other ∈ Icc (massCorner (!mu) false:ℝ) (massCorner (!mu) true:ℝ)) :
    (∑ i ∈ range ds.length, slopeRealNode kind mu a b other (j+i)) ∈ slopeBlock kind mu ds := by
  have hh := slopeBlock_mem h kind mu ha hab hb ho
  rw [show (ds.map (fun d => slopeRealNode kind mu a b other d.d.j)) =
      (ds.map (fun d => d.d.j)).map (slopeRealNode kind mu a b other) by rw [List.map_map]; rfl,
    hj,List.map_map] at hh
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hh
  exact hh

/-- Add the interval sums for consecutive blocks. -/
def slopeBlocks (kind : SlopeKind) (mu : Bool) : List (List VertexNodeData) → GridInterval
  | [] => 0
  | d::ds => slopeBlock kind mu d + slopeBlocks kind mu ds

theorem slopeBlocks_mem {ds : List (List VertexNodeData)} {j : ℤ} (h : vertexBlocksValid j ds)
    (kind : SlopeKind) (mu : Bool) {a b other : ℝ}
    (ha : (massCorner mu false:ℝ) ≤ a) (hab : a < b) (hb : b ≤ (massCorner mu true:ℝ))
    (ho : other ∈ Icc (massCorner (!mu) false:ℝ) (massCorner (!mu) true:ℝ)) :
    (∑ i ∈ range (vertexBlocksLength ds), slopeRealNode kind mu a b other (j+i)) ∈ slopeBlocks kind mu ds := by
  induction ds generalizing j with
  | nil => simpa [vertexBlocksLength, slopeBlocks] using (Interval.mem_zero (S := gridScale))
  | cons d ds ih =>
    have hh : vertexValidList d ∧ d.map (fun d => d.d.j) = (List.range d.length).map (fun n : ℕ => j+n) ∧
      vertexBlocksValid (j+d.length) ds := h
    have h1 := slopeBlockRange_mem hh.1 hh.2.1 kind mu ha hab hb ho
    have h2 := ih hh.2.2
    simp only [vertexBlocksLength, slopeBlocks, sum_range_add, Nat.cast_add, ← add_assoc]
    exact Interval.mem_add h1 h2

theorem slopeGrid_mem {ds : List (List VertexNodeData)} (h : vertexBlocksValid (-638) ds)
    (hlen : vertexBlocksLength ds = 1387) (kind : SlopeKind) (mu : Bool) {a b other : ℝ}
    (ha : (massCorner mu false:ℝ) ≤ a) (hab : a < b) (hb : b ≤ (massCorner mu true:ℝ))
    (ho : other ∈ Icc (massCorner (!mu) false:ℝ) (massCorner (!mu) true:ℝ)) :
    (∑ j ∈ Finset.Icc (-638:ℤ) 748, slopeRealNode kind mu a b other j) ∈ slopeBlocks kind mu ds := by
  have hh := slopeBlocks_mem h kind mu ha hab hb ho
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
  rw [he,sum_map]
  exact hh

end QED.FourLoop.MuonTau
end
