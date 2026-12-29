/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.FirstOrders
public import QED.FourLoop.GroupV.Link.CodeTables

/-!
# The graphs of the catalogues are the words with counterterms, each once
-/

@[expose] public section

open QED
open QED.OrderNine.Campaign.Source
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The four parts of the table. -/
private def packedFourSlice : ℕ → List ℕ
  | 0 => packed1
  | 1 => packed2
  | 2 => packed3
  | 3 => packed4
  | _ => []

private theorem packed_four_slice (i : ℕ) (hi : i < 4) :
    (decoratedCodes true 4 i).map packCode = packedFourSlice i := by
  interval_cases i
  · exact packed1_eq
  · exact packed2_eq
  · exact packed3_eq
  · exact packed4_eq

/-- The table with the graph without photons. -/
private def packedBookFour : List ℕ :=
  packCode (treeCode true 4) :: (List.range 4).flatMap packedFourSlice

private theorem packed_book_four :
    (bookCodes true 4).map packCode = packedBookFour := by
  simp only [bookCodes, packedBookFour, List.map_cons, List.map_flatMap]
  exact congrArg (List.cons _) (List.flatMap_congr fun i hi => packed_four_slice i
      (List.mem_range.mp hi))

/-- Check the catalogue conditions directly on the decoded numbers. -/
private theorem packed_four_valid : packedBookFour.all (checkPacked 9) = true := by
  have htree : checkPacked 9 (packCode (treeCode true 4)) = true := by decide +kernel
  simp only [packedBookFour, show List.range 4 = [0,1,2,3] from rfl, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.all_cons, List.all_append, packedFourSlice,
    packed1_valid, packed2_valid, packed3_valid, packed4_valid, htree, Bool.and_true]

private theorem packed_four_length : packedBookFour.length = 1512 := by
  decide +kernel

/-- The sorted order-nine numbers are all distinct and positive. -/
private theorem packed_four_strict :
    let sorted := sortCodes 11 packedBookFour
    sameIncreasing 0 sorted sorted = true := by
  decide +kernel

private theorem vertex_perm_four : (vertexCodes 4).Perm (bookCodes true 4) := by
  obtain ⟨_, hpos, hstrict⟩ := sameIncreasing_sound packed_four_strict
  have hp := sortCodes_perm 11 packedBookFour
  have hnodup : (bookCodes true 4).Nodup := by
    apply List.Nodup.of_map packCode
    rw [packed_book_four]
    exact hp.nodup_iff.mp (hstrict.imp Nat.ne_of_lt)
  have hvalid (c : GraphCode) (hm : c ∈ bookCodes true 4) : validVertexCode 9 c := by
    have hm := List.mem_map_of_mem (f := packCode) hm
    rw [packed_book_four] at hm
    have hz := Nat.ne_of_gt (hpos _ (hp.mem_iff.mpr hm))
    have h := List.all_eq_true.mp packed_four_valid _ hm
    simp only [checkPacked, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨henc, hv⟩ := h
    have hd := pack_inj (henc.symm ▸ hz) henc
    exact hd ▸ checkValid_sound hv
  have hl : (bookCodes true 4).length = (vertexCodes 4).length := by
    calc
      _ = ((bookCodes true 4).map packCode).length := (List.length_map _).symm
      _ = 1512 := by rw [packed_book_four, packed_four_length]
      _ = _ := ((vertex_length 4).trans (congrArg Prod.fst QED.OpenCatalogue.census_nine)).symm
  exact vertex_perm_of_codes hnodup hvalid hl

/-- **The codes of the vertex graphs are those of the placed words with counterterms**, each as
often. -/
theorem vertex_codes : VertexCodes := by
  intro n hlo hhi
  rw [vertex_codes_eq]
  refine List.Perm.trans ?_ (book_perm true n hhi).symm
  interval_cases n
  · exact vertex_perm_of_bookCheck book_check_one census_three
  · exact vertex_perm_of_bookCheck book_check_two census_five
  · exact vertex_perm_of_bookCheck book_check_three (congrArg Prod.fst
      QED.OpenCatalogue.census_seven)
  · exact vertex_perm_four

/-- It is decidable whether all vertices are on the open electron line. -/
def selfOpenDec_aux {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : WickModel.Contraction 1 0 κ) :
    Decidable (IsOpenSelfEnergy C) := by
  unfold IsOpenSelfEnergy
  infer_instance

/-- The codes of the open self-energy graphs of a table. -/
private def tableCodes {k : ℕ} (T : QED.OrderNine.Campaign.Source.Table 1 0 k) : List GraphCode :=
  (List.range (k+1)).flatMap fun N =>
    ((T.rows N).filter fun r => @decide (IsOpenSelfEnergy r.rep) (selfOpenDec_aux r.rep)).map
      fun r => (⟨N, r.kinds, r.rep, r.grad⟩ : CatalogueEntry 0).code

/-- The computable filter keeps exactly the rows kept by the table's open-line test. -/
private theorem table_codes_eq {k : ℕ} (T : QED.OrderNine.Campaign.Source.Table 1 0 k) :
    (openRows T).map CatalogueEntry.code = tableCodes T := by
  rw [openRows, tableCodes, List.map_flatMap]
  apply List.flatMap_congr
  intro N _
  rw [List.map_map]
  apply congrArg (List.map fun r : QED.OrderNine.Campaign.Source.Entry 1 0 k N =>
    (⟨N, r.kinds, r.rep, r.grad⟩ : CatalogueEntry 0).code)
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

/-- Check the order-three self-energy codes from the open rows of the Sigma source table. -/
private theorem self_check_three :
    sameIncreasing 0 (sortedCodes (tableCodes Sigma.table)) (sortedCodes (bookCodes false 3)) =
      true := by
  decide +kernel

/-- **The codes of the self-energy graphs are those of the words with counterterms**, each as
often. -/
theorem selfEnergy_codes : SelfEnergyCodes := by
  intro n hlo hhi
  by_cases h : n = 3
  · subst n
    rw [selfEnergyCatalogue, table_codes_eq]
    exact (perm_of_check self_check_three).trans (book_perm false 3 (by decide)).symm
  · exact selfEnergy_codes_two n hlo (by omega)

end

end QED.FourLoop.GroupV.Link
