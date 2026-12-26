/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenDistinct

/-! # The standard fermion pairing visits every vertex, in order -/

@[expose] public section
namespace QED.OpenCatalogue
open WickModel ChainProof.SetCLink ChainProof.SetEEnum ChainProof.SetALink

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

def Std (C : Contraction 1 1 κ) : Prop := ∀ z, C.1.1 z = ChainProof.SetCLink.stdNext κ N false z

theorem node (hk : ∀ t, κ t ≠ .photonCt) {i : ℕ} (hi : i < N) :
    toFN κ i = .inr ⟨⟨i,hi⟩,hk _⟩ := by simp [toFN,hi,hk]

theorem next (v : Wick.FermionVertex κ) :
    ChainProof.SetCLink.stdNext κ N false (.inr v) = toFN κ (v.1.val + 1) := by
  have hv := v.1.isLt
  by_cases h : v.1.val+1 < N
  · simp [ChainProof.SetCLink.stdNext,h]
  simp [ChainProof.SetCLink.stdNext,show v.1.val+1 = N by omega,toFN]

theorem first : ChainProof.SetCLink.stdNext κ N false (.inl 0) = toFN κ 0 := by
  by_cases h : 0 < N
  · simp [ChainProof.SetCLink.stdNext,h]
  simp [ChainProof.SetCLink.stdNext,h,toFN]

theorem std_bij (hk : ∀ i, κ i ≠ .photonCt) (hN : 0 < N) :
    Function.Bijective (ChainProof.SetCLink.stdNext κ N false) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,rfl⟩
  rintro (x | ⟨⟨i,hi⟩,hx⟩)
  · let j : Fin N := ⟨N-1,by omega⟩
    refine ⟨.inr ⟨j,hk j⟩,?_⟩
    rw [next,Subsingleton.elim x 0]
    simp [j,toFN,Nat.sub_add_cancel hN]
  cases i with
  | zero => exact ⟨.inl 0,first.trans (node hk hi)⟩
  | succ i => exact ⟨.inr ⟨⟨i,by omega⟩,hk _⟩,(next _).trans (node hk hi)⟩

theorem std_of_mem (hk : ∀ i, κ i ≠ .photonCt) (hN : 0 < N)
    (h : C ∈ standard κ) : Std C ∧ SeCovered C := by
  obtain ⟨hm,hs⟩ := List.mem_filter.mp h
  rw [make_eq] at hm
  obtain ⟨τ,_,hτ⟩ := List.mem_filterMap.mp hm
  have he := (make_snd (C := C) (τ := τ) hτ).1
  refine ⟨fun z => ?_,of_decide_eq_true hs⟩
  rw [he,stdSigma,dite_eq_left (std_bij hk hN)]
  rfl

theorem walk {a n : ℕ} (hk : ∀ i, κ i ≠ .photonCt) (h : Std C) (hs : a+n=N) :
    (seWalk C n (fvt (toFN κ a))).map Fin.val = List.range' a n := by
  induction n generalizing a with
  | zero =>
    have he : a = N := by omega
    simp [seWalk,he,toFN,fvt]
  | succ n ih =>
    have ha : a < N := by omega
    rw [seWalk,node hk ha]
    have he : fstep C ⟨a,ha⟩ = fvt (toFN κ (a+1)) := by
      rw [fstep,dite_eq_right (hk _),h,next]
    change (([⟨a,ha⟩] : List (Fin N)) ++
      seWalk C n ([⟨a,ha⟩].flatMap (fstep C))).map _ = _
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,he,
      List.singleton_append,List.map_cons, List.range'_succ]
    exact congrArg (List.cons a) (ih (a := a+1) (by omega))

theorem line (hk : ∀ i, κ i ≠ .photonCt) (h : Std C) :
    (seLine C).map Fin.val = List.range' 0 N := by
  rw [seLine,h,first]
  exact walk hk h (zero_add N)

theorem all_on_line (hk : ∀ i, κ i ≠ .photonCt) (h : Std C) (t : Fin N) : t ∈ seLine C := by
  have hu : t.val ∈ List.range' 0 N := List.mem_range'.mpr ⟨t.val,t.isLt,by simp⟩
  rw [← line hk h] at hu
  obtain ⟨u,hu,he⟩ := List.mem_map.mp hu
  exact (Fin.ext he) ▸ hu

end QED.OpenCatalogue
end
