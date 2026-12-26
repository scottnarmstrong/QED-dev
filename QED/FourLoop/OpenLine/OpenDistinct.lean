/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenEntries

/-! # The matching generator has no duplicate oriented representatives -/

@[expose] public section
namespace QED.OpenCatalogue
open WickModel ChainProof.SetCLink

section
variable {α : Type*} [DecidableEq α]

theorem fixes {n : ℕ} {l : List α} {m : List (α × α)} (hm : m ∈ matchings n l)
    {u : α} (hu : u ∉ l) : swapsPerm m u = u := by
  induction n generalizing l m with
  | zero =>
    cases l with
    | nil => simp only [matchings,List.mem_singleton] at hm; rw [hm]; rfl
    | cons a l => simp [matchings] at hm
  | succ n ih =>
    cases l with
    | nil => simp only [matchings,List.mem_singleton] at hm; rw [hm]; rfl
    | cons x l =>
      rw [matchings] at hm
      obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hm
      obtain ⟨m',hm',rfl⟩ := List.mem_map.mp h
      have hx : u ≠ x := fun h => hu (by simp [h])
      have hl : u ∉ l := fun h => hu (List.mem_cons_of_mem x h)
      have h' := ih hm' (fun h => hl (List.mem_of_mem_erase h))
      change (Equiv.swap x y * swapsPerm m') u = u
      rw [Equiv.Perm.mul_apply,h']
      exact Equiv.swap_apply_of_ne_of_ne hx (fun h => hl (h.symm ▸ hy))

theorem head_mate {n : ℕ} {l : List α} {m : List (α × α)} {x y : α}
    (hx : x ∉ l) (hm : m ∈ matchings n (l.erase y)) :
    swapsPerm ((x,y)::m) x = y := by
  change (Equiv.swap x y * swapsPerm m) x = y
  rw [Equiv.Perm.mul_apply,fixes hm (fun h => hx (List.mem_of_mem_erase h)),Equiv.swap_apply_left]

theorem distinct_perms (n : ℕ) (l : List α) (hl : l.Nodup) :
    ((matchings n l).map swapsPerm).Nodup := by
  induction n generalizing l with
  | zero => cases l <;> simp [matchings]
  | succ n ih =>
    cases l with
    | nil => simp [matchings]
    | cons x l =>
      obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
      rw [matchings,List.map_flatMap,List.nodup_flatMap]
      constructor
      · intro y _
        rw [List.map_map]
        have h := List.Nodup.map (f := fun τ => Equiv.swap x y * τ)
          (fun _ _ => mul_left_cancel) (ih _ (hl.erase y))
        rw [List.map_map] at h
        exact h
      · refine hl.imp ?_
        intro a b hab
        apply List.disjoint_left.mpr
        intro τ ha hb
        obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ha
        obtain ⟨m₁,hm₁,rfl⟩ := List.mem_map.mp hm
        obtain ⟨m',hm',he⟩ := List.mem_map.mp hb
        obtain ⟨m₂,hm₂,rfl⟩ := List.mem_map.mp hm'
        exact hab ((head_mate hx hm₁).symm.trans
          ((congrArg (fun σ : Equiv.Perm α => σ x) he.symm).trans (head_mate hx hm₂)))

end

variable {N K : ℕ}

def make (κ : Fin N → Wick.VertexKind) (τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot κ)) :
    Option (Contraction 1 1 κ) :=
  if h : ∀ x, τ (τ x) = x ∧ τ x ≠ x then some ⟨(stdSigma κ N false,τ),h⟩ else none

theorem make_snd {κ : Fin N → Wick.VertexKind} {τ : Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot κ)}
    {C : Contraction 1 1 κ} (h : C ∈ make κ τ) :
    C.1.1 = stdSigma κ N false ∧ C.1.2 = τ := by
  rw [make] at h
  split at h
  · obtain rfl := Option.mem_some_iff.mp h
    exact ⟨rfl,rfl⟩
  · simp at h

theorem make_eq (κ : Fin N → Wick.VertexKind) :
    stdContractions κ N false =
    ((matchings (slotList κ).length (slotList κ)).map swapsPerm).filterMap (make κ) := by
  rw [List.filterMap_map]
  rfl

theorem nodup_standard (κ : Fin N → Wick.VertexKind) : (standard κ).Nodup := by
  unfold standard
  rw [make_eq]
  apply List.Nodup.filter
  refine List.Nodup.filterMap ?_ (distinct_perms _ _ (slotList_nodup _))
  exact fun _ _ _ h h' => (make_snd h).2.symm.trans (make_snd h').2

theorem nodup_entries (K N : ℕ) : (entries K N).Nodup := by
  rw [entries,List.nodup_flatMap]
  refine ⟨fun w _ => List.Nodup.map ?_ (nodup_standard _),?_⟩
  · intro C D he
    rw [pack,pack,RepC.mk.injEq] at he
    exact eq_of_heq he.2.1
  refine (nodup_codes N K).imp_of_mem ?_
  intro w v hw hv ne
  refine List.disjoint_left.mpr ?_
  intro R h h'
  obtain ⟨C,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨D,_,he⟩ := List.mem_map.mp h'
  have ha := congrArg (fun R : RepC N => cost R.grad) he
  change cost (grad v) = cost (grad w) at ha
  rw [cost_grad ((mem_codes _).mp hw).1,cost_grad ((mem_codes _).mp hv).1] at ha
  exact ne ha.symm

end QED.OpenCatalogue
end
