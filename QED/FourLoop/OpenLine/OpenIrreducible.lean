/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSequence
import QED.WickModel.ThreePointClassificationBasic

/-!
# Sufficiency of covered cuts for a standard open-line contraction

On deleting a fermion edge, travel to a photon crossing its cut, cross
that photon and return along the other half of the fermion line.
-/

@[expose] public section
namespace QED.OpenCatalogue
open WickModel ChainProof.SetCLink ChainProof.SetEEnum Relation

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

theorem successive (hk : ∀ t, κ t ≠ .photonCt) (h : Std C) {u v : Fin N}
    (he : v.val = u.val + 1) :
    ∃ f : FermionLine C, f.1.1 = u ∧ Line.ends (.inl f : Line C) = (v,u) := by
  let a : Wick.FermionVertex κ := ⟨u,hk u⟩
  let b : Wick.FermionVertex κ := ⟨v,hk v⟩
  have ha : C.1.1 (.inr a) = .inr b := by
    rw [h,next]
    change toFN κ (u.val+1) = _
    rw [← he,node hk v.isLt]
  let f : FermionLine C := ⟨a,by rw [ha]; rfl⟩
  have htail : f.tail = b :=
    Sum.inr_injective ((Sum.inr_getRight _ f.2).trans ha)
  exact ⟨f,rfl,by rw [Line.ends,htail]⟩

theorem walk_forward (hk : ∀ t, κ t ≠ .photonCt) (h : Std C) {S : Set (Line C)}
    (u v : Fin N) (huv : u ≤ v)
    (ha : ∀ f : FermionLine C, u ≤ f.1.1 → f.1.1 < v → (.inl f : Line C) ∉ S) :
    ReflTransGen (Joined C S) u v := by
  suffices ∀ n, ∀ v : Fin N, v.val ≤ n → u ≤ v →
      (∀ f : FermionLine C, u ≤ f.1.1 → f.1.1 < v → (.inl f : Line C) ∉ S) →
        ReflTransGen (Joined C S) u v from this _ v le_rfl huv ha
  clear ha huv v
  intro n
  induction n with
  | zero =>
    intro v hn hu _
    rw [show u=v by omega]
  | succ n ih =>
    intro v hn hu hv
    rcases eq_or_lt_of_le hu with rfl|hlt
    · exact .refl
    let j : Fin N := ⟨v.val-1,by omega⟩
    have hj : j.val = v.val-1 := rfl
    have hjv : j < v := by omega
    obtain ⟨f,hf,he⟩ := successive hk h (u := j) (v := v) (by omega)
    exact (ih j (by omega) (by omega) (fun g hg ht => hv g hg (ht.trans hjv))).tail
      ⟨.inl f,hv f (by rw [hf]; omega) (by rwa [hf]),Or.inr he⟩

theorem reverse {S : Set (Line C)} {u v : Fin N} (h : ReflTransGen (Joined C S) u v) :
    ReflTransGen (Joined C S) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hx ih =>
    obtain ⟨f,hf,e⟩ := hx
    exact ih.head ⟨f,hf,e.symm⟩

theorem uncut (hk : ∀ t, κ t ≠ .photonCt) (h : Std C) {S : Set (Line C)}
    (hs : ∀ f : FermionLine C, (.inl f : Line C) ∉ S) (u v : Fin N) :
    ReflTransGen (Joined C S) u v := by
  rcases le_total u v with hu|hv
  · exact walk_forward hk h u v hu (fun f _ _ => hs f)
  · exact reverse (walk_forward hk h v u hv (fun f _ _ => hs f))

theorem bypass (hk : ∀ t, κ t ≠ .photonCt) (h : Std C) (hc : SeCovered C)
    (f : FermionLine C) :
    ReflTransGen (Joined C {.inl f}) f.tail.1 f.1.1 := by
  have he : C.1.1 (.inr f.1) = .inr f.tail := (Sum.inr_getRight _ _).symm
  rw [h] at he
  have hs := val_of_stdNext he
  obtain ⟨a,ha,ha'⟩ := hc f.1.1 (by omega)
  rcases e : C.1.2 (.inr a) with u|b
  · simp [e] at ha'
  have hb : f.1.1 < b.1 := by simpa [e] using ha'
  have hn : a ≠ b := fun eg => (not_le.mpr hb) (eg ▸ ha)
  have hp : Joined C {.inl f} b.1 a.1 :=
    ⟨.inr (photonLineOfPair e hn),by simp,(ends_photonLineOfPair e hn).symm⟩
  have h₁ : ReflTransGen (Joined C {.inl f}) f.tail.1 b.1 := by
    refine walk_forward hk h _ _ (by omega) ?_
    intro g hg _ hgf
    obtain rfl : g = f := Sum.inl_injective (Set.mem_singleton_iff.mp hgf)
    omega
  refine (h₁.tail hp).trans (walk_forward hk h a.1 f.1.1 ha ?_)
  intro g _ hg hgf
  obtain rfl : g = f := Sum.inl_injective (Set.mem_singleton_iff.mp hgf)
  exact lt_irrefl _ hg

theorem irreducible (hk : ∀ t, κ t ≠ .photonCt) (hN : 0 < N) (h : Std C) :
    IsOnePI C ↔ SeCovered C := by
  refine ⟨seCovered_of_isOnePI h, fun hc =>
    ⟨⟨?_,?_⟩, uncut hk h (fun _ => Set.notMem_empty _),?_⟩⟩
  · intro i j
    rw [Subsingleton.elim i 0,h,first,node hk hN]
    simp
  · intro i j
    rw [Subsingleton.elim j i]
    exact (C.2 _).2
  · rintro (f|f) hf
    · exact hf (bypass hk h hc f)
    · exact hf (uncut hk h (fun _ => by simp) _ _)

end QED.OpenCatalogue
end
