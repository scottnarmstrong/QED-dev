/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixOrder

/-!
# Disjointness from the triple chain and from the odd-cycle selection
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

open CyclePilot OrderNine

def closed (C : Contraction 1 1 κ) (v : Wick.FermionVertex κ) :=
  ¬ C.1.1.SameCycle (.inl 0) (.inr v)

def count (C : Contraction 1 1 κ) (v : Wick.FermionVertex κ) : ℕ :=
  ∑ t ∈ Finset.univ.filter
      (fun t : Wick.FermionVertex κ => C.1.1.SameCycle (.inr v) (.inr t)),
    (κ t.1).photonSlots

theorem counted (C : Contraction 1 1 κ) (v : Wick.FermionVertex κ) :
    count C v = cyclePhotons C v := by
  unfold count cyclePhotons
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext
  simp only [Finset.mem_filter]

def Normal (C : Contraction 1 1 κ) :=
  ∑ t, (κ t).order = 9 ∧ ∀ v, closed C v → κ v.1 = .gauge ∧ count C v = 2

def EvenCycles (C : Contraction 1 1 κ) :=
  ∀ v, closed C v → count C v % 2 = 0

instance (C : Contraction 1 1 κ) (v : Wick.FermionVertex κ) : Decidable (closed C v) := by
  unfold closed; infer_instance

instance (C : Contraction 1 1 κ) : Decidable (Normal C) := by
  unfold Normal; infer_instance

instance (C : Contraction 1 1 κ) : Decidable (EvenCycles C) := by
  unfold EvenCycles; infer_instance

theorem normal (h : VPChain.IsVPChain 3 C) : Normal C := by
  refine ⟨Quick.order_sum_of_isVPChain h,?_⟩
  obtain ⟨W,g⟩ := (isVPChain_iff _ _).mp h
  intro t hn
  have ha : C.1.1.SameCycle (.inl 0) (.inr W.a) :=
    g.s0a ▸ (Equiv.Perm.SameCycle.refl C.1.1 (.inl 0)).apply_right
  have hb : C.1.1.SameCycle (.inl 0) (.inr W.b) := g.sab ▸ ha.apply_right
  have hc : C.1.1.SameCycle (.inl 0) (.inr W.c) := g.sbc ▸ hb.apply_right
  rcases g.exh t.1 with e|e|e|⟨i,e⟩
  · exact (hn ((Subtype.ext e : t = W.a) ▸ ha)).elim
  · exact (hn ((Subtype.ext e : t = W.b) ▸ hb)).elim
  · exact (hn ((Subtype.ext e : t = W.c) ▸ hc)).elim
  rcases g.ins i with ⟨hd,hs,ne,u,w,hu,hw,a,b⟩|⟨hd,hs,_⟩
  · have gu : κ u.1 = .gauge := hu ▸ hd
    have gw : κ w.1 = .gauge := hw ▸ hs
    have hne : u ≠ w := fun ee => ne (hu.symm.trans ((congrArg Subtype.val ee).trans hw))
    rcases e with e|e
    · rw [show t = u from Subtype.ext (e.trans hu.symm)]
      exact ⟨gu,(counted _ _).trans (pairCount u w gu gw hne a b)⟩
    · rw [show t = w from Subtype.ext (e.trans hw.symm)]
      exact ⟨gw,(counted _ _).trans (pairCount w u gw gu hne.symm b a)⟩
  · exfalso
    apply t.2
    rcases e with e|e
    · rw [e,hd]
    · rw [e,hs,hd]

variable (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)

theorem cycle_rel (C : Contraction 1 1 κ) (v : Wick.FermionVertex κ) :
    count (relabelK π hκ C) (fvMap π hκ v) = count C v := by
  classical
  unfold count
  simp only [Finset.sum_filter]
  rw [← Equiv.sum_comp (fvMap π hκ)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he := SetALink.sameCycle_relabelK π hκ C (.inr v) (.inr t)
  simp only [extFK_inr] at he
  simp only [he,fvMap_val,hκ]

theorem closed_rel (C : Contraction 1 1 κ) (v : Wick.FermionVertex κ) :
    closed (relabelK π hκ C) (fvMap π hκ v) ↔ closed C v :=
  not_congr (SetALink.sameCycle_relabelK π hκ C (.inl 0) (.inr v))

theorem remains (ho : IsOnePI C) (h : ¬ Normal C) (hev : EvenCycles C)
    (g : Graded.Grading κ') : restSel (relabelK π hκ C) g := by
  refine ⟨⟨(isOnePI_relabelK_iff _ _ _).mpr ho,?_⟩,fun hu => h ?_⟩
  · rintro ⟨v,hv,hw⟩
    obtain ⟨t,rfl⟩ := (fvMap π hκ).surjective v
    have he := hev t ((closed_rel π hκ C t).mp (hv 0))
    rw [← counted,cycle_rel] at hw
    obtain ⟨i,hi⟩ := hw
    omega
  obtain ⟨hn,hc⟩ := normal hu
  rw [← Equiv.sum_comp π] at hn
  simp only [hκ] at hn
  refine ⟨hn,fun v hv => ?_⟩
  have hh := hc _ ((closed_rel π hκ C v).mpr hv)
  rwa [cycle_rel,fvMap_val,hκ] at hh

end QED.ChainPilot.Mixed
end
