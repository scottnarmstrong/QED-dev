/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A nonexternal flavor requires at least two internal photons
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

open QED.Graded
open scoped Classical

theorem path_const (p : Fin N → Prop) (S : Set (Line C))
    (hk : ∀ e : Line C, e ∉ S → (p e.ends.1 ↔ p e.ends.2)) {u v : Fin N}
    (h : Relation.ReflTransGen (Joined C S) u v) : p u ↔ p v := by
  induction h with
  | refl => rfl
  | tail _ e ih =>
    refine ih.trans ?_
    obtain ⟨f,hf,h⟩ := e
    have he := hk f hf
    rcases h with h|h
    · rw [h] at he; exact he
    · rw [h] at he; exact he.symm

theorem crossing (hc : IsOnePI C) (p : Fin N → Prop)
    (hf : ∀ f : FermionLine C, p f.1.1 ↔ p f.tail.1)
    {u v : Fin N} (hu : p u) (hv : ¬p v) :
    2 ≤ Fintype.card (PhotonLine C) := by
  have he : ∃ a : PhotonLine C, ¬ (p a.1.1 ↔ p a.head.1) := by
    by_contra! he
    exact hv (across hc.2.1 p hf he hu v)
  obtain ⟨a,ha⟩ := he
  by_contra! h
  have hsub : Subsingleton (PhotonLine C) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hg : ¬ IsBridge (C:=C) (.inr a) := hc.2.2 _
  apply ha
  apply path_const p {(.inr a : Line C)} _ (not_not.mp hg)
  rintro (f|b) hb
  · exact (hf f).symm
  · exact (hb (Set.mem_singleton_iff.mpr (congrArg Sum.inr (hsub.elim b a)))).elim

variable {F : Type} (Φ : Lepton.Flavors F)
def colored (φ : Flavoring F κ) (t : Fin N) : Prop :=
  ∃ h : κ t ≠ .photonCt, φ ⟨t,h⟩ ≠ Φ.openLine

theorem color_test (φ : Flavoring F κ) (s : Wick.FermionVertex κ) :
    colored Φ φ s.1 ↔ φ s ≠ Φ.openLine :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨s.2,h⟩⟩

theorem two_photons (hc : IsOnePI C) (hn : 0 < nf) {φ : Flavoring F κ}
    (hp : Preserves Φ C φ) (t : Wick.FermionVertex κ) (ht : φ t ≠ Φ.openLine) :
    2 ≤ Fintype.card (PhotonLine C) := by
  let j : Fin nf := ⟨0,hn⟩
  cases he : C.1.1 (.inl j) with
  | inl i => exact absurd he (hc.1.1 _ _)
  | inr s =>
    have h := hp (.inl j)
    rw [he] at h
    refine crossing hc (colored Φ φ) ?_ ((color_test Φ φ t).mpr ht)
      (v:=s.1) (fun q => (color_test Φ φ s).mp q h)
    intro f
    have hf := hp (.inr f.1)
    rw [sigma f] at hf
    change φ f.tail = φ f.1 at hf
    rw [color_test,color_test,hf]

theorem four_ports (hc : IsOnePI C) (hn : 0 < nf) {φ : Flavoring F κ}
    (hp : Preserves Φ C φ) (t : Wick.FermionVertex κ) (ht : φ t ≠ Φ.openLine) :
    4 ≤ ∑ i, (κ i).photonSlots := by
  have h := Fintype.card_le_of_injective _ (side_inj (C:=C))
  rw [Fintype.card_sum] at h
  have hi := two_photons Φ hc hn hp t ht
  have ha : Fintype.card (Wick.PhotonSlot κ) = ∑ i, (κ i).photonSlots := by
    simp [Wick.PhotonSlot,Fintype.card_sigma]
  omega

end
end QED.PowerCounting
end
