/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.ThreeLoop.IsSetA
public import QED.Frozen.ThreeLoop.IsSetC
public import QED.Frozen.VPChain.IsVPChain
import QED.ChainProof.EnumWitness

/-!
# Disjointness of set (d)

Helper for (MD₂) in `QED/Frozen/ThreeLoop/IsSetDDisjoint.lean`.
The external photon distinguishes set (d) from sets (a) and (b).
For set (c), the gauge-only condition excludes both counterterm branches, and three
distinct photon partners on the closed loop exclude the two-vertex bubble.
-/

public section

open QED.WickModel (Contraction)

namespace QED.ChainProof.SetDLink

open QED.ChainProof.Enum (ps_eq_of_gauge)

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

private theorem setD_externalPhoton_not_on_openLine (C : Contraction 1 1 κ)
    (hD : ThreeLoop.IsSetD C) {a b : Wick.FermionVertex κ} {sb : Wick.PhotonSlot κ}
    (h₀ : C.1.1 (.inl 0) = .inr a) (h₁ : C.1.1 (.inr a) = .inr b)
    (hsb : sb.1 = b.1) (hphoton : C.1.2 (.inl 0) = .inr sb) : False := by
  obtain ⟨-, -, -, -, u, -, -, -, su, -, -, -, -, -, -, -, hclosed, -, hsu, hu, -⟩ := hD
  have hslot : su = sb := Sum.inr_injective (hu.symm.trans hphoton)
  have hub : u = b := Subtype.ext (hsu.symm.trans ((congrArg Sigma.fst hslot).trans hsb))
  have ha : C.1.1.SameCycle (.inl 0) (.inr a) := by
    rw [← h₀, Equiv.Perm.sameCycle_apply_right]
  have hb : C.1.1.SameCycle (.inl 0) (.inr b) := by
    rw [← h₁, Equiv.Perm.sameCycle_apply_right]
    exact ha
  exact hclosed 0 (hub ▸ hb)

private theorem setD_distinct_partner_vertices (C : Contraction 1 1 κ)
    (hgauge : ∀ t : Fin N, κ t = .gauge)
    {p q : Fin 1 ⊕ Wick.PhotonSlot κ} {s t : Wick.PhotonSlot κ}
    (hp : C.1.2 p = .inr s) (hq : C.1.2 q = .inr t) (hne : p ≠ q) :
    s.1 ≠ t.1 := by
  intro h
  have hslot := ps_eq_of_gauge h (hgauge s.1)
  exact hne (C.1.2.injective (hp.trans (hslot ▸ hq.symm)))

private theorem setD_not_setC (C : Contraction 1 1 κ) (g : Graded.Grading κ)
    (hD : ThreeLoop.IsSetD C) (hC : ThreeLoop.IsSetC C g) : False := by
  obtain ⟨hgauge, a, b, -, u, sa, sb, -, su, xa, xb, -, h₀, h₁, -, -, hclosed, -,
    hsu, hu, hsa, hsb, -, hxa, hxb, -, va, vb, -, hva, hvb, -, hca, hcb, -⟩ := hD
  rcases hC.2 with ⟨t, ht, -⟩ | ⟨p, q, -, -, -, -, -, hcover⟩ | ⟨-, t, -, -⟩
  · have hkind := (hgauge t).symm.trans ht
    cases hkind
  · have closed_mem (v : Wick.FermionVertex κ)
        (hv : C.1.1.SameCycle (.inr u) (.inr v)) : v.1 = p.1 ∨ v.1 = q.1 := by
      rcases hcover v.1 with h | h | ⟨w, hw, hline⟩
      · exact Or.inl h
      · exact Or.inr h
      · have hwv : w = v := Subtype.ext hw
        rw [hwv] at hline
        exact (hclosed 0 (hline.trans hv.symm)).elim
    have hab : a ≠ b := by
      intro h
      have he := C.1.1.injective (h₀.trans ((congrArg Sum.inr h).trans h₁.symm))
      exact Sum.inl_ne_inr he
    have hinputs : (Sum.inr sa : Fin 1 ⊕ Wick.PhotonSlot κ) ≠ .inr sb := by
      intro h
      have hslots := congrArg Sigma.fst (Sum.inr_injective h)
      exact hab (Subtype.ext (hsa.symm.trans (hslots.trans hsb)))
    have hua : u.1 ≠ va.1 := by
      rw [hsu.symm, hva]
      exact setD_distinct_partner_vertices C hgauge hu hxa Sum.inl_ne_inr
    have hub : u.1 ≠ vb.1 := by
      rw [hsu.symm, hvb]
      exact setD_distinct_partner_vertices C hgauge hu hxb Sum.inl_ne_inr
    have hvab : va.1 ≠ vb.1 := by
      rw [hva, hvb]
      exact setD_distinct_partner_vertices C hgauge hxa hxb hinputs
    have hmemu := closed_mem u Equiv.Perm.SameCycle.rfl
    have hmema := closed_mem va hca
    have hmemb := closed_mem vb hcb
    grind only
  · exact t.2 (hgauge t.1)

/-- (MD₂) Set (d) is disjoint from sets (a), (b), and (c) at every grading. -/
theorem isSetD_disjoint {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (g : Graded.Grading κ) :
    ¬ (QED.ThreeLoop.IsSetD C ∧ QED.ThreeLoop.IsSetA C) ∧
      ¬ (QED.ThreeLoop.IsSetD C ∧ VPChain.IsVPChain 2 C) ∧
      ¬ (QED.ThreeLoop.IsSetD C ∧ QED.ThreeLoop.IsSetC C g) := by
  refine ⟨?_, ?_, fun ⟨hD, hC⟩ => setD_not_setC C g hD hC⟩
  · rintro ⟨hD, a, b, -, -, sb, -, -, -, -, -, -, h₀, h₁, -, -, hsb, hphoton, -⟩
    exact setD_externalPhoton_not_on_openLine C hD h₀ h₁ hsb hphoton
  · rintro ⟨hD, a, b, -, sb, -, -, -, -, -, h₀, h₁, -, -, hsb, hphoton, -⟩
    exact setD_externalPhoton_not_on_openLine C hD h₀ h₁ hsb hphoton

end QED.ChainProof.SetDLink

end
