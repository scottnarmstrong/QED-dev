/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEEnumLine
public import QED.ChainProof.SetEEnumSearch
public import QED.ChainProof.SetCLinkClassMain

/-!
# Set (e) enumeration: the classification

`QED.ChainProof.SetEEnum.exists_rep_setE`: every 1PI graded contraction of graded order `7`
satisfying (Se₁) `QED.ThreeLoop.IsOpenLineOnly` is a relabelling of a representative in `repsE N`,
with its grading. With `relabelK_repE_inj` the representative and the relabelling are unique
(`existsUnique_rep_setE`).
-/

@[expose] public section

namespace QED.ChainProof.SetEEnum

open QED.WickModel QED.TwoLoop.Relabel QED.ChainProof.Enum QED.GradedProof.VP2
open QED.ChainProof.SetCLink

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- **The grading of a relabelled representative is determined by graded order `7`.** -/
theorem grad_eq_of_rigid {R : RepC N} (hR : SeRigid R)
    (h7 : Graded.gradedOrder R.kinds R.grad = 7) (π : Equiv.Perm (Fin N))
    (hκ : ∀ t, κ (π t) = R.kinds t) (g : Graded.Grading κ) (hg : Graded.gradedOrder κ g = 7) :
    g = gradMap π hκ R.grad := by
  rcases hR with ⟨ho, h0⟩ | hu
  · rw [show R.grad = 0 from funext h0]
    exact SetALink.grad_eq_zero π hκ g hg ho
  · have h7' := (SetALink.gradedOrder_gradMap π hκ R.grad).trans h7
    rw [SetALink.gradedOrder_eq] at hg h7'
    funext t
    have ht : ∀ s : Graded.CtVertex κ, s = t := fun s =>
      (ctMap π hκ).symm.injective (hu _ _)
    rw [Fintype.sum_eq_single t fun s hs => absurd (ht s) hs] at hg h7'
    omega

/-- **The set (e) classification.** Every 1PI graded contraction `(κ, g, C)` of graded order `7`
satisfying (Se₁) is a relabelling of one of the 122 representatives, with its grading. -/
theorem exists_rep_setE (g : Graded.Grading κ) (hg : Graded.gradedOrder κ g = 7)
    {C : Contraction 1 1 κ} (h1 : IsOnePI C) (hC : QED.ThreeLoop.IsOpenLineOnly C) :
    ∃ R ∈ repsE N, ∃ π : Equiv.Perm (Fin N), ∃ hκ : ∀ t, κ (π t) = R.kinds t,
      C = relabelK π hκ R.rep ∧ g = gradMap π hκ R.grad := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp [SetALink.gradedOrder_eq] at hg
    · exact h
  obtain ⟨L, ov, hol⟩ := exists_openLine hN C
  have hb := bijective_ext (k := 0) ov (fun _ => ⟨0, hN⟩) hol.inj
    (fun i j hi hj _ => by omega) (fun i j hi hj => by omega)
    (fun t => by
      obtain ⟨v, rfl, hv⟩ := hC t
      obtain ⟨i, hi, e⟩ := hol.cover v hv
      exact Or.inl ⟨i, hi, e⟩)
  have hLN : L = N := by simpa using Fintype.card_of_bijective hb
  subst hLN
  set π : Equiv.Perm (Fin L) := Equiv.ofBijective _ hb with hπdef
  have hπ : ∀ a : Fin L, a.val < L → π a = ov a.val := fun a ha => by
    show (if a.val < L then ov a.val else _) = ov a.val
    rw [ite_eq_left ha]
  set ℓ : Fin L → Wick.VertexKind := fun i => κ (π i) with hℓdef
  have hℓ : ∀ i, ℓ i ≠ .photonCt := fun i => by
    obtain ⟨v, hv, -⟩ := hC (π i)
    show κ (π i) ≠ _
    rw [← hv]
    exact v.2
  have h' : ∀ t, ℓ (π.symm t) = κ t := fun t => by simp [hℓdef]
  have hstd : ∀ z, (relabelK π.symm h' C).1.1 z = stdNext ℓ L false z := by
    refine std_of_agree π h' C L false fun z => ?_
    rcases z with i | ⟨j, hj⟩
    · rw [Subsingleton.elim i 0]
      exact agree_inl π h' hol hπ false
    · exact agree_open π h' hol hπ le_rfl false j hj j.isLt
  have hsum : ∑ t, (ℓ t).order = ∑ t, (κ t).order := Equiv.sum_comp π fun t => (κ t).order
  have hg' := hg
  rw [SetALink.gradedOrder_eq] at hg'
  have hle : ∑ t, (ℓ t).order ≤ 7 := by omega
  have hct : ∑ t, (ℓ t).order = 7 ∨ ∃ t, ℓ t ≠ .gauge := by
    by_contra! hc
    refine hc.1 ?_
    have : ∑ t : Graded.CtVertex κ, 2 * g t = 0 := Finset.sum_eq_zero fun t _ =>
      absurd (by simpa [hℓdef] using hc.2 (π.symm t.1)) t.2
    omega
  have hL : L ≤ 7 := (card_le_sum_order (κ := ℓ)).trans hle
  obtain ⟨R, hR, ρ, -, h, hCR⟩ := seSearch_of_le hL ℓ hℓ hle hct _
    (mem_stdContractions _ L false hstd)
    (seCovered_of_isOnePI hstd ((isOnePI_relabelK_iff _ _ _).mpr h1))
  obtain ⟨hκ, hCeq⟩ := eq_relabelK_of_std π h' C R ρ h hCR
  obtain ⟨-, -, h7, -, hrig, -⟩ := repsE_check R hR
  exact ⟨R, hR, π * ρ, hκ, hCeq, grad_eq_of_rigid hrig h7 _ hκ g hg⟩

/-- **Exactly one representative**, and exactly one relabelling of it. -/
theorem existsUnique_rep_setE (g : Graded.Grading κ) (hg : Graded.gradedOrder κ g = 7)
    {C : Contraction 1 1 κ} (h1 : IsOnePI C) (hC : QED.ThreeLoop.IsOpenLineOnly C) :
    ∃! p : Fin (repsE N).length × Equiv.Perm (Fin N),
      ∃ hκ : ∀ t, κ (p.2 t) = ((repsE N).get p.1).kinds t,
        C = relabelK p.2 hκ ((repsE N).get p.1).rep ∧
          g = gradMap p.2 hκ ((repsE N).get p.1).grad := by
  obtain ⟨R, hR, π, hκ, hCR, hgR⟩ := exists_rep_setE g hg h1 hC
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hR
  refine ⟨(i, π), ⟨hκ, hCR, hgR⟩, ?_⟩
  rintro ⟨j, π'⟩ ⟨hκ', hCR', -⟩
  obtain ⟨h2, h3⟩ := relabelK_repE_inj hκ' hκ (hCR'.symm.trans hCR)
  exact Prod.ext h2 h3

end QED.ChainProof.SetEEnum

end
