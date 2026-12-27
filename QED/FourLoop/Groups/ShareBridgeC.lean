/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.LabelsC
public import QED.FourLoop.Groups.LimitsC
public import QED.FourLoop.Groups.ShareBridgeB

/-!
# The amplitude of group I(c) with its counterterm share

The graphs of group I(c) read the counterterms only at level `0`. The six insertions read the
level-`1` electron counterterms and the level-`2` photon counterterm, and vanish if these vanish.
So the sum of the group and of the insertions at the counterterms `withPhotonShare D σ` is the
group at `D`, plus the insertions at the share (`family_isSetIc_or_insertion`). The insertions at
the share are the change of the sum of all graphs with the label I(d) in the generated table when
the share goes from `0` to `σ` (`dressedLoop_eq_raw_sub`). Both hold for all counterterms, momenta
and `ε`.
-/

@[expose] public section

open Complex QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink QED.ChainPilot
open QED.Numerical.Level (Agree row_low)
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {P : Params} {D : Ct}

/-- The replaced counterterms agree with `D` at level `0`. -/
theorem withPhotonShare_agree (D : Ct) (σ : (ℝ × ℝ × ℝ) × ℝ) : Agree (withPhotonShare D σ) D 1 :=
  ⟨fun f j hj => by simp [withPhotonShare, Graded.Counterterms.withLevel, show j ≠ 1 by omega,
      show j ≠ 2 by omega],
    fun j hj => by simp [withPhotonShare, Graded.Counterterms.withLevel, show j ≠ 1 by omega,
      show j ≠ 2 by omega]⟩

/-- A sum of graphs whose counterterms have level `0` reads only this level. -/
theorem shapeAmplitude_low {S : Selection}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → IsOnePI C → S C g → ¬ Raised g)
    {A B : Ct} (ho : Agree A B 1) (P : Params) : shapeAmplitude S P A = shapeAmplitude S P B := by
  classical
  funext p' p ε μ
  ext i j
  simp only [shapeAmplitude, Graded.familyVertex, Matrix.of_apply, Graded.selectedPart]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun C hC => congrArg _ ?_))
  have hC := (Finset.mem_filter.mp hC).2
  refine row_low _ _ A B C _ _ _ _ _ _ ho g fun t => ?_
  have hn := h C g (Finset.mem_filter.mp hg).2 hC.1 hC.2
  exact Nat.lt_one_iff.mpr (Nat.eq_zero_of_not_pos fun ht => hn ⟨t, ht⟩)

/-- In a row with the label I(d) and a counterterm of level at least `1`, every counterterm vertex
is an electron counterterm of level `1` or a photon counterterm of level `2`. -/
theorem raised_rowsC : ∀ n : Fin 10, ∀ E ∈ (only roster .Id).rows n.val, Raised E.row.grad →
    ∀ t : Graded.CtVertex E.row.kinds, (E.row.kinds t.1 ≠ .photonCt ∧ E.row.grad t = 1) ∨
      (E.row.kinds t.1 = .photonCt ∧ E.row.grad t = 2) := by
  decide +kernel

/-- **The counterterms of the insertions**: electron counterterms of level `1` and photon
counterterms of level `2`. -/
theorem IsDressedLoopInsertion.counterterm {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 1 κ} {g : Graded.Grading κ} (h : IsDressedLoopInsertion C g)
    (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) (t : Graded.CtVertex κ) :
    (κ t.1 ≠ .photonCt ∧ g t = 1) ∨ (κ t.1 = .photonCt ∧ g t = 2) := by
  obtain ⟨hl, hr⟩ := (lookup_eq_Id_iff hg hi).mpr h
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := row_of_lookup hi (by decide) hl
  obtain ⟨t, rfl⟩ := (ctMap π hκ).surjective t
  have h := raised_rowsC ⟨N, size_lt E.degree⟩ E hE ((raised_relabel π hκ _).mp hr) t
  rw [gradMap, Equiv.symm_apply_apply]
  rwa [show κ (ctMap π hκ t).1 = E.row.kinds t.1 from hκ t.1]

/-- With vanishing level-`1` electron counterterms and level-`2` photon counterterm the insertions
are zero. -/
theorem shapeAmplitude_dressedLoop_zero {A : Ct} (h₁ : ∀ f, A.d₁ f 1 = 0)
    (h₂ : ∀ f, A.d₂ f 1 = 0) (hm : ∀ f, A.dm f 1 = 0) (h₃ : A.d₃ 2 = 0) (P : Params)
    (p' p : Momentum) (ε : ℝ) :
    shapeAmplitude (fun C g => IsDressedLoopInsertion C g) P A p' p ε = 0 := by
  classical
  funext μ
  ext i j
  simp only [shapeAmplitude, Graded.familyVertex, Matrix.of_apply, Graded.selectedPart,
    Pi.zero_apply, Matrix.zero_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n _ => mul_eq_zero_of_right _
    (Finset.sum_eq_zero fun κ _ => Finset.sum_eq_zero fun g hg => Finset.sum_eq_zero fun C hC =>
      mul_eq_zero_of_right _ ?_))
  obtain ⟨hi, hs⟩ := (Finset.mem_filter.mp hC).2
  obtain ⟨_, _, _, _, -, -, -, -, -, -, t₀, -, -⟩ := id hs
  have ht := hs.counterterm (Finset.mem_filter.mp hg).2 hi t₀
  have hamp (φ : Graded.Flavoring Fields κ) (k : Line C → Momentum) :
      Graded.contractionAmplitude { P with ε } (flavors P) A C φ g (fun _ => p) (fun _ => p' - p) k
        (fun _ => i) (fun _ => j) (fun _ => μ) = 0 := by
    unfold Graded.contractionAmplitude
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
      Finset.sum_eq_zero fun lor _ => mul_eq_zero_of_right _ (mul_eq_zero_of_left
        (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ t₀.1) ?_) _) _)
    simp only [dite_eq_right t₀.2, Subtype.coe_eta]
    rcases ht with ⟨hk, ht⟩ | ⟨hk, ht⟩
    · simp only [ht, h₁, h₂, hm, mul_zero]
      unfold Wick.vertexFactor
      split
      · exact absurd (by assumption) t₀.2
      · simp
      · simp
      · exact absurd (by assumption) hk
    · simp only [ht, h₃, mul_zero]
      unfold Wick.vertexFactor
      split
      · exact absurd (by assumption) t₀.2
      · exact absurd (hk.symm.trans (by assumption)) (by decide)
      · exact absurd (hk.symm.trans (by assumption)) (by decide)
      · simp
  simp only [Graded.contractionValue, Graded.regulatedAmplitude, hamp, mul_zero,
    Finset.sum_const_zero, TwoLoop.jointEnergyFirstIntegral, MeasureTheory.integral_zero]

/-- The amplitude with the label I(d), as a sum over the graphs with this label. -/
theorem raw_Id : raw (lookup roster) .Id = shapeAmplitude fun C g => lookup roster C g = .Id :=
  raw_eq (by decide) (by decide) fun _ _ _ _ => Iff.rfl

/-- The insertions at the share `σ` are the change of the sum of all graphs with the label I(d)
between the shares `0` and `σ`. -/
theorem dressedLoop_eq_raw_sub (P : Params) (D : Ct) (σ : (ℝ × ℝ × ℝ) × ℝ) (p' p : Momentum)
    (ε : ℝ) :
    shapeAmplitude (fun C g => IsDressedLoopInsertion C g) P (withPhotonShare D σ) p' p ε =
      raw (lookup roster) .Id P (withPhotonShare D σ) p' p ε -
        raw (lookup roster) .Id P (withPhotonShare D 0) p' p ε := by
  have split (A : Ct) : raw (lookup roster) .Id P A p' p ε =
      shapeAmplitude (fun C g => IsDressedLoopInsertion C g) P A p' p ε +
        shapeAmplitude (fun C g => lookup roster C g = .Id ∧ ¬ Raised g) P A p' p ε := by
    rw [raw_Id, shapeAmplitude_split _ (fun _ g => Raised g)]
    refine congrArg (· + _) ?_
    exact congrFun (congrFun (congrFun (congrFun (congrFun (shapeAmplitude_congr
      fun C g hg hi => lookup_eq_Id_iff hg hi) P) A) p') p) ε
  have hrest := congrFun (congrFun (congrFun (shapeAmplitude_low
    (S := fun C g => lookup roster C g = .Id ∧ ¬ Raised g) (fun _ _ _ _ hs => hs.2)
    (Numerical.Level.below_trans (withPhotonShare_agree D σ)
      (Numerical.Level.below_symm (withPhotonShare_agree D 0))) P) p') p) ε
  rw [split (withPhotonShare D σ), split (withPhotonShare D 0), hrest,
    shapeAmplitude_dressedLoop_zero (A := withPhotonShare D 0)
      (fun _ => by simp [withPhotonShare, Graded.Counterterms.withLevel])
      (fun _ => by simp [withPhotonShare, Graded.Counterterms.withLevel])
      (fun _ => by simp [withPhotonShare, Graded.Counterterms.withLevel])
      (by simp [withPhotonShare, Graded.Counterterms.withLevel])]
  abel

/-- **Group I(c) with its six insertions at the share `σ`** is group I(c) at `D`,
plus the insertions at the share. -/
theorem family_isSetIc_or_insertion (P : Params) (D : Ct) (σ : (ℝ × ℝ × ℝ) × ℝ)
    (p' p : Momentum) (ε : ℝ) :
    shapeAmplitude (fun C g => IsSetIc C g ∨ IsDressedLoopInsertion C g) P (withPhotonShare D σ)
        p' p ε =
      shapeAmplitude (fun C g => IsSetIc C g) P D p' p ε +
        shapeAmplitude (fun C g => IsDressedLoopInsertion C g) P (withPhotonShare D σ) p' p ε := by
  rw [← congrFun (congrFun (congrFun (shapeAmplitude_low (S := fun C g => IsSetIc C g)
      (fun C g hg hi hs => fun ⟨t, ht⟩ => by
        rw [(hs.counterterm hg hi t).2] at ht
        exact absurd ht (by decide))
      (withPhotonShare_agree D σ) P) p') p) ε,
    shapeAmplitude_split _ (fun C g => IsSetIc C g)]
  refine congrArg₂ _ ?_ ?_
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (shapeAmplitude_congr
      fun C g _ _ => ⟨fun h => h.2, fun h => ⟨.inl h, h⟩⟩) P) _) p') p) ε
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (shapeAmplitude_congr
      fun C g _ _ => ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun hs =>
        not_isSetIc_and_isDressedLoopInsertion ⟨hs, h⟩⟩⟩) P) _) p') p) ε

end QED.FourLoop

end
