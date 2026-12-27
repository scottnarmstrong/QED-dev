/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.FourLoop.Groups.LevelOneValue

/-!
# Two forms of the subtraction for group II(b)

Form 1: the sum of the group and of the 15 insertions, where the level-`1` electron counterterm is a
given triple `s = (d₁, d₂, d_m)`.

Form 2: the group, plus what the sum of all graphs with the label III loses when `s` is subtracted
from the level-`1` electron counterterms: its value at `D` minus its value at the shifted
counterterms.

The two are equal for every triple `s` and all momenta, if `ε > 0`, the regulators are admissible
and the counterterms are renormalized on shell through order `e⁴` (`family_isSetIIb_or_levelOne`).
The reasons:
* the graphs of group II(b) have no electron counterterm at all, and their photon counterterms have
  level `0`, so they do not read the replaced level;
* a graph of group III with an electron counterterm of level `1` is one of the 15 insertions. It
  has no other electron counterterm, and its value is linear in the coefficients.
-/

@[expose] public section

open Complex QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot.Marked.Coil.Panel

namespace QED.FourLoop

variable {P : Params} {D : Ct}

/-- `D` with the level-`1` electron counterterms of every flavour replaced by `s`. -/
abbrev atOne (D : Ct) (s : ℝ × ℝ × ℝ) : Ct := D.withLevel 1 (fun _ => s) (D.d₃ 1)

theorem only_atOne (D : Ct) (s r : ℝ × ℝ × ℝ) : Spectator.Only (atOne D s) (atOne D r) :=
  ⟨rfl, fun f n hn => by simp [Graded.Counterterms.withLevel, hn]⟩

theorem atOne_only (D : Ct) (s : ℝ × ℝ × ℝ) : Spectator.Only (atOne D s) D := by
  refine ⟨?_, fun f n hn => by simp [Graded.Counterterms.withLevel, hn]⟩
  funext n
  by_cases hn : n = 1 <;> simp [Graded.Counterterms.withLevel, hn]

/-- A sum of graphs without electron counterterms of level `1` does not read this level. -/
theorem shapeAmplitude_untouched {S : Selection}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → IsOnePI C → S C g → ¬ Touched g)
    {A B : Ct} (ho : Spectator.Only A B) (P : Params) :
    shapeAmplitude S P A = shapeAmplitude S P B := by
  classical
  funext p' p ε μ
  ext i j
  simp only [shapeAmplitude, Graded.familyVertex, Matrix.of_apply, Graded.selectedPart]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun C hC => ?_))
  have hC := (Finset.mem_filter.mp hC).2
  exact Spectator.equal ho { P with ε } p' p μ i j ⟨κ, C, g⟩
    (decide_eq_false (h C g (Finset.mem_filter.mp hg).2 hC.1 hC.2))

/-- With vanishing coefficients at level `1` the insertions are zero. -/
theorem shapeAmplitude_insertion_zero {A : Ct} (h₁ : ∀ f, A.d₁ f 1 = 0)
    (h₂ : ∀ f, A.d₂ f 1 = 0) (hm : ∀ f, A.dm f 1 = 0) (P : Params) (p' p : Momentum) (ε : ℝ) :
    shapeAmplitude (fun C g => IsLevelOneVPInsertion C g) P A p' p ε = 0 := by
  classical
  funext μ
  ext i j
  simp only [shapeAmplitude, Graded.familyVertex, Matrix.of_apply, Graded.selectedPart,
    Pi.zero_apply, Matrix.zero_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n _ => mul_eq_zero_of_right _
    (Finset.sum_eq_zero fun κ _ => Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun C hC =>
      mul_eq_zero_of_right _ ?_))
  obtain ⟨-, -, t₀, ho, ht, -⟩ := (Finset.mem_filter.mp hC).2
  have hp : κ t₀.1 ≠ .photonCt := by
    obtain ⟨v, hv, -⟩ := ho
    exact hv ▸ v.2
  have hamp (φ : Graded.Flavoring Fields κ) (k : Line C → Momentum) :
      Graded.contractionAmplitude { P with ε } (flavors P) A C φ g (fun _ => p) (fun _ => p' - p) k
        (fun _ => i) (fun _ => j) (fun _ => μ) = 0 := by
    unfold Graded.contractionAmplitude
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
      Finset.sum_eq_zero fun lor _ => mul_eq_zero_of_right _ (mul_eq_zero_of_left
        (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ t₀.1) ?_) _) _)
    simp only [dite_eq_right t₀.2, Subtype.coe_eta, ht, h₁, h₂, hm, mul_zero]
    unfold Wick.vertexFactor
    split
    · exact absurd (by assumption) t₀.2
    · simp
    · simp
    · exact absurd (by assumption) hp
  simp only [Graded.contractionValue, Graded.regulatedAmplitude, hamp, mul_zero,
    Finset.sum_const_zero, TwoLoop.jointEnergyFirstIntegral, MeasureTheory.integral_zero]

/-- The amplitude with the label III, as a sum over the graphs with this label. -/
theorem raw_III : raw (lookup roster) .III =
    shapeAmplitude fun C g => lookup roster C g = .III :=
  raw_eq (by decide) (by decide) fun _ _ _ _ => Iff.rfl

/-- The insertions at the triple `s` are the change of group III between `s` and `0`. -/
theorem insertion_eq_raw_sub (P : Params) (D : Ct) (s : ℝ × ℝ × ℝ) (p' p : Momentum) (ε : ℝ) :
    shapeAmplitude (fun C g => IsLevelOneVPInsertion C g) P (atOne D s) p' p ε =
      raw (lookup roster) .III P (atOne D s) p' p ε -
        raw (lookup roster) .III P (atOne D 0) p' p ε := by
  have split (A : Ct) : raw (lookup roster) .III P A p' p ε =
      shapeAmplitude (fun C g => IsLevelOneVPInsertion C g) P A p' p ε +
        shapeAmplitude (fun C g => lookup roster C g = .III ∧ ¬ Touched g) P A p' p ε := by
    rw [raw_III, shapeAmplitude_split _ (fun _ g => Touched g)]
    refine congrArg (· + _) ?_
    exact congrFun (congrFun (congrFun (congrFun (congrFun (shapeAmplitude_congr
      fun C g hg hi => lookup_eq_III_iff hg hi) P) A) p') p) ε
  have hrest := congrFun (congrFun (congrFun (shapeAmplitude_untouched
    (S := fun C g => lookup roster C g = .III ∧ ¬ Touched g)
    (fun _ _ _ _ hs => hs.2) (only_atOne D s 0) P) p') p) ε
  rw [split (atOne D s), split (atOne D 0), hrest,
    shapeAmplitude_insertion_zero (A := atOne D 0)
      (fun _ => by simp [Graded.Counterterms.withLevel])
      (fun _ => by simp [Graded.Counterterms.withLevel])
      (fun _ => by simp [Graded.Counterterms.withLevel])]
  abel

/-- **The 15 insertions at the triple `s` are what group III loses when `s` is subtracted from the
level-`1` electron counterterms**: its value at `D` minus its value at the shifted counterterms. -/
theorem insertion_eq_transfer (hp : Regulated P) (hd : lower P D) (s : ℝ × ℝ × ℝ)
    (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude (fun C g => IsLevelOneVPInsertion C g) P (atOne D s) p' p ε =
      raw (lookup roster) .III P D p' p ε -
        raw (lookup roster) .III P (Solitary.shift ⟨s.1, s.2.1, s.2.2⟩ D) p' p ε := by
  let P' : Params := { P with ε }
  have hp' : Regulated P' := ⟨hp.he, hp.hm, hp.hγ, hp.hΛ, hp.h₁, hp.h₂, hp.ha, hp.hb⟩
  have hu := (Solitary.compatible hd).shared
  have shared (X : Ct) (hX : ∀ f, X.d₁ f 1 = X.d₁ (Graded.leptonRep f) 1 ∧
      X.d₂ f 1 = X.d₂ (Graded.leptonRep f) 1 ∧ X.dm f 1 = X.dm (Graded.leptonRep f) 1) :
      Shared (Spectator.offset P X) := fun f => by
    obtain ⟨a, b, c⟩ := hX f
    simp only [Spectator.offset, a, b, c, and_self]
  have hD (f) : D.d₁ f 1 = D.d₁ (Graded.leptonRep f) 1 ∧ D.d₂ f 1 = D.d₂ (Graded.leptonRep f) 1 ∧
      D.dm f 1 = D.dm (Graded.leptonRep f) 1 := by
    rw [rep_eq]
    exact hu f 1 one_lt_two
  have hshift : Shared (Spectator.offset P (Solitary.shift ⟨s.1, s.2.1, s.2.2⟩ D)) := by
    refine shared _ fun f => ?_
    obtain ⟨a, b, c⟩ := hD f
    simp only [Solitary.shift, a, b, c, and_self]
  have hconst (r : ℝ × ℝ × ℝ) : Shared (Spectator.offset P (atOne D r)) :=
    shared _ fun f => by simp [Graded.Counterterms.withLevel]
  have hz := atPoint_split (P := P') hp' hε (A := Spectator.offset P (atOne D 0))
    (B := Spectator.offset P (atOne D 0)) (E := Spectator.offset P (atOne D 0))
    ⟨by simp [Spectator.offset, Graded.Counterterms.withLevel],
      by simp [Spectator.offset, Graded.Counterterms.withLevel],
      by simp [Spectator.offset, Graded.Counterterms.withLevel], rfl, rfl⟩
    (hconst 0) (hconst 0) p' p
  have hs := atPoint_split (P := P') hp' hε (A := Spectator.offset P D)
    (B := Spectator.offset P (Solitary.shift ⟨s.1, s.2.1, s.2.2⟩ D))
    (E := Spectator.offset P (atOne D s))
    ⟨fun f => by simp [Spectator.offset, Solitary.shift, Graded.Counterterms.withLevel]; ring,
      fun f => by simp [Spectator.offset, Solitary.shift, Graded.Counterterms.withLevel]; ring,
      fun f => by simp [Spectator.offset, Solitary.shift, Graded.Counterterms.withLevel]; ring,
      rfl, by simp [Spectator.offset, Graded.Counterterms.withLevel]⟩
    hshift (hconst s) p' p
  have h₁ := congrFun (congrFun (congrFun (Spectator.exact_sub (only_atOne D s 0) P) p') p) ε
  have h₂ := congrFun (congrFun (congrFun (Spectator.exact_sub
    (Solitary.only ⟨s.1, s.2.1, s.2.2⟩ D) P) p') p) ε
  rw [insertion_eq_raw_sub]
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  change Spectator.atPoint P' _ p' p - Spectator.atPoint P' _ p' p =
    Spectator.atPoint P' _ p' p - Spectator.atPoint P' _ p' p
  rw [hs, left_eq_add.mp hz]
  abel

/-- **Group II(b) with the 15 insertions at the triple `s`** is group II(b) plus what
group III loses when `s` is subtracted from the level-`1` electron counterterms (its value at `D`
minus its value at the shifted counterterms). -/
theorem family_isSetIIb_or_levelOne (hp : Regulated P) (hd : lower P D) (s : ℝ × ℝ × ℝ)
    (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    shapeAmplitude (fun C g => IsSetIIb C g ∨ IsLevelOneVPInsertion C g) P (atOne D s) p' p ε =
      shapeAmplitude (fun C g => IsSetIIb C g) P D p' p ε +
        (raw (lookup roster) .III P D p' p ε -
          raw (lookup roster) .III P (Solitary.shift ⟨s.1, s.2.1, s.2.2⟩ D) p' p ε) := by
  rw [← insertion_eq_transfer hp hd s p' p hε,
    ← congrFun (congrFun (congrFun (shapeAmplitude_untouched (S := fun C g => IsSetIIb C g)
      (fun C g hg hi hs => fun ⟨t, _, ht⟩ => ht (hs.counterterm hg hi t).1)
      (atOne_only D s) P) p') p) ε,
    shapeAmplitude_split _ (fun C g => IsSetIIb C g)]
  refine congrArg₂ _ ?_ ?_
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (shapeAmplitude_congr
      fun C g _ _ => ⟨fun h => h.2, fun h => ⟨.inl h, h⟩⟩) P) _) p') p) ε
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (shapeAmplitude_congr
      fun C g _ _ => ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun hs =>
        not_isSetIIb_and_isLevelOneVPInsertion ⟨hs, h⟩⟩⟩) P) _) p') p) ε

end QED.FourLoop

end
