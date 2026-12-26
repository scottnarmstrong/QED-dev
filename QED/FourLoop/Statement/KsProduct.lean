/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsTensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A certified functional of the graded two-point functions

This statement does not assume existence of counterterms at the next level.
The order-nine vertex theorem needs an extra argument relating the remaining
Minkowski integral to the Euclidean Pauli functional.
-/

@[expose] public section
open QED.WickModel (Params)
namespace QED.OrderNine

theorem Cutoffs.witness {P : Params} (hm : 0 < P.m) {G : Params → Prop}
    (h : Cutoffs P G) : ∃ X, G X := by
  obtain ⟨R,hr⟩ := h
  obtain ⟨M,hM⟩ := exists_gt (max P.m R)
  rw [max_lt_iff] at hM
  have h0 := hm.trans hM.1
  let c := (P.m^2-4*M^2)/(3*M^2)
  let d := (M^2-P.m^2)/(3*M^2)
  have hc : 1+c+d = 0 := by unfold c d;field_simp;ring
  have hd : P.m^2+c*M^2+d*(2*M)^2 = 0 := by unfold c d;field_simp;ring
  obtain ⟨δ,hδ,L,hL⟩ := hr M (2*M) c d hM.1 (by linarith) hM.2 (by linarith) hc hd
  obtain ⟨m,hm0,hmd⟩ := exists_between hδ
  obtain ⟨B,hB⟩ := exists_gt (max 0 L)
  rw [max_lt_iff] at hB
  exact ⟨_,hL m B hm0 hB.1 hmd hB.2⟩

end QED.OrderNine
end

@[expose] public section
open Real Set Filter Topology MeasureTheory QED.Graded QED.Chain QED.Chain.ChainB
open QED.ChainProof.HCValue QED.ChainProof.SetAKS QED.ChainProof.SetANestedAt
open QED.ChainProof.SetAPauli QED.ChainProof.SetARegLim QED.ChainPilot
open QED.TwoLoop.UnitVPLink QED.TwoLoop.VPHalf QED.TwoLoop.VPUnit QED.OrderNine
open QED.WickModel (Params)
namespace QED.ChainPilot.KS
noncomputable section

def functional (X : Params) (H : ℝ → ℝ) (Q : ℝ) :=
  256 * π^8 / X.e^8 * (X.e^2 * outerAt X.m Q H)

def Outcome (G : ℝ → Prop) (X : Params) : Prop :=
  (∃ D, lower X D) ∧ ∀ D, lower X D →
    (∃! H, IsKernel X D H) ∧ ∀ H, IsKernel X D H →
      (∀ Q, 0 ≤ Q → IntegrableAt X.m Q H) ∧
      ∃ Q₀ > 0, ∀ Q, 0 < Q → Q < Q₀ → G (functional X H Q)

def Coefficient (P : Params) (A : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → Cutoffs P (Outcome fun z => |z-A| < η)

variable {P X : Params}

theorem Physical.integrable (h : Physical X) {Q : ℝ} (hQ : 0 ≤ Q) :
    IntegrableAt X.m Q (R X X) := by
  have hk : Measurable (fun z : ℝ × ℝ => vpK X.m Q z) := by
    unfold vpK QED.TwoLoop.VPUnitNested.kC
    fun_prop
  obtain ⟨C,hc⟩ := h.valid.bounded
  exact integrableAt_of_bound hQ (h.valid.meas.comp hk).aestronglyMeasurable hc

theorem physical (he : P.e ≠ 0) (hm : 0 < P.m) :
    Cutoffs P fun X => Physical X ∧ scalar X X = scalar P X := by
  refine ⟨P.m,?_⟩
  intro M N c d hM hN _ _ hc hd
  refine ⟨2*P.m,by positivity,2*P.m,?_⟩
  intro m L hg hL ht hu
  exact ⟨⟨⟨he,hm,hg,hL,hM,hN,hc,hd⟩,ht.trans hu,ht⟩,rfl⟩

theorem of_scalar (he : P.e ≠ 0) (hm : 0 < P.m) {G : ℝ → Prop}
    (h : Cutoffs P fun X => ∃ T > 0, ∀ Q, 0 < Q → Q < T → G (scalar P X Q)) :
    Cutoffs P (Outcome G) := by
  apply Cutoffs.zip (physical he hm) h
  rintro X _ _ ⟨hp,heq⟩ hh
  refine ⟨hp.toRegulated.lower_exists,fun D hd =>
    ⟨⟨_,hp.isKernel hd,fun _ hu => hu.unique (hp.isKernel hd)⟩,?_⟩⟩
  intro H hH
  rw [hH.unique (hp.isKernel hd)]
  refine ⟨fun _ hQ => hp.integrable hQ,?_⟩
  rw [← heq] at hh
  exact hh

theorem coefficient (he : P.e ≠ 0) (hm : 0 < P.m) : Coefficient P mixed :=
  fun _ hη => of_scalar he hm (scalar_limit he hm hη)

theorem Coefficient.unique {A B : ℝ} (hm : 0 < P.m) (h : Coefficient P A)
    (g : Coefficient P B) : A = B := by
  by_contra hne
  have hd := dist_pos.mpr hne
  let η := dist A B / 3
  have hη : 0 < η := by unfold η;positivity
  have hj : Cutoffs P fun X => Outcome (fun z => |z-A| < η) X ∧ Outcome (fun z => |z-B| < η) X :=
    (h _ hη).zip (g _ hη) fun _ _ _ ha hb => ⟨ha,hb⟩
  obtain ⟨X,⟨⟨D,hD⟩,ha⟩,_,hb⟩ := hj.witness hm
  obtain ⟨⟨H,hH,_⟩,hu⟩ := ha D hD
  obtain ⟨_,S,hS,hs⟩ := hu H hH
  obtain ⟨_,T,hT,ht⟩ := (hb D hD).2 H hH
  obtain ⟨Q,hQ,hqt⟩ := exists_between (lt_min hS hT)
  rw [lt_min_iff] at hqt
  have ha' := hs _ hQ hqt.1
  have hb' := ht _ hQ hqt.2
  dsimp only at ha' hb'
  rw [← Real.dist_eq,dist_comm] at ha'
  rw [← Real.dist_eq] at hb'
  dsimp [η] at ha' hb'
  linarith [dist_triangle A (functional X H Q) B]

theorem certified_product (he : P.e ≠ 0) (hm : 0 < P.m) :
    (∃! A : ℝ, Coefficient P A) ∧
    (∀ A, Coefficient P A → 0.01532528290201293 < A ∧ A < 0.01532528290201343) ∧
    Cutoffs P (Outcome fun z => 0.01532528290201292 < z ∧ z < 0.01532528290201344) := by
  have h := coefficient he hm
  exact ⟨⟨_,h,fun _ hu => hu.unique hm h⟩,fun _ hu => (hu.unique hm h).symm ▸ enclosure,
    of_scalar he hm (scalar_enclosure he hm)⟩

end
end QED.ChainPilot.KS
end
