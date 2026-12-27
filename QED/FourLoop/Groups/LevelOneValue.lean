/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.FourLoop.Groups.LabelsB
public import QED.Frozen.ThreeLoop.JointEnergyFirstIntegrableSetC

/-!
# The 15 insertions are linear in the level-one electron counterterms

A graph with one counterterm vertex on the electron line has an integrand that is linear in the
coefficients `(d₁, d₂, d_m)` of this vertex. The integral is linear too, because for `ε > 0` and
Pauli–Villars conditions on the regulators the integrand is integrable: these are graphs of the
three-loop set (c) (`QED.ThreeLoop.jointEnergyFirstIntegrable_setC`), with a level-`1` counterterm
in place of one of level `0`.
-/

@[expose] public section

open Complex QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainProof.SetCLink QED.ChainProof.SetCPauli

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {P : Params}

/-- The level-`0` electron coefficients of `A` are the sums of those of `B` and `E`, for every
flavour, and the level-`0` photon coefficients are equal. -/
structure SplitZero (A B E : Ct) : Prop where
  d₁ : ∀ f, A.d₁ f 0 = B.d₁ f 0 + E.d₁ f 0
  d₂ : ∀ f, A.d₂ f 0 = B.d₂ f 0 + E.d₂ f 0
  dm : ∀ f, A.dm f 0 = B.dm f 0 + E.dm f 0
  left : B.d₃ 0 = A.d₃ 0
  right : E.d₃ 0 = A.d₃ 0

/-- The level-`0` electron coefficients are the same for a particle and its regulators. -/
def Shared (D : Ct) : Prop :=
  ∀ f, D.d₁ f 0 = D.d₁ (Graded.leptonRep f) 0 ∧ D.d₂ f 0 = D.d₂ (Graded.leptonRep f) 0 ∧
    D.dm f 0 = D.dm (Graded.leptonRep f) 0

/-- Additivity of the vertex factor of an electron counterterm. -/
theorem vertexFactor_split (e c m x₃ : ℝ) (x y z : ℝ × ℝ × ℝ) (h₁ : x.1 = y.1 + z.1)
    (h₂ : x.2.1 = y.2.1 + z.2.1) (hm : x.2.2 = y.2.2 + z.2.2)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ) {t : Fin N}
    (h : κ t ≠ .gauge) (h' : κ t ≠ .photonCt) :
    Wick.vertexFactor e (c * x.1) (c * x.2.1) (c * x.2.2) x₃ m α β lor kψ kA t =
      Wick.vertexFactor e (c * y.1) (c * y.2.1) (c * y.2.2) x₃ m α β lor kψ kA t +
        Wick.vertexFactor e (c * z.1) (c * z.2.1) (c * z.2.2) x₃ m α β lor kψ kA t := by
  rw [h₁, h₂, hm]
  unfold Wick.vertexFactor
  split
  · exact absurd (by assumption) h
  · push_cast
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · exact absurd (by assumption) h'

/-- The amplitude of a contraction with one electron counterterm vertex `t₀`, all levels `0`, is
additive in the coefficients. -/
theorem regulatedAmplitude_split {A B E : Ct} (hs : SplitZero A B E) (C : Contraction 1 1 κ)
    {t₀ : Fin N} (h : κ t₀ ≠ .gauge) (h' : κ t₀ ≠ .photonCt)
    (ho : ∀ t, t ≠ t₀ → κ t = .gauge ∨ κ t = .photonCt) (pIn kIn : Fin 1 → Fin 4 → ℝ)
    (k : Line C → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.regulatedAmplitude P (flavors P) A C 0 pIn kIn k αOut βIn μ =
      Graded.regulatedAmplitude P (flavors P) B C 0 pIn kIn k αOut βIn μ +
        Graded.regulatedAmplitude P (flavors P) E C 0 pIn kIn k αOut βIn μ := by
  classical
  unfold Graded.regulatedAmplitude
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← mul_add]
  refine congrArg (_ * ·) ?_
  unfold Graded.contractionAmplitude
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  rw [← mul_add, ← add_mul, ← add_mul]
  congr 3
  simp only [Pi.zero_apply, dite_eq_ite, ite_self]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
  have rest (X : Ct) (hX : X.d₃ 0 = A.d₃ 0) :
      (∏ t ∈ Finset.univ.erase t₀, Wick.vertexFactor P.e
        (P.e ^ (2 * (0 + 1)) * X.d₁ (if h : κ t = .photonCt then (flavors P).openLine
          else φ ⟨t, h⟩) 0)
        (P.e ^ (2 * (0 + 1)) * X.d₂ (if h : κ t = .photonCt then (flavors P).openLine
          else φ ⟨t, h⟩) 0)
        (P.e ^ (2 * (0 + 1)) * X.dm (if h : κ t = .photonCt then (flavors P).openLine
          else φ ⟨t, h⟩) 0)
        (P.e ^ (2 * (0 + 1)) * X.d₃ 0)
        ((flavors P).mass (if h : κ t = .photonCt then (flavors P).openLine else φ ⟨t, h⟩))
        α β lor (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k) t) =
      ∏ t ∈ Finset.univ.erase t₀, Wick.vertexFactor P.e
        (P.e ^ (2 * (0 + 1)) * A.d₁ (if h : κ t = .photonCt then (flavors P).openLine
          else φ ⟨t, h⟩) 0)
        (P.e ^ (2 * (0 + 1)) * A.d₂ (if h : κ t = .photonCt then (flavors P).openLine
          else φ ⟨t, h⟩) 0)
        (P.e ^ (2 * (0 + 1)) * A.dm (if h : κ t = .photonCt then (flavors P).openLine
          else φ ⟨t, h⟩) 0)
        (P.e ^ (2 * (0 + 1)) * A.d₃ 0)
        ((flavors P).mass (if h : κ t = .photonCt then (flavors P).openLine else φ ⟨t, h⟩))
        α β lor (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k) t := by
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [hX]
    unfold Wick.vertexFactor
    rcases ho t (Finset.ne_of_mem_erase ht) with hg | hg <;>
      (split <;> first | rfl | (rename_i he; rw [hg] at he; cases he))
  rw [rest B hs.left, rest E hs.right, ← add_mul, hs.left, hs.right]
  refine congrArg (· * _) ?_
  exact vertexFactor_split P.e _ _ _ (A.d₁ _ 0, A.d₂ _ 0, A.dm _ 0) (B.d₁ _ 0, B.d₂ _ 0, B.dm _ 0)
    (E.d₁ _ 0, E.d₂ _ 0, E.dm _ 0) (hs.d₁ _) (hs.d₂ _) (hs.dm _) α β lor _ _ h h'

/-- The value of a graph of the three-loop set (c) with one electron counterterm vertex, all levels
`0`, is additive in the electron coefficients. -/
theorem clsVal_split (hp : Regulated P) (hε : 0 < P.ε) {A B E : Ct} (hs : SplitZero A B E)
    (hB : Shared B) (hE : Shared E) (C : Contraction 1 1 κ) (hi : IsOnePI C)
    (hC : ThreeLoop.IsSetC C 0) (hg : Graded.gradedOrder κ 0 = 7)
    {t₀ : Fin N} (h : κ t₀ ≠ .gauge) (h' : κ t₀ ≠ .photonCt)
    (ho : ∀ t, t ≠ t₀ → κ t = .gauge ∨ κ t = .photonCt) (p' p : Momentum) (μ : Fin 4) :
    clsVal P (flavors P) A C 0 p' p μ =
      clsVal P (flavors P) B C 0 p' p μ + clsVal P (flavors P) E C 0 p' p μ := by
  have hb₁ := QED.GradedProof.RPi4.leptonFlavors_blockPV₁ P
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hp.ha (fun ℓ => ℓ.elim0)
  have hb₂ := QED.GradedProof.RPi4.leptonFlavors_blockPV₂ P
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hp.hb (fun ℓ => ℓ.elim0)
  have hint (X : Ct) (hX : Shared X) (α β : Fin 4) :=
    ThreeLoop.jointEnergyFirstIntegrable_setC P (flavors P) X Graded.leptonRep hε
      QED.GradedProof.RPi4.leptonRep_idem hb₁ hb₂ hX 0 hg C hi hC (fun _ => p') (fun _ => p)
      (fun _ => p' - p) (add_sub_cancel p p').symm (fun _ => α) (fun _ => β) (fun _ => μ)
  ext α β
  simp only [clsVal, Matrix.add_apply, Matrix.of_apply, Graded.contractionValue,
    regulatedAmplitude_split hs C h h' ho, mul_add]
  exact TwoLoop.ClassLimit.jointEnergyFirstIntegral_add (hint B hB α β) (hint E hE α β)

/-- **The sum of the 15 insertions is additive in the electron coefficients.** -/
theorem atPoint_split (hp : Regulated P) (hε : 0 < P.ε) {A B E : Ct} (hs : SplitZero A B E)
    (hB : Shared B) (hE : Shared E) (p' p : Momentum) :
    Spectator.atPoint P A p' p = Spectator.atPoint P B p' p + Spectator.atPoint P E p' p := by
  have hcb (μ : Fin 4) (k : Fin 5) : cbVal P (flavors P) A p' p μ k =
      cbVal P (flavors P) B p' p μ k + cbVal P (flavors P) E p' p μ k := by
    fin_cases k
    · exact clsVal_split hp hε hs hB hE repCB0 isOnePI_repCB0 isSetC_repCB0 gradedOrder_kCB0
        (t₀ := 1) (by decide) (by decide) (by decide) p' p μ
    · exact clsVal_split hp hε hs hB hE repCB1 isOnePI_repCB1 isSetC_repCB1 gradedOrder_kCB1
        (t₀ := 2) (by decide) (by decide) (by decide) p' p μ
    · exact clsVal_split hp hε hs hB hE repCB2 isOnePI_repCB2 isSetC_repCB2 gradedOrder_kCB2
        (t₀ := 0) (by decide) (by decide) (by decide) p' p μ
    · exact clsVal_split hp hε hs hB hE repCB3 isOnePI_repCB3 isSetC_repCB3 gradedOrder_kCB3
        (t₀ := 1) (by decide) (by decide) (by decide) p' p μ
    · exact clsVal_split hp hε hs hB hE repCB4 isOnePI_repCB4 isSetC_repCB4 gradedOrder_kCB4
        (t₀ := 2) (by decide) (by decide) (by decide) p' p μ
  have hcd (μ : Fin 4) (s : Fin 2) (k : Fin 5) : cdVal P (flavors P) A p' p μ s k =
      cdVal P (flavors P) B p' p μ s k + cdVal P (flavors P) E p' p μ s k := by
    fin_cases k
    · exact clsVal_split hp hε hs hB hE (repCD0 s) (isOnePI_repCD0 s) (isSetC_repCD0 s)
        gradedOrder_kCD0 (t₀ := 1) (by decide) (by decide) (by decide) p' p μ
    · exact clsVal_split hp hε hs hB hE (repCD1 s) (isOnePI_repCD1 s) (isSetC_repCD1 s)
        gradedOrder_kCD1 (t₀ := 2) (by decide) (by decide) (by decide) p' p μ
    · exact clsVal_split hp hε hs hB hE (repCD2 s) (isOnePI_repCD2 s) (isSetC_repCD2 s)
        gradedOrder_kCD2 (t₀ := 0) (by decide) (by decide) (by decide) p' p μ
    · exact clsVal_split hp hε hs hB hE (repCD3 s) (isOnePI_repCD3 s) (isSetC_repCD3 s)
        gradedOrder_kCD3 (t₀ := 1) (by decide) (by decide) (by decide) p' p μ
    · exact clsVal_split hp hε hs hB hE (repCD4 s) (isOnePI_repCD4 s) (isSetC_repCD4 s)
        gradedOrder_kCD4 (t₀ := 2) (by decide) (by decide) (by decide) p' p μ
  funext μ
  simp only [Spectator.atPoint, Pi.add_apply, ← smul_add, ← Finset.sum_add_distrib, hcb, hcd]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [Finset.sum_add_distrib]
  abel

end QED.FourLoop

end
