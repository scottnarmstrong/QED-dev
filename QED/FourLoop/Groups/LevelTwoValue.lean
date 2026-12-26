/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Roster.DonorPlacement
import Mathlib.Tactic.Ring

/-!
# The five graphs are linear in the level-two electron counterterms

A graph with one counterterm vertex on the open line has an integrand that is linear in the
coefficients `(d₁, d₂, d_m)` of this vertex. The integral is linear too, because for `ε > 0` the
one-loop integrand of each of the five graphs is integrable for all coefficients.
-/

@[expose] public section

open Complex QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.ChainProof.SetCLink
open QED.TwoLoop.Enumeration (lineData)

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- The coefficients `(δ₁, δ₂, δ_m)` of the electron counterterms in `R`, replaced by `x`. -/
def withElectronCt (R : Params) (x : ℝ × ℝ × ℝ) : Params :=
  { R with δ₁ := x.1, δ₂ := x.2.1, δm := x.2.2 }

theorem vertexFactor_add (e δ₃ m : ℝ) (x y : ℝ × ℝ × ℝ) (α β : Wick.FermionVertex κ → Fin 4)
    (lor : Wick.PhotonSlot κ → Fin 4) (kψ : Wick.FermionVertex κ → Fin 4 → ℝ)
    (kA : Wick.PhotonSlot κ → Fin 4 → ℝ) {t : Fin N} (h : κ t ≠ .gauge) (h' : κ t ≠ .photonCt) :
    Wick.vertexFactor e (x + y).1 (x + y).2.1 (x + y).2.2 δ₃ m α β lor kψ kA t =
      Wick.vertexFactor e x.1 x.2.1 x.2.2 δ₃ m α β lor kψ kA t +
        Wick.vertexFactor e y.1 y.2.1 y.2.2 δ₃ m α β lor kψ kA t := by
  unfold Wick.vertexFactor
  split
  · exact absurd (by assumption) h
  · simp only [Prod.fst_add, ofReal_mul, ofReal_add]
    ring
  · simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, Matrix.smul_apply, ofReal_mul,
      ofReal_add, smul_eq_mul]
    ring
  · exact absurd (by assumption) h'

/-- The amplitude of a contraction with one counterterm vertex `t₀` on an electron line is additive
in the coefficients of this vertex. -/
theorem contractionAmplitude₂_add (R : Params) (x y : ℝ × ℝ × ℝ) (C : Contraction 1 1 κ)
    (φ : Flavoring κ) {t₀ : Fin N} (h : κ t₀ ≠ .gauge) (h' : κ t₀ ≠ .photonCt)
    (ho : ∀ t, t ≠ t₀ → κ t = .gauge) (pIn kIn : Fin 1 → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ)
    (αOut βIn μ : Fin 1 → Fin 4) :
    contractionAmplitude₂ (withElectronCt R (x + y)) C φ pIn kIn k αOut βIn μ =
      contractionAmplitude₂ (withElectronCt R x) C φ pIn kIn k αOut βIn μ +
        contractionAmplitude₂ (withElectronCt R y) C φ pIn kIn k αOut βIn μ := by
  classical
  have hm (z : ℝ × ℝ × ℝ) (i : Fin 3) : (withElectronCt R z).mass i = R.mass i := rfl
  have hε (z : ℝ × ℝ × ℝ) : (withElectronCt R z).ε = R.ε := rfl
  have hγ (z : ℝ × ℝ × ℝ) : (withElectronCt R z).mγ = R.mγ := rfl
  have hΛ (z : ℝ × ℝ × ℝ) : (withElectronCt R z).Λ = R.Λ := rfl
  unfold contractionAmplitude₂
  simp only [← Finset.sum_add_distrib, hm, hε, hγ, hΛ]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  rw [← mul_add, ← add_mul, ← add_mul]
  congr 3
  have split (z : ℝ × ℝ × ℝ) : ∏ t, Wick.vertexFactor (withElectronCt R z).e
      (withElectronCt R z).δ₁ (withElectronCt R z).δ₂ (withElectronCt R z).δm
      (withElectronCt R z).δ₃ (withElectronCt R z).m α β lor (psiMomentum₂ C pIn k)
      (photonMomentum₂ C kIn k) t =
      Wick.vertexFactor R.e z.1 z.2.1 z.2.2 R.δ₃ R.m α β lor (psiMomentum₂ C pIn k)
        (photonMomentum₂ C kIn k) t₀ *
      ∏ t ∈ Finset.univ.erase t₀, Wick.vertexFactor R.e 0 0 0 R.δ₃ R.m α β lor
        (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k) t := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun t ht => ?_)
    have hg := ho t (Finset.ne_of_mem_erase ht)
    rw [WickModel.vertexFactor_of_gauge (h := hg), WickModel.vertexFactor_of_gauge (h := hg)]
    rfl
  rw [split, split, split, vertexFactor_add _ _ _ _ _ _ _ _ _ _ h h', add_mul]

/-- The three coefficients of the level-`2` electron counterterms of the open line. -/
def levelTwo (D : Ct) : ℝ × ℝ × ℝ :=
  (D.d₁ (.inl 0) 2, D.d₂ (.inl 0) 2, D.dm (.inl 0) 2)

/-- The value of a one-loop graph with one counterterm vertex of level `2` on the open line is
additive in the level-`2` coefficients, for `ε > 0`. -/
theorem contractionValue_add (P : Params) (hε : 0 < P.ε) {A B E : Ct}
    (h₀ : levelTwo A = levelTwo B + levelTwo E) (hB : B.d₃ 2 = A.d₃ 2) (hE : E.d₃ 2 = A.d₃ 2)
    (C : Contraction 1 1 κ) (hcyc : ∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0))
    (hL : loopCount C = 1) (hcrit : GradedProof.X0.OneCrit (lineData C) κ)
    {t₀ : Fin N} (h : κ t₀ ≠ .gauge) (h' : κ t₀ ≠ .photonCt)
    (ho : ∀ t, t ≠ t₀ → κ t = .gauge) (pOut pIn kIn : Fin 1 → Fin 4 → ℝ)
    (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.contractionValue P (flavors P) A C (fun _ => 2) pOut pIn kIn αOut βIn μ =
      Graded.contractionValue P (flavors P) B C (fun _ => 2) pOut pIn kIn αOut βIn μ +
        Graded.contractionValue P (flavors P) E C (fun _ => 2) pOut pIn kIn αOut βIn μ := by
  let R := ctParamsLevel P (flavors P) A 2
  let u : ℝ := P.e ^ (2 * (2 + 1))
  have hp (G : Ct) (hG : G.d₃ 2 = A.d₃ 2) :
      ctParamsLevel P (flavors P) G 2 = withElectronCt R (u • levelTwo G) := by
    unfold ctParamsLevel withElectronCt
    rw [hG]
    rfl
  have hint (G : Ct) := by
    obtain ⟨hd, hn⟩ := GradedProof.X0.oneCrit_bounds hcrit
    exact GradedProof.X0.jointEnergyFirstIntegrable_oneCt (ctParamsLevel P (flavors P) G 2) hε C
      (TwoLoop.Insertion.zeroFlavoring κ) _ (GradedProof.X0.extPart C pOut pIn kIn) hd hn pIn kIn
      αOut βIn μ (((2 * Real.pi) ^ (4 * 1) : ℝ) : ℂ)⁻¹
  unfold Graded.contractionValue
  rw [hL, ← TwoLoop.ClassLimit.jointEnergyFirstIntegral_add]
  · refine congrArg _ (funext fun ℓ => ?_)
    rw [regulatedAmplitude_eq_ctLevel P _ A C hcyc, regulatedAmplitude_eq_ctLevel P _ B C hcyc,
      regulatedAmplitude_eq_ctLevel P _ E C hcyc, hp A rfl, hp B hB, hp E hE, h₀, smul_add,
      contractionAmplitude₂_add R _ _ C _ h h' ho, mul_add]
  · simpa only [regulatedAmplitude_eq_ctLevel P _ B C hcyc,
      GradedProof.X0.lineMomentum₂_eq_oneMom] using hint B
  · simpa only [regulatedAmplitude_eq_ctLevel P _ E C hcyc,
      GradedProof.X0.lineMomentum₂_eq_oneMom] using hint E

/-- **The sum of the five graphs is additive in the level-`2` electron counterterms**, for
`ε > 0`. -/
theorem five_add (P : Params) (hε : 0 < P.ε) {A B E : Ct}
    (h₀ : levelTwo A = levelTwo B + levelTwo E) (hB : B.d₃ 2 = A.d₃ 2) (hE : E.d₃ 2 = A.d₃ 2)
    (p' p : Momentum) (μ i j : Fin 4) :
    Donor.five P A p' p μ i j = Donor.five P B p' p μ i j + Donor.five P E p' p μ i j := by
  obtain ⟨l0, l1, l2, l3, l4⟩ := loopCount_repS
  obtain ⟨c0, c1, c2, c3, c4⟩ := oneCrit_repS
  simp only [Donor.five, Donor.picked, Donor.charges, Donor.lines, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, OpenCatalogue.Routing.original]
  rw [contractionValue_add P hε h₀ hB hE repS4 cycle_repS4 l4 c4 (t₀ := 2) (by decide)
      (by decide) (by decide),
    contractionValue_add P hε h₀ hB hE repS3 cycle_repS3 l3 c3 (t₀ := 1) (by decide)
      (by decide) (by decide),
    contractionValue_add P hε h₀ hB hE repS2 cycle_repS2 l2 c2 (t₀ := 0) (by decide)
      (by decide) (by decide),
    contractionValue_add P hε h₀ hB hE repS1 cycle_repS1 l1 c1 (t₀ := 2) (by decide)
      (by decide) (by decide),
    contractionValue_add P hε h₀ hB hE repS0 cycle_repS0 l0 c0 (t₀ := 1) (by decide)
      (by decide) (by decide)]
  ring

end QED.FourLoop

end
