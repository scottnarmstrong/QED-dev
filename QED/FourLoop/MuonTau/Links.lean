module

public import QED.FourLoop.MuonTau.Flavours
public import QED.FourLoop.MuonTau.Projection
public import QED.FourLoop.MuonTau.Spectrum

/-! Independent analytical statements for the four selected families. Every
predicate quantifies over the full set of theories to which it applies. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace QED.FourLoop.MuonTau

open WickModel (Params Contraction)
open Lepton (HeavyLepton leptonFlavors)
open ChainProof (CovFamily IsMirrorRel)
open ChainProof.SetECtNumLink (LinkDiff)

variable {n : ℕ}

/-- Both shell equations, including the trees, must characterize the indicated
triple in each new theory. The unrestricted group I terms require no share. -/
def Family.shareLaw (G : Family) (P : Params) (H : Fin n → HeavyLepton) (D : Terms n) : Prop :=
  match G with
  | .Ia | .Ib => True
  | .IIa => ∀ s, Shares.IsTwoLoopVPShareOnShell P (leptonFlavors P H) D s ↔
      s = G.share P H
  | .IIc => ∀ s, Shares.IsVPChainTwoShareOnShell P (leptonFlavors P H) D s ↔
      s = G.share P H

/-- The two level-two identifications. -/
structure ShareLaws : Prop where
  twoLoop : ∀ {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n},
    Physical P H → Lower P H D → Family.IIa.shareLaw P H D
  chain : ∀ {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n},
    Physical P H → Lower P H D → Family.IIc.shareLaw P H D

/-- Properties of the prescription limit used by the transfer theorem. -/
structure Regular (G : Family) (P : Params) (H : Fin n → HeavyLepton) (D : Terms n) : Prop where
  covariance : CovFamily P.m (G.limit P H D)
  mirror : IsMirrorRel P.m (G.limit P H D)
  differentiable : LinkDiff P.m (G.vertex P H D)

/-- Every selected term at the given counterterms is a genuine integral. -/
def Family.convergent (G : Family) (P : Params) (H : Fin n → HeavyLepton) (D : Terms n) : Prop :=
  ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ},
    G.select C g → Graded.gradedOrder κ g = 9 → Genuine P H D C g

/-- Only fixed regulators occur in these regularity obligations. -/
def Prescription : Prop :=
  ∀ (G : Family) {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n},
    Physical P H → Lower P H D → G.convergent P H (G.terms P H D) →
      Regular G P H (G.terms P H D)

/-- Identify the actual complex derivative with a real scalar, one group at a time.
This equality also proves reality. -/
def Evaluation (G : Family) : Prop :=
  ∀ {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n},
    Physical P H → Lower P H D → G.convergent P H (G.terms P H D) →
    Regular G P H (G.terms P H D) →
      G.soft P H (G.terms P H D) = (G.fixed P H : ℂ)

/-- A joint window for both photons, after fixing all fermion regulators. -/
def PhotonLimit (G : Family) : Prop :=
  ∀ {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}, Fermions P H →
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ R : ℝ, ∀ a b : ℝ, 0 < a → a < δ → R < b →
      |G.fixed { P with mγ := a, Λ := b } H - G.dispersion P H| < ε

/-- Independent pairs in all blocks. Only the masses must exceed the threshold. -/
def Above (R : ℝ) (P : Params) (H : Fin n → HeavyLepton) : Prop :=
  R < P.M₁ ∧ R < P.M₂ ∧ (∀ i, R < (H i).M₁) ∧ ∀ i, R < (H i).M₂

/-- The integrated density error with all fermion regulators varied independently.
Integrability is required here for the regulated density. The physical density
is integrable by the electron comparison. -/
def FermionLimit (G : Family) : Prop :=
  ∀ {n : ℕ} (P₀ : Params) (mH : Fin n → ℝ), P₀.e ≠ 0 → 0 < P₀.m →
    (∀ i, P₀.m < mH i) → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
    ∀ (P : Params) (H : Fin n → HeavyLepton), P.e = P₀.e → P.m = P₀.m →
      (∀ i, (H i).m = mH i) → Fermions P H → Above R P H →
      IntervalIntegrable (G.pvDensity P H) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1,
        |G.pvDensity P H x - G.integrand (fun i => P₀.m / mH i) x|) < ε

/-- The four separate reductions. No group limit or interval bound is an input. -/
structure Reductions : Prop where
  Ia : Evaluation .Ia
  Ib : Evaluation .Ib
  IIa : Evaluation .IIa
  IIc : Evaluation .IIc

/-- The joint photon limits split by the type of outer vertex. -/
structure PhotonLimits : Prop where
  Ia : PhotonLimit .Ia
  Ib : PhotonLimit .Ib
  IIa : PhotonLimit .IIa
  IIc : PhotonLimit .IIc

/-- Analytical inputs with distinct fixed, photon and fermion stages. -/
structure Inputs : Prop where
  shares : ShareLaws
  regular : Prescription
  reductions : Reductions
  photons : PhotonLimits
  fermions : ∀ G, FermionLimit G

theorem Inputs.share {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
    (h : Inputs) (G : Family) (hp : Physical P H) (hd : Lower P H D) :
    G.shareLaw P H D := by
  cases G with
  | Ia | Ib => trivial
  | IIa => exact h.shares.twoLoop hp hd
  | IIc => exact h.shares.chain hp hd

theorem Reductions.eval (h : Reductions) (G : Family) : Evaluation G := by
  cases G with
  | Ia => exact h.Ia
  | Ib => exact h.Ib
  | IIa => exact h.IIa
  | IIc => exact h.IIc

theorem PhotonLimits.limit (h : PhotonLimits) (G : Family) : PhotonLimit G := by
  cases G with
  | Ia => exact h.Ia
  | Ib => exact h.Ib
  | IIa => exact h.IIa
  | IIc => exact h.IIc

/-- Fixed-regulator reduction to the real value with the correct share installed. -/
theorem Inputs.transfer {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
    (h : Inputs) (G : Family) (hp : Physical P H) (hd : Lower P H D) {η : ℝ} (hη : 0 < η) :
    G.test P H (G.terms P H D) (G.fixed P H) η := by
  have hc : G.convergent P H (G.terms P H D) := fun hs hg => Family.genuine hp hd hs hg
  have r := h.regular G hp hd hc
  rw [← h.reductions.eval G hp hd hc r]
  exact Family.transfer hp.he r.covariance r.mirror r.differentiable hη

end QED.FourLoop.MuonTau

end
