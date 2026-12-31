module

public import QED.FourLoop.MuonTau.Regulators
public import QED.ChainProof.SetAPauliLinkGen
public import QED.ChainProof.SetECtNumLinkLimit
import Mathlib.Tactic.NormNum

/-! From the derivative at rest to every positive-energy pair of small transfer. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open ChainProof (CovFamily IsPairQ IsMirrorRel)
open ChainProof.SetECtNumLink (linkProj LinkDiff tendsto_pauliAtCanonical_linkProj)

variable {n : ℕ}

/-- The actual order-nine prescription limit, with the supplied counterterms. -/
def Family.limit (G : Family) (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (p' p : Momentum) (V : Vertex) : Prop :=
  Graded.IsFamilyVertexLimit P (leptonFlavors P H) D G.select 9 p' p V

/-- The entrywise right limit. Its use on shell requires existence. -/
def Family.vertex (G : Family) (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (p' p : Momentum) : Vertex :=
  fun μ => Matrix.of fun i j => limUnder (𝓝[>] (0 : ℝ)) fun ε =>
    Graded.familyVertex { P with ε } (leptonFlavors P H) D G.select 9 p' p μ i j

/-- The soft projection in units of the fourth power of α/π. -/
def Family.soft (G : Family) (P : Params) (H : Fin n → HeavyLepton) (D : Terms n) : ℂ :=
  256 * (Real.pi : ℂ) ^ 8 / (P.e : ℂ) ^ 8 *
    ((P.e : ℂ)⁻¹ * linkProj P.m (G.vertex P H D))

/-- The transfer window of the approved predicate with its centre still complex. -/
def Family.test (G : Family) (P : Params) (H : Fin n → HeavyLepton) (D : Terms n)
    (a : ℂ) (η : ℝ) : Prop :=
  ∃ q₀ > 0, ∀ p' p : Momentum, Minkowski.dot p' p' = -P.m ^ 2 →
    Minkowski.dot p p = -P.m ^ 2 → 0 < p' 0 → 0 < p 0 →
    0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
    (∃ V, G.limit P H D p' p V) ∧ ∀ V, G.limit P H D p' p V →
      (∃ F, OneLoop.IsFormFactorPair P.e P.m p' p V F) ∧
      ∀ F, OneLoop.IsFormFactorPair P.e P.m p' p V F →
        ‖256 * (Real.pi : ℂ) ^ 8 * F.2 / (P.e : ℂ) ^ 8 - a‖ < η

variable {G : Family} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

theorem Family.vertex_eq {p' p : Momentum} {V : Vertex} (h : G.limit P H D p' p V) :
    G.vertex P H D p' p = V := by
  ext μ i j
  exact (h μ i j).limUnder_eq

/-- Covariance supplies a limit at every admissible pair. Mirror symmetry supplies
form factors. Differentiability supplies their common small-transfer bound. -/
theorem Family.transfer (he : P.e ≠ 0)
    (hc : CovFamily P.m (G.limit P H D)) (hr : IsMirrorRel P.m (G.limit P H D))
    (hd : LinkDiff P.m (G.vertex P H D)) {η : ℝ} (hη : 0 < η) :
    G.test P H D (G.soft P H D) η := by
  have hv (p' p) (hp : IsPairQ P.m p' p) : G.limit P H D p' p (G.vertex P H D p' p) := by
    obtain ⟨V, hV⟩ := hc.exists' p' p hp
    rwa [Family.vertex_eq hV]
  have ht := tendsto_pauliAtCanonical_linkProj (e := P.e) hc hd
    (.of_forall fun x => hv x.1 x.2)
  let c := 256 * (Real.pi : ℂ) ^ 8 / (P.e : ℂ) ^ 8
  have hc₀ : 0 < ‖c‖ := norm_pos_iff.mpr (div_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr he)))
  obtain ⟨q, hq, hu⟩ := hc.uniform_of_tendsto P.e ht (η / ‖c‖) (div_pos hη hc₀)
  refine ⟨q, hq, fun p' p ha hb h₁ h₂ h₃ h₄ => ?_⟩
  have hp : IsPairQ P.m p' p := ⟨ha, hb, h₁, h₂, h₃⟩
  refine ⟨hc.exists' p' p hp, fun V hV => ⟨?_, fun F hF => ?_⟩⟩
  · exact (OneLoop.existsUnique_isFormFactorPair_of_mirror he hc.pos.ne' ha hb h₃
      (hc.isLittleGroupCovariant hp hV) (hc.isMirrorSymmetric_of_mirrorRel hr hp hV)).exists
  · have hF₂ : F.2 = OneLoop.formFactorProj₂ P.e P.m p' p V := by
      rw [OneLoop.eq_formFactorProj_of_isFormFactorPair he hc.pos.ne' ha hb h₃ hF]
    have h := hu p' p hp h₄ V hV
    rw [← div_mul_eq_mul_div, Family.soft, ← mul_sub, norm_mul, hF₂, mul_comm]
    exact (lt_div_iff₀ hc₀).mp h

theorem Family.test_move {a b : ℂ} {δ ε : ℝ} (h : G.test P H D a δ) (hab : ‖a - b‖ < ε) :
    G.test P H D b (δ + ε) := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, fun p' p ha hb e f t u => ?_⟩
  obtain ⟨ex, all⟩ := h p' p ha hb e f t u
  exact ⟨ex, fun V hV => ⟨(all V hV).1, fun F hF =>
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      (add_lt_add ((all V hV).2 F hF) hab)⟩⟩

end QED.FourLoop.MuonTau

end

end
