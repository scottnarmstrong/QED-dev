/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleResult
public import QED.FourLoop.SetOne.TripleJoint
import QED.TwoLoop.CountertermScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The nonvacuous, unique on-shell coefficient of the three-insertion chain

For any nonzero charge and positive mass the admissible parameters are
cofinal, with a concrete choice of photon counterterm. At every requested
accuracy the assertion includes existence of both the matrix and the
form factors, and it bounds every possible witness.
-/

@[expose] public section

open QED.OrderNine QED.WickModel QED.ChainProof QED.ChainPilot.Words

namespace QED.ChainPilot.Eight

def Region (e m R δ L : ℝ) (P : Params) : Prop :=
  P.e = e ∧ P.m = m ∧ ChainAdmissible P ∧ R < P.M₁/P.m ∧ R < P.M₂/P.m ∧
    P.mγ/P.m < δ ∧ L < P.Λ/P.m

theorem cofinal {e m δ : ℝ} (he : e ≠ 0) (hm : 0 < m) (hδ : 0 < δ) (R L : ℝ) :
    ∃ P : Params, Region e m R δ L P := by
  obtain ⟨M,hM⟩ := exists_gt (max m (R*m))
  obtain ⟨g,hg,hg'⟩ := exists_between (lt_min (mul_pos hδ hm) (show 0 < 2*m by positivity))
  obtain ⟨B,hB⟩ := exists_gt (max (2*m) (L*m))
  rw [max_lt_iff] at hM hB
  rw [lt_min_iff] at hg'
  have h0 := hm.trans hM.1
  let a := (m^2-4*M^2)/(3*M^2)
  let b := (M^2-m^2)/(3*M^2)
  have ha : 1+a+b = 0 := by unfold a b; field_simp; ring
  have hb : m^2+a*M^2+b*(2*M)^2 = 0 := by unfold a b; field_simp; ring
  let T : Params := ⟨e,0,0,0,0,m,g,B,1,M,2*M,a,b⟩
  let P : Params := {T with δ₃ := vacuumPolarizationLoop T 0}
  have hM₂ : m < 2*M := by linarith
  have hon : IsPhotonOnShell P hm hM.1 hM₂ ha hb :=
    (TwoLoop.Scaling.isPhotonOnShell_iff P hm hM.1 hM₂ ha hb).mpr rfl
  have hB0 : 0 < B := hg.trans (hg'.2.trans hB.1)
  refine ⟨P,rfl,rfl,⟨hm,hg,hB0,hM.1,hM₂,ha,hb,he,hg'.2.trans hB.1,hg'.2,hon⟩,
    (lt_div_iff₀ hm).mpr hM.2, (lt_div_iff₀ hm).mpr ?_, (div_lt_iff₀ hm).mpr hg'.1,
    (lt_div_iff₀ hm).mpr hB.2⟩
  change R * m < 2 * M
  linarith

def Control (P : Params) (G : ℂ → Prop) : Prop :=
  ∃ Q > 0, ∀ p' p, shell P.m Q p' p →
    (∃ V, VPChain.IsVertexChainLimit 3 P (chainFlavors P) p' p V) ∧
    ∀ V, VPChain.IsVertexChainLimit 3 P (chainFlavors P) p' p V → test P p' p V G

def Coefficient (e m A : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∃ δ > 0, ∃ L : ℝ, ∀ P : Params, Region e m R δ L P →
    Control P (fun z => ‖z - (A:ℂ)‖ < η)

theorem coefficient (e m : ℝ) : Coefficient e m (moment 3) := by
  intro η hη
  obtain ⟨R,δ,hδ,L,h⟩ := conditional_moment table Spectral.Path.laws η hη
  refine ⟨R,δ,hδ,L,?_⟩
  rintro P ⟨_,_,hp,h₁,h₂,h₃,h₄⟩
  obtain ⟨Q,hQ,hp'⟩ := h P hp h₁ h₂ h₃ h₄
  refine ⟨Q,hQ,fun p' p hs => ?_⟩
  obtain ⟨V,F,hV,hF,hb⟩ := hp' p' p hs
  rw [scaled_three] at hb
  refine ⟨⟨V,hV⟩,fun W hW => ?_⟩
  rw [isVertexChainLimit_unique hW hV]
  refine ⟨⟨F,hF⟩,fun G hG => ?_⟩
  have proj := @OneLoop.eq_formFactorProj_of_isFormFactorPair P.e P.m hp.he hp.hm.ne'
    p' p hs.1 hs.2.1 hs.2.2.2.2.1 V
  rw [(proj hG).trans (proj hF).symm]
  exact hb

theorem common {P : Params} (hm : 0 < P.m) {G H : ℂ → Prop}
    (h : Control P G) (h' : Control P H) : ∃ z, G z ∧ H z := by
  obtain ⟨Q,hQ,hq⟩ := h
  obtain ⟨T,hT,ht⟩ := h'
  obtain ⟨v,w,hvw,hvw'⟩ := pair hm hQ hT
  obtain ⟨⟨V,hV⟩,h₁⟩ := hq v w hvw
  obtain ⟨⟨F,hF⟩,h₂⟩ := h₁ V hV
  exact ⟨_,h₂ F hF,((ht v w hvw').2 V hV).2 F hF⟩

theorem Coefficient.unique {e m A B : ℝ} (he : e ≠ 0) (hm : 0 < m)
    (h : Coefficient e m A) (k : Coefficient e m B) : A = B := by
  by_contra ne
  have hd := dist_pos.mpr ne
  let η := dist A B / 3
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R,δ,hδ,L,h⟩ := h η hη
  obtain ⟨R',δ',hδ',L',k⟩ := k η hη
  obtain ⟨P,heq,hmq,hp,ha,hb,hc,hl⟩ := cofinal he hm (lt_min hδ hδ') (max R R') (max L L')
  rw [max_lt_iff] at ha hb hl
  rw [lt_min_iff] at hc
  obtain ⟨z,h₁,h₂⟩ := common hp.hm (h P ⟨heq,hmq,hp,ha.1,hb.1,hc.1,hl.1⟩)
    (k P ⟨heq,hmq,hp,ha.2,hb.2,hc.2,hl.2⟩)
  have ht := dist_triangle (A:ℂ) z (B:ℂ)
  rw [dist_eq_norm (A:ℂ) (B:ℂ),← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm,
    dist_comm (A:ℂ),dist_eq_norm z _,dist_eq_norm z _] at ht
  dsimp [η] at h₁ h₂
  linarith

/-- The unique limit, its strict rational enclosure and the corresponding
graded block. Only the last conjunct refers to graded counterterms. -/
theorem certified_four_loop_class {e m : ℝ} (he : e ≠ 0) (hm : 0 < m) :
    (∃! A : ℝ, Coefficient e m A) ∧
    ∀ A : ℝ, Coefficient e m A →
      (0.0008768658588899899 < A ∧ A < 0.0008768658588899911) ∧ Block triple A := by
  refine ⟨⟨moment 3,coefficient e m,fun _ h => h.unique he hm (coefficient e m)⟩, fun A h => ?_⟩
  rw [h.unique he hm (coefficient e m)]
  exact ⟨eight_bounds,block_of_laws Spectral.Path.laws⟩

end QED.ChainPilot.Eight
end
