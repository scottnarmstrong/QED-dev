/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.SingleLoop
public import QED.FourLoop.PowerCounting.BendPhoton

/-!
# Vacuum-polarization graphs near the light cone, for any family of leptons

For a photon momentum `p` with `-r² < p·p`, where `r` is the smallest mass of the theory
(`lightRadius`), every irreducible graph with two external photons is integrable at `ε > 0` and has
a limit as `ε → 0⁺` (`photon_passage`).
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.Graded QED.PowerCounting
open QED.TwoLoop
open QED.Minkowski (dot)
open QED.PowerCounting.Network

namespace QED.LeptonFamilies

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} [Fintype F] [DecidableEq F]
variable {P : Params} {Φ : Lepton.Flavors F} {rep : F → F} {D : Counterterms F}
  {g : Grading κ}

/-- A feasible flow of the external momenta gives an admissible shift of the energies. -/
theorem Admissible.clear_of_feasible (hA : Admissible P Φ rep) {po pi : Fin nf → Vec}
    {q : Fin na → Vec} {u : Space} {w : Line C → ℝ} (h : Feasible P po pi q C u w)
    (hc : External C) (hm : ∑ i, po i = ∑ i, pi i + ∑ i, q i) :
    ∃ θ, LineClear P Φ po pi q C θ := by
  obtain ⟨s, hs⟩ := translate po pi q hc hm h.balanced
  refine ⟨shear s u, line_clear ⟨shear_cont s u, fun i => ?_⟩⟩
  obtain ⟨δ, hδ⟩ := give_gap (hA.threshold_pos i) (h.margin i) (hs i)
  exact ⟨threshold P i, δ, hδ, fun _ hM => hA.threshold_le hM⟩

theorem Admissible.lightRadius_pos (hA : Admissible P Φ rep) : 0 < lightRadius P :=
  lt_min hA.electron_pos (lt_min hA.photon_pos hA.cutoff_pos)

/-- Near the light cone the photon momentum can be routed without meeting a threshold. -/
theorem Admissible.photon_clear (hA : Admissible P Φ rep) {A : Contraction 0 2 κ}
    (hc : IsOnePI A) {p : Vec} (h : -(lightRadius P) ^ 2 < dot p p) :
    ∃ θ, LineClear P Φ ![] ![] ![p, -p] A θ := by
  have ha := sq_pos_of_pos hA.lightRadius_pos
  obtain ⟨a, he⟩ := photon_slot hc.1 0
  obtain ⟨b, hb⟩ := photon_slot hc.1 1
  obtain ⟨f, hf⟩ := path (hc.2.1 a.1 b.1)
  have hw : Feasible P ![] ![] ![p, -p] A (adapted ((lightRadius P) ^ 2) p)
      (residual (adapted ((lightRadius P) ^ 2) p) p • f) := by
    refine ⟨photon_supply he hb hf p _, fun i => ?_⟩
    have ht : f i ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf.2.2 i) 2
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) ht).trans_lt ((virtual_slack ha h).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.lightRadius_pos.le (radius_le P i) _)
        (adapted_future ha h).le))
  exact hA.clear_of_feasible hw (.of_one hc (by decide)) (by simp [Fin.sum_univ_two])

/-- The counterterms of the levels below `l` agree within each block. -/
def BlockedBelow (D : Counterterms F) (rep : F → F) (l : ℕ) : Prop :=
  ∀ f k, k < l → D.d₁ f k = D.d₁ (rep f) k ∧ D.d₂ f k = D.d₂ (rep f) k ∧
    D.dm f k = D.dm (rep f) k

theorem level_lt {l : ℕ} (hg : gradedOrder κ g < 2 * (l + 1)) {t : Fin N}
    (h : κ t ≠ .gauge) : level g t < l := by
  have h₁ : (κ t).order ≤ ∑ t, (κ t).order :=
    Finset.single_le_sum (f := fun t => (κ t).order) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  have h₂ : 2 * g ⟨t, h⟩ ≤ ∑ t : CtVertex κ, 2 * g t :=
    Finset.single_le_sum (f := fun t : CtVertex κ => 2 * g t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  have h₃ : 2 ≤ (κ t).order := by
    cases hk : κ t <;> simp_all [Wick.VertexKind.order]
  have h₄ : level g t = g ⟨t, h⟩ := by simp [level, h]
  unfold gradedOrder at hg
  omega

omit [Fintype F] [DecidableEq F] in
theorem BlockedBelow.blocked {l : ℕ} (hD : BlockedBelow D rep l)
    (hg : gradedOrder κ g < 2 * (l + 1)) : Blocked Φ D g rep C :=
  fun _ _ _ ht => hD _ _ (level_lt hg ht)

omit [Fintype F] [DecidableEq F] in
/-- Clearing the level `l` leaves one more level that agrees within the blocks. -/
theorem BlockedBelow.cleared {l : ℕ} (hD : BlockedBelow D rep l) :
    BlockedBelow (QED.Numerical.Level.cleared D l) rep (l + 1) := by
  intro f k hk
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | h
  · simp [QED.Numerical.Level.cleared, QED.Numerical.Level.replaceAt, Counterterms.withLevel]
  · have := hD f k h
    simpa [QED.Numerical.Level.cleared, QED.Numerical.Level.replaceAt, Counterterms.withLevel,
      h.ne] using this

/-- **Vacuum-polarization graphs near the light cone.** -/
theorem photon_passage (hA : Admissible P Φ rep) {A : Contraction 0 2 κ} (hc : IsOnePI A)
    (hb : Blocked Φ D g rep A) {p : Vec} (h : -(lightRadius P) ^ 2 < dot p p) (μ ν : Fin 4) :
    ∃ G : Family (n A), Passage (L := n A) (fun ε =>
      OrderNine.VertexReduction.density {P with ε} Φ D A g ![] ![] ![p, -p] ![] ![] ![μ, ν]) G := by
  obtain ⟨θ, hθ⟩ := hA.photon_clear hc h
  exact ⟨_, full_passage P ![] ![] ![p, -p] ![] ![] ![μ, ν] hA.toBlocks hb
    (.of_one hc (by decide)) hθ⟩

end

end QED.LeptonFamilies

end
