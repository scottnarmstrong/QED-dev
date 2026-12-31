module

public import QED.FourLoop.MuonTau.Statement
import QED.Frozen.Lepton.ExistsHeavyLeptonRegulators
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QED.FourLoop.MuonTau

open QED.WickModel (Params)

/-- Intersect all regulator and transfer windows, using a common share in group II. -/
theorem unique_group {G : Family} {n : ℕ} {P₀ : Params} {mH : Fin n → ℝ}
    (hm : 0 < P₀.m) {A B : ℝ} (h : IsGroupLimit G P₀ mH A) (h' : IsGroupLimit G P₀ mH B) :
    A = B := by
  by_contra hn
  have hd : 0 < |A - B| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨r, e⟩ := h _ hd
  obtain ⟨r', e'⟩ := h' _ hd
  obtain ⟨a, b, c, d, a1, a2, a3, a4, a5, a6⟩ := Checks.pv_pair P₀.m (max r r')
  obtain ⟨u, v, w, z, b1, b2, b3, b4, b5, b6⟩ := Lepton.exists_heavyLepton_regulators mH (max r r')
  have l := fun {x} (h : max r r' < x) => (le_max_left _ _).trans_lt h
  have j := fun {x} (h : max r r' < x) => (le_max_right _ _).trans_lt h
  obtain ⟨δ, hδ, R, p⟩ := e a b c d a1 a2 (l a3) (l a4) a5 a6 u v w z b1 b2
    (fun i => l (b3 i)) (fun i => l (b4 i)) b5 b6
  obtain ⟨δ', hδ', R', p'⟩ := e' a b c d a1 a2 (j a3) (j a4) a5 a6 u v w z b1 b2
    (fun i => j (b3 i)) (fun i => j (b4 i)) b5 b6
  have hmδ := lt_min hδ hδ'
  obtain ⟨Λ, hΛ⟩ := exists_gt (max (max R R') 0)
  have h0 := (le_max_right _ _).trans_lt hΛ
  have h1 := (le_max_left _ _).trans_lt hΛ
  obtain ⟨⟨D, hD⟩, J⟩ := p _ Λ (half_pos hmδ) h0
    ((half_lt_self hmδ).trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt h1) _ rfl
  obtain ⟨-, J'⟩ := p' _ Λ (half_pos hmδ) h0
    ((half_lt_self hmδ).trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt h1) _ rfl
  specialize J D hD
  specialize J' D hD
  cases G
  all_goals
    first
    | obtain ⟨⟨s, hs⟩, K⟩ := J
      have K' := J'.2 s hs
      specialize K s hs
    | have K := J
      have K' := J'
    obtain ⟨q, hq, W⟩ := K
    obtain ⟨q', hq', W'⟩ := K'
    obtain ⟨r₁, r₂, c1, c2, c3, c4, c5, c6⟩ := Checks.transfer hm (lt_min hq hq')
    obtain ⟨⟨V, hV⟩, U⟩ := W r₁ r₂ c1 c2 c3 c4 c5 (c6.trans_le (min_le_left _ _))
    have U' := (W' r₁ r₂ c1 c2 c3 c4 c5 (c6.trans_le (min_le_right _ _))).2 V hV
    obtain ⟨⟨F, hF⟩, J1⟩ := U V hV
    have hA := J1 F hF
    have hB := U'.2 F hF
    have ht := norm_sub_le (256 * (Real.pi : ℂ) ^ 8 * F.2 / (P₀.e : ℂ) ^ 8 - (B : ℂ))
      (256 * (Real.pi : ℂ) ^ 8 * F.2 / (P₀.e : ℂ) ^ 8 - (A : ℂ))
    rw [sub_sub_sub_cancel_left, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
    linarith only [ht, hA, hB]

/-- Each of the two limits has a unique value. -/
theorem unique_single {G : Family} {P : Params} (hm : 0 < P.m) {x A B : ℝ}
    (h : IsSingle G P x A) (h' : IsSingle G P x B) : A = B := by
  obtain ⟨e, f, ae, af, rfl⟩ := h
  obtain ⟨i, j, bi, bj, rfl⟩ := h'
  rw [unique_group hm ae bi, unique_group hm af bj]

/-- Uniqueness survives inclusion and exclusion across four theories. -/
theorem unique_mixed {G : Family} {P : Params} (hm : 0 < P.m) {x y A B : ℝ}
    (h : IsMixed G P x y A) (h' : IsMixed G P x y B) : A = B := by
  obtain ⟨e, f, g, k, ae, af, ag, ak, rfl⟩ := h
  obtain ⟨i, j, m, n, bi, bj, bm, bn, rfl⟩ := h'
  rw [unique_group hm ae bi, unique_group hm af bj, unique_group hm ag bm, unique_group hm ak bn]

end QED.FourLoop.MuonTau

end
