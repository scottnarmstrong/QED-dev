module

public import QED.FourLoop.MuonTau.Limit
public import QED.FourLoop.MuonTau.Unique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Identification of the three flavour columns at any physical scale. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QED.FourLoop.MuonTau

open WickModel (Params)

theorem muon_range {y : ℝ} (hy : y ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    y ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) hy.1, lt_of_le_of_lt hy.2 (by norm_num)⟩

theorem tau_range {y : ℝ} (hy : y ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    y ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) hy.1, lt_of_le_of_lt hy.2 (by norm_num)⟩

theorem mass_gt {m M y : ℝ} (hm : 0 < m) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (he : m / M = y) :
    m < M := by
  have hp : 0 < M := by
    by_contra! hn
    exact hy.1.not_ge (he ▸ div_nonpos_of_nonneg_of_nonpos hm.le hn)
  exact (div_lt_one hp).mp (he.trans_lt hy.2)

private theorem Inputs.empty (h : Inputs) (G : Family) (P : Params)
    (he : P.e ≠ 0) (hm : 0 < P.m) : IsGroupLimit G P ![] (G.whole ![]) := by
  have h₀ := h.group G P ![] he hm fun i => i.elim0
  rwa [Subsingleton.elim (fun i : Fin 0 => P.m / (![] : Fin 0 → ℝ) i) ![]] at h₀

private theorem Inputs.one (h : Inputs) (G : Family) (P : Params) (M : ℝ)
    (he : P.e ≠ 0) (hm : 0 < P.m) (hM : P.m < M) {y : ℝ} (e : P.m / M = y) :
    IsGroupLimit G P ![M] (G.whole ![y]) := by
  have h₁ := h.group G P ![M] he hm (by simp [hM])
  have eq : (fun i => P.m / (![M] : Fin 1 → ℝ) i) = ![y] := by
    funext i
    fin_cases i
    exact e
  rwa [eq] at h₁

/-- Both theories exist, and every competing coefficient has the same value. -/
theorem Inputs.single_iff (h : Inputs) (G : Family) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (P : Params) (M : ℝ) (he : P.e ≠ 0) (hm : 0 < P.m) (e : P.m / M = y) (B : ℝ) :
    IsSingle G P M B ↔ B = G.single y := by
  have value : IsSingle G P M (G.single y) :=
    ⟨_, _, h.empty G P he hm, h.one G P M he hm (mass_gt hm hy e) e,
      G.single_eq y (electron_integrable G)
        (G.integrable ![y] (by simp [abs_of_pos hy.1, hy.2.le]))⟩
  exact ⟨fun u => unique_single hm u value, fun hb => hb.symm ▸ value⟩

/-- All four limits are taken with their own subtractions and shares. -/
theorem Inputs.mixed_iff (h : Inputs) (G : Family) {y z : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (P : Params) (M T : ℝ) (he : P.e ≠ 0) (hm : 0 < P.m)
    (e : P.m / M = y) (f : P.m / T = z) (B : ℝ) :
    IsMixed G P M T B ↔ B = G.mixed y z := by
  have hM := mass_gt hm hy e
  have hT := mass_gt hm hz f
  have h₂ := h.group G P ![M, T] he hm (by simp [Fin.forall_fin_two, hM, hT])
  have eq : (fun i => P.m / (![M, T] : Fin 2 → ℝ) i) = ![y, z] := by
    funext i
    fin_cases i
    · exact e
    · exact f
  rw [eq] at h₂
  have value : IsMixed G P M T (G.mixed y z) :=
    ⟨_, _, _, _, h.empty G P he hm, h.one G P M he hm hM e, h.one G P T he hm hT f, h₂,
      G.mixed_eq y z (electron_integrable G)
        (G.integrable ![y] (by simp [abs_of_pos hy.1, hy.2.le]))
        (G.integrable ![z] (by simp [abs_of_pos hz.1, hz.2.le]))
        (G.integrable ![y, z] (by
          simp [Fin.forall_fin_two, abs_of_pos hy.1, abs_of_pos hz.1, hy.2.le, hz.2.le]))⟩
  exact ⟨fun u => unique_mixed hm u value, fun hb => hb.symm ▸ value⟩

end QED.FourLoop.MuonTau

end
