module

public import QED.FourLoop.MuonTau.Envelope
import QED.TotalProof.LeptonIntRho
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Simultaneous estimates and pointwise limits along arbitrary sequences of PV pairs. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real Filter Topology

namespace QED.FourLoop.MuonTau

open Lepton (HeavyLepton)
open TotalProof.LeptonInt
open ChainProof.SetCK (setCKQ)
open QFT.Corner (J)

/-- Only the two masses have to escape. -/
structure Escapes (u : ℕ → HeavyLepton) (m : ℝ) : Prop where
  fixed : ∀ j, (u j).m = m
  pair : ∀ j, Pair m (u j).M₁ (u j).M₂ (u j).c₁ (u j).c₂
  first : Tendsto (fun j => (u j).M₁) atTop atTop
  second : Tendsto (fun j => (u j).M₂) atTop atTop

variable {u : ℕ → HeavyLepton} {m M K : ℝ}

theorem Escapes.rate (h : Escapes u M) (hM : 0 < M) :
    Tendsto (fun j => remainderRate (min ((u j).M₁ ^ 2 / M ^ 2) ((u j).M₂ ^ 2 / M ^ 2)))
      atTop (𝓝 0) := by
  refine remainderRate_zero.comp (g := remainderRate)
    (f := fun j => min ((u j).M₁ ^ 2 / M ^ 2) ((u j).M₂ ^ 2 / M ^ 2)) ?_
  have h₁ := (tendsto_div_const_atTop_of_pos (pow_pos hM 2)).mpr
    ((tendsto_pow_atTop two_ne_zero).comp h.first)
  have h₂ := (tendsto_div_const_atTop_of_pos (pow_pos hM 2)).mpr
    ((tendsto_pow_atTop two_ne_zero).comp h.second)
  exact tendsto_atTop.2 fun a => ((h₁.eventually (eventually_ge_atTop a)).and
    (h₂.eventually (eventually_ge_atTop a))).mono fun _ h => le_min h.1 h.2

private theorem copy_zero {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) (hK : 0 ≤ K) (M : ℝ) :
    Tendsto (fun j => spaceP M (v j) K) atTop (𝓝 0) := by
  have hz : Tendsto (fun j => K / v j ^ 2 / 15) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((((tendsto_pow_atTop two_ne_zero).comp hv).inv_tendsto_atTop).const_mul K).div_const 15
  refine squeeze_zero_norm' (.of_forall fun j => ?_) hz
  have h := div_nonneg hK (sq_nonneg (v j))
  rw [Real.norm_eq_abs, spaceP, abs_of_nonneg (piHatTwo_nonneg h)]
  exact piHatTwo_le_div h

/-- The limit of a block contains exactly its physical copy. -/
theorem Escapes.copies (h : Escapes u M) (hM : 0 < M) (hK : 0 ≤ K) :
    Tendsto (fun j => block spaceP (u j) K) atTop (𝓝 (spaceP M M K)) ∧
    Tendsto (fun j => block spaceQ (u j) K) atTop (𝓝 (spaceQ M M K)) := by
  have hp := (copy_zero h.first hK M).add (copy_zero h.second hK M)
  have hq := (h.rate hM).const_mul (√(K / M ^ 2))
  rw [zero_add] at hp
  rw [mul_zero] at hq
  simp only [block, h.fixed]
  constructor
  · have ht : Tendsto (fun j => (u j).c₁ * spaceP M (u j).M₁ K +
        (u j).c₂ * spaceP M (u j).M₂ K) atTop (𝓝 0) :=
      squeeze_zero_norm' (.of_forall fun j => by
        rw [Real.norm_eq_abs]
        exact (h.pair j).errorP hM hK) hp
    simpa using ht.const_add (spaceP M M K)
  · have ht : Tendsto (fun j => (u j).c₁ * spaceQ M (u j).M₁ K +
        (u j).c₂ * spaceQ M (u j).M₂ K) atTop (𝓝 0) :=
      squeeze_zero_norm' (.of_forall fun j => by
        rw [Real.norm_eq_abs]
        exact (h.pair j).errorQ hM hK) hq
    simpa using ht.const_add (spaceQ M M K)

/-- A single index works for every point of the integration interval. -/
theorem Escapes.bound (h : Escapes u M) (hm : 0 < m) (hmM : m ≤ M) :
    ∀ᶠ j in atTop, ∀ x ∈ J,
      |block spaceP (u j) (m ^ 2 * setCKQ x)| ≤ 3 * bubble 1 x ∧
      |block spaceQ (u j) (m ^ 2 * setCKQ x)| ≤ 3 * capQ x := by
  have hM := hm.trans_le hmM
  filter_upwards [(h.rate hM).eventually (gt_mem_nhds zero_lt_one)] with j hj
  intro x hx
  let K := m ^ 2 * setCKQ x
  have hs := momentum_nonneg hx
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) hs
  have hk (A : ℝ) (ha : m ≤ A) : K / A ^ 2 ≤ setCKQ x := by
    rw [div_le_iff₀ (pow_pos (hm.trans_le ha) 2), mul_comm (setCKQ x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le ha 2) hs
  have hp (A : ℝ) (ha : m ≤ A) : spaceP M A K ≤ bubble 1 x := by
    simp only [bubble, one_pow, one_mul]
    exact piHatTwo_mono (div_nonneg hK (sq_nonneg A)) (hk A ha)
  have hq : spaceQ M M K ≤ polarization 1 x := by
    simp only [spaceQ_self hM, polarization, one_pow, one_mul]
    exact piHatFour_mono (div_nonneg hK (sq_nonneg M)) (hk M hmM)
  have hp₀ : 0 ≤ spaceP M M K := piHatTwo_nonneg (div_nonneg hK (sq_nonneg M))
  have hq₀ : 0 ≤ spaceQ M M K := by
    rw [spaceQ_self hM]
    exact piHatFour_nonneg (div_nonneg hK (sq_nonneg M))
  simp only [block, h.fixed]
  constructor
  · refine (abs_add_le _ _).trans ((add_le_add (abs_of_nonneg hp₀).le
      ((h.pair j).errorP hM hK)).trans ?_)
    linarith only [hp M hmM, hp _ (hmM.trans (h.pair j).first.le),
      hp _ (hmM.trans (h.pair j).second.le)]
  · refine (abs_add_le _ _).trans ((add_le_add (abs_of_nonneg hq₀).le
      ((h.pair j).errorQ hM hK)).trans ?_)
    have ht := (mul_le_of_le_one_right (sqrt_nonneg (K / M ^ 2)) hj.le).trans
      (Real.sqrt_le_sqrt (hk M hmM))
    exact (add_le_add hq ht).trans (le_mul_of_one_le_left (capQ_nonneg hx) (by norm_num))

end QED.FourLoop.MuonTau

end

end
