/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ExtLimit
public import QED.FourLoop.Ends.PowerFast
public import QED.DimReg.GaussCert.ConvBelow

/-!
# A label is holomorphic near the dimension four, from a finite check

A label below the threshold has a pole of finite order at `d = 4`. If it has a limit at each single
value of the external square, there is no pole.

* `ext_of_limit`: a label with pointwise limits has a holomorphic extension near `(4, z₀)`;
* `ExtCert`, `extOk`: a certificate, without a numerator or with one, and its check;
* `ext_of_extOk`: **a label that passes the check** has a holomorphic extension near `(4, z₀)`, for
  each `z₀ < 1`.
-/

@[expose] public section

open Filter Topology QED.DimReg QED.DimReg.GaussCert QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.Ends

/-- The filter of the dimensions near `4` is finer than the punctured neighbourhood filter. -/
theorem toFour_le : toFour ≤ 𝓝 4 := nhdsWithin_le_nhds

/-- An irrational dimension is not `4`. -/
theorem ne_four_of_irr' {l : Filter ℝ} (hi : ∀ᶠ d : ℝ in l, Irr d) : ∀ᶠ d in l, d ≠ 4 :=
  hi.mono fun d h h4 => h 4 (by rw [h4]; norm_num)

/-- The limit at one value of the external square. -/
theorem tendsto_of_joint {f : ℝ → ℝ → ℂ} {l : Filter ℝ} {z : ℝ} (hz : z ≤ 1) {L : ℂ}
    (h : Tendsto (fun q : ℝ × ℝ => f q.1 q.2) (l ×ˢ 𝓝[Set.Iic 1] z) (𝓝 L)) :
    Tendsto (fun d => f d z) l (𝓝 L) :=
  h.comp (f := fun d : ℝ => ((d, z) : ℝ × ℝ))
    (tendsto_id.prodMk (tendsto_const_nhdsWithin (Set.mem_Iic.2 hz)))

/-- A label below the threshold with a limit for `d → 4` at each `z` near `z₀` has a holomorphic
extension near `(4, z₀)`. -/
theorem ext_of_limit {P : Prob} {k K κ : ℕ} {R : ℝ → Prop} (h : P.Below k R) (hK : (P.sec k).K = K)
    (hk : κ / 16 ^ K = k) (hκ : ∀ a < K, (P.sec k).N ≤ a → dgt κ a ≤ 6) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {z₀ : ℝ} (hR : ∀ᶠ t in 𝓝 z₀, R t)
    (hv : ∀ᶠ z in 𝓝 z₀, ∃ v, Tendsto (fun d => P.packVal K d z κ) l (𝓝 v)) :
    Ext l z₀ 0 fun x => P.packVal K x.1 x.2 κ :=
  (h.ext_pack hK hk hκ hl hi hR).of_tendsto hl (ne_four_of_irr' hi) hv

/-- A certificate that a label has no pole at `d = 4`: weights of bases for a label without
numerators, or the data of `labFast`, for a label with a numerator. -/
inductive ExtCert where
  /-- without numerators: a common denominator and the bases with their weights -/
  | mix (p : ℕ) (ws : List (ℕ × ℕ))
  /-- with a numerator -/
  | num (e : Lab) (a : Flat)

/-- **The check of a label.** `bs` gives the bases of a family and `rk` the table of its ranks. -/
def extOk (P : Prob) (K : ℕ) (bs : ℕ → List (List ℕ)) (rk : ℕ → ℕ) (κ : ℕ) : ExtCert → Bool
  | .mix p ws => P.mixOk K bs κ p ws
  | .num e a => ((List.range K).all fun i => Nat.blt i (P.sec (κ / 16 ^ K)).N ||
      Nat.ble (dgt κ i) 6) &&
    labFast (P.sec (κ / 16 ^ K)) P.L (rk (κ / 16 ^ K)) κ e a

/-- **A label that passes the check** has a holomorphic extension near `(4, z₀)`, for each `z₀ < 1`.
The external square is `-z`. -/
theorem ext_of_extOk (L : ℕ) (secs : List Sec) {k K : ℕ} {D : ℤ} {κ : ℕ}
    {bs : ℕ → List (List ℕ)} {rk : ℕ → ℕ} {c : ExtCert}
    (hs : (⟨L, -1, 0, secs⟩ : Prob).Shell k 0 D)
    (hb : ∀ i : Fin (((⟨L, 0, -1, secs⟩ : Prob).sec k).N + ((⟨L, 0, -1, secs⟩ : Prob).sec k).M),
      (((⟨L, 0, -1, secs⟩ : Prob).sec k).var i).b = 0)
    (hB : (⟨L, 0, -1, secs⟩ : Prob).Below k fun z => z < 1)
    (hf : ∀ d z : ℝ, Irr d → z ≤ 1 → (⟨L, 0, -1, secs⟩ : Prob).Fine d z k)
    (hK : ((⟨L, 0, -1, secs⟩ : Prob).sec k).K = K) (hk : κ / 16 ^ K = k)
    (hbs : bs k = (⟨L, 0, -1, secs⟩ : Prob).bases k)
    (hr : rankOk ((⟨L, 0, -1, secs⟩ : Prob).sec k).N ((⟨L, 0, -1, secs⟩ : Prob).bases k) (rk k) =
      true)
    (hc : extOk ⟨L, 0, -1, secs⟩ K bs rk κ c = true) {l : Filter ℝ} [l.NeBot] (hl : l ≤ toFour)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {z₀ : ℝ} (hz : z₀ < 1) :
    Ext l z₀ 0 fun x => (⟨L, 0, -1, secs⟩ : Prob).packVal K x.1 x.2 κ := by
  have hl4 := hl.trans toFour_le
  match c, hc with
  | .mix p ws, hc => exact hB.ext_pack_of_mix hK hk hbs hc hl4 hi (gt_mem_nhds hz)
  | .num e a, hc =>
    rw [extOk, Bool.and_eq_true, hk] at hc
    refine ext_of_limit hB hK hk (fun i h1 h2 => ?_) hl4 hi (gt_mem_nhds hz) ?_
    · have h3 := List.all_eq_true.1 hc.1 i (List.mem_range.2 h1)
      rw [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h3
      exact h3.resolve_left (by omega)
    · filter_upwards [gt_mem_nhds hz] with z hz
      obtain ⟨m, f, p, b, -, -, h1⟩ :=
        exists_limit L secs k K D _ κ e hs hb hf hK hk hr (labOk_of_fast hc.2)
      have h2 := tendsto_of_joint (f := fun d z => Prob.packVal _ K d z κ) hz.le (h1 z hz.le).2
      exact ⟨_, h2.mono_left hl⟩

end QED.FourLoop.Ends

end
