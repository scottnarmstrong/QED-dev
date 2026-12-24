/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVWordFib
public import QED.ThreeLoopE.SetEI1Link

/-!
# One term of the `t` step

`rat_fib`: words at infinity in rational letters of `u` are glued words in `u`, with one letter that
may change its sign at `b`. `term_value`: the integral over `t` of a prefactor with simple poles and
one double pole against a sum of words. `dilog_words`: a dilogarithm as a sum of words.
The letters, the table and the prefactor are data.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable
open QED.TwoLoop.UnitXClose (dilogI dilogKer)

namespace QED.ThreeLoopE

/-- **Fibration for rational letters**, on both sides of the root `b`. The letter `d` has the
denominator `κ * (b - u)`, and all other nonzero letters are positive. -/
theorem rat_fib {T : MwordTable} {r : ℕ → RatLetter} {R Λ : ℕ → ℝ} {d : ℕ} {b κ : ℝ} (hb : 0 < b)
    (hR0 : R 0 = 0) (hR : ∀ k, 0 < k → 0 < R k ∨ R k = -b) (hT : T.ok = true) (hd0 : 0 < d)
    (hdT : d < T.lead.length) (h0 : (r 0).P = []) (hκ : 0 < κ)
    (hden : ∀ y, (r d).den y = κ * (b - y)) (hnum : ∀ y ≥ 0, 0 < (r d).num y)
    (hpos : ∀ i, 0 < i → i < T.lead.length → i ≠ d → ∀ y ≥ 0, 0 < (r i).num y ∧ 0 < (r i).den y)
    (hq : (r 0).Q = [1] ∧ (r 0).n = 0)
    (gap : ∀ y > 0, y ≠ b → ∀ p ∈ T.gaps, SlGap (fun k y => (y + R k)⁻¹) r y p)
    (lim_zero : Λ 0 = 0) (lim_pos : ∀ i < T.lead.length, 0 < i → 0 < Λ (T.leadOf i).2)
    (lead : ∀ i < T.lead.length, 0 < i → (r i).Q.headD 0 ≠ 0 ∧ (T.leadOf i).1 = (r i).m - (r i).n ∧
      (r i).P.headD 0 / (r i).Q.headD 0 = Λ (T.leadOf i).2) (atom : T.atoms = [])
    {y : ℝ} (hy : 0 < y) (hyb : y ≠ b) {w : List ℕ} (hw : PvOk T d w) :
    pvWords (fun i => (r i).val) d w y =
      (fib T w.length w).value 0 Λ fun w => mwordGlue b mword (w.map R) y := by
  have hdn (i : ℕ) (hi : i < T.lead.length) (y : ℝ) (hy : 0 ≤ y) (hyb : i = d → y ≠ b) :
      (r i).den y ≠ 0 := by
    rcases i.eq_zero_or_pos with rfl | h
    · simp [RatLetter.den, hq, listPoly]
    by_cases e : i = d
    · rw [e, hden]; exact mul_ne_zero hκ.ne' (sub_ne_zero.2 (hyb e).symm)
    · exact (hpos i h hi e y hy).2.ne'
  have hdpos (y : ℝ) (hy : y ∈ Ioo 0 b) : 0 < (r d).val y :=
    div_pos (hnum y hy.1.le) (hden y ▸ mul_pos hκ (sub_pos.2 hy.2))
  have h₀ : MwordFamily T b 0 (fun i => (r i).val) (fun i => (r i).val')
      (fun k y => (y + R k)⁻¹) Λ :=
    { zero := fun y => by simp [RatLetter.val, RatLetter.num, h0, listPoly]
      zero' := fun y => by
        simp [RatLetter.val', RatLetter.num, RatLetter.num', h0, listPoly, listPoly']
      pos := fun i hi hl y hy => by
        by_cases e : i = d
        · exact e ▸ hdpos y hy
        · exact (hpos i hi hl e y hy.1.le).elim div_pos
      deriv := fun i _ hl y hy => RatLetter.val_hasDerivAt (hdn i hl y hy.1.le fun _ => hy.2.ne)
      cont := fun i _ hl => RatLetter.val'_continuousOn fun y hy =>
        hdn i hl y hy.1.le fun _ => hy.2.ne
      good := fun k => by
        have hG := mwordGood_real (B := b) (r := R k)
          (k.eq_zero_or_pos.elim (fun h => .inl (h ▸ hR0.ge)) fun h =>
            (hR k h).imp le_of_lt le_of_eq)
        exact ⟨fun hk t => by simp [hk, hR0], hG.cont, fun hk x hx => hG.bdd ((hR k
          (Nat.pos_of_ne_zero hk)).elim ne_of_gt fun h => h ▸ neg_ne_zero.2 hb.ne') x hx⟩
      gap := fun p hp y hy => gap y hy.1 hy.2.ne p hp
      lim_zero := lim_zero
      lim_pos := fun i hi hl => lim_pos i hl hi
      lead := fun i hi hl => RatLetter.lead (lead i hl hi).1 (lead i hl hi).2.1 (lead i hl hi).2.2
      atom := by simp [atom] }
  rcases lt_or_gt_of_ne hyb with h | h
  · rw [← ((mwordBehind_glue (B := b) hb hR0 hR hT h₀ (by simp)).2 y ⟨hy, h⟩).2 _ w le_rfl hw.1
      hw.2.1]
    exact ite_eq_right fun h1 => h1.2.not_gt (hdpos y ⟨hy, h⟩)
  · exact pvWords_fib (B := y + 1) (q := fun y => (r d).num y / κ) hb hR0 hR hT h₀
      (fun y => by rw [RatLetter.val, hden, div_div])
      ((RatLetter.num_hasDerivAt b).differentiableAt.div_const κ)
      (fun y hy => div_pos (hnum y (hb.le.trans hy.1)) hκ) hd0 hdT
      (fun i hi hl e y hy => (hpos i hi hl e y (hb.le.trans hy.1)).elim div_pos)
      (fun i hl y hy e => RatLetter.val_hasDerivAt (hdn i hl y (hb.le.trans hy.1) e))
      (fun i hl => RatLetter.val'_continuousOn fun y hy =>
        hdn i hl y (hb.trans hy.1).le fun _ => hy.1.ne')
      (fun p hp y hy => gap y (hb.trans hy.1) hy.1.ne' p hp) hw ⟨h, by linarith⟩

end QED.ThreeLoopE
