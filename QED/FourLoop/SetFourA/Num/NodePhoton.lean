/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalConstants
public import QED.FourLoop.SetFourA.Num.NodeParts
import QED.FourLoop.SetFourA.Num.ClosedBubble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sum of the three vacuum polarizations

For `Q ^ 2 ≤ 1 / 4` the vacuum polarization `Π` is evaluated by its power series, otherwise by the
closed formula `12 Π + 20 / 3 = 4 w + 2 g - w g`, where `w = 4 / Q ^ 2`, `g = f (1 + w)` and
`f = -4 log (decay Q) Q / √(Q ^ 2 + 4)`. The term `20 / 3` is subtracted from the sum of the three.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodePhoton
open Eval NodeSpan NodeParts

/-! ### Definitions -/

/-- The power series: one evaluation at the lower end. The derivative is at most `1 / 8`. -/
def seriesSpan (P : ℕ) (terms : Series) (a : Span) (k : Span → ℕ) : ℕ :=
  guard (Nat.ble (Nat.mul 4 a.lo) (Nat.pow 2 P)) <| force (polarSeries P terms a.lo) fun L =>
    bind ⟨Nat.sub L 2, Nat.add (Nat.add L 3) (Nat.shiftRight (Nat.sub a.hi a.lo) 3)⟩ k

/-- `12 Π + 20 / 3` for one length `Q`, with `Q ^ 2 = s.length ^ 2 / d` and `d' = 4 d`. -/
def photonTerm (P : ℕ) (terms : Series) (d d' : Span) (s : Side) (k : Span → ℕ) : ℕ :=
  bind (s.length.mul P s.length) fun p =>
  bif Nat.ble (Nat.mul 4 p.hi) d.lo then
    quotient P p d fun a => seriesSpan P terms a fun L =>
      bind ((L.times 12).add (((Span.one P).times 20).part 3)) k
  else quotient P d' p fun w => bind (s.loop.mul P ((Span.one P).add w)) fun g =>
    bind (((w.times 4).add (g.times 2)).sub (w.mul P g)) k

/-- The sum of the three vacuum polarizations, divided by `exp x ^ 4` in the lower form.
`photonSum` is the same computation in a form which costs the kernel less. -/
def plainPhotons (C : Constants) (S : Scale) (s₀ s₁ s₂ : Side) (k : Span → ℕ) : ℕ :=
  force C.bits fun P =>
  bind (bif S.up then S.square else Span.one P) fun d => bind (d.times 4) fun d' =>
  photonTerm P C.polarTerms d d' s₀ fun a => photonTerm P C.polarTerms d d' s₁ fun b =>
  photonTerm P C.polarTerms d d' s₂ fun c =>
  bind ((((a.add b).add c).sub ((Span.one P).times 20)).part 12) fun W =>
  bif S.up then k W else quotient P W S.square fun w => quotient P w S.square k

/-! ### The form for the kernel

Intervals are given by their ends, and each function is applied to all its arguments at once. -/

/-- `12 Π + 20 / 3` from the power series. -/
def smallEnds (P : ℕ) (terms : Series) (k : ℕ → ℕ → ℕ) (a₀ a₁ : ℕ) : ℕ :=
  guard (Nat.ble (Nat.mul 4 a₀) (Nat.pow 2 P)) <|
    k (Nat.add (Nat.mul 12 (Nat.sub (polarSeries P terms a₀) 2))
        (Nat.div (Nat.mul 20 (Nat.pow 2 P)) 3))
      (Nat.add (Nat.mul 12 (Nat.add (Nat.add (polarSeries P terms a₀) 3)
        (Nat.shiftRight (Nat.sub a₁ a₀) 3))) (Nat.add (Nat.div (Nat.mul 20 (Nat.pow 2 P)) 3) 1))

/-- `12 Π + 20 / 3 = 4 w + 2 g - w g`. -/
def loopEnds (P : ℕ) (k : ℕ → ℕ → ℕ) (w₀ w₁ g₀ g₁ : ℕ) : ℕ :=
  k (Nat.sub (Nat.add (Nat.mul 4 w₀) (Nat.mul 2 g₀)) (Nat.add (Nat.shiftRight (Nat.mul w₁ g₁) P) 1))
    (Nat.sub (Nat.add (Nat.mul 4 w₁) (Nat.mul 2 g₁)) (Nat.shiftRight (Nat.mul w₀ g₀) P))

/-- `12 Π + 20 / 3` from the closed formula. -/
def largeEnds (P : ℕ) (k : ℕ → ℕ → ℕ) (f₀ f₁ w₀ w₁ : ℕ) : ℕ :=
  loopEnds P k w₀ w₁ (Nat.shiftRight (Nat.mul f₀ (Nat.add (Nat.pow 2 P) w₀)) P)
    (Nat.add (Nat.shiftRight (Nat.mul f₁ (Nat.add (Nat.pow 2 P) w₁)) P) 1)

/-- `12 Π + 20 / 3` for `Q ^ 2 = p / d`. -/
def ratioEnds (P : ℕ) (terms : Series) (k : ℕ → ℕ → ℕ) (d₀ d₁ f₀ f₁ p₀ p₁ : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ)
    (guard (Nat.ble 1 p₀) (largeEnds P k f₀ f₁ (Nat.div (Nat.shiftLeft (Nat.mul 4 d₀) P) p₁)
      (Nat.add (Nat.div (Nat.shiftLeft (Nat.mul 4 d₁) P) p₀) 1)))
    (guard (Nat.ble 1 d₀) (smallEnds P terms k (Nat.div (Nat.shiftLeft p₀ P) d₁)
      (Nat.add (Nat.div (Nat.shiftLeft p₁ P) d₀) 1)))
    (Nat.ble (Nat.mul 4 p₁) d₀)

/-- `12 Π + 20 / 3` for the length `q`. -/
def termEnds (P : ℕ) (terms : Series) (k : ℕ → ℕ → ℕ) (d₀ d₁ f₀ f₁ q₀ q₁ : ℕ) : ℕ :=
  ratioEnds P terms k d₀ d₁ f₀ f₁ (Nat.shiftRight (Nat.mul q₀ q₀) P)
    (Nat.add (Nat.shiftRight (Nat.mul q₁ q₁) P) 1)

/-- The sum of the three terms, in the form that belongs to the scale. -/
def sumEnds (P : ℕ) (S : Scale) (k : Span → ℕ) (W₀ W₁ : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ)
    (quotient P ⟨W₀, W₁⟩ S.square fun w => quotient P w S.square k) (k ⟨W₀, W₁⟩) S.up

/-- The third photon. -/
def thirdPhoton (P : ℕ) (S : Scale) (k : Span → ℕ) (a₀ a₁ b₀ b₁ c₀ c₁ : ℕ) : ℕ :=
  sumEnds P S k
    (Nat.div (Nat.sub (Nat.add (Nat.add a₀ b₀) c₀) (Nat.mul 20 (Nat.pow 2 P))) 12)
    (Nat.add (Nat.div (Nat.sub (Nat.add (Nat.add a₁ b₁) c₁) (Nat.mul 20 (Nat.pow 2 P))) 12) 1)

/-- The second photon, and the third one. -/
def secondPhoton (P : ℕ) (terms : Series) (S : Scale) (s₂ : Side) (k : Span → ℕ)
    (d₀ d₁ a₀ a₁ b₀ b₁ : ℕ) : ℕ :=
  termEnds P terms (thirdPhoton P S k a₀ a₁ b₀ b₁) d₀ d₁ s₂.loop.lo s₂.loop.hi s₂.length.lo
    s₂.length.hi

/-- The first photon, and the others. -/
def firstPhoton (P : ℕ) (terms : Series) (S : Scale) (s₁ s₂ : Side) (k : Span → ℕ)
    (d₀ d₁ a₀ a₁ : ℕ) : ℕ :=
  termEnds P terms (secondPhoton P terms S s₂ k d₀ d₁ a₀ a₁) d₀ d₁ s₁.loop.lo s₁.loop.hi
    s₁.length.lo s₁.length.hi

/-- The three photons for `exp (-2 x)` or `1` between `d₀` and `d₁`. -/
def photonsFrom (P : ℕ) (terms : Series) (S : Scale) (s₀ s₁ s₂ : Side) (k : Span → ℕ)
    (d₀ d₁ : ℕ) : ℕ :=
  termEnds P terms (firstPhoton P terms S s₁ s₂ k d₀ d₁) d₀ d₁ s₀.loop.lo s₀.loop.hi
    s₀.length.lo s₀.length.hi

/-- The sum of the three vacuum polarizations, divided by `exp x ^ 4` in the lower form. -/
def photonSum (C : Constants) (S : Scale) (s₀ s₁ s₂ : Side) (k : Span → ℕ) : ℕ :=
  photonsFrom C.bits C.polarTerms S s₀ s₁ s₂ k
    (@Bool.rec (fun _ => ℕ) (Nat.pow 2 C.bits) S.square.lo S.up)
    (@Bool.rec (fun _ => ℕ) (Nat.pow 2 C.bits) S.square.hi S.up)

theorem termEnds_eq (P : ℕ) (terms : Series) (k : ℕ → ℕ → ℕ) (d : Span) (s : Side) :
    termEnds P terms k d.lo d.hi s.loop.lo s.loop.hi s.length.lo s.length.hi =
      photonTerm P terms d (d.times 4) s fun a => k a.lo a.hi := by
  unfold photonTerm
  cases h : Nat.ble (Nat.mul 4 (s.length.mul P s.length).hi) d.lo <;>
  · unfold termEnds ratioEnds
    change @Bool.rec _ _ _ (Nat.ble (Nat.mul 4 (s.length.mul P s.length).hi) d.lo) = _
    rw [bind_eq, h]
    rfl

theorem photonSum_eq (C : Constants) (S : Scale) (s₀ s₁ s₂ : Side) (k : Span → ℕ) :
    photonSum C S s₀ s₁ s₂ k = plainPhotons C S s₀ s₁ s₂ k := by
  unfold photonSum plainPhotons
  cases h : S.up
  · refine (termEnds_eq _ _ _ (Span.one C.bits) s₀).trans ?_
    refine congrArg (photonTerm _ _ _ _ s₀) (funext fun a => ?_)
    refine (termEnds_eq _ _ _ (Span.one C.bits) s₁).trans ?_
    refine congrArg (photonTerm _ _ _ _ s₁) (funext fun b => ?_)
    refine (termEnds_eq _ _ _ (Span.one C.bits) s₂).trans ?_
    refine congrArg (photonTerm _ _ _ _ s₂) (funext fun c => ?_)
    unfold thirdPhoton sumEnds
    rw [h]
    rfl
  · refine (termEnds_eq _ _ _ S.square s₀).trans ?_
    refine congrArg (photonTerm _ _ _ _ s₀) (funext fun a => ?_)
    refine (termEnds_eq _ _ _ S.square s₁).trans ?_
    refine congrArg (photonTerm _ _ _ _ s₁) (funext fun b => ?_)
    refine (termEnds_eq _ _ _ S.square s₂).trans ?_
    refine congrArg (photonTerm _ _ _ _ s₂) (funext fun c => ?_)
    unfold thirdPhoton sumEnds
    rw [h]
    rfl

/-! ### The formulas -/

/-- The closed form as the integral of the series. -/
theorem photonClosed_eq {Q : ℝ} (hQ : 0 < Q) : photonClosed Q = polarIntegral (Q ^ 2) := by
  rw [← photon_closed hQ, QED.ThreeLoop.piHatTwo, polarIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [mul_comm (t * (1 - t)) (Q ^ 2)]

/-- The closed formula with the numbers of the evaluation. -/
theorem photonClosed_loop {Q : ℝ} (hQ : 0 < Q) :
    4 * (4 / Q ^ 2) + 2 * (-4 * Real.log (decay Q) * Q / √(Q ^ 2 + 4) * (1 + 4 / Q ^ 2))
      - 4 / Q ^ 2 * (-4 * Real.log (decay Q) * Q / √(Q ^ 2 + 4) * (1 + 4 / Q ^ 2))
      = 12 * photonClosed Q + 20 / 3 := by
  have h : 0 < √(Q ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  unfold photonClosed bubble
  field_simp
  ring

/-- The integrand `x (1 - x) log (1 + a x (1 - x))` grows at most by `(b - a) / 16`. -/
theorem polarIntegral_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    polarIntegral a ≤ polarIntegral b ∧ polarIntegral b ≤ polarIntegral a + (b - a) / 8 := by
  have hc : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable
      (fun x : ℝ => x * (1 - x) * Real.log (1 + c * (x * (1 - x)))) MeasureTheory.volume 0 1 := by
    intro c hc
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hx
    have := mul_nonneg hc (mul_nonneg hx.1 (sub_nonneg.2 hx.2))
    positivity
  have key : ∀ x ∈ Set.Icc (0 : ℝ) 1, x * (1 - x) * Real.log (1 + a * (x * (1 - x)))
        ≤ x * (1 - x) * Real.log (1 + b * (x * (1 - x))) ∧
      x * (1 - x) * Real.log (1 + b * (x * (1 - x)))
        ≤ x * (1 - x) * Real.log (1 + a * (x * (1 - x))) + (b - a) / 16 := by
    intro x hx
    have h0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
    have h1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    generalize x * (1 - x) = y at h0 h1
    have h2 : 0 < 1 + a * y := by positivity
    have h3 : a * y ≤ b * y := mul_le_mul_of_nonneg_right hab h0
    refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_log h2 (by linarith)) h0, ?_⟩
    have h4 := Real.log_le_sub_one_of_pos (div_pos (h2.trans_le (by linarith)) h2 :
      0 < (1 + b * y) / (1 + a * y))
    rw [Real.log_div (by linarith) h2.ne'] at h4
    have h5 : (1 + b * y) / (1 + a * y) - 1 ≤ (b - a) * y := by
      rw [div_sub_one h2.ne', div_le_iff₀ h2]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hab) h0) (mul_nonneg ha h0)]
    have h6 := mul_le_mul_of_nonneg_left (h4.trans h5) h0
    have h7 : y * ((b - a) * y) ≤ (b - a) * (1 / 16) := by
      have : y * y ≤ 1 / 16 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hab)]
    linarith
  have hb := ha.trans hab
  have i1 := intervalIntegral.integral_mono_on zero_le_one (hc a ha) (hc b hb) fun x hx =>
    (key x hx).1
  have i2 := intervalIntegral.integral_mono_on zero_le_one (hc b hb)
    ((hc a ha).add intervalIntegrable_const) fun x hx => (key x hx).2
  rw [intervalIntegral.integral_add (hc a ha) intervalIntegrable_const,
    intervalIntegral.integral_const] at i2
  unfold polarIntegral
  simp only [mul_assoc] at i1 i2 ⊢
  norm_num at i2
  constructor <;> linarith

theorem polarIntegral_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ polarIntegral a := by
  refine le_trans (le_of_eq ?_) (polarIntegral_bounds le_rfl ha).1
  simp [polarIntegral]

/-! ### The enclosures -/

variable {P : ℕ}

theorem seriesSpan_gives {terms : Series} (hterms : ∀ a : ℕ, 4 * a ≤ 2 ^ P →
      |(polarSeries P terms a : ℝ) - 2 ^ P * polarIntegral (scaled P a)| ≤ 2)
    {a : Span} {y : ℝ} (h : a.Holds P y) :
    Gives P (polarIntegral y) (seriesSpan P terms a) := fun k hk => by
  obtain ⟨h₁, h₂⟩ := guard_ne hk
  have err := abs_le.mp (hterms a.lo (Nat.le_of_ble_eq_true h₁))
  have hD := two_pos P
  have h₀ : 0 ≤ scaled P a.lo := div_nonneg (Nat.cast_nonneg _) hD.le
  obtain ⟨b₁, b₂⟩ := polarIntegral_bounds h₀ h.lower
  refine ⟨_, ?_, h₂.trans ((force_eq _ _).trans (bind_eq _ _))⟩
  generalize polarSeries P terms a.lo = L at *
  constructor
  · change scaled P (L - 2) ≤ _
    rcases Nat.le_total L 2 with h₆ | h₆
    · rw [Nat.sub_eq_zero_of_le h₆]
      simpa [scaled] using polarIntegral_nonneg (h₀.trans h.lower)
    · refine scaled_le ?_
      rw [Nat.cast_sub h₆]
      push_cast
      have := mul_le_mul_of_nonneg_left b₁ hD.le
      linarith [err.2]
  · change _ ≤ scaled P (L + 3 + Nat.shiftRight (a.hi - a.lo) 3)
    refine le_scaled ?_
    have hle : a.lo ≤ a.hi := by
      have := (div_le_div_iff_of_pos_right hD).mp (h.lower.trans h.upper)
      exact_mod_cast this
    have s₁ := (shift_bounds (a.hi - a.lo) 3).2
    rw [Nat.cast_sub hle, show (2 : ℝ) ^ 3 = 8 by norm_num] at s₁
    have s₂ := mul_le_mul_of_nonneg_left (b₂.trans (add_le_add_right
      (div_le_div_of_nonneg_right (sub_le_sub_right h.upper (scaled P a.lo)) (by norm_num :
        (0 : ℝ) ≤ 8)) _)) hD.le
    have s₃ : 2 ^ P * (polarIntegral (scaled P a.lo) + (scaled P a.hi - scaled P a.lo) / 8)
        = 2 ^ P * polarIntegral (scaled P a.lo) + ((a.hi : ℝ) - a.lo) / 8 := by
      unfold scaled
      field_simp
    push_cast
    linarith [err.1]

theorem times_one (n : ℕ) : ((Span.one P).times n).Holds P n := by
  simpa using (Span.one_holds P).times n

/-- One vacuum polarization. -/
theorem photonTerm_gives {terms : Series} (hterms : ∀ a : ℕ, 4 * a ≤ 2 ^ P →
      |(polarSeries P terms a : ℝ) - 2 ^ P * polarIntegral (scaled P a)| ≤ 2)
    {d d' : Span} {s : Side} {Q q D : ℝ} (hQ : 0 < Q) (hD : D ≠ 0) (hq : q ^ 2 / D = Q ^ 2)
    (hd : d.Holds P D) (hd' : d'.Holds P (4 * D)) (hs : s.length.Holds P q)
    (hf : s.loop.Holds P (-4 * Real.log (decay Q) * Q / √(Q ^ 2 + 4))) :
    Gives P (12 * photonClosed Q + 20 / 3) (photonTerm P terms d d' s) := fun k hk => by
  unfold photonTerm at hk ⊢
  rw [bind_eq] at hk ⊢
  have hp := hs.mul hs
  rw [← sq] at hp
  cases hb : Nat.ble (Nat.mul 4 (s.length.mul P s.length).hi) d.lo
  · rw [hb, Bool.cond_false] at hk
    rw [Bool.cond_false]
    obtain ⟨w, hw, e₁⟩ := quotient_gives hd' hp _ hk
    rw [e₁, bind_eq, bind_eq] at hk
    rw [e₁, bind_eq, bind_eq]
    have e : 4 * D / q ^ 2 = 4 / Q ^ 2 := by
      have : q ^ 2 = Q ^ 2 * D := by rw [← hq, div_mul_cancel₀ _ hD]
      rw [this]
      field_simp
    rw [e] at hw
    have hg := hf.mul ((Span.one_holds P).add hw)
    refine ⟨_, ?_, rfl⟩
    have pos : 0 ≤ photonClosed Q := by
      rw [photonClosed_eq hQ]
      exact polarIntegral_nonneg (sq_nonneg Q)
    have eq := photonClosed_loop hQ
    rw [← eq]
    refine ((hw.times 4).add (hg.times 2)).sub (hw.mul hg) ?_
    push_cast
    linarith
  · rw [hb, Bool.cond_true] at hk
    rw [Bool.cond_true]
    obtain ⟨a, ha, e₁⟩ := quotient_gives hp hd _ hk
    rw [e₁] at hk
    rw [e₁]
    rw [hq] at ha
    obtain ⟨L, hL, e₂⟩ := seriesSpan_gives hterms ha _ hk
    rw [e₂, bind_eq]
    rw [← photonClosed_eq hQ] at hL
    refine ⟨_, ?_, rfl⟩
    have := (hL.times 12).add ((times_one 20).part (n := 3) (by norm_num))
    push_cast at this
    exact this

/-- **The sum of the three vacuum polarizations**, divided by `exp x ^ 4` in the lower form.
Unless it fails, the computation gives an enclosure. -/
theorem photonSum_gives {C : Constants} (hC : C.Valid) {S : Scale} {x r w : ℝ} (hr : 0 < r)
    (hw : 0 ≤ w) (hS : S.Holds C.bits x) {s : Fin 3 → Side}
    (hs : ∀ i, (s i).Holds C.bits S.up x (sideLen x r w i)) :
    Gives C.bits ((∑ i, photonClosed (sideLen x r w i)) / (if S.up then 1 else Real.exp x ^ 4))
      (photonSum C S (s 0) (s 1) (s 2)) := fun k hk => by
  have hQ : ∀ i, 0 < sideLen x r w i := fun i => by
    have h1 : 0 < ratioLen r w i := by
      fin_cases i
      · exact hr
      · exact one_pos
      · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr.le hw)
    exact mul_pos (Real.exp_pos x) h1
  have hterms := fun a h => hC.polar (a := a) h
  rw [photonSum_eq] at hk ⊢
  unfold plainPhotons at hk ⊢
  rw [force_eq, bind_eq, bind_eq] at hk ⊢
  set d : Span := bif S.up then S.square else Span.one C.bits with hd
  have hu : 0 < unit S.up x := by
    unfold unit
    split_ifs
    · exact Real.exp_pos x
    · exact one_pos
  have hdD : d.Holds C.bits (1 / unit S.up x ^ 2) := by
    have h1 := hS.square
    rw [hd]
    unfold unit
    revert h1
    cases S.up <;> intro h1
    · simpa using Span.one_holds C.bits
    · have e : Real.exp (-2 * x) = 1 / Real.exp x ^ 2 := by
        rw [one_div, ← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1
        push_cast
        ring
      rw [Bool.cond_true, ite_eq_left rfl, ← e]
      exact h1
  have hd4 : (d.times 4).Holds C.bits (4 * (1 / unit S.up x ^ 2)) := by
    simpa using hdD.times 4
  have term := fun i => photonTerm_gives hterms (hQ i) (one_div_pos.2 (pow_pos hu 2)).ne'
    (q := sideLen x r w i / unit S.up x) (by field_simp) hdD hd4 (hs i).length (hs i).loop
  obtain ⟨a, ha, e₁⟩ := term 0 _ hk
  rw [e₁] at hk ⊢
  obtain ⟨b, hb, e₂⟩ := term 1 _ hk
  rw [e₂] at hk ⊢
  obtain ⟨c, hc, e₃⟩ := term 2 _ hk
  rw [e₃, bind_eq] at hk ⊢
  have pos : ∀ i, 0 ≤ photonClosed (sideLen x r w i) := fun i => by
    rw [photonClosed_eq (hQ i)]
    exact polarIntegral_nonneg (sq_nonneg _)
  have hW := (((ha.add hb).add hc).sub (times_one 20) (by
    push_cast
    linarith [pos 0, pos 1, pos 2])).part (n := 12) (by norm_num)
  have e₄ : ((12 * photonClosed (sideLen x r w 0) + 20 / 3
      + (12 * photonClosed (sideLen x r w 1) + 20 / 3)
      + (12 * photonClosed (sideLen x r w 2) + 20 / 3) - ((20 : ℕ) : ℝ)) / ((12 : ℕ) : ℝ))
      = ∑ i, photonClosed (sideLen x r w i) := by
    rw [Fin.sum_univ_three]
    push_cast
    ring
  rw [e₄] at hW
  generalize ∑ i, photonClosed (sideLen x r w i) = Y at *
  generalize Span.part 12 _ = W at *
  have h2 := hS.square
  cases hup : S.up
  · rw [hup, Bool.cond_false] at hk
    rw [hup] at h2
    rw [Bool.cond_false]
    simp only [Bool.false_eq_true, ite_false] at h2 ⊢
    obtain ⟨y, hy, e₅⟩ := quotient_gives hW h2 _ hk
    rw [e₅] at hk ⊢
    obtain ⟨z, hz, e₆⟩ := quotient_gives hy h2 _ hk
    refine ⟨z, ?_, e₆⟩
    have e : Real.exp x ^ 4 = Real.exp (2 * x) * Real.exp (2 * x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e, ← div_div]
    exact hz
  · rw [hup, Bool.cond_true] at hk
    rw [Bool.cond_true]
    exact ⟨W, by simpa using hW, rfl⟩

end QED.FourLoop.SetFourA.Num.NodePhoton
end
