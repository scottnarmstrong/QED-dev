/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordContinuation
public import QED.ThreeLoopE.SetEI1H8Inst
public import QED.ThreeLoopE.SetEI1H8Link
public import QED.ThreeLoopE.SetEI1WB2Conv

/-!
# The end of `I1H8`: from the units of the `u` step to the table `WB2`

The parts are combined for both charts.

* `UData`: the data of one unit of the `u` step: the input `E`, its value `m`, `F` after the first
  step, and the values `n₀`, `N₀`, `N` after the second step. `UData.Ok`: the two checks.
* `Fams`: the families of letters in `s` and in `g` on a box `(0, a) × (0, b)`.
* `UData.Ok.val`: on the box the input has the value `WB2Conv.unitVal`.
* `inVal`, `outVal`: the sums over the units with prefactors, before and after the two steps.
* `value_of`: if a function is `inVal` for all `s, g > 0` (the link), `outVal` is the table (the
  constants), and `inVal` and the table are analytic in each variable, then the function is the
  table for all `s, g > 0`.
-/

@[expose] public section

open Set MeasureTheory QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.H8

/-- The data of one unit of the `u` step. -/
structure UData where
  /-- The input. -/
  E : MwordPacked.Sum
  /-- The constant after the first step. -/
  m : MwordPacked.Sum
  /-- The words in `s`. -/
  F : Target
  /-- The value of the constant: numbers. -/
  n₀ : MwordPacked.Sum
  /-- The value of the constant: words in `g`. -/
  N₀ : Target
  /-- The values of the words in `s`. -/
  N : Nodes

/-- The two steps of a unit: `T`, `W` letters and words of the first step, `V` words of the second
step. -/
structure UData.Ok (T : MwordTable) (W V : Table) (u : UData) : Prop where
  /-- The first step. -/
  first : ∀ (σ : ℝ) (Λ : ℕ → ℝ), u.E.eval (keySeries (serV σ Λ T W)) =
    WordSeries.const (u.m.eval (digitProd (atomV Λ V))) + u.F.eval (atomV Λ V)
  /-- The second step for the constant. -/
  const : check V 5 u.m.shift u.n₀ u.N₀ = true
  /-- The second step for the words in `s`. -/
  nodes : ∀ {R A : ℕ → ℝ} {Z : List ℕ → ℝ}, Z [] = 1 →
    (∀ {E m : MwordPacked.Sum} {F : Target}, check V 5 E m F = true →
      E.eval (keyVal Z R) = m.eval (digitProd A) + F.value A Z) → Nodes.Ok R A Z u.F u.N

/-- The families of letters of the two steps on the box `(0, a) × (0, b)`. `c n s g` is letter `n`
of the first step, `d n g` that of the second step, `K g`, `L` are the kernels in `s` and in `g`,
and `Λ₀` the constant letters. -/
structure Fams (T T' : MwordTable) (a b : ℝ) (Λ₀ : ℕ → ℝ) (c : ℕ → ℝ → ℝ → ℝ) (d : ℕ → ℝ → ℝ)
    (K : ℝ → ℕ → ℝ → ℝ) (L : ℕ → ℝ → ℝ) : Prop where
  /-- The family in `s`. Its limits are the letters of the second step. -/
  fst : ∀ g ∈ Ioo 0 b, ∃ (σ : ℝ) (c' : ℕ → ℝ → ℝ),
    MwordFamily T a σ (fun n s => c n s g) c' (K g) (fun n => d n g)
  /-- The family in `g`. -/
  snd : ∃ (σ : ℝ) (d' : ℕ → ℝ → ℝ), MwordFamily T' b σ d d' L Λ₀

/-- The words in the kernels `K`, which are numbered from `1`. -/
noncomputable def kWord (K : ℕ → ℝ → ℝ) (y : ℝ) (v : List ℕ) : ℝ := mwordK K 0 (v.map Nat.pred) y

variable {T T' : MwordTable} {W V At : Table} {G : Gaps} {a b : ℝ} {Λ₀ : ℕ → ℝ}
  {c : ℕ → ℝ → ℝ → ℝ} {d : ℕ → ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ} {L : ℕ → ℝ → ℝ} {s g : ℝ}

/-- **The two steps for one unit**, on the box. -/
theorem UData.Ok.val {u : UData} (hu : u.Ok T W V) (hT : T.ok = true)
    (hL : W.Rows fun w _ _ => WordOk T (dec 5 w)) (hT' : T'.ok = true) (hG : G.Good T')
    (hV : V.Rows fun w d m => rowOk T' G V At w d m = true)
    (hL' : V.Rows fun w _ _ => WordOk T' (dec 5 w)) (Φ : Fams T T' a b Λ₀ c d K L)
    (hs : s ∈ Ioo 0 a) (hg : g ∈ Ioo 0 b) :
    u.E.eval (keyVal (kWord (K g) s) (wval₀ (fun n => c n s g) W)) =
      WB2Conv.unitVal (atomV Λ₀ At) (kWord (K g) s) (kWord L g) u.n₀ u.N₀ u.F u.N := by
  obtain ⟨σ, c', h1⟩ := Φ.fst g hg
  obtain ⟨τ, d', h2⟩ := Φ.snd
  have hc {E m : MwordPacked.Sum} {F : Target} (h : check V 5 E m F = true) :
      E.eval (keyVal (kWord L g) (atomV (fun n => d n g) V)) =
        m.eval (digitProd (atomV Λ₀ At)) + F.value (atomV Λ₀ At) (kWord L g) :=
    h2.packed_eq hT' hG hV hL' h hg
  have hZ : kWord L g [] = 1 := by simp [kWord]
  refine (h1.packed_of_eval hT hL (hu.first σ _) hs).trans ?_
  rw [← Sum.eval_shift hZ u.m, hc hu.const, WB2Conv.unitVal, ← (hu.nodes hZ hc).value]
  rfl

/-- Prefactors and units. A unit has the number of its constant. -/
abbrev UList := List ((ℝ → ℝ → ℝ) × List (ℕ × UData))

/-- The sum over the units before the two steps, as the link gives it. -/
noncomputable def inVal (W : Table) (us : UList) (Λ : ℕ → ℝ) (Y : List ℕ → ℝ) (s g : ℝ) : ℝ :=
  (us.map fun u => u.1 s g * esVal Λ W Y (u.2.map fun e => (e.1, e.2.E))).sum

/-- The sum over the units after the two steps. -/
noncomputable def outVal (us : UList) (A : ℕ → ℝ) (Y Z : List ℕ → ℝ) (s g : ℝ) : ℝ :=
  (us.map fun u => u.1 s g * (u.2.map fun e =>
    i1WB2Const e.1 * WB2Conv.unitVal A Y Z e.2.n₀ e.2.N₀ e.2.F e.2.N).sum).sum

/-- **The two steps for all units**, on the box. -/
theorem inVal_eq {us : UList} (hu : ∀ u ∈ us, ∀ e ∈ u.2, e.2.Ok T W V) (hT : T.ok = true)
    (hL : W.Rows fun w _ _ => WordOk T (dec 5 w)) (hT' : T'.ok = true) (hG : G.Good T')
    (hV : V.Rows fun w d m => rowOk T' G V At w d m = true)
    (hL' : V.Rows fun w _ _ => WordOk T' (dec 5 w)) (Φ : Fams T T' a b Λ₀ c d K L)
    (hs : s ∈ Ioo 0 a) (hg : g ∈ Ioo 0 b) :
    inVal W us (fun n => c n s g) (kWord (K g) s) s g =
      outVal us (atomV Λ₀ At) (kWord (K g) s) (kWord L g) s g := by
  refine congrArg _ (List.map_congr_left fun u h => ?_)
  rw [esVal, List.map_map]
  refine congrArg _ (congrArg _ (List.map_congr_left fun e he => ?_))
  exact congrArg _ ((hu u h e he).val hT hL hT' hG hV hL' Φ hs hg)

/-- Analytic in each variable on the quadrant. -/
def AnSep (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ s > 0, ∀ g > 0, AnalyticAt ℝ (F · g) s) ∧ ∀ s > 0, ∀ g > 0, AnalyticAt ℝ (F s) g

/-- **From the box to the quadrant.** -/
theorem value_of {F R B : ℝ → ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlink : ∀ s > 0, ∀ g > 0, F s g = R s g)
    (hbox : ∀ s ∈ Ioo 0 a, ∀ g ∈ Ioo 0 b, R s g = B s g) (hR : AnSep R) (hB : AnSep B) :
    ∀ᵐ x ∂i1fDlog2, F x.1 x.2 = B x.1 x.2 := by
  filter_upwards [ae_pos_ne] with x ⟨h1, h2, _⟩
  rw [hlink _ h1 _ h2]
  exact eq_of_eq_box ha hb hR.1 hR.2 hB.1 hB.2 hbox h1 h2

end QED.ThreeLoopE.H8

end
