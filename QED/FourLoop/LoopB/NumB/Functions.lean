/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Labels
public import QED.FourLoop.LoopB.NumB.Decays
public import QED.FourLoop.LoopB.NumB.Bounds.All
public import QED.FourLoop.LoopB.NumB.Bounds.Decay
public import QED.FourLoop.LoopB.NumB.Bounds.Decay2

/-!
# The bounds and the decay of the functions

* `exp_by`: **the bound of each function** for `x ≥ 1`, by `expB κ * x ^ (-expPw κ)`;
* `decay_by`: **the decay of each function** for `x → ∞`, with the fractions in `decay`.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Families
open QED.FourLoop.Passage.Leg

noncomputable section

/-- The two tables have the same labels. -/
theorem label_eq (i : Fin N) : labelAt Bounds.table i = label i := by
  have h : ∀ i : Fin N, Nat.beq (labelAt Bounds.table i) (label i) = true := by decide +kernel
  exact Nat.eq_of_beq_eq_true (h i)

/-- The constants of the bounds. -/
def expB : ℕ → ℚ := lookB Bounds.table

/-- The powers of the bounds. -/
def expPw : ℕ → ℕ := lookPw Bounds.table

/-- **The bound of each function.** -/
theorem exp_by (i : Fin N) : BoundBy (label i) (expB (label i)) (expPw (label i)) :=
  label_eq i ▸ Bounds.bound_by i

/-- The exponent of the function 2. -/
theorem own2 : NumberB.Decays [(0x366677777777757, 3, 4)] :=
  .single Bounds.decay2

/-- The exponent of the function 4. -/
theorem own4 : NumberB.Decays [(0x466677777777775, 3, 4)] :=
  .single Bounds.decay4

/-- The exponent of the function 20. -/
theorem own20 : NumberB.Decays [(0x466677787776775, 3, 4)] :=
  .single Bounds.decay20

/-- The exponent of the function 54. -/
theorem own54 : NumberB.Decays [(0x356677777777767, 3, 4)] :=
  .single Bounds.decay54

/-- The exponent of the function 57. -/
theorem own57 : NumberB.Decays [(0x466687777777775, 7, 4)] :=
  .single Bounds.decay57

/-- The exponent of the function 154, from its bound. -/
theorem own154 : NumberB.Decays [(0x366669999666666, 4, 1)] :=
  .of_bound (exp_by ⟨154, by decide⟩) (by decide +kernel)

/-- The labels of the functions with the exponents of their decay, in the order of the row. -/
def rows : List (ℕ × ℕ × ℕ) :=
  [(0x366667777777767, 3, 4), (0x366667777777776, 3, 4), (0x366677777777757, 3, 4),
   (0x466676777777677, 3, 4), (0x466677777777775, 3, 4), (0x366667777777677, 3, 4),
   (0x366668677777776, 3, 4), (0x366667768777767, 3, 4), (0x466677777677776, 3, 4),
   (0x366668688677776, 7, 4), (0x366667777687776, 3, 4), (0x366677777777767, 7, 4),
   (0x466677777777766, 3, 4), (0x466677778777766, 7, 4), (0x366667777787766, 3, 4),
   (0x366677776777767, 3, 4), (0x466667777777776, 3, 4), (0x466677777777776, 7, 4),
   (0x466677777777676, 3, 4), (0x466678777777676, 7, 4), (0x466677787776775, 3, 4),
   (0x466676877777677, 7, 4), (0x466677787686776, 7, 4), (0x466677778777676, 7, 4),
   (0x466676777777767, 3, 4), (0x366677778777666, 3, 4), (0x466676778777767, 7, 4),
   (0x366667877777776, 7, 4), (0x366678677777677, 7, 4), (0x366677777777667, 3, 4),
   (0x466676778777677, 7, 4), (0x466686777777676, 3, 4), (0x366667787777767, 7, 4),
   (0x466678777777766, 7, 4), (0x466676787777677, 7, 4), (0x366667877777767, 7, 4),
   (0x366667787777776, 7, 4), (0x466677777777677, 7, 4), (0x366677777777677, 7, 4),
   (0x366677787777667, 7, 4), (0x366667778777766, 3, 4), (0x366677779777666, 7, 4),
   (0x466676777877676, 3, 4), (0x366667779777766, 7, 4), (0x366687777777667, 7, 4),
   (0x366677778777667, 7, 4), (0x366687776777767, 7, 4), (0x366677877677777, 11, 4),
   (0x466676867767777, 3, 4), (0x466676877877666, 3, 4), (0x466676787777676, 3, 4),
   (0x366668688777676, 7, 4), (0x366668677687776, 3, 4), (0x466676877777766, 3, 4),
   (0x356677777777767, 3, 4), (0x466677877786776, 7, 4), (0x366676877777676, 3, 4),
   (0x466687777777775, 7, 4), (0x366677777667777, 3, 4), (0x366668777777767, 7, 4),
   (0x466667778777776, 7, 4), (0x366686986776766, 7, 4), (0x466677877677776, 7, 4),
   (0x466667777877676, 3, 4), (0x466686777777677, 7, 4), (0x366668777687766, 3, 4),
   (0x366668777777776, 7, 4), (0x466677787777676, 7, 4), (0x366668668777677, 3, 4),
   (0x466686877776676, 3, 4), (0x366677877777667, 7, 4), (0x466677778677776, 7, 4),
   (0x466677777677777, 7, 4), (0x366667778787766, 7, 4), (0x466667788776776, 7, 4),
   (0x366678777686766, 3, 4), (0x466687967766677, 7, 4), (0x366669678776776, 7, 4),
   (0x366667777867677, 3, 4), (0x466677877776776, 7, 4), (0x466686776877667, 3, 4),
   (0x466677877876666, 3, 4), (0x466677877777676, 7, 4), (0x466677877777677, 11, 4),
   (0x366677877677767, 7, 4), (0x466677686787766, 3, 4), (0x366677777677767, 3, 4),
   (0x366668877777766, 7, 4), (0x366669777777766, 7, 4), (0x466686866777767, 3, 4),
   (0x366677777677776, 3, 4), (0x466687777677776, 7, 4), (0x366667778777767, 7, 4),
   (0x466676887777676, 7, 4), (0x366667777887666, 3, 4), (0x466687777777676, 7, 4),
   (0x366667769777767, 7, 4), (0x466686777777767, 7, 4), (0x366678788676766, 7, 4),
   (0x366677777677677, 3, 4), (0x466676878777766, 7, 4), (0x466676888776676, 7, 4),
   (0x366678868776766, 7, 4), (0x466686877777676, 7, 4), (0x366676887667777, 7, 4),
   (0x366678877686766, 7, 4), (0x366668777777766, 3, 4), (0x466686877876676, 7, 4),
   (0x466677878676776, 7, 4), (0x366687866787766, 7, 4), (0x466676977777766, 7, 4),
   (0x466667878876676, 7, 4), (0x366678786776767, 7, 4), (0x366677777677777, 7, 4),
   (0x366678786786766, 7, 4), (0x366687777677767, 7, 4), (0x366668778777766, 7, 4),
   (0x466678966776767, 7, 4), (0x366668778677676, 3, 4), (0x366667878786766, 7, 4),
   (0x466676878777676, 7, 4), (0x466667877877676, 7, 4), (0x466676788777676, 7, 4),
   (0x466688967766667, 7, 4), (0x466676977777676, 7, 4), (0x366668777687776, 7, 4),
   (0x466697877677666, 7, 4), (0x466677967786766, 7, 4), (0x466677698776676, 7, 4),
   (0x366668887686766, 7, 4), (0x466676777887666, 3, 4), (0x366667786877676, 3, 4),
   (0x366676977667777, 7, 4), (0x366677887686766, 7, 4), (0x366667878667776, 3, 4),
   (0x366678777777667, 7, 4), (0x366686976676777, 7, 4), (0x366687867686766, 3, 4),
   (0x366669768677767, 7, 4), (0x466687866787666, 3, 4), (0x366678676977676, 3, 4),
   (0x366686966877667, 7, 4), (0x466678886766766, 3, 4), (0x466678697876666, 7, 4),
   (0x366668877767766, 3, 4), (0x366668878866666, 3, 4), (0x366668787777766, 7, 4),
   (0x366687878686666, 7, 4), (0x366688779676666, 7, 4), (0x366668878676766, 3, 4),
   (0x466689686767766, 7, 4), (0x366676878667777, 7, 4), (0x466686698686676, 7, 4),
   (0x466686887866667, 7, 4), (0x366669999666666, 4, 1)]

theorem rows_ok : NumberB.Decays rows :=
  Decays.of_allIn
  (.append part0_ok (.append part1_ok (.append part2_ok (.append part3_ok (.append own2 (.append
    own4 (.append own20 (.append own54 (.append own57 own154)))))))))
    (by decide +kernel)

theorem rows_labels : rows.map Prod.fst = labels := by
  decide +kernel

/-- The exponents of the decay, as fractions. -/
def decay : List (ℕ × ℕ) := rows.map Prod.snd

theorem decay_pos (i : Fin N) : 0 < (Stored.decOf decay i 0).2 :=
  decOf_pos (by decide +kernel) (i.2.trans_eq (by decide +kernel))

/-- **The decay of each function.** -/
theorem decay_by (i : Fin N) :
    DecayBy (label i) ((Stored.decOf decay i 0).1 / (Stored.decOf decay i 0).2) :=
  rows_ok.at' rows_labels (i.2.trans_eq labels_length.symm)

end

end QED.FourLoop.LoopB.NumB
