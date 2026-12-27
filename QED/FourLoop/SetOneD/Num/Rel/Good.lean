/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.Link
public import QED.FourLoop.SetOneD.Num.Rel.ExistA
public import QED.FourLoop.SetOneD.Num.Rel.ExistB
public import QED.FourLoop.SetOneD.Num.Rel.ExistC
public import QED.FourLoop.SetOneD.Num.Rel.ExistD
public import QED.FourLoop.SetOneD.Num.Rel.ExistE
public import QED.FourLoop.SetOneD.Num.Rel.ExistF
public import QED.FourLoop.SetOneD.Num.Rel.ExistG
public import QED.FourLoop.SetOneD.Num.Rel.ExistH
public import QED.FourLoop.SetOneD.Num.Rel.ExistI
public import QED.FourLoop.SetOneD.Num.Rel.ExistJ

/-!
# The conditions of the kernel checks for the sectors of group I(d)

`prob_good`: for the dimensions of the statement and `s > 0` all labels of the 44 sectors have
values. `relation_of_check`: a certificate for these sectors is a relation of the statement.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num.Rel

deriving instance DecidableEq for Var, Sec

theorem irr_of_mem {d : ℝ} (hd : d ∈ Dims) : Irr d := fun q h =>
  hd.2.2 ⟨q, by exact_mod_cast h.symm⟩

theorem prob_fine {d t : ℝ} (hd : Irr d) (ht : 0 < t) :
    ∀ k < prob.secs.length, prob.Fine d t k := by
  intro k hk
  have hk' : k < 44 := hk
  interval_cases k
  · exact fine0 hd ht
  · exact fine1 hd ht
  · exact fine2 hd ht
  · exact fine3 hd ht
  · exact fine4 hd ht
  · exact fine5 hd ht
  · exact fine6 hd ht
  · exact fine7 hd ht
  · exact fine8 hd ht
  · exact fine9 hd ht
  · exact fine10 hd ht
  · exact fine11 hd ht
  · exact fine12 hd ht
  · exact fine13 hd ht
  · exact fine14 hd ht
  · exact fine15 hd ht
  · exact fine16 hd ht
  · exact fine17 hd ht
  · exact fine18 hd ht
  · exact fine19 hd ht
  · exact fine20 hd ht
  · exact fine21 hd ht
  · exact fine22 hd ht
  · exact fine23 hd ht
  · exact fine24 hd ht
  · exact fine25 hd ht
  · exact fine26 hd ht
  · exact fine27 hd ht
  · exact fine28 hd ht
  · exact fine29 hd ht
  · exact fine30 hd ht
  · exact fine31 hd ht
  · exact fine32 hd ht
  · exact fine33 hd ht
  · exact fine34 hd ht
  · exact fine35 hd ht
  · exact fine36 hd ht
  · exact fine37 hd ht
  · exact fine38 hd ht
  · exact fine39 hd ht
  · exact fine40 hd ht
  · exact fine41 hd ht
  · exact fine42 hd ht
  · exact fine43 hd ht

theorem prob_le (k : ℕ) : (prob.sec k).N + (prob.sec k).M ≤ 9 := by
  by_cases hk : k < 44
  · have h : ∀ k < 44, (prob.sec k).N + (prob.sec k).M ≤ 9 := by decide +kernel
    exact h k hk
  · have h : prob.secs.length = 44 := rfl
    rw [Prob.sec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

/-- **All labels of the sectors have values.** -/
theorem prob_good {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : prob.Good d s where
  pos := by have := hd.1; linarith
  irr := irr_of_mem hd
  nonneg := hs.le
  le := prob_le
  fine := prob_fine (irr_of_mem hd) hs

theorem same_sectors : Same prob sectors := by
  constructor <;> decide +kernel

/-- **The value of a packed label** of the sectors, with a factor `2` for each numerator. -/
theorem stands {κ : ℕ} (h : Proper sectors κ) :
    Stands prob κ (2 ^ deg (unpack sectors κ)) (unpack sectors κ) := by
  refine ⟨by positivity, (same_sectors.sec h.1).2, fun d hd s hs => ?_⟩
  have hG := prob_good hd hs
  have h1 := value_eq same_sectors h hG.pos (hG.fine _ h.1)
  rwa [prob_sq] at h1

/-- **A certificate for the sectors is a relation of the statement.** -/
theorem relation_of_check {W D : ℕ} {T : T} {E : List (ℕ × List (ℕ × ℕ × ℤ))}
    {l : List (Stp prob)} (hE : ∀ p ∈ E, Proper sectors p.1) (hc : check W D T E l = true) :
    Expands (fun _ _ => 0) (combOf sectors false E) :=
  expands_of_check same_sectors (fun _ _ => prob_sq) (fun _ hd _ hs => prob_good hd hs) hE hc

end QED.FourLoop.QuenchedLoop.Num.Rel
