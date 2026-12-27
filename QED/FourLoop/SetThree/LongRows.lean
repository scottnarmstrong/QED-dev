/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LongRowsBound
public import QED.FourLoop.SetThree.LongRowsCut
public import QED.FourLoop.SetThree.LongRowsTableTwo

/-!
# The rows with one longitudinal photon

`LongRows n` holds for the irreducible graphs with one longitudinal and `n` other photons, for
`n = 0, 1, 2` (`longRows_zero`, `longRows_one`, `longRows_two`): the sum over all graphs and all
their photons is the sum over all places of a longitudinal photon in the graphs with `n` photons.

Both sides are sums of integrals of finitely many words. The words agree one by one, up to the names
of the photons; this is checked by the kernel (`match_zero`, `match_one`, `match_two`).
-/

public section

open Complex Matrix MeasureTheory
open QED.WickModel QED.OrderNine QED.Dirac QED.OneLoop
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree.Ward

namespace Long

theorem whole_zero : ∀ x ∈ [vertLoop], whole (atoms x) = true := by decide +kernel

theorem whole_one : ∀ x ∈ List.ofFn graphTwo, whole (atoms x) = true := by decide +kernel

theorem whole_two : ∀ x ∈ List.ofFn graphThree, whole (atoms x) = true := by decide +kernel

/-- The words with `Dia.check` are integrable. -/
theorem Env.fine_of_check {E : Env} {b : Bool → ℝ} {e : ℝ} {x : Bool → Pt} {z : Pt}
    (ho : E.X.Offsets 2 b e) (hq : E.q = pair b x) (hκ : E.κ = turn e z) {d : Dia}
    (hd : d.check = true) : E.Fine d := by
  refine MatIntegrable.sum fun t _ => ?_
  have h := check_integrable E ho hq hκ hd t
    (∏ k, (I * Mixed.norm 1 * (Minkowski.metric (t k).1 (t k).2 : ℂ)))
  simpa only [light, Finset.prod_mul_distrib] using h

/-- A real momentum is on the contour, with its energy as the offset. -/
theorem cv_eq_turn (p : Fin 4 → ℝ) : cv p = turn (p 0) (Fin.cons 0 fun j => p j.succ) := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp [cv, turn]

/-- **The rows follow from the matching of the words.** -/
theorem longRows_of {n : ℕ} (hn : n ≤ 2) {L : List LineGraph}
    (hm : ((cutList L).map Dia.rename).Perm ((placeList n).map Dia.rename))
    (hc : ∀ d ∈ cutList L, d.check = true) (hw : ∀ x ∈ L, whole (atoms x) = true) :
    LongRows n L := by
  intro P D Φ X e p' p μ hd hX hD ho z
  let E : Env := ⟨P, D, X, ext p' p, turn e z, μ⟩
  have hq : E.q = pair (fun o => (if o then p' else p) 0)
      fun o => Fin.cons 0 fun j => (if o then p' else p) j.succ :=
    funext fun o => cv_eq_turn _
  have hf (d : Dia) (h : d.check = true) : E.Fine d := Env.fine_of_check ho hq rfl h
  have hN : E.Nice := ⟨hd, ⟨_, _, _, z, ho, hq, rfl⟩, hf⟩
  obtain ⟨h1, h2⟩ := Env.cutList_total (E := E) (Φ := Φ) (e := e) (z := z) rfl rfl hX hD L hw
    fun d h => hf d (hc d h)
  refine ⟨h1, h2.trans ?_⟩
  rw [Env.total_eq hm, Env.placeList_total hN hn, smul_smul, mul_comm]

end Long

/-- **The rows without other photons.** -/
theorem longRows_zero : LongRows 0 [vertLoop] :=
  Long.longRows_of (by norm_num) Long.match_zero Long.check_zero Long.whole_zero

/-- **The rows with one other photon.** -/
theorem longRows_one : LongRows 1 (List.ofFn graphTwo) :=
  Long.longRows_of (by norm_num) Long.match_one Long.check_one Long.whole_one

/-- **The rows with two other photons.** -/
theorem longRows_two : LongRows 2 (List.ofFn graphThree) :=
  Long.longRows_of le_rfl Long.match_two Long.check_two Long.whole_two

end QED.FourLoop.SetThree.Ward

end
