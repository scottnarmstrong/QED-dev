/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceWordsOne
public import QED.FourLoop.SetOneD.TraceWordsTwo
public import QED.FourLoop.SetOneD.TraceWordsThree
public import QED.FourLoop.SetOneD.TraceWordsFour
public import QED.FourLoop.SetOneD.ElectronSchwinger

/-!
# The traces of the words with two photons

`traceStatement` proves `TraceStatement`: the trace of every word with two photons, contracted over
all polarizations, is given by `traceTable`.
-/

@[expose] public section
open QED.WickModel
namespace QED.FourLoop.QuenchedLoop.Trace
noncomputable section
open Complex QED.Algebra.DiracTrace
open QED.PowerCounting
open QED.PowerCounting.Plane (point)
open QED.FourLoop.Turn QED.FourLoop.QuenchedLoop.Euclid
open QED.FourLoop.QuenchedLoop.Electron

theorem words_agree {l : List (Letter 2)} (h : l ∈ loopWords 2 0) :
    agrees (rawTable l) (target l) = true := by
  rw [bare_words.1, List.mem_toFinset, List.mem_append] at h
  rcases h with h | h
  · rw [← List.take_append_drop 8 bareWords, List.mem_append] at h
    exact h.elim (words_one l) (words_two l)
  · rw [← List.take_append_drop 8 (bareWords.map _), List.mem_append] at h
    exact h.elim (words_three l) (words_four l)

theorem words_closed : ∀ l ∈ loopWords 2 0, Closed (vertices l).flatten := by
  decide +kernel

theorem dot_point (v w : Vec) :
    dotV (point (turnPlane I) 0 v) (point (turnPlane I) 0 w) = (dotE v w : ℂ) := by
  have h (v : Vec) (μ : Fin 4) :
      point (turnPlane I) 0 v μ = (if μ = 0 then I else 1) * v μ := by
    refine Fin.cases ?_ (fun j => ?_) μ <;>
      simp [point, turnPlane, Matrix.mulVec_diagonal, QED.ChainProof.RepsIntBB.cv, Fin.succ_ne_zero]
  simp only [dotV, h, dotE, Fin.sum_univ_four, Minkowski.metric]
  simp
  linear_combination -(v 0 * w 0 : ℂ) * I_sq

/-- **The traces of the words with two photons.** -/
theorem traceStatement : TraceStatement := by
  intro l hl x q κ
  have hlen : l.length = 5 := length_word hl
  rw [word_trace l (words_closed l hl)]
  have hG (i j : ℕ) : dotV (turned x ![0, κ, 0, 0] q l i) (turned x ![0, κ, 0, 0] q l j) =
      (dotE (lineAfter x ![0, κ, 0, 0] q (l.take i))
        (lineAfter x ![0, κ, 0, 0] q (l.take j)) : ℂ) := dot_point _ _
  simp only [hG]
  rw [agrees_eval (fun i j => by simp only [dotE, mul_comm]) (words_agree hl), hlen]
  have hd : ∏ j ∈ Finset.range (5 + 1), ((den x ![0, κ, 0, 0] q l j : ℂ))⁻¹ =
      ((∏ i : Fin 9 with i < 6, (dotE (lineMom (lineRow l) (lineExt l) κ (joined (x, q)) i)
        (lineMom (lineRow l) (lineExt l) κ (joined (x, q)) i) + 1)⁻¹ : ℝ) : ℂ) := by
    have h1 : ∏ i : Fin 9 with i < 6, (dotE (lineMom (lineRow l) (lineExt l) κ (joined (x, q)) i)
        (lineMom (lineRow l) (lineExt l) κ (joined (x, q)) i) + 1)⁻¹ =
        ∏ i : Fin 9 with i < 6, (den x ![0, κ, 0, 0] q l i)⁻¹ := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [lineMom_after l κ (x, q) (Finset.mem_filter.mp hi).2, den, sq4, dotE]
      simp only [sq]
    have h2 : (Finset.univ.filter fun i : Fin 9 => i < 6) = {0, 1, 2, 3, 4, 5} := by decide
    rw [h1, h2]
    simp [Finset.prod_range_succ]
    ring
  have ht : evalTable (fun i j => (dotE (lineAfter x ![0, κ, 0, 0] q (l.take i))
      (lineAfter x ![0, κ, 0, 0] q (l.take j)) : ℂ)) (target l) =
      ((-4 * tableSum l (pairProduct (lineMom (lineRow l) (lineExt l) κ (joined (x, q)))) : ℝ) :
        ℂ) := by
    have hs := (traceTable_spec l hl).2
    rw [target, tableSum]
    generalize traceTable l = T at hs
    induction T with
    | nil => simp [evalTable]
    | cons r T ih =>
      have h1 := ih fun s hs' => hs s (List.mem_cons_of_mem _ hs')
      have h2 : evalPairs (fun i j => (dotE (lineAfter x ![0, κ, 0, 0] q (l.take i))
          (lineAfter x ![0, κ, 0, 0] q (l.take j)) : ℂ))
            (r.2.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
          (pairProduct (lineMom (lineRow l) (lineExt l) κ (joined (x, q))) r.2 : ℂ) := by
        rw [evalPairs, pairProduct, ← Complex.ofRealHom_eq_coe, map_list_prod, List.map_map,
          List.map_map]
        refine congrArg _ (List.map_congr_left fun p hp => ?_)
        obtain ⟨a, b⟩ := (hs r List.mem_cons_self).2.2 p hp
        simp only [Function.comp_apply, lineMom_after l κ (x, q) a, lineMom_after l κ (x, q) b,
          Complex.ofRealHom_eq_coe]
      simp only [evalTable, List.map_cons, List.sum_cons] at h1 ⊢
      rw [h1, h2]
      push_cast
      ring
  rw [hd, ht]
  push_cast
  ring

end
end QED.FourLoop.QuenchedLoop.Trace
end
