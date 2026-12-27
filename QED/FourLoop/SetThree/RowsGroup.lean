/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsCheck4
public import QED.FourLoop.SetThree.RowsCheck5
public import QED.FourLoop.SetThree.RowsCheck6
public import QED.FourLoop.SetThree.RowsCheck7
public import QED.FourLoop.SetThree.RowsCheck8
public import QED.FourLoop.SetThree.RowsCheck9
public import QED.FourLoop.SetThree.RowsRaised
public import QED.FourLoop.SetThree.RowsLayout
public import QED.FourLoop.Results.GroupLimitThree

/-!
# Group III is the first-order change of the open-line vertex of order `e⁷`

`markedVertex_eq_varied`: at admissible regulators, for counterterms `D` renormalized on shell
through order `e⁴` and for `0 < ε ≤ 1`, the amplitude `markedVertex` of group III is, up to the
factor `1 / i`, the sum of `LineGraph.varied` over the 121 graphs of `graphThree`:
* each photon in turn is replaced by the photon with one renormalized vacuum polarization, with the
  counterterms `noLoopRemainder D s` at the vertices;
* each counterterm in turn is raised by one level, with the counterterms `withLineShares D s σ`.
Here `(s, σ)` are the shares `dressedLineShare P D`.

The two parts are `shapeAmplitude_marked` and `shapeAmplitude_raised`. The integrands with the
renormalized photon are integrable in the energy-first sense (`marked_integrable`).
-/

@[expose] public section

open QED.WickModel QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel
open QED.ChainPilot
open QED.ChainPilot.Mixed (Ends)
open QED.ChainPilot.KS (Physical)
open QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ThreeLoop (noLoopRemainder)
open QED.FourLoop.Shares (withLineShares)
open QED.FourLoop.Ring (renormalizedPhoton only_rows)
open Complex

namespace QED.FourLoop.Rows

theorem no_rows : ∀ n ∈ Finset.range 4, ((roster.rows n).all fun r => !decide (r.job = .III)) := by
  decide +kernel

/-- The places of the 825 rows. -/
def allPlaces : List Place := list4 ++ (list5 ++ (list6 ++ (list7 ++ (list8 ++ list9))))

/-- A number for each place. -/
def placeCode (x : Place) : ℕ := 100 * x.1.val + 10 * x.2.1.val + x.2.2.val

theorem all_nodup : allPlaces.Nodup := by
  refine List.Nodup.of_map placeCode ?_
  decide +kernel

theorem all_length : allPlaces.length = 825 := by decide +kernel

theorem card_places : Fintype.card Place = 825 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [← Finset.sum_mul, graph_count.1.1]
  norm_num

/-- Every graph with an insertion on one photon is a row of the campaign table. -/
theorem all_placed (x : Place) :
    ∃ (N : ℕ) (e : Entry N), Placed e (graphThree x.1) x.2.1 x.2.2 := by
  have h := complete_list all_nodup (all_length.trans card_places.symm) x
  simp only [allPlaces, List.mem_append] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨_, forall₂_exists pack4 h⟩
  · exact ⟨_, forall₂_exists pack5 h⟩
  · exact ⟨_, forall₂_exists pack6 h⟩
  · exact ⟨_, forall₂_exists pack7 h⟩
  · exact ⟨_, forall₂_exists pack8 h⟩
  · exact ⟨_, forall₂_exists pack9 h⟩

/-- The amplitude of the shape III is the sum of 825 integrals. -/
theorem shapeAmplitude_places (P : Params) (E : Ct) (p' p : Momentum) (ε : ℝ) (μ α β : Fin 4) :
    shapeAmplitude (fun C g => IsSetIII C g) P E p' p ε μ α β =
      (1 / I) * ∑ x : Place, term { P with ε } E p' p (α, β, μ) (graphThree x.1) x.2.1 x.2.2 := by
  rw [← raw_III_shape, by_rows roster (by decide) (by decide)]
  simp only [signed, Matrix.of_apply]
  refine congrArg _ ?_
  have h0 (n : ℕ) (hn : n ∈ Finset.range 4) : (only roster .III).rows n = [] := by
    change (roster.rows n).filter _ = []
    rw [List.filter_eq_nil_iff]
    intro r hr
    have := List.all_eq_true.mp (no_rows n hn) r hr
    simpa using this
  rw [← sum_list all_nodup (all_length.trans card_places.symm)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun n hn => by
      rw [h0 n hn]; rfl, zero_add]
  simp only [only_rows, allPlaces, List.map_append, List.sum_append, add_assoc]
  have k {n : ℕ} {es : List (Entry n)} {xs : List Place} (h : Pack es xs) :=
    congrArg List.sum (h.values { P with ε } E p' p (α, β, μ))
  exact congrArg₂ (· + ·) (k pack4) (congrArg₂ (· + ·) (k pack5) (congrArg₂ (· + ·) (k pack6)
    (congrArg₂ (· + ·) (k pack7) (congrArg₂ (· + ·) (k pack8) (k pack9)))))

/-- The first vertex of a graph is no counterterm of the electron line. -/
theorem three_first (i : Fin 121) : ((graphThree i).step 0).port ≠ none :=
  (three_layout i).1.2.2.2

variable {P : Params} {D : Ct}

/-- Changing the electron counterterms of level `1`, for all flavours by the same amount, keeps the
levels below `2` independent of the flavour. -/
theorem uniform_remainder (h : PowerCounting.Uniform (flavors P) D 2) (s : ℝ × ℝ × ℝ) :
    PowerCounting.Uniform (flavors P) (noLoopRemainder D s) 2 := by
  intro x j hj
  have := h x j hj
  by_cases h₁ : j = 1
  · subst h₁
    simp_all [noLoopRemainder, Graded.Counterterms.withLevel]
  · simpa [noLoopRemainder, Graded.Counterterms.withLevel, h₁] using this

theorem remainder_photon (D : Ct) (s : ℝ × ℝ × ℝ) : (noLoopRemainder D s).d₃ 0 = D.d₃ 0 := by
  simp [noLoopRemainder, Graded.Counterterms.withLevel]

/-- **The integrand of each graph with one renormalized photon is integrable** in the energy-first
sense, at every `0 < ε ≤ 1`. -/
theorem marked_integrable (h : Physical P) (hd : lower P D) (he : 0 < P.ε) (h1 : P.ε ≤ 1)
    (s : ℝ × ℝ × ℝ) (p' p : Momentum) (t : Ends) (i : Fin 121) (k : Fin (graphThree i).c) :
    jointEnergyFirstIntegrable (graphThree i).c fun ℓ =>
      (graphThree i).integrand P (noLoopRemainder D s)
        ((graphThree i).onPhoton P k (renormalizedPhoton P D)) p' p t.2.2 ℓ t.1 t.2.1 :=
  (sum_term p' p t _ k h hd he h1 (remainder_photon D s) (three_first i) fun a => by
    obtain ⟨N, e, he'⟩ := all_placed ⟨i, k, a⟩
    exact he'.regular h.toRegulated (uniform_remainder (PowerCounting.uniform hd _) s) he
      p' p t).1

/-- **The graphs of group III at finite regulators**: every photon of every graph of `graphThree`
replaced by the renormalized photon. -/
theorem shapeAmplitude_marked (h : Physical P) (hd : lower P D) (s : ℝ × ℝ × ℝ) {ε : ℝ}
    (he : 0 < ε) (h1 : ε ≤ 1) (p' p : Momentum) (μ α β : Fin 4) :
    shapeAmplitude (fun C g => IsSetIII C g) P (noLoopRemainder D s) p' p ε μ α β =
      (1 / I) * ∑ i, ∑ k, (graphThree i).marked { P with ε } (noLoopRemainder D s) D p' p
        (α, β, μ) k := by
  have h' : Physical { P with ε } :=
    ⟨⟨h.he, h.hm, h.hγ, h.hΛ, h.h₁, h.h₂, h.ha, h.hb⟩, h.hL, h.ht⟩
  have hd' : lower { P with ε } D := hd
  rw [shapeAmplitude_places]
  refine congrArg _ (sum_places (G := graphThree) h' hd' he h1 (remainder_photon D s) three_first
    p' p (α, β, μ) fun x => ?_)
  obtain ⟨N, e, he'⟩ := all_placed x
  exact he'.regular h'.toRegulated (uniform_remainder (PowerCounting.uniform hd' _) s) he p' p _

/-- **Group III is the first-order change of the open-line vertex of order `e⁷`**, at admissible
regulators and for `0 < ε ≤ 1`: the sum over the 121 graphs of `graphThree`, where each photon in
turn is replaced by the photon with one renormalized vacuum polarization and each counterterm in
turn is raised by one level. -/
theorem markedVertex_eq_varied (h : Physical P) (hd : lower P D) {ε : ℝ} (he : 0 < ε)
    (h1 : ε ≤ 1) (p' p : Momentum) (μ α β : Fin 4) :
    markedVertex P D p' p ε μ α β = (1 / I) * ∑ i, (graphThree i).varied { P with ε }
      (noLoopRemainder D (dressedLineShare P D).1)
      (withLineShares D (dressedLineShare P D).1 (dressedLineShare P D).2) D p' p (α, β, μ) := by
  simp only [LineGraph.varied, Finset.sum_add_distrib, mul_add]
  rw [← shapeAmplitude_marked h hd _ he h1, ← shapeAmplitude_raised]
  rfl

end QED.FourLoop.Rows

end
