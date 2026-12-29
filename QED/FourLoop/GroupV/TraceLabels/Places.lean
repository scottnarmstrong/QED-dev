/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.Factors
public import QED.FourLoop.LineTrace.Parts

/-!
# From the lists of the runs to the terms

A run gives the value of a sum over a list of electron lines with weights.

* `agree`, `partValue_num`: the numbers of the lines matter only at the lines of the word;
* `factorLabels_places`: a factor of a term from the list of its run;
* `terms_places`, `terms_of_run`: the terms with one factor from the list of their run;
* `reading_of_parts`: the whole reading from the runs of its parts.
-/

@[expose] public section

open Finset QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.LineTrace hiding Point
open QED.FourLoop.LineTrace (Point)
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.TraceLabels

/-! ### The numbers of the lines -/

/-- `num` and `num'` agree at the lines of the word and of its words with a transfer point. -/
def agree (num num' : List (ℕ × ℤ) → ℕ) (v : List Point) : Bool :=
  (v :: (List.range (v.length - 1)).map fun g => v.insertIdx (g + 1) .kick).all fun w =>
    (List.range (w.length - 1)).all fun e => Nat.beq (num (lineAt w e)) (num' (lineAt w e))

section
variable {C : Type*} [CommRing C] (Δ : Data C) {num num' : List (ℕ × ℤ) → ℕ}

private theorem lineInv_num {w : List Point}
    (h : ∀ e < w.length - 1, num (lineAt w e) = num' (lineAt w e)) :
    lineInv Δ num w = lineInv Δ num' w := by
  have h1 : lineNos num w = lineNos num' w := List.map_congr_left fun e he =>
    h e (List.mem_range.1 he)
  rw [lineInv, lineInv, h1]

private theorem agree_spec {v : List Point} (h : agree num num' v = true) :
    lineInv Δ num v = lineInv Δ num' v ∧ ∀ g < v.length - 1,
      lineInv Δ num (v.insertIdx (g + 1) .kick) = lineInv Δ num' (v.insertIdx (g + 1) .kick) := by
  rw [agree, List.all_eq_true] at h
  have key (w) (hw : w ∈ v :: (List.range (v.length - 1)).map fun g => v.insertIdx (g + 1) .kick) :
      lineInv Δ num w = lineInv Δ num' w :=
    lineInv_num Δ fun e he => Nat.eq_of_beq_eq_true (List.all_eq_true.1
      (h w hw) e (List.mem_range.2 he))
  exact ⟨key v List.mem_cons_self, fun g hg => key _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨g,
    List.mem_range.2 hg, rfl⟩))⟩

private theorem reading_num {v : List Point} (h : agree num num' v = true) :
    reading Δ num v = reading Δ num' v := by
  obtain ⟨h1, h2⟩ := agree_spec Δ h
  simp only [reading, h1]
  congr 2
  exact List.map_congr_left fun g hg => by rw [h2 g (List.mem_range.1 hg)]

private theorem lineValue_num {v : List Point} (h : agree num num' v = true) :
    lineValue Δ num v = lineValue Δ num' v := by
  simp only [lineValue, reading_num Δ h, (agree_spec Δ h).1]

/-- The value of a part of a word depends only on the numbers of its lines. -/
theorem partValue_num {v : List Point} (h : agree num num' v = true) (r : Bool)
    {gs : List ℕ} (hg : ∀ g ∈ gs, g < v.length - 1) :
    partValue Δ num v r gs = partValue Δ num' v r gs := by
  obtain ⟨h1, h2⟩ := agree_spec Δ h
  simp only [partValue, h1]
  congr 2
  exact List.map_congr_left fun g h => by rw [kickValue, kickValue, h2 g (hg g h)]

/-- **The sum over a list of lines, with other numbers of the lines.** -/
private theorem places_num {l : List (ℤ × List Point)}
    (h : (l.all fun y => agree num num' y.2) = true) :
    (l.map fun y => (y.1 : C) * reading Δ num y.2).sum = (l.map fun y =>
      (y.1 : C) * reading Δ num' y.2).sum :=
  congrArg List.sum (List.map_congr_left fun y hy =>
    by rw [reading_num Δ (List.all_eq_true.1 h y hy)])

/-- The parts of a run make up the whole: transfer zero once, each place of the transfer once. -/
def partsOk (v : List Point) (ps : List (Bool × List ℕ)) : Bool :=
  Nat.beq (ps.map fun p => if p.1 then 1 else 0).sum 1 && decide ((ps.flatMap Prod.snd).Perm
    (List.range (v.length - 1)))

/-- **The reading from its parts.** `g p` is the value of the part `p` from its run. -/
theorem reading_of_parts {v : List Point} (m : ℤ) {ps : List (Bool × List ℕ)}
    (hp : partsOk v ps = true) (g : Bool × List ℕ → C)
    (hg : ∀ p ∈ ps, (m : C) * partValue Δ num v p.1 p.2 = g p) :
    (m : C) * reading Δ num v = (ps.map g).sum := by
  rw [partsOk, Bool.and_eq_true, decide_eq_true_eq] at hp
  rw [← reading_parts Δ num v (Nat.eq_of_beq_eq_true hp.1) hp.2, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left hg)

end

/-! ### Factors and terms -/

/-- The list of a run with the weight `m` for the words of the factor `x`. -/
def linesOf (m : ℤ) (x : ReadingFactor) :
    List (ℤ × List Point) := (factorWords x).map fun v => (m, v.map toLinePoint)

noncomputable section
variable {q M : ℕ} {mask : Fin q → Finset Photon} {D : Fin 5 → Fin 5 →
  MvPolynomial (Fin (4 + q + M)) ℝ}
  {Δ : Data (LabelSum (4 + q + M))} {num : List (ℕ × ℤ) → ℕ} {d : ℝ}

/-- **A factor of a term from the list of its run.** -/
theorem factorLabels_places (h : Matches mask D Δ num d) (hi : Function.Injective mask)
    {x : ReadingFactor} {n : ℕ} {v₀ : List (Word.Point 4)} (hx : FactorFits mask x n v₀)
    {l : List (ℤ × List Point)} (hl : l.Perm (linesOf 1 x)) :
    factorLabels mask D d x = ((1 / 2 : ℝ) ^ ReadingFactor.twos x n) •
      (photonMonomial M v₀ * (l.map fun y => (y.1 : LabelSum (4 + q + M)) *
        lineValue Δ num y.2).sum) := by
  rw [factorLabels_eq h hi hx, (hl.map _).sum_eq, linesOf, List.map_map]
  congr 4
  funext v
  simp

/-- The term with the coefficient `m` and one vertex at the place `p` of the word `w`, without
unit points. -/
def bare (m : ℤ) (w : List Photon) (p : ℕ) : ReadingTerm := ((m : ℚ), [.vertex true w p 0 0])

/-- **The terms with one factor** of one run; `ks` are their coefficients, words and places of the
vertex. -/
theorem terms_places (h : Matches mask D Δ num d) (hi : Function.Injective mask)
    {ks : List (ℤ × List Photon × ℕ)} {n : ℕ} {v₀ : List (Word.Point 4)}
    (hx : ∀ k ∈ ks, FactorFits mask (.vertex true k.2.1 k.2.2 0 0) n v₀) {l : List (ℤ × List Point)}
    (hl : l.Perm (ks.flatMap fun k => linesOf k.1 (.vertex true k.2.1 k.2.2 0 0))) :
    (ks.map fun k => termLabels mask D d (bare k.1 k.2.1 k.2.2)).sum = ((1 / 2 : ℝ) ^ (n + 2)) •
      (photonMonomial M v₀ * (l.map fun y => (y.1 : LabelSum (4 + q + M)) *
        reading Δ num y.2).sum) := by
  rw [(hl.map _).sum_eq, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    ← List.sum_map_mul_left, List.smul_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  have hpr (v) (hv : v ∈ factorWords (.vertex true k.2.1 k.2.2 0 0)) : Point.probe ∈ v.map
      toLinePoint :=
    (List.mem_map_of_injective toLinePoint_injective (a := Word.Point.external)).2
      (((hx k hk).external v hv).2 rfl)
  have h1 : (((factorWords (.vertex true k.2.1 k.2.2 0 0)).map fun v =>
    lineValue Δ num (v.map toLinePoint)) : List (LabelSum (4 + q + M))) =
      (factorWords (.vertex true k.2.1 k.2.2 0 0)).map fun v => reading Δ num (v.map toLinePoint) :=
    List.map_congr_left fun v hv => by rw [lineValue, ite_eq_left (hpr v hv)]
  have h2 : ((k.1 : ℚ) * ([ReadingFactor.vertex true k.2.1 k.2.2 0 0].map
    ReadingFactor.ratUnit).prod : ℚ) = k.1 := by simp [ReadingFactor.ratUnit]
  rw [termLabels, bare, h2, List.map_singleton, List.prod_singleton, factorLabels_eq h hi (hx k hk),
    h1, ReadingFactor.twos]
  simp only [Function.comp_def, linesOf, List.map_map, List.sum_map_mul_left, Rat.cast_intCast]
  rw [smul_comm, ← mul_smul_comm, ← map_intCast (algebraMap ℝ (LabelSum (4 + q + M))),
    ← Algebra.smul_def]

/-- **The same with the numbers `num'` of the lines from the run**, which agree at the lines of
its words. -/
theorem terms_of_run (h : Matches mask D Δ num d) (hi : Function.Injective mask)
    {ks : List (ℤ × List Photon × ℕ)} {n : ℕ} {v₀ : List (Word.Point 4)}
    (hx : ∀ k ∈ ks, FactorFits mask (.vertex true k.2.1 k.2.2 0 0) n v₀) {l : List (ℤ × List Point)}
    (hl : l.Perm (ks.flatMap fun k => linesOf k.1 (.vertex true k.2.1 k.2.2 0 0)))
    {num' : List (ℕ × ℤ) → ℕ} (hn : (l.all fun y => agree num' num y.2) = true) :
    (ks.map fun k => termLabels mask D d (bare k.1 k.2.1 k.2.2)).sum = ((1 / 2 : ℝ) ^ (n + 2)) •
      (photonMonomial M v₀ * (l.map fun y => (y.1 : LabelSum (4 + q + M)) *
        reading Δ num' y.2).sum) := by
  rw [places_num Δ hn]
  exact terms_places h hi hx hl

end

end QED.FourLoop.GroupV.TraceLabels

end
