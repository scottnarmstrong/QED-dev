/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceMassForm
public import QED.FourLoop.SetOneD.TraceProof

/-!
# The traces of the words with mass insertions

`massTraceStatement` proves `MassTraceStatement`: the trace of every word with one photon and one
mass insertion, or with one or two mass insertions and no photon, contracted over all
polarizations, is given by `massTable`.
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

variable {n : ℕ}

/-- The table of a word with mass insertions, with the constant of `MassTraceStatement`. -/
def massTarget (l : List (Letter n)) : List (ℤ × List (ℕ × ℕ)) :=
  (massTable l).map fun r => (-4 * (-1) ^ n * r.1, r.2.map fun p => ((p.1 : ℕ), (p.2 : ℕ)))

/-- What the kernel checks for a word. -/
def Checked (l : List (Letter n)) : Prop :=
  Closed (vertices l).flatten ∧ agrees (rawTable l) (massTarget l) = true

instance (l : List (Letter n)) : Decidable (Checked l) := by
  unfold Checked
  infer_instance

theorem checked_one : ∀ l ∈ loopWords 1 1, Checked l := by decide +kernel

theorem checked_single : ∀ l ∈ loopWords 0 1, Checked l := by decide +kernel

theorem checked_double : ∀ l ∈ loopWords 0 2, Checked l := by decide +kernel

theorem leg_wide (l : List (Letter n)) : Letter.leg ∈ l.map wide ↔ Letter.leg ∈ l := by
  rw [List.mem_map]
  constructor
  · rintro ⟨b, hb, h⟩
    cases b <;> simp_all [wide]
  · exact fun h => ⟨_, h, rfl⟩

theorem count_wide (l : List (Letter 1)) :
    (l.map wide).count (Letter.light (0 : Fin 2)) = l.count (Letter.light 0) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    congr 1
    cases b with
    | light i => rw [Subsingleton.elim i 0]; simp [wide]
    | leg => simp [wide]
    | mass => simp [wide]

/-- The electron lines are those of the word. -/
theorem massMom_after (hn : n ≤ 1) (l : List (Letter n)) (κ : ℝ) (z : Vec × (Fin n → Vec))
    {i : Fin 9} (hi : (i : ℕ) < 6) :
    massMom l κ z i = lineAfter z.1 ![0, κ, 0, 0] z.2 (l.take i) := by
  have h0 : massExt l i = if Letter.leg ∈ l.take i then 0 else 1 := by
    simp only [massExt, lineExt, hi, ite_true, ← List.map_take, leg_wide]
  have h1 : massRow l i = ![1, openAt ((l.take i).map wide) 0, openAt ((l.take i).map wide) 1] := by
    simp only [massRow, lineRow, hi, ite_true, ← List.map_take]
  funext μ
  rw [massMom, lineMom, h0, h1]
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · have h2 : Electron.placed z = ![z.1, 0, 0] := by
      funext a
      fin_cases a <;> rfl
    rw [h2]
    simp only [lineAfter, Fin.sum_univ_three, Pi.add_apply, Finset.univ_eq_empty,
      Finset.sum_empty, Matrix.cons_val]
    split_ifs <;> simp
  · have h2 : Electron.placed z = ![z.1, z.2 0, 0] := by
      funext a
      fin_cases a <;> rfl
    rw [h2]
    simp only [lineAfter, Fin.sum_univ_three, Pi.add_apply, Fin.sum_univ_one, openAt, count_wide,
      Matrix.cons_val]
    split_ifs <;> simp <;> ring

/-- **The trace of a word whose table has been checked.** -/
theorem trace_checked (hn : n ≤ 1) {l : List (Letter n)} {m c : ℕ} (hm : m ≤ 6)
    (hs : TableSpec m c l) (hc : Checked l) (z : Vec × (Fin n → Vec)) (κ : ℝ) :
    ∑ a, (Minkowski.metric a a : ℂ) * wordTraceAt a 1 z.1 ![0, κ, 0, 0] z.2 l =
      ((-4 * (-1) ^ n * massSum l (pairProduct (massMom l κ z)) *
        ∏ i ∈ Finset.univ.filter fun i : Fin 9 => (i : ℕ) < m,
          (dotE (massMom l κ z i) (massMom l κ z i) + 1)⁻¹ : ℝ) : ℂ) := by
  obtain ⟨hlen, -, hs⟩ := hs
  rw [word_trace l hc.1]
  have hG (i j : ℕ) : dotV (turned z.1 ![0, κ, 0, 0] z.2 l i) (turned z.1 ![0, κ, 0, 0] z.2 l j) =
      (dotE (lineAfter z.1 ![0, κ, 0, 0] z.2 (l.take i))
        (lineAfter z.1 ![0, κ, 0, 0] z.2 (l.take j)) : ℂ) := dot_point _ _
  simp only [hG]
  rw [agrees_eval (fun i j => by simp only [dotE, mul_comm]) hc.2, hlen]
  have hd : ∏ j ∈ Finset.range m, ((den z.1 ![0, κ, 0, 0] z.2 l j : ℂ))⁻¹ =
      ((∏ i ∈ Finset.univ.filter fun i : Fin 9 => (i : ℕ) < m,
        (dotE (massMom l κ z i) (massMom l κ z i) + 1)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine (Finset.prod_bij (fun (i : Fin 9) _ => (i : ℕ)) (fun i hi => ?_)
      (fun i _ j _ h => Fin.ext h) (fun j hj => ?_) fun i hi => ?_).symm
    · exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · have := Finset.mem_range.mp hj
      exact ⟨⟨j, by omega⟩, by simpa using this, rfl⟩
    · have h6 : (i : ℕ) < 6 := (Finset.mem_filter.mp hi).2.trans_le hm
      rw [massMom_after hn l κ z h6, den, sq4, dotE]
      simp only [sq]
      push_cast
      rfl
  have ht : evalTable (fun i j => (dotE (lineAfter z.1 ![0, κ, 0, 0] z.2 (l.take i))
      (lineAfter z.1 ![0, κ, 0, 0] z.2 (l.take j)) : ℂ)) (massTarget l) =
      ((-4 * (-1) ^ n * massSum l (pairProduct (massMom l κ z)) : ℝ) : ℂ) := by
    rw [massTarget, massSum]
    generalize massTable l = T at hs
    induction T with
    | nil => simp [evalTable]
    | cons r T ih =>
      have h1 := ih fun s hs' => hs s (List.mem_cons_of_mem _ hs')
      have h2 : evalPairs (fun i j => (dotE (lineAfter z.1 ![0, κ, 0, 0] z.2 (l.take i))
          (lineAfter z.1 ![0, κ, 0, 0] z.2 (l.take j)) : ℂ))
            (r.2.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
          (pairProduct (massMom l κ z) r.2 : ℂ) := by
        rw [evalPairs, pairProduct, ← Complex.ofRealHom_eq_coe, map_list_prod, List.map_map,
          List.map_map]
        refine congrArg _ (List.map_congr_left fun p hp => ?_)
        obtain ⟨a, b⟩ := (hs r List.mem_cons_self).2.2 p hp
        simp only [Function.comp_apply, massMom_after hn l κ z (a.trans_le hm),
          massMom_after hn l κ z (b.trans_le hm), Complex.ofRealHom_eq_coe]
      simp only [evalTable, List.map_cons, List.sum_cons] at h1 ⊢
      rw [h1, h2]
      push_cast
      ring
  rw [hd, ht]
  push_cast
  ring

/-- **The traces of the words with mass insertions.** -/
theorem massTraceStatement : MassTraceStatement := by
  intro n r h l hl z κ
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact trace_checked le_rfl (by norm_num) (massTable_one l hl) (checked_one l hl) z κ
  · exact trace_checked (by norm_num) (by norm_num) (massTable_single l hl) (checked_single l hl)
      z κ
  · exact trace_checked (by norm_num) (by norm_num) (massTable_double l hl) (checked_double l hl)
      z κ

end
end QED.FourLoop.QuenchedLoop.Trace
end
