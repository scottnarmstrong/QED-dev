/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.NoneLabel
public import QED.FourLoop.SetOneD.Num.Rel.SectorsOne
public import QED.FourLoop.SetOneD.Num.WordOneExist

/-!
# Sectors with one and two loop momenta: lines and values

For the sectors of the lists `RelOne.sectors` and `RelTwo.sectors`, and for sectors with the same
lines, the conditions `GaussForm.Lines` hold and all labels have values, at each squared momentum
`s > 0`, and also at rest if no line contains the external momentum.

* `values_one`, `values_two`: the two properties, in the form in which a tadpole splits off.
* `bubble_values`, `tadpole_values`: the sectors of the loops without photon.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussForm QED.DimReg.GaussCert QED.DimReg.DilVal
open QED.DimReg.ThreeLoop (mellinZeroExtend)

namespace QED.FourLoop.QuenchedLoop.Num.OneLoop

noncomputable section

/-- **The conditions on the lines** of a sector with rows. -/
theorem lines_of_rows {S : Sector} {s : ℝ} (hs : 0 ≤ s) (hS : S.loopy = true)
    (h : Sector.Rows S.loops S.lines.length S.detAt (S.phiAt s)) :
    (toForm S).Lines (lineEmb S) s := by
  have hB (i : Fin S.lines.length) (a b : Fin (S.loops + 1)) : (toForm S).B (lineEmb S i) a b =
      ((S.lines.getD i (0, [])).2.getD a 0 : ℝ) * (S.lines.getD i (0, [])).2.getD b 0 := by
    simp only [lineEmb, Fin.castAddEmb_apply, toForm, Fin.addCases_left, Matrix.of_apply]
  refine ⟨S.toForm_symm, fun i => ?_, fun i => ?_, hs, fun _ => 1, fun _ => one_pos, ?_⟩
  · refine ⟨fun a => ((S.lines.getD i (0, [])).2.getD a 0 : ℝ), ?_, ?_⟩
    · ext a b
      exact hB i a b
    · simp only [Sector.loopy, List.all_eq_true, List.any_eq_true, List.mem_range,
        decide_eq_true_eq] at hS
      have h1 : S.lines.getD i (0, []) ∈ S.lines := by
        rw [List.getD, List.getElem?_eq_getElem i.2]
        exact List.getElem_mem i.2
      obtain ⟨j, hj, h2⟩ := hS _ h1
      exact ⟨⟨j, hj⟩, Int.cast_ne_zero.2 h2⟩
  · simp only [lineEmb, Fin.castAddEmb_apply, toForm, Fin.addCases_left]
    exact Nat.cast_nonneg _
  · obtain ⟨W, P, -, hx⟩ := h
    have h1 : (fun _ => 1 : Fin S.lines.length → ℝ) ∈ orth _ := mem_orth.2 fun _ => one_pos
    rw [Sector.Q_lines rfl hB]
    have h2 := (hx _ h1).1
    rw [Sector.detAt] at h2
    rw [h2]
    exact (P.U_pos h1).ne'

/-- The conditions on the lines and the values, at `s` or at rest. -/
def Sound (S : Sector) (r : Bool) : Prop :=
  (∀ s, 0 < s → (toForm S).Lines (lineEmb S) (if r then 0 else s)) ∧
    ∀ d ∈ Dims, ∀ s, 0 < s → (toForm S).Valued (lineEmb S) d (if r then 0 else s)

theorem sound_of_prob {P : Prob} {l : List Sector} (hP : Rel.Same P l) (hq : ∀ t, P.sq t = t)
    {k : ℕ} (hk : k < l.length) (hF : P.Fams k) {S : Sector}
    (h : S.likeOK (l.getD k ⟨0, [], []⟩) = true) (r : Bool)
    (hr : r = true → S.still = true ∧ (l.getD k ⟨0, [], []⟩).still = true) : Sound S r := by
  have key (s : ℝ) (hs : 0 < s) : 0 < (if r then 0 else s) ∨ 0 ≤ (if r then 0 else s) ∧
      S.still = true ∧ (l.getD k ⟨0, [], []⟩).still = true := by
    cases r with
    | false => exact .inl hs
    | true => exact .inr ⟨le_rfl, hr rfl⟩
  refine ⟨fun s hs => ?_, fun d hd s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := OneWord.rows_of_prob hP hq hk hF h ((key s hs).imp_right And.right)
    exact lines_of_rows ((key s hs).elim le_of_lt And.left) h1 h2
  · exact OneWord.valued_of_prob hP hq hk hF h (Rel.irr_of_mem hd) (key s hs)

/-- **Sectors with one loop momentum.** -/
theorem values_one {k : ℕ} (hk : k < 2) {S : Sector}
    (h : S.likeOK (RelOne.sectors.getD k ⟨0, [], []⟩) = true) (r : Bool)
    (hr : r = true → S.still = true ∧ (RelOne.sectors.getD k ⟨0, [], []⟩).still = true) :
    Sound S r :=
  sound_of_prob RelOne.same_sectors (fun _ => RelOne.prob_sq) hk (RelOne.prob_fams k hk) h r hr

/-- **Sectors with two loop momenta.** -/
theorem values_two {k : ℕ} (hk : k < 8) {S : Sector}
    (h : S.likeOK (RelTwo.sectors.getD k ⟨0, [], []⟩) = true) (r : Bool)
    (hr : r = true → S.still = true ∧ (RelTwo.sectors.getD k ⟨0, [], []⟩).still = true) :
    Sound S r :=
  sound_of_prob RelTwo.same_sectors (fun _ => RelTwo.prob_sq) hk (RelTwo.prob_fams k hk) h r hr

/-- The two lines of the loop at the external momentum. -/
theorem bubble_values : Sound bubble false :=
  values_one (k := 0) (by decide) (by decide +kernel) false (by simp)

/-- The single line at rest. -/
theorem tadpole_values : Sound tadpole true :=
  values_one (k := 1) (by decide) (by decide +kernel) true fun _ => by decide +kernel

end

end QED.FourLoop.QuenchedLoop.Num.OneLoop
end
