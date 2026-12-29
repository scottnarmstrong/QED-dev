/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

@@if squares@@
public import QED.FourLoop.Ends.PowerFast
public import QED.FourLoop.Ends.SquareCheck
public import QED.FourLoop.Ends.SquareShell
@@else@@
public import QED.FourLoop.Ends.PowerFast
@@fi@@
public import @@NS@@.EndIdent
public import @@NS@@.EndRanks

/-!
# The limits of the functions with a numerator of @@NAME@@

The @@WNUM@@ functions with a numerator are single labels of further families. A finite check for
each label gives the convergence of its integral on the mass shell, and so for all `z ≤ 1`.

* `numLabels`: the labels with the data of the check;
* `tendsto_numLabel`: **the limit for `d → 4` and `z → z₀`**, for `z₀ ≤ 1`;
* `tendsto_endRows`: the limit for `d → 4` at one `z ≤ 1`, for the labels of `endRows`.
-/

@[expose] public section

open Filter Topology MeasureTheory QED.DimReg QED.DimReg.GaussCert QED.DimReg.LineCone
open QED.FourLoop.Ends QED.DimReg.DilVal
open QED.FourLoop.SetThree.Num (toFour)

namespace @@NS@@

/-- The labels with a numerator, each with the data of its check. -/
def numLabels : List ((ℕ × Lab) × Flat) := [
@@labels@@]

/-- The check of one label. -/
def labelOk (l : ℕ × Lab) : Bool :=
  Nat.blt (l.1 / 16 ^ 14) @@NFAM@@ &&
    labOk (probAll.sec (l.1 / 16 ^ 14)) 4 (rankTable (hostOf (l.1 / 16 ^ 14))) l.1 l.2

/-- The faster check of one label. -/
def fastOk (l : (ℕ × Lab) × Flat) : Bool :=
  Nat.blt (l.1.1 / 16 ^ 14) @@NFAM@@ && labFast (probAll.sec (l.1.1 / 16 ^ 14)) 4
    (rankTable (hostOf (l.1.1 / 16 ^ 14))) l.1.1 l.1.2 l.2

/-- The fast check of a label gives the check of the label. -/
theorem labelOk_of_fast {l : (ℕ × Lab) × Flat} (h : fastOk l = true) : labelOk l.1 = true := by
  rw [fastOk, Bool.and_eq_true] at h
  rw [labelOk, Bool.and_eq_true]
  exact ⟨h.1, labOk_of_fast h.2⟩

/-- The labels with a numerator pass the fast check. -/
theorem numLabels_ok : numLabels.all fastOk = true := by decide +kernel

/-- **The limit of a label that passes the check**, as an integral at `d = 4`. -/
theorem limit_of_labelOk {l : ℕ × Lab} (h : labelOk l = true) :
    ∃ (m : ℕ) (f : Fin m ↪ Fin (probAll.sec (l.1 / 16 ^ 14)).N) (p : Fin m → ℕ)
      (b : Option (Fin ((probAll.sec (l.1 / 16 ^ 14)).N + (probAll.sec (l.1 / 16 ^ 14)).M))),
      IsLab probAll (l.1 / 16 ^ 14) f p b (QED.Algebra.CompactCert.idx _ l.1) ∧
      (b.map fun i => (i : ℕ)) = l.2.b ∧
      ∀ z₀ ≤ (1 : ℝ), IntegrableOn (labDens probAll (l.1 / 16 ^ 14) f p b 4 z₀) (orth (Fin m)) ∧
        Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 l.1) (toFour ×ˢ 𝓝[Set.Iic 1] z₀)
          (𝓝 ((∫ x in orth (Fin m), labDens probAll (l.1 / 16 ^ 14) f p b 4 z₀ x : ℝ) : ℂ)) := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  have hk : l.1 / 16 ^ 14 < @@NFAM@@ := by simpa only [Nat.blt_eq] using h1
  refine exists_limit 4 (hosts ++ endHosts) (l.1 / 16 ^ 14) 14 1 _ l.1 l.2 (shellAll ⟨_, hk⟩)
    (b_probAll ⟨_, hk⟩) (fun d z hd hz => ?_) ?_ rfl (rankTable_ok ⟨_, hk⟩) h2
  · rcases hz.lt_or_eq with hz | rfl
    · exact fineAll hd hz ⟨_, hk⟩
    · exact fineAll_one hd ⟨_, hk⟩
  · exact (by decide : ∀ k : Fin @@NFAM@@, (probAll.sec k).N + (probAll.sec k).M = 14) ⟨_, hk⟩

/-- A label that passes the check has a limit for `d → 4` and `z → z₀`, at each `z₀ ≤ 1`. -/
theorem tendsto_of_labelOk {l : ℕ × Lab} (h : labelOk l = true) {z₀ : ℝ} (hz : z₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 l.1)
      (toFour ×ˢ 𝓝[Set.Iic 1] z₀) (𝓝 (L : ℂ)) := by
  obtain ⟨m, f, p, b, h1⟩ := limit_of_labelOk h
  exact ⟨_, (h1.2.2 z₀ hz).2⟩

/-- **The functions with a numerator have a limit** for `d → 4` and `z → z₀`, at each `z₀ ≤ 1`. -/
theorem tendsto_numLabel {l : (ℕ × Lab) × Flat} (hl : l ∈ numLabels) {z₀ : ℝ} (hz : z₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 l.1.1)
      (toFour ×ˢ 𝓝[Set.Iic 1] z₀) (𝓝 (L : ℂ)) :=
  tendsto_of_labelOk (labelOk_of_fast (List.all_eq_true.1 numLabels_ok l hl)) hz

@@if squares@@
/-- The families satisfy the hypotheses of the theorems on the ends. -/
theorem fam_probAll (k : Fin @@NFAM@@) {κ : ℕ} (hκ : κ / 16 ^ 14 = k) :
    Fam 4 (hosts ++ endHosts) k 14 1 (rankTable (hostOf k)) κ := by
  refine ⟨shellAll k, b_probAll k, fun d z hd hz => ?_, ?_, hκ, rankTable_ok k⟩
  · rcases hz.lt_or_eq with hz | rfl
    · exact fineAll hd hz k
    · exact fineAll_one hd k
  · exact (by decide : ∀ k : Fin @@NFAM@@, (probAll.sec k).N + (probAll.sec k).M = 14) k

/-- The labels with a squared numerator, each with the data of its check. -/
def squareLabels : List ((ℕ × Lab) × Flat) := [
@@sqlabels@@]

/-- The check of one label with a squared numerator. -/
def squareLabelOk (l : (ℕ × Lab) × Flat) : Bool :=
  Nat.blt (l.1.1 / 16 ^ 14) @@NFAM@@ && Nat.blt 0 l.1.2.up && Nat.ble l.1.2.up l.1.2.den &&
    squareR (probAll.sec (l.1.1 / 16 ^ 14)) 4 (rankTable (hostOf (l.1.1 / 16 ^ 14))) l.1.1 l.1.2 l.2

/-- The first six labels with a squared numerator pass the check. In several theorems, so that the
kernel needs less memory. -/
private theorem squareLabels_ok₁ : (squareLabels.take 6).all squareLabelOk = true := by
  decide +kernel

/-- The next six labels pass the check. -/
private theorem squareLabels_ok₂ : ((squareLabels.drop 6).take 6).all squareLabelOk = true := by
  decide +kernel

/-- The other labels pass the check. -/
private theorem squareLabels_ok₃ : ((squareLabels.drop 6).drop 6).all squareLabelOk = true := by
  decide +kernel

/-- The labels with a squared numerator pass the check. -/
theorem squareLabels_ok : squareLabels.all squareLabelOk = true := by
  rw [← List.take_append_drop 6 squareLabels, ← List.take_append_drop 6 (squareLabels.drop 6),
    List.all_append, List.all_append, squareLabels_ok₁, squareLabels_ok₂, squareLabels_ok₃]
  rfl

/-- **The functions with a squared numerator have a limit** for `d → 4` and `z → z₀`, at each
`z₀ ≤ 1`. -/
theorem tendsto_squareLabel {l : (ℕ × Lab) × Flat} (hl : l ∈ squareLabels) {z₀ : ℝ} (hz : z₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 l.1.1)
      (toFour ×ˢ 𝓝[Set.Iic 1] z₀) (𝓝 (L : ℂ)) := by
  have h := List.all_eq_true.1 squareLabels_ok l hl
  simp only [squareLabelOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hk, h1⟩, h2⟩, h3⟩ := h
  obtain ⟨F, hF, -⟩ := exists_shell_rate_square 4 (hosts ++ endHosts) _ 14 1 _ _ l.1.2
    (fam_probAll ⟨_, hk⟩ rfl) (squareOk_of_squareR h3) h1 h2
  have h4 := hF (1 - z₀) (sub_nonneg.2 hz)
  rw [IsLim, sub_sub_cancel] at h4
  exact ⟨_, h4⟩

/-- The label of each row of the identities is one of the checked labels. -/
theorem endRows_labels : (endRows.all fun r => (numLabels.any fun l => Nat.beq l.1.1 r.2.1) ||
    squareLabels.any fun l => Nat.beq l.1.1 r.2.1) = true := by
  decide +kernel

@@else@@
/-- The rows of the identities and the checked labels have the same labels. -/
theorem endRows_labels : (endRows.map fun r => r.2.1) = numLabels.map fun l => l.1.1 := by
  decide +kernel

@@fi@@
/-- A joint limit in `d` and `z` gives the limit in `d` at a fixed `z`. -/
theorem tendsto_fst_of_joint {f : ℝ → ℝ → ℂ} {l : Filter ℝ} {z : ℝ} (hz : z ≤ 1) {L : ℂ}
    (h : Tendsto (fun q : ℝ × ℝ => f q.1 q.2) (l ×ˢ 𝓝[Set.Iic 1] z) (𝓝 L)) :
    Tendsto (fun d => f d z) l (𝓝 L) := by
  have h1 : Tendsto (fun d : ℝ => ((d, z) : ℝ × ℝ)) l (l ×ˢ 𝓝[Set.Iic 1] z) :=
    tendsto_id.prodMk (tendsto_const_nhdsWithin (Set.mem_Iic.2 hz))
  exact h.comp h1

/-- From the limit for `d → 4` and `z → z₀` to the limit at `z₀`. -/
theorem tendsto_at {κ : ℕ} {z : ℝ} (hz : z ≤ 1) (h : ∃ L : ℝ, Tendsto
    (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 κ) (toFour ×ˢ 𝓝[Set.Iic 1] z) (𝓝 (L : ℂ))) :
    ∃ L : ℝ, Tendsto (fun d => probAll.packVal 14 d z κ) toFour (𝓝 (L : ℂ)) :=
  h.imp fun _ hL => tendsto_fst_of_joint (f := fun d z => probAll.packVal 14 d z κ) hz hL

@@if squares@@
/-- The label of each row has a limit for `d → 4` and `z → z₀`, at each `z₀ ≤ 1`. -/
theorem tendsto_endRow {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) {z₀ : ℝ} (hz : z₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 r.2.1)
      (toFour ×ˢ 𝓝[Set.Iic 1] z₀) (𝓝 (L : ℂ)) := by
  have h := List.all_eq_true.1 endRows_labels r hr
  simp only [Bool.or_eq_true, List.any_eq_true, Nat.beq_eq] at h
  rcases h with ⟨l, hl, h1⟩ | ⟨l, hl, h1⟩
  · exact h1 ▸ tendsto_numLabel hl hz
  · exact h1 ▸ tendsto_squareLabel hl hz

@@else@@
/-- The label of each row is one of the checked labels. -/
theorem exists_numLabel {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) :
    ∃ l ∈ numLabels, l.1.1 = r.2.1 := by
  have h : ∀ (A : List (ℕ × ℕ × List (ℕ × ℕ × ℤ))) (B : List ((ℕ × Lab) × Flat)),
      (A.map fun r => r.2.1) = (B.map fun l => l.1.1) → ∀ r ∈ A, ∃ l ∈ B, l.1.1 = r.2.1 :=
    fun A B h r hr => List.mem_map.1 (h ▸ List.mem_map.2 ⟨r, hr, rfl⟩)
  exact h _ _ endRows_labels r hr

@@fi@@
/-- **The complex values of the @@WNUM@@ functions with a numerator have a limit for `d → 4`**,
at each `z ≤ 1`, and the limit is real. -/
theorem tendsto_endRows {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) {z : ℝ} (hz : z ≤ 1) :
    ∃ L : ℝ, Tendsto (fun d => probAll.packVal 14 d z r.2.1) toFour (𝓝 (L : ℂ)) :=
@@if squares@@
  tendsto_at hz (tendsto_endRow hr hz)
@@else@@
  Exists.elim (exists_numLabel hr) fun _ h => h.2 ▸ tendsto_at hz (tendsto_numLabel h.1 hz)
@@fi@@

end @@NS@@

end
