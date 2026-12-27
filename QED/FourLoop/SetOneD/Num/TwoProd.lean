/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.LabelProd
public import QED.FourLoop.SetOneD.Num.Rel.Sectors
public import QED.FourLoop.SetOneD.Num.SectorValues

/-!
# Products with a tadpole for one, two and three loop momenta

The labels in which a tadpole splits off: `prod0` to `prod3` lead from one loop momentum to two,
`prod4` to `prod8` from two to three.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.TwoLoop

open QED.FourLoop.QuenchedLoop.Num.OneLoop

noncomputable section

/-- **The finite check of a product**: the tadpole is the line `k` with the loop momentum `j`; the
loop momenta, lines and scalar products of the other factor are `e`, `f`, `g`. -/
def TadOK (l l₁ : Label) (j k : ℕ) (e f g : List ℕ) : Prop :=
  (l.Proper ∧ l₁.Proper) ∧ ∃ (hj : j < l.sector.loops) (hk : k < l.sector.lines.length)
    (he : ∀ i < l₁.sector.loops, e.getD i 0 < l.sector.loops)
    (hf : ∀ i < l₁.sector.lines.length, f.getD i 0 < l.sector.lines.length)
    (hg : ∀ i < l₁.sector.dots.length, g.getD i 0 < l.sector.dots.length),
    TadSplit l.sector l₁.sector ⟨j, hj⟩ ⟨k, hk⟩ (fun i => ⟨e.getD i 0, he i i.2⟩)
      (fun i => ⟨f.getD i 0, hf i i.2⟩) (fun i => ⟨g.getD i 0, hg i i.2⟩) ∧
    TadPow l l₁ (fun i => ⟨f.getD i 0, hf i i.2⟩) fun i => ⟨g.getD i 0, hg i i.2⟩

instance (l l₁ : Label) (j k : ℕ) (e f g : List ℕ) : Decidable (TadOK l l₁ j k e f g) := by
  unfold TadOK
  infer_instance

/-- **A tadpole splits off**, from the finite check. -/
theorem expands_of_tad {l l₁ : Label} {j k : ℕ} {e f g : List ℕ} {r : Bool}
    (h : TadOK l l₁ j k e f g) (v : Sound l₁.sector r) : Expands (fun _ _ => 0)
      [(fun _ _ => 1, ⟨l, r⟩), (fun d _ => -tadFactor (l.den.getD k 0) d, ⟨l₁, r⟩)] := by
  obtain ⟨⟨h1, h2⟩, hj, hk, he, hf, hg, h3, h4⟩ := h
  exact expands_tadpole (l := l) (l₁ := l₁) (j₀ := ⟨j, hj⟩) (k₀ := ⟨k, hk⟩)
    (e := fun i => ⟨e.getD i 0, he i i.2⟩) (f := fun i => ⟨f.getD i 0, hf i i.2⟩)
    (g := fun i => ⟨g.getD i 0, hg i i.2⟩) r h1 h2 h3 h4 v.1 v.2

/-- The single line, at rest or with any external momentum. -/
theorem tadpole_sound (r : Bool) : Sound tadpole r :=
  values_one (k := 1) (by decide) (by decide +kernel) r fun _ => by decide +kernel

/-- The upper label of the product 0. -/
def up0 : Label :=
  ⟨RelTwo.sectors.getD 6 ⟨0, [], []⟩, [1, 1, 1], [0, 0]⟩

/-- The label without the tadpole. -/
def low0 : Label :=
  ⟨bubble, [1, 1], []⟩

theorem prod0 : Expands (fun _ _ => 0)
    [(fun _ _ => 1, ⟨up0, false⟩), (fun d _ => -tadFactor (up0.den.getD 2 0) d, ⟨low0, false⟩)] :=
  expands_of_tad (l := up0) (l₁ := low0) (j := 0) (k := 2) (e := [1]) (f := [0, 1])
    (g := []) (by decide +kernel)
    (bubble_values)

/-- The upper label of the product 1. -/
def up1 : Label :=
  ⟨RelTwo.sectors.getD 6 ⟨0, [], []⟩, [1, 2, 1], [0, 0]⟩

/-- The label without the tadpole. -/
def low1 : Label :=
  ⟨bubble, [1, 2], []⟩

theorem prod1 : Expands (fun _ _ => 0)
    [(fun _ _ => 1, ⟨up1, false⟩), (fun d _ => -tadFactor (up1.den.getD 2 0) d, ⟨low1, false⟩)] :=
  expands_of_tad (l := up1) (l₁ := low1) (j := 0) (k := 2) (e := [1]) (f := [0, 1])
    (g := []) (by decide +kernel)
    (bubble_values)

/-- The upper label of the product 2. -/
def up2 : Label :=
  ⟨RelTwo.sectors.getD 6 ⟨0, [], []⟩, [2, 2, 1], [0, 0]⟩

/-- The label without the tadpole. -/
def low2 : Label :=
  ⟨bubble, [2, 2], []⟩

theorem prod2 : Expands (fun _ _ => 0)
    [(fun _ _ => 1, ⟨up2, false⟩), (fun d _ => -tadFactor (up2.den.getD 2 0) d, ⟨low2, false⟩)] :=
  expands_of_tad (l := up2) (l₁ := low2) (j := 0) (k := 2) (e := [1]) (f := [0, 1])
    (g := []) (by decide +kernel)
    (bubble_values)

/-- The upper label of the product 3. -/
def up3 : Label :=
  ⟨RelTwo.sectors.getD 4 ⟨0, [], []⟩, [1, 3], [0, 0, 0]⟩

/-- The label without the tadpole. -/
def low3 : Label :=
  ⟨tadpole, [3], []⟩

theorem prod3 (r : Bool) : Expands (fun _ _ => 0)
    [(fun _ _ => 1, ⟨up3, r⟩), (fun d _ => -tadFactor (up3.den.getD 0 0) d, ⟨low3, r⟩)] :=
  expands_of_tad (l := up3) (l₁ := low3) (j := 1) (k := 0) (e := [0]) (f := [1])
    (g := []) (by decide +kernel)
    (tadpole_sound r)

/-- The upper label of the product 4. -/
def up4 : Label :=
  ⟨Rel.sectors.getD 0 ⟨0, [], []⟩, [1, 1, 1], [0, 0, 0, 0, 0, 0]⟩

/-- The label without the tadpole. -/
def low4 : Label :=
  ⟨RelTwo.sectors.getD 4 ⟨0, [], []⟩, [1, 1], [0, 0, 0]⟩

theorem prod4 (r : Bool) : Expands (fun _ _ => 0)
    [(fun _ _ => 1, ⟨up4, r⟩), (fun d _ => -tadFactor (up4.den.getD 0 0) d, ⟨low4, r⟩)] :=
  expands_of_tad (l := up4) (l₁ := low4) (j := 2) (k := 0) (e := [0, 1]) (f := [1, 2])
    (g := [0, 3, 4]) (by decide +kernel)
    (values_two (k := 4) (by decide) (by decide +kernel) r fun _ => by decide +kernel)

/-- The upper label of the product 5. -/
def up5 : Label :=
  ⟨Rel.sectors.getD 3 ⟨0, [], []⟩, [1, 1, 1, 1], [0, 0, 0, 0, 0]⟩

/-- The label without the tadpole. -/
def low5 : Label :=
  ⟨RelTwo.sectors.getD 5 ⟨0, [], []⟩, [1, 1, 1], [0, 0]⟩

theorem prod5 : Expands (fun _ _ => 0)
    [(fun _ _ => 1, ⟨up5, false⟩), (fun d _ => -tadFactor (up5.den.getD 1 0) d, ⟨low5, false⟩)] :=
  expands_of_tad (l := up5) (l₁ := low5) (j := 2) (k := 1) (e := [0, 1]) (f := [0, 2, 3])
    (g := [0, 3]) (by decide +kernel)
    (values_two (k := 5) (by decide) (by decide +kernel) false (by simp))

/-- The upper label of the product 6. -/
def up6 : Label :=
  ⟨Rel.sectors.getD 3 ⟨0, [], []⟩, [1, 1, 1, 2], [0, 0, 0, 0, 0]⟩

/-- The label without the tadpole. -/
def low6 : Label :=
  ⟨RelTwo.sectors.getD 5 ⟨0, [], []⟩, [1, 1, 2], [0, 0]⟩

theorem prod6 : Expands (fun _ _ => 0)
    [(fun _ _ => 1, ⟨up6, false⟩), (fun d _ => -tadFactor (up6.den.getD 1 0) d, ⟨low6, false⟩)] :=
  expands_of_tad (l := up6) (l₁ := low6) (j := 2) (k := 1) (e := [0, 1]) (f := [0, 2, 3])
    (g := [0, 3]) (by decide +kernel)
    (values_two (k := 5) (by decide) (by decide +kernel) false (by simp))

/-- The upper label of the product 7. -/
def up7 : Label :=
  ⟨Rel.sectors.getD 5 ⟨0, [], []⟩, [1, 1, 1, 1], [0, 0, 0, 0, 0]⟩

/-- The label without the tadpole. -/
def low7 : Label :=
  ⟨RelTwo.sectors.getD 6 ⟨0, [], []⟩, [1, 1, 1], [0, 0]⟩

theorem prod7 : Expands (fun _ _ => 0)
    [(fun _ _ => 1, ⟨up7, false⟩), (fun d _ => -tadFactor (up7.den.getD 2 0) d, ⟨low7, false⟩)] :=
  expands_of_tad (l := up7) (l₁ := low7) (j := 1) (k := 2) (e := [0, 2]) (f := [0, 1, 3])
    (g := [1, 3]) (by decide +kernel)
    (values_two (k := 6) (by decide) (by decide +kernel) false (by simp))

/-- The upper label of the product 8. -/
def up8 : Label :=
  ⟨Rel.sectors.getD 18 ⟨0, [], []⟩, [1, 1, 1, 1, 1], [0, 0, 0, 0]⟩

/-- The label without the tadpole. -/
def low8 : Label :=
  ⟨RelTwo.sectors.getD 7 ⟨0, [], []⟩, [1, 1, 1, 1], [0]⟩

theorem prod8 : Expands (fun _ _ => 0)
    [(fun _ _ => 1, ⟨up8, false⟩), (fun d _ => -tadFactor (up8.den.getD 4 0) d, ⟨low8, false⟩)] :=
  expands_of_tad (l := up8) (l₁ := low8) (j := 0) (k := 4) (e := [1, 2]) (f := [0, 1, 2, 3])
    (g := [2]) (by decide +kernel)
    (values_two (k := 7) (by decide) (by decide +kernel) false (by simp))

end

end QED.FourLoop.QuenchedLoop.Num.TwoLoop
end
