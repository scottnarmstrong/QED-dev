/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLabelWords

/-! # The reading of a line from the tests of its run

`run_value`: **if the kernel has accepted the parts of the traces and of the change to labels, and
the finite tests on the program, the notes and the line hold, then the reading of the line is the
value of the last register as a sum of labels**, in every commutative ring, for every dimension and
all labels. The theorem on a stored run is this one with the names of the run. -/

@[expose] public section

open QED.FourLoop.LineTrace (Point dataAt reading)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest.Lab

/-- See the head of the file. -/
theorem run_value {K : Type*} [CommRing K] (δ : K) (two : Kˣ) (h2 : (two : K) = 2) (u : ℕ → Kˣ)
    -- the line and its scalar products
    {num : List (ℕ × ℤ) → ℕ} {base : List ℕ} {m : ℤ} {v : List Point} {P : Par}
    {M : List (List (List (ℕ × ℤ)))} (hG : P.G = tab M) (hg : okGram M = true)
    (hL : okLines P num v = true) (hT : okTransfer P num v = true)
    -- the traces
    {T : Table} {ps : List Part} (h0 : T.reg 0 = (1, 0, .cons 0 1 1 .nil)) (ht : Tested T ps)
    {i j e : ℕ} (hw : okRunsL num base m v ps i j = true)
    -- the change to labels
    {FY FX : List (ℕ × ℕ)} {Q : List ℕ} {tY tX t : PackedTest.Blk} (eY : (T.reg i).2.2 = tY)
    (eX : (T.reg j).2.2 = tX) (et : (T.reg e).2.2 = t) {N N' : ℕ}
    (cY : PackedTest.clean N (bad FY .one) tY = true)
    (cX : PackedTest.clean N' (bad FX (.opn Q)) tX = true) {qs : List LabPart}
    (hq : Tested T (qs.map (·.part))) (hlab : okLab P T FY FX qs i j e = true) :
    (m : K) * reading (dataAt δ u P.G) num v =
      4 * (base.map (dataAt δ u P.G).inv).prod * finVal δ two u P (st t) := by
  subst eY eX et
  have hN : Nums δ two u P := nums_of hg hG h2
  obtain ⟨x, y, hY, hX, -, h3, h4, h5, h6⟩ :=
    runs_words hN.symm hN.one (lines_spec hL) h0 ht hw
  rw [h6, labels_value hN hT hY hX h3 h4 h5 cY cX hq hlab]

end QED.FourLoop.LineTrace.PackedSound
