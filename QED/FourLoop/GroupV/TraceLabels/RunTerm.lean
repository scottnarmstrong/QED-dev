/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLabelWords
public import QED.FourLoop.GroupV.TraceLabels.LastRegister

/-! # The term of a diagram from the tests of its run

`term_of_run`: **the end of the chain for a word.** If the kernel has accepted the parts of the
traces and of the change to labels, and the finite tests on the program, the notes and the line
hold, then the last register gives the term of the diagram: the monomial of the photons and lines
times the value of the register is a rational number times `termLabels`. This is the form that the
sum over a host starts from. -/

@[expose] public section

open Finset Polynomial QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.LineTrace (Point Gram dataAt gramOf reading lineNos)
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest.Lab
noncomputable section

/-- **The value of a register with labels**: a record with the key `k` and the polynomial `f` stands
for `f` at `d - 4` times the inverse labels with the exponents in `k`. -/
def labelValue (d : ℝ) (t : PackedTest.Blk) : HostLabels :=
  LastRegister.keySum (st t).support fun k =>
      (eval₂RingHom (Int.castRingHom HostLabels) (scalar d - 4)) (st t k)

variable {mask : Fin 7 → Finset Photon} {D : Fin 5 → Fin 5 → MvPolynomial (Fin (4 + 7 + 3)) ℝ}
  {M : List (List (List (ℕ × ℤ)))} {num num' : List (ℕ × ℤ) → ℕ} {d : ℝ}

/-- **The term of a diagram from the tests of its run.** -/
theorem term_of_run (hm : Matches mask D (dataAt (scalar d) runUnits (gramOf M)) num d)
    (hi : Function.Injective mask)
    -- the diagram and its line
    {m m₁ o : ℤ} (ho : o ≠ 0) (hm₁ : m = o * m₁) {w : List Photon} {a n : ℕ}
        {v₀ : List (Word.Point 4)}
    (hx : FactorFits mask (.vertex true w a 0 0) n v₀) {v : List Point}
        (hl : TraceLabels.linesOf m (.vertex true w a 0 0) = [(m, v)])
    (hn : agree num' num v = true) {ph : List ℕ} {P : Par}
        (hb : monoOk v₀ ph (lineNos num' v ++ P.ls) = true)
    -- the finite tests of the data of the run against the line
    (hG : P.G = tab M) (hg : okGram M = true) (hL : okLines P num' v = true)
        (hT : okTransfer P num' v = true)
    -- the traces
    {T : Table} {ps : List Part} (h0 : T.reg 0 = (1, 0, .cons 0 1 1 .nil)) (ht : Tested T ps)
        {i j e : ℕ}
    (hw : okRunsL num' (lineNos num' v) m₁ v ps i j = true)
    -- the change to labels
    {FY FX : List (ℕ × ℕ)} {tY tX t : PackedTest.Blk} (eY : (T.reg i).2.2 = tY)
        (eX : (T.reg j).2.2 = tX) (et : (T.reg e).2.2 = t)
    {N N' : ℕ} (cY : PackedTest.clean N (bad FY .one) tY = true)
        (cX : PackedTest.clean N' (bad FX (.opn five)) tX = true)
    {qs : List LabPart} (hq : Tested T (qs.map (·.part))) (hlab : okLab P T FY FX qs i j e = true) :
    (monomial (baseExponents ph (lineNos num' v ++ P.ls)) : HostLabels) * labelValue d t =
      ((2 ^ (n + 2) * 2 ^ 6 / (4 * 2 ^ (lineNos num' v).length * o) : ℚ) : ℝ) • termLabels mask D d
          (bare m w a) := by
  subst eY eX et
  have hN : Nums (scalar d) (two labelCount) runUnits P := nums_of hg hG (two_val labelCount)
  have hG' : gramOf M = P.G := hG.symm
  rw [hG'] at hm
  obtain ⟨x, y, hY, hX, -, h1, h2, h3, h4⟩ := runs_words hN.symm hN.one (lines_spec hL) h0 ht hw
  rw [labels_value hN hT hY hX h1 h2 h3 cY cX hq hlab, finVal_eq] at h4
  exact LastRegister.term_of_keys hm hi ho hm₁ hx hl hn hb h4
end
end QED.FourLoop.LineTrace.PackedSound
