/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.RunTerm

/-!
# The term of a diagram on its host, from its run

`term_of_host_run` is `term_of_run` for a whole word with eight points on a host: the four photons
have the labels `0, …, 3`, and the numbers of the lines are those of the host.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LineTrace (Point dataAt gramOf lineNos)
open QED.FourLoop.LineTrace.PackedTest.Lab
open QED.FourLoop.LineTrace.PackedSound
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.TraceLabels

/-- **The term of a diagram on the host `k`**: the last register `t` of its run, times the monomial
of the photons and lines, is `64 / m` times the term with the coefficient `m`. -/
theorem term_of_host_run {k : Fin 17} {M : List (List (List (ℕ × ℤ)))}
    {num : List (ℕ × ℤ) → ℕ}
    (hm : ∀ d, Matches (hostPhotons k) (hostDots k) (dataAt (scalar d) runUnits (gramOf M)) num d)
    -- the diagram and its line
    {m : ℤ} (h0 : m ≠ 0) {w : List Photon} {a : ℕ} {v : List Point} {P : Par}
    (hx : factorTest (hostPhotons k) (.vertex true w a 0 0) 8
      [.photon 0, .photon 1, .photon 2, .photon 3] = true)
    (hl : TraceLabels.linesOf m (.vertex true w a 0 0) = [(m, v)]) (hv : (lineNos num v).length = 8)
    (hn : agree num num v = true)
    (hb : monoOk [.photon 0, .photon 1, .photon 2, .photon 3] [0, 1, 2, 3]
      (lineNos num v ++ P.ls) = true)
    -- the finite tests of the run
    (hG : P.G = tab M) (hg : okGram M = true) (hL : okLines P num v = true)
    (hT : okTransfer P num v = true) {T : Table} {ps : List Part}
    (hz : T.reg 0 = (1, 0, .cons 0 1 1 .nil)) (ht : Tested T ps) {i j e : ℕ}
    (hw : okRunsL num (lineNos num v) 1 v ps i j = true) {FY FX : List (ℕ × ℕ)}
    {tY tX t : LineTrace.PackedTest.Blk} (eY : (T.reg i).2.2 = tY) (eX : (T.reg j).2.2 = tX)
    (et : (T.reg e).2.2 = t) {N N' : ℕ}
    (cY : LineTrace.PackedTest.clean N (bad FY .one) tY = true)
    (cX : LineTrace.PackedTest.clean N' (bad FX (.opn five)) tX = true) {qs : List LabPart}
    (hq : Tested T (qs.map (·.part))) (hlab : okLab P T FY FX qs i j e = true) (d : ℝ) :
    (monomial (baseExponents [0, 1, 2, 3] (lineNos num v ++ P.ls)) : HostLabels) * labelValue d t =
      ((64 / m : ℚ) : ℝ) • termLabels (hostPhotons k) (hostDots k) d (bare m w a) := by
  have h := term_of_run (hm d) (hostPhotons_spec k).1 h0 (mul_one m).symm
    (factorFits_of_test hx) hl hn hb hG hg hL hT hz ht hw eY eX et cY cX hq hlab
  rw [h, hv]
  congr 2
  norm_num
  ring

end QED.FourLoop.GroupV.TraceLabels
