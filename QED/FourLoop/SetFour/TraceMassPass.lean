/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableGroups
public import QED.FourLoop.SetFour.TraceArgsOne
public import QED.FourLoop.SetFour.TraceMassRun
public import QED.FourLoop.SetFour.TracePassCheck

/-!
# The checks of the pass without inner photon

* `packGram_eq`: the packed scalar products are those of the check of the numbers;
* `oneLabel_of_fits`: the labels that pass the check of the sizes are labels of the words without
  inner photon;
* `onePass_of_checks`: **the checks of the pass prove that its lists are the sum of its traces**,
  for every real dimension;
* `RunOne.onePass`: the same for the numbers `RunOne` of the run.
-/

@[expose] public section

open Finset MvPolynomial
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Link QED.FourLoop.LoopB.Table
open QED.FourLoop.TraceKernel (Read Tabs Col Vec Dot)

namespace QED.FourLoop.TraceModel

/-- The packed scalar products are those of the check of the numbers. -/
theorem packGram_eq (N : ℕ) :
    packGram N = packG (2 ^ N - 1) oneColKey oneColWidth gramMC := by
  funext a b
  rw [packGram, packG, colForm, Fintype.linearCombination_apply]

/-- **The labels of the lists.** The digits of `165389795328` are the smallest ones of a label,
those of `17322647943751624567` the largest. -/
theorem oneLabel_of_fits {A hd : ℕ} {e : ℕ × List ℤ}
    (h : FitsEntry A 165389795328 17322647943751624567 hd e) : OneLabel e.1 where
  under j := by
    have h1 : ∀ j : Fin 14, 17322647943751624567 / 16 ^ j.val % 16 ≤ topOne j + 6 := by decide
    exact ((h.2.1 j (by omega)).2).trans (h1 j)
  seven := le_antisymm (h.2.1 7 (by norm_num)).2 (h.2.1 7 (by norm_num)).1
  eight := le_antisymm (h.2.1 8 (by norm_num)).2 (h.2.1 8 (by norm_num)).1
  zero := Nat.le_zero.1 (h.2.1 14 (by norm_num)).2

/-- **The checks of the pass without inner photon** prove that its lists are the sum of its traces.
The hypotheses are: the arguments of the run are the data of the loop; the start contains all words;
the run gives the lists; and the labels and the coefficients of the lists have the right sizes. The
modulus is `2 ^ N - 1` for an odd `N` above `9800`, and `u` is a power of `3`. -/
theorem onePass_of_checks {N : ℕ} (hN : 9800 < N) (ho : Odd N) {L : Tabs} {u e b n : ℕ}
    (hu : (u : ZMod (2 ^ N - 1)) = 3 ^ e) (hb : b ≤ 2 ^ 49)
    {basis : ℕ → Vec} {k1 k3 pv : Vec} {lineV : ℕ → Vec} {lineD : ℕ → ℕ → Dot} {kx sx : ℕ → ℕ}
    (ha : argsOk (2 ^ N - 1) oneColKey oneColWidth gramMC 0 basis k1 k3 pv lineV lineD = true)
    (hx : ∀ i < 6, kx i = oneKey (some (some (lineVar 0 (Fin.ofNat 5 (i + 4))))) ∧
      sx i = oneWidth (some (some (lineVar 0 (Fin.ofNat 5 (i + 4))))))
    {ws : List (Fin 27)} (hw : ws.toFinset = univ) {start : Col}
    (hs : startOk oneColKey oneColWidth gramMC (2 ^ N - 1) 0 (codeS 0) ws start = true)
    (h : TraceKernel.checkRun (2 ^ N - 1) (2 ^ 50) u oneReader n
      (TraceKernel.run (TraceKernel.adM (2 ^ N - 1)) (TraceKernel.scM (2 ^ N - 1))
        (TraceKernel.dmM (2 ^ N - 1) 50) basis k1 k3 pv (16 ^ 15) 0 lineV lineD kx sx stepsO
          (runStart (2 ^ N - 1) u start)) L = true)
    (h' : TraceKernel.checkFits oneReader 165389795328 17322647943751624567 3 b L = true) :
    OnePass L := by
  obtain ⟨f1, f2⟩ := fits h'
  have hM : 0 < 2 ^ N - 1 := by
    have := Nat.one_lt_two_pow (n := N) (by omega)
    omega
  have hD := shareRel_of_check ha (mk := 16 ^ 15) (mh := 0) (dim := (2 : ZMod (2 ^ N - 1)) ^ 50)
    (kx := kx) (sx := sx) (x := fun i => onePack N (massX i)) fun i hi => by
      rw [onePack_massX, (hx i hi).1, (hx i hi).2]
  rw [pow_zero, ← packGram_eq] at hD
  have hq : QuadRel (RepMod (2 ^ N - 1)) (runStart (2 ^ N - 1) u start) _ := quadRel_start hM u hs
  rw [hw, ← packGram_eq] at hq
  have hl : StepsOk stepsO := by simp [stepsO, StepsOk]
  have key := checkRun_eq hM (P₀ := _) (fun f hf => by
    obtain ⟨p, P, h1, h2, h3⟩ := runC_rel (arith_mod hM 50) (hasTwo_mod _) hD hl hq hf
    have h4 := congrArg (fun X : Cols (AddMonoidAlgebra (ZMod (2 ^ N - 1)) ℕ) => X 0 0) h3
    simp only [Finsupp.single_eq_same] at h4
    exact ⟨p, h4 ▸ h1, h2⟩) h
  refine ⟨fun d => ?_, fun t ht e he => oneLabel_of_fits (f1 e (List.mem_flatMap.2 ⟨t, ht, he⟩))⟩
  have h5 : sumLabels L = oneEntries ((tabs L).flatMap entries) := sumLabels_eq L
  rw [h5]
  refine isOne_of_run hN ho massPoly_mul_lines (oneFits_of_digits hb f1 f2) hu ?_ d
  exact (single_mul_massPoly N _).symm.trans key

/-- The comparison of the run, with the names of the model. -/
theorem RunOne.check_eq (start : Col) (n : ℕ) (t : Tabs) : RunOne.check start n t =
    passCheck 9801 6534 50 (16 ^ 15) oneReader RunOne.basis RunOne.k1 RunOne.k3 RunOne.pv
      RunOne.lineV RunOne.lineD RunOne.kx RunOne.sx TraceModel.stepsO start n t := rfl

/-- **The checks of the pass without inner photon**, for the numbers `RunOne`: the check of the
start with all words in the order `ws`, the comparison with the lists `t`, and the check of the
sizes. -/
theorem RunOne.onePass {ws : List (Fin 27)} (hw : ws.toFinset = univ) {start : Col} {t : Tabs}
    {n b : ℕ} (hb : b ≤ 2 ^ 49)
    (hs : startOk oneColKey oneColWidth gramMC (2 ^ 9801 - 1) 0 (codeS 0) ws start = true)
    (h : RunOne.check start n t = true)
    (h' : TraceKernel.checkFits RunOne.rd RunOne.lo RunOne.up 3 b t = true) : OnePass t := by
  rw [RunOne.check_eq, passCheck_eq] at h
  exact onePass_of_checks (N := 9801) (by norm_num) (by decide) (cast_unit 9801 6534) hb
    RunOne.args_ok RunOne.lines_ok hw hs h h'

end QED.FourLoop.TraceModel

end
