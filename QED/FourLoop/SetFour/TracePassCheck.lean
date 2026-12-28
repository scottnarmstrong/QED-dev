/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceJoin
public import QED.FourLoop.SetFour.TracePasses
public import QED.FourLoop.SetFour.TraceStart

/-!
# The checks of one pass of the traces of group IV(b)

* `stepsT`, `codeT`: the list of steps and the letters of the words, for the inner photon around
  one outer photon and around none;
* `colKey`, `colWidth`: the keys and the widths of the fifteen columns of the linear forms;
* `runStart`: the start of a run, multiplied by the number `u`; `isUnit_mod`: this is a unit;
* `Pass.ok_of_checks`: **the checks of a pass prove that its lists are the sum of its traces.**
-/

@[expose] public section

open Finset MvPolynomial
open QED.FourLoop.LoopB.Link QED.FourLoop.LoopB.Table
open QED.FourLoop.TraceKernel (Read Tabs Pol El Col Vec Dot Steps)
open QED.FourLoop.TraceBlade.Code (run_polyV run_polyS map_shareData map_shareDot base_startC)

namespace QED.FourLoop.TraceModel

/-- The list of steps. -/
def stepsT (E : Fin 3) (v : Bool) : Steps := bif v then stepsV E else stepsS E

/-- The letters of the words. -/
def codeT (E : Fin 3) (v : Bool) : Fin 27 → ℕ := bif v then codeV E else codeS E

/-- The keys of the columns: the dimension and the fourteen variables are packed as in `packE`. -/
def colKey (E : Fin 3) : Fin 15 → ℕ :=
  colOf (readKey (fun h : Fin 14 => h.val) (packVar E).1.val (packVar E).2.val)

/-- The widths of the columns, for fields of `B` bits. -/
def colWidth (E : Fin 3) (B : ℕ) : Fin 15 → ℕ :=
  colOf (readWidth (fun h : Fin 14 => h.val) B (packVar E).1.val (B * 4) (packVar E).2.val
    (B * (4 * ((packTop E).1 + 1))))

/-- The start of a run: the coefficients of the words times `u`. -/
noncomputable def runStart (M u : ℕ) (start : Col) : TraceKernel.Quad :=
  .mk (TraceKernel.mapC (fun x => El.rec (motive := fun _ => El) .nil
    (fun b p _ ih => .cons b (TraceKernel.smul (TraceKernel.scM M) (nat_lit 0) (nat_lit 0) u
      (nat_lit 0) p) ih) x) start) .nil .nil .nil

/-- The variable of the line number `i`; the number `0` is not a line. -/
def varT (E : Fin 3) (i : ℕ) : Fin 14 :=
  if i = 0 then 3 else Fin.ofNat 14 (lineNo E (Fin.ofNat 5 (i + 4)))

theorem polyX_eq (E : Fin 3) (i : ℕ) : polyX E i = 2 * X (some (varT E i)) := rfl

/-- The number `u` of a run is a unit if it is a power of `3` modulo `2 ^ N - 1`. -/
theorem isUnit_mod {N : ℕ} (h : Odd N) (e : ℕ) :
    IsUnit ((3 ^ e % (2 ^ N - 1) : ℕ) : ZMod (2 ^ N - 1)) := by
  rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  exact isUnit_three h e

/-- **The checks of a pass** prove that its lists are the sum of its traces, for every dimension.
The hypotheses are: the numbers `r`, `lo`, `up`, `b`, `B`, `N`, `u` fit together; the arguments of
the run are the data of the arrangement; the start contains the words; the run gives the lists; and
the labels and the coefficients of the lists have the right sizes. -/
theorem Pass.ok_of_checks {E : Fin 3} {P : Pass} {B N lo up b u n : ℕ} {r : Read}
    (hr : Layout E B N r lo up) (hb : 2 ^ 55 + b ≤ 2 ^ B) (hu : IsUnit (u : ZMod (2 ^ N - 1)))
    {basis : ℕ → Vec} {k1 k3 pv : Vec} {lineV : ℕ → Vec} {lineD : ℕ → ℕ → Dot} {kx sx : ℕ → ℕ}
    (ha : argsOk (2 ^ N - 1) (colKey E) (colWidth E B) (gramC E) E basis k1 k3 pv lineV
      lineD = true)
    (hx : ∀ i < 6, kx i = colKey E (varT E i).castSucc ∧
      sx i = colWidth E B (varT E i).castSucc)
    {start : Col} (hs : startOk (colKey E) (colWidth E B) (gramC E) (2 ^ N - 1) E
      (codeT E P.vert) P.words start = true)
    (h : TraceKernel.checkRun (2 ^ N - 1) (2 ^ B) u r n
      (TraceKernel.run (TraceKernel.adM (2 ^ N - 1)) (TraceKernel.scM (2 ^ N - 1))
        (TraceKernel.dmM (2 ^ N - 1) B) basis k1 k3 pv 0 0 lineV lineD kx sx (stepsT E P.vert)
          (runStart (2 ^ N - 1) u start)) P.lists = true)
    (h' : TraceKernel.checkFits r lo up 3 b P.lists = true) : P.Ok E := by
  have hN : 0 < 2 ^ N - 1 := by
    have h1 : N ≠ 0 := by
      rintro rfl
      exact absurd hr.odd (by decide)
    have := Nat.one_lt_two_pow h1
    omega
  have hl : StepsOk (stepsT E P.vert) := by
    cases P.vert
    exacts [(TraceBlade.Code.fit_S E).ok, (TraceBlade.Code.fit_V E).ok]
  have hT : ((polyData E).runC (shareDot E (gramZ E)) (stepsT E P.vert)
      (startC P.words.toFinset (codeT E P.vert) fun w => wordCoef E w (gramZ E))).s3 0 0 *
        (2 * X (some (lineVar E 0))) * ∏ i, (2 * X (some (lineVar E i))) =
      2 ^ 11 * traceSum E P.words.toFinset {p ∈ places | p.vert = P.vert} := by
    cases P.vert
    exacts [run_polyS E _, run_polyV E _]
  have hG : (fun a c => packE E B N (gramZ E a c)) =
      packG (2 ^ N - 1) (colKey E) (colWidth E B) (gramC E) := by
    funext a c
    exact packHom_gramZ _ _ _ E a c
  have hX (i : Fin 14) : packE E B N (X (some i)) =
      .single (colKey E i.castSucc) (2 ^ colWidth E B i.castSucc) := by
    refine (packHom_X _ _ _ _).trans ?_
    have h1 (f : Option (Fin 14) → ℕ) : colOf f i.castSucc = f (some i) := dite_eq_left i.is_lt
    rw [colKey, colWidth, h1, h1]
  have h2x (i : ℕ) (hi : i < 6) : packE E B N (polyX E i) = .single (kx i) (2 * 2 ^ sx i) := by
    rw [polyX_eq, map_mul, map_ofNat, hX, (hx i hi).1, (hx i hi).2, two_mul, two_mul,
      AddMonoidAlgebra.single_add]
  have hD : ShareRel (TermMod (2 ^ N - 1)) (2 ^ B) basis k1 k3 pv 0 0 lineV lineD kx sx
      ((polyData E).map (packE E B N)) fun i z => packE E B N (shareDot E (gramZ E) i z) := by
    have h1 := shareRel_of_check ha (mk := 0) (mh := 0) (dim := (2 : ZMod (2 ^ N - 1)) ^ B) h2x
    have h3 : packE E B N (X none) = .single 0 (2 ^ B) := packHom_X _ _ _ _
    rw [pow_zero, ← AddMonoidAlgebra.one_def] at h1
    rw [polyData, map_shareData, h3, map_one, hG]
    simp only [map_shareDot, hG]
    exact h1
  have hq : QuadRel (RepMod (2 ^ N - 1)) (runStart (2 ^ N - 1) u start)
      (((startC P.words.toFinset (codeT E P.vert) fun w => wordCoef E w (gramZ E)).base
        (packE E B N)).scale (.single 0 (u : ZMod (2 ^ N - 1)))) := by
    have h1 := quadRel_start hN u hs
    rw [base_startC, startC_scale]
    have h3 (w : Fin 27) : packE E B N (wordCoef E w (gramZ E)) =
        wordCoef E w (packG (2 ^ N - 1) (colKey E) (colWidth E B) (gramC E)) := by
      rw [map_wordCoef, hG]
    simp only [h3]
    exact h1
  have key := eq_of_checks (filter_subset _ _) hT hr hb hu
    (fun f hf => exists_run hN (packE E B N) hl (u : ZMod (2 ^ N - 1)) hD hq hf) h h'
  refine Pass.ok_of_poly hT hr (b := b) ?_ key.1
  rw [hr.read] at h'
  exact inBox_of_fits h'

end QED.FourLoop.TraceModel

end
