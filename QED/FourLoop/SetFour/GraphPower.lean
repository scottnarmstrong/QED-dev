/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphHost
public import QED.FourLoop.PowerCounting.FiveBases

/-!
# Power counting for the graphs of IV(b)

For one flavour on the loop. An electron line decays with the power `1`, a photon with its two
denominators with the power `4`.

* `packed_chordB`, `packed_massB`: the graphs of IV(b) without counterterm and those with a mass
  insertion have five bases (`PowerCounting.Packed`), so their integrands are absolutely
  integrable for each flavour alone;
* `packed_plainB`: the same for the loop of four lines, if one of them has a scalar denominator
  more;
* `ringPick`, `basesFour`: the form of the bases for IV(c) and IV(d), see `GraphPowerC` and
  `GraphPowerD`.

The bases do not depend on the order `i` of the loop.

`hostLines` is the family of the denominators of a graph in the form of `SetECtProj.ProjLines`, and
`powerCount_chordB`, `powerCount_massB`, `powerCount_scalarB` the hypothesis `PowerCount` of the
limit theorems there.
-/

@[expose] public section

open QED.WickModel QED.PowerCounting
open QED.ChainProof.SetECtProj
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.FourLoop.Ring

/-- The number of electron and photon lines of a graph without inserted pieces. -/
abbrev lineCount (H : Host) : ℕ := H.m + (H.c + 1) + H.w

/-- The coefficients of the momenta of the lines: first the open line, then the loop, then the
photons. -/
def lineMomentum (H : Host) : Fin (lineCount H) → ChainPilot.Mixed.Linear H.l :=
  Fin.append (Fin.append H.electron H.ring) H.light

/-- The coefficients of the loop momenta. -/
def lineRow (H : Host) (j : Fin (lineCount H)) : Row H.l := fun s => lineMomentum H j (.inl s)

/-- The decay powers of the lines. -/
def decays (H : Host) : Fin (lineCount H) → ℕ := Fin.append (fun _ => 1) fun _ => 4

/-- The line `j` of the loop. -/
def loopLine (H : Host) (j : Fin (H.c + 1)) : Fin (lineCount H) := (j.natAdd H.m).castAdd H.w

/-! ### IV(b) -/

/-- The graph of IV(b) and IV(c) without the additional photon and without counterterm. -/
abbrev plain (i : Fin 6) : Host :=
  wordHost (lineThree id) (loopFour id i) (.inr 0) threeMomenta 2

def basesB : Fin 10 → Fin 5 → Fin 4 → Fin 12 :=
  let a := ![![0, 1, 2, 3], ![4, 8, 9, 11], ![5, 8, 9, 11], ![6, 8, 9, 11], ![7, 8, 9, 11]]
  let b := ![![0, 1, 2, 4], ![3, 8, 9, 11], ![5, 8, 9, 11], ![6, 8, 9, 11], ![7, 8, 9, 11]]
  let c := ![![0, 1, 2, 5], ![3, 8, 9, 11], ![4, 8, 9, 11], ![6, 8, 9, 11], ![7, 8, 9, 11]]
  let d := ![![0, 1, 2, 6], ![3, 8, 9, 11], ![4, 8, 9, 11], ![5, 8, 9, 11], ![7, 8, 9, 11]]
  ![a, a, a, a, b, b, b, c, c, d]

theorem uses_basesB : ∀ a, ∀ j : Fin (8 + 4), uses (basesB a) j ≤
    (Fin.append (fun _ => 1) (fun _ => 4) : Fin (8 + 4) → ℕ) j := by decide +kernel

theorem packed_chordB (i a) : Packed (lineRow (chordB i a)) (decays (chordB i a)) :=
  .of_detZ (basesB a) (by revert i a; decide +kernel) (uses_basesB a)

/-- The bases of the graphs with a mass insertion on the loop. -/
def basesMassB : Fin 5 → Fin 3 → Fin 10 :=
  ![![0, 1, 2], ![3, 7, 8], ![4, 7, 8], ![5, 7, 8], ![6, 7, 8]]

theorem packed_massB (i v) : Packed (lineRow (massB i v)) (decays (massB i v)) :=
  .of_detZ basesMassB (by revert i v; decide +kernel) (by revert i v; decide +kernel)

/-- `decays` with `x` powers more on the line `s` of the loop. -/
def decaysAt (H : Host) (x : ℕ) (s : Fin (H.c + 1)) (j : Fin (lineCount H)) : ℕ :=
  decays H j + if j = loopLine H s then x else 0

def basesPlainB : Fin 4 → Fin 5 → Fin 3 → Fin 9 :=
  ![![![0, 1, 2], ![2, 6, 7], ![2, 6, 7], ![3, 6, 7], ![4, 6, 7]],
    ![![0, 1, 2], ![3, 6, 7], ![3, 6, 7], ![3, 6, 7], ![4, 6, 7]],
    ![![0, 1, 2], ![3, 6, 7], ![4, 6, 7], ![4, 6, 7], ![4, 6, 7]],
    ![![0, 1, 2], ![3, 6, 7], ![4, 6, 7], ![5, 6, 7], ![5, 6, 7]]]

/-- The loop of four lines with one scalar denominator more on the line `s`. -/
theorem packed_plainB (i s) : Packed (lineRow (plain i)) (decaysAt (plain i) 2 s) :=
  .of_detZ (basesPlainB s) (by revert i s; decide +kernel) (by revert i s; decide +kernel)

/-! ### Bases for IV(c) and IV(d) -/

/-- The five lines of the loop that are used if the line `s` counts twice. The first loop line of
the graph has the number `n`. -/
def ringPick {N : ℕ} (n : Fin 4 → Fin N) : Fin 4 → Fin 5 → Fin N :=
  ![![n 0, n 0, n 1, n 2, n 3], ![n 0, n 1, n 1, n 2, n 3], ![n 0, n 1, n 2, n 2, n 3],
    ![n 0, n 1, n 2, n 3, n 3]]

/-- Five bases of four loop momenta: in each one line `n` of the loop, and in the first two the
lines `x`, `y` of the open line. `q` are three independent photons. -/
def basesFour (x : Fin 3 → Fin 12) (y : Fin 3 → Fin 12) (q : Fin 3 → Fin 12) (s : Fin 4) :
    Fin 5 → Fin 4 → Fin 12 :=
  let n := ringPick ![4, 5, 6, 7] s
  ![![x 0, x 1, x 2, n 0], ![y 0, y 1, y 2, n 1], ![n 2, q 0, q 1, q 2], ![n 3, q 0, q 1, q 2],
    ![n 4, q 0, q 1, q 2]]

/-! ### The denominators as a family of lines -/

/-- The line of a denominator. Each photon has two. -/
def denLine (H : Host) : Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool → Fin (lineCount H) :=
  Sum.elim (fun j => (j.castAdd (H.c + 1)).castAdd H.w)
    (Sum.elim (loopLine H) fun j => j.1.natAdd (H.m + (H.c + 1)))

/-- **The denominators of a graph** with an electron of mass `m` on the open line and mass `M` on
the loop, photon mass `μ` and cutoff `Λ`. The external momenta are the rest momentum plus and minus
half the transfer. -/
noncomputable def hostLines (H : Host) (m M μ Λ : ℝ) :
    ProjLines H.l (Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool) where
  row j := lineRow H (denLine H j)
  q j := ((lineMomentum H (denLine H j) (.inr false) +
    lineMomentum H (denLine H j) (.inr true) : ℤ) : ℝ) • restMomentum m
  c j := ((lineMomentum H (denLine H j) (.inr true) -
    lineMomentum H (denLine H j) (.inr false) : ℤ) : ℝ) / 2
  M := Sum.elim (fun _ => m) (Sum.elim (fun _ => M) fun j => if j.2 then Λ else μ)

/-- The degree of the numerator: `1` for an electron, `0` for a photon. -/
def hostDeg (H : Host) : Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun _ => 0)

theorem sum_hostDeg (H : Host) (k : Fin (lineCount H)) :
    ∑ a with denLine H a = k, (2 - hostDeg H a) = decays H k := by
  rw [Finset.sum_filter]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, denLine, hostDeg,
    Sum.elim_inl, Sum.elim_inr, loopLine, decays]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · have h' (x : Fin (H.c + 1)) : x.natAdd H.m ≠ k.castAdd (H.c + 1) := by
        simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
        omega
      have h (x : Fin H.w) : x.natAdd (H.m + (H.c + 1)) ≠ (k.castAdd (H.c + 1)).castAdd H.w := by
        simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
        omega
      simp [h, h', Fin.append_left]
    · have h' (x : Fin H.m) : x.castAdd (H.c + 1) ≠ k.natAdd H.m := by
        simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
        omega
      have h (x : Fin H.w) : x.natAdd (H.m + (H.c + 1)) ≠ (k.natAdd H.m).castAdd H.w := by
        simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
        omega
      simp [h, h', Fin.append_left]
  · have h (x : Fin (H.m + (H.c + 1))) : x.castAdd H.w ≠ k.natAdd (H.m + (H.c + 1)) := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    simp [h, Fin.append_right, Finset.sum_add_distrib]

/-- **Power counting for a graph with five bases**, in the form of the limit theorems. -/
theorem powerCount_hostLines {H : Host} (h : Packed (lineRow H) (decays H)) (m M μ Λ : ℝ) :
    (hostLines H m M μ Λ).PowerCount (hostDeg H) := by
  refine ProjLines.powerCount_of_bases _ _ ?_ (lineRow H) (denLine H) (fun _ => rfl)
    (h.mono fun k => (sum_hostDeg H k).ge)
  rintro (j | j | j) <;> simp [hostDeg]

/-- The denominators of a graph, and once more the denominator of the line `s` of the loop. -/
noncomputable def hostLinesAt (H : Host) (s : Fin (H.c + 1)) (m M μ Λ : ℝ) :
    ProjLines H.l ((Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool) ⊕ Unit) :=
  let S := hostLines H m M μ Λ
  let t := Sum.elim id fun _ : Unit => .inr (.inl s)
  ⟨S.row ∘ t, S.q ∘ t, S.c ∘ t, S.M ∘ t⟩

/-- **Power counting with one scalar denominator more on the loop.** -/
theorem powerCount_hostLinesAt {H : Host} {s : Fin (H.c + 1)}
    (h : Packed (lineRow H) (decaysAt H 2 s)) (m M μ Λ : ℝ) :
    (hostLinesAt H s m M μ Λ).PowerCount (Sum.elim (hostDeg H) fun _ => 0) := by
  refine ProjLines.powerCount_of_bases _ _ ?_ (lineRow H)
    (denLine H ∘ Sum.elim id fun _ => .inr (.inl s)) (fun _ => rfl) (h.mono fun k => ?_)
  · rintro ((j | j | j) | j) <;> simp [hostDeg]
  · refine le_of_eq ?_
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have h1 := sum_hostDeg H k
    rw [Finset.sum_filter] at h1
    refine congrArg₂ (· + ·) h1.symm ?_
    simp [denLine, eq_comm]

theorem powerCount_chordB (i a) (m M μ Λ : ℝ) :
    (hostLines (chordB i a) m M μ Λ).PowerCount (hostDeg (chordB i a)) :=
  powerCount_hostLines (packed_chordB i a) m M μ Λ

theorem powerCount_massB (i v) (m M μ Λ : ℝ) :
    (hostLines (massB i v) m M μ Λ).PowerCount (hostDeg (massB i v)) :=
  powerCount_hostLines (packed_massB i v) m M μ Λ

/-- The term with the factor `ε` that a self-energy counterterm on the loop leaves. -/
theorem powerCount_scalarB (i s) (m M μ Λ : ℝ) :
    (hostLinesAt (plain i) s m M μ Λ).PowerCount (Sum.elim (hostDeg (plain i)) fun _ => 0) :=
  powerCount_hostLinesAt (packed_plainB i s) m M μ Λ

end QED.FourLoop.Ring

end
