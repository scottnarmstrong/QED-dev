/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedBlocks
public import QED.FourLoop.LineTrace.PackedRegisters

/-! # Steps, runs, tests

The meaning of an instruction `i` up to the grade `g` is a linear map `act g i` on the sums of
polynomials at keys. `Block act I` says that the kernel function of each instruction with `I i`
finds this map on every block; everything else follows here:

* `sum_spec`: the list of the contributions of a step;
* `step_spec`: **a step gives exactly the sum of its terms**;
* `run_spec`, `test_exact`: **the registers at the end of a part of a program are the values of the
  program**.

All sums are exact: polynomials with integer coefficients, nothing modulo a number. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk NL Reg KB Env)
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd
    PackedTest.offs PackedTest.high

/-- What a state stands for. -/
abbrev St := ℕ →₀ ℤ[X]
/-- The meaning of the instructions. -/
abbrev Act := ℕ → PackedTest.Ins → St →ₗ[ℤ[X]] St

/-! ### Programs without the packing -/

/-- The value of a sum of terms; `L` are the registers, the last one first. -/
noncomputable def sval (act : Act) (g : ℕ) (L : List St) : PackedTest.Sum → St
  | .nil => 0
  | .cons p r i j tl => dif p r • act g i (L.getD j 0) + sval act g L tl
/-- The registers after a program. -/
noncomputable def vals (act : Act) : PackedTest.Prog → List St → List St
  | .nil, L => L
  | .cons g _ _ _ s _ tl, L => vals act tl (sval act g L s :: L)
/-- The registers of the packed test. -/
noncomputable def sts : Env → List St
  | .nil => []
  | .cons _ _ t r => st t :: sts r

theorem At.sts {e : Env} {i b D : ℕ} {t : Blk} (h : At e i b D t) : (sts e).getD i 0 = st t := by
  induction e generalizing i with
  | nil => exact absurd h id
  | cons b1 D1 t1 r ih => cases i with
    | zero => obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    | succ i => exact ih h

def SumAll (I : PackedTest.Ins → Prop) : PackedTest.Sum → Prop
  | .nil => True
  | .cons _ _ i _ tl => I i ∧ SumAll I tl
def ProgAll (I : PackedTest.Ins → Prop) : PackedTest.Prog → Prop
  | .nil => True
  | .cons _ _ _ _ s _ tl => SumAll I s ∧ ProgAll I tl

/-! ### Contributions -/

/-- What the kernel finds for one block: `m` lanes `z`, and if they are not too many and the block
is in order, they are small and have the right sum. -/
def Finds (act : Act) (N g b R : ℕ) (i : PackedTest.Ins) (p r b0 D0 : ℕ) (f : PackedTest.Act) :
    Prop :=
  ∀ {c n x : ℕ} {k : PackedTest.KN}, f p r c n x k = true → ∃ m z, k m z = true ∧
      (m ≤ N → Ok N (2 ^ b0) D0 c n x →
    z < 2 ^ (PackedTest.w * m) ∧ Dig (cap b R) 6 z ∧ arr 0 z = dif p r • act g i
        (arr (c * 2 ^ PackedTest.E) x))

/-- **The kernel functions of the instructions with `I` find the maps `act`.** -/
def Block (act : Act) (I : PackedTest.Ins → Prop) : Prop :=
  ∀ {N g b R : ℕ} {i : PackedTest.Ins} {p r b0 D0 : ℕ} {k : PackedTest.Act → Bool}, I i → p <
      2 ^ 66 → r < 2 ^ 66 → b < 30 →
    PackedTest.roomI b R p r b0 D0 i = true → PackedTest.insA N g i k = true → ∃ f, k f = true ∧
        Finds act N g b R i p r b0 D0 f

variable {act : Act} {I : PackedTest.Ins → Prop} {N g b D R : ℕ}

/-- The state of the collection. -/
def Good (N b R : ℕ) (l : Blk) (v : St) : Prop :=
  ArTotal l ≤ N → ArFits l ∧ ArAll (DigOk (cap b R) 6) l ∧ ar l = v

theorem blocks_spec {i : PackedTest.Ins} {p r b0 D0 : ℕ} {f : PackedTest.Act}
    (hf : Finds act N g b R i p r b0 D0 f) {t acc : Blk}
    {k : KB} (ht : StOk N (2 ^ b0) D0 t) {v : St} (ha : Good N b R acc v)
        (h : PackedTest.blocks f p r t acc k = true) :
    ∃ l, k l = true ∧ ArTotal acc ≤ ArTotal l ∧ Good N b R l (dif p r • act g i (st t) + v) := by
  induction t generalizing acc v with
  | nil => exact ⟨acc, h, le_rfl, by rw [st, map_zero, smul_zero, zero_add]; exact ha⟩
  | cons c n x tl ih =>
    obtain ⟨m, z, h1, h2⟩ := hf h
    obtain ⟨l, h3, h4, h5⟩ := ih ht.2 (acc := .cons 0 m z acc)
        (v := dif p r • act g i (arr (c * 2 ^ PackedTest.E) x) + v)
      (fun hN => by
        rw [ArTotal] at hN
        obtain ⟨a1, a2, a3⟩ := h2 (by omega) ht.1
        obtain ⟨b1, b2, b3⟩ := ha (by omega)
        exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩, by rw [ar, a3, b3]⟩) h1
    refine ⟨l, h3, by rw [ArTotal] at h4; omega, ?_⟩
    have e : dif p r • act g i (st (.cons c n x tl)) + v =
        dif p r • act g i (st tl) + (dif p r • act g i (arr (c * 2 ^ PackedTest.E) x) + v) := by
      rw [st, map_add, smul_add]; abel
    rw [e]
    exact h5

theorem sum_spec (hB : Block act I) (hb : b < 30) {e : Env} (he : EnvOk N e) {s : PackedTest.Sum}
    (hs : SumAll I s) {acc : Blk}
    {k : KB} {v : St} (ha : Good N b R acc v) (h : PackedTest.sumA N g b R e s acc k = true) :
    ∃ l, k l = true ∧ Good N b R l (sval act g (sts e) s + v) := by
  induction s generalizing acc v with
  | nil => exact ⟨acc, h, by rw [sval, zero_add]; exact ha⟩
  | cons p r i j tl ih =>
    obtain ⟨h1, h⟩ := cif_true h
    obtain ⟨hp, hr⟩ := factors_lt h1
    obtain ⟨b0, D0, t, h2, h3⟩ := get_spec h
    obtain ⟨h4, h5⟩ := cif_true h3
    obtain ⟨f, h6, h7⟩ := hB hs.1 hp hr hb h4 h5
    obtain ⟨l, h8, -, h9⟩ := blocks_spec h7 (he.at h2).2.2 ha h6
    obtain ⟨l', h10, h11⟩ := ih hs.2 h9 h8
    refine ⟨l', h10, ?_⟩
    rw [sval, h2.sts, add_assoc, add_left_comm]
    exact h11

/-! ### Steps and runs -/

/-- **A step gives exactly the sum of its terms**, and the claims about the new register are right.
-/
theorem step_spec (hB : Block act I) (hN : N ≤ 2 ^ PackedTest.K) {e : Env} (he : EnvOk N e)
    {s : PackedTest.Sum} (hs : SumAll I s)
    {h : PackedTest.Hint} {k : KB} (H : PackedTest.step N g b D R s h e k = true) :
    ∃ a, k a = true ∧ EnvOk N (.cons b D a e) ∧ st a = sval act g (sts e) s := by
  obtain ⟨h1, H⟩ := cif_true H
  obtain ⟨h2, H⟩ := cif_true H
  have hb : b < 30 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h1)
  have hD : D < 7 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h2)
  obtain ⟨l, h3, h4⟩ := sum_spec hB hb he hs (acc := .nil) (v := 0) (fun _ =>
      ⟨trivial, trivial, rfl⟩) H
  have h3 : collect N b D R h l k = true := h3
  obtain ⟨h5, h6, h7⟩ := h4 (collect_total h3)
  obtain ⟨a, h8, h9, -, h10⟩ := collect_spec hN hb hD h3 h5 h6
  exact ⟨a, h8, ⟨⟨hb, hD, h9⟩, he⟩, by rw [h10, h7, add_zero]⟩

/-- **A run.** -/
theorem run_spec (hB : Block act I) (hN : N ≤ 2 ^ PackedTest.K) {l : PackedTest.Prog}
    (hl : ProgAll I l) {e : Env} (he : EnvOk N e)
    {k : Env → Bool} (H : PackedTest.run N l e k = true) : ∃ r, k r = true ∧ EnvOk N r ∧ sts r =
        vals act l (sts e) := by
  induction l generalizing e with
  | nil => exact ⟨e, H, he, rfl⟩
  | cons g b D R s h tl ih =>
    have H : PackedTest.step N g b D R s h e (fun t => PackedTest.run N tl (.cons b D t e) k) =
        true := H
    obtain ⟨a, h1, h2, h3⟩ := step_spec hB hN he hl.1 H
    obtain ⟨r, h4, h5, h6⟩ := ih hl.2 h2 h1
    refine ⟨r, h4, h5, ?_⟩
    rw [h6, sts, h3, vals]

/-- What a list of registers says about the values of a program: each has the claimed blocks, in
order for `N`. -/
def Holds (N : ℕ) (L : List St) : PackedTest.End → Prop
  | .last i b D t => (b < 30 ∧ D < 7 ∧ StOk N (2 ^ b) D t) ∧ L.getD i 0 = st t
  | .cons i b D t tl => ((b < 30 ∧ D < 7 ∧ StOk N (2 ^ b) D t) ∧ L.getD i 0 = st t) ∧ Holds N L tl

/-- The first registers of a part, for some `M`: they come from a part with this `M`, or from
`good`. -/
def EnvFrom : Env → Prop
  | .nil => True
  | .cons b D t r => (b < 30 ∧ D < 7 ∧ ∃ M, StOk M (2 ^ b) D t) ∧ EnvFrom r
theorem EnvFrom.at {r : Env} (h : EnvFrom r) {i b D : ℕ} {t : Blk} (h' : At r i b D t) :
    b < 30 ∧ D < 7 ∧ ∃ M, StOk M (2 ^ b) D t := by
  induction r generalizing i with
  | nil => exact absurd h' id
  | cons b1 D1 t1 r ih =>
    cases i with
    | zero => obtain ⟨rfl, rfl, rfl⟩ := h'; exact h.1
    | succ i => exact ih h.2 h'

/-- **The test of a part of a program.** The registers named in `z` have the values of the program.
-/
theorem test_exact (hB : Block act I) (hN : N ≤ 2 ^ PackedTest.K) {l : PackedTest.Prog}
    (hl : ProgAll I l) {e : Env} (he : EnvFrom e)
    {z : PackedTest.End} (H : PackedTest.test N l e z = true) : Holds N (vals act l (sts e)) z := by
  obtain ⟨h1, k, h2, h3⟩ := test_spec H
  have he' : EnvOk N e := envOk_of_at fun i b D t h => by
    obtain ⟨a1, a2, M, a3⟩ := he.at h
    exact ⟨a1, a2, a3.change (h1 i b D t h)⟩
  obtain ⟨r, h4, h5, h6⟩ := run_spec hB hN hl he' h2
  have h7 := h3 r h4
  rw [← h6]
  clear H h2 h3 h4 h6
  induction z with
  | last i b D t => exact ⟨h5.at h7, h7.sts⟩
  | cons i b D t tl ih => exact ⟨⟨h5.at h7.1, h7.1.sts⟩, ih h7.2⟩

/-! ### From part to part -/

/-- A register that is stored at the end of a part. -/
def EndAt : PackedTest.End → ℕ → ℕ → ℕ → Blk → Prop
  | .last i b D t, i', b', D', t' => i = i' ∧ b = b' ∧ D = D' ∧ t = t'
  | .cons i b D t tl, i', b', D', t' => (i = i' ∧ b = b' ∧ D = D' ∧ t = t') ∨ EndAt tl i' b' D' t'

/-- **A stored register** has the value of the program, and other parts can start with it: any
number of them, each with its own `N`, and with registers of other parts beside it. -/
theorem Holds.at {N : ℕ} {L : List St} {z : PackedTest.End} (h : Holds N L z) {i b D : ℕ} {t : Blk}
    (h' : EndAt z i b D t) :
    (b < 30 ∧ D < 7 ∧ ∃ M, StOk M (2 ^ b) D t) ∧ st t = L.getD i 0 := by
  induction z with
  | last i1 b1 D1 t1 => obtain ⟨rfl, rfl, rfl, rfl⟩ := h'; exact ⟨⟨h.1.1, h.1.2.1, N, h.1.2.2⟩,
        h.2.symm⟩
  | cons i1 b1 D1 t1 tl ih =>
    rcases h' with ⟨rfl, rfl, rfl, rfl⟩ | h'
    · exact ⟨⟨h.1.1.1, h.1.1.2.1, N, h.1.1.2.2⟩, h.1.2.symm⟩
    · exact ih h.2 h'
/-- The first register of a program. -/
theorem good_from {N b D : ℕ} {t : Blk} (h : PackedTest.good N b D t = true) : b < 30 ∧ D < 7 ∧ ∃ M,
    StOk M (2 ^ b) D t :=
  have h1 := good_spec h
  ⟨h1.1, h1.2.1, N, h1.2.2⟩

end QED.FourLoop.LineTrace.PackedSound
