/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.KernelClose
public import QED.FourLoop.LineTrace.Run

/-!
# The program of the kernel computes the formal program

`compile` translates a formal program (`QED.FourLoop.LineTrace.Run`) into a program of
`QED.FourLoop.LineTrace.Kernel`, if its conditions are satisfied. The two have the same result.

* `Info`: what is known about a register: its open indices and a lower bound of its keys;
* `compile`, `Code`: the translation, for given tables of the scalar products and of the labels;
* `Tab.Rep`: the tables have the values of the data of the formal program;
* `runP_eq`: **the program of the kernel has the result of the formal program**;
* `result_of_lastP`: a comparison of the last polynomial gives the value of the formal program.
-/

@[expose] public section

open Finset QED.FourLoop.LineTrace
open QED.FourLoop.TraceKernel (Pol El Dot)
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace.Kernel

/-! ### The translation -/

/-- The tables of a word: the scalar products of a vector with the generators, the key and the
exponent of the inverse of each label. -/
structure Tab where
  /-- The scalar products of a vector with the generators. -/
  dots : List (ℕ × ℤ) → Dots
  /-- The key of a label. -/
  key : ℕ → ℕ
  /-- The exponent of `2` in the inverse of a label. -/
  ex : ℕ → ℕ
  /-- The exponent of `2` in the dimension. -/
  W : ℕ

/-- What is known about a register. -/
structure Info where
  /-- The open indices. -/
  o : List ℕ
  /-- A lower bound for the keys. -/
  l : ℕ

/-- The register zero. -/
def Info.zero : Info := ⟨[], 0⟩

/-- A list of indices in the program. -/
def opOf : List ℕ → Comp
  | [] => .nil
  | q :: o => .cons q 0 (opOf o)

/-- The side in the program. -/
def sideOf (s : Bool) : ℕ := if s then 1 else 0

/-- A polynomial in the dimension at `2 ^ W`. -/
def numOf (W : ℕ) (c : List ℤ) : ℤ := c.foldr (fun a r => a + 2 ^ W * r) 0

/-- One instruction, and what is known about its result. -/
def Tab.ins (T : Tab) (r : List Info) : LineTrace.Ins → Option (Ins × Info)
  | .vec i s g v =>
    let a := r.getD i .zero
    if g < 15 ∧ ∀ e ∈ v, e.1 < 5 ∧ (e.2 = 1 ∨ e.2 = -1) then
      some (.vec i (sideOf s) g (.mk (compOf v) (T.dots v)) (opOf a.o), a) else none
  | .opn i s g q =>
    let a := r.getD i .zero
    if g < 15 ∧ q < 6 ∧ q ∉ a.o then
      some (.opn i (sideOf s) g q (opOf a.o), ⟨q :: a.o, a.l⟩) else none
  | .cls i s g q =>
    let a := r.getD i .zero
    if g < 15 ∧ q ∈ a.o then
      some (.cls i (sideOf s) g q (opOf (a.o.erase q)), ⟨a.o.erase q, a.l⟩) else none
  | .dia i g _ => some (.dia i g, r.getD i .zero)
  | .lin i c =>
    let x := numOf T.W c
    some (.lin i (if x < 0 then 1 else 0) x.natAbs 0, r.getD i .zero)
  | .add i j =>
    let a := r.getD i .zero
    let b := r.getD j .zero
    if (∀ q ∈ a.o, q ∈ b.o) ∧ ∀ q ∈ b.o, q ∈ a.o then
      some (.add i j, ⟨a.o, min a.l b.l⟩) else none
  | .div i j =>
    let a := r.getD i .zero
    if T.key j ≤ a.l then some (.subk i (T.key j) (T.ex j), ⟨a.o, a.l - T.key j⟩) else none
  | .ren i p q =>
    let a := r.getD i .zero
    if ((p = 4 ∧ q = 5) ∨ (p = 5 ∧ q = 4)) ∧ p ∈ a.o ∧ q ∉ a.o then
      some (.ren i p q (opOf (a.o.erase p)), ⟨q :: a.o.erase p, a.l⟩) else none
  | .drop _ => none

/-- **The translation of a program.** -/
def Tab.compile (T : Tab) : List LineTrace.Ins → List Info → Option Prog
  | [], _ => some .done
  | .drop i :: l, r => (T.compile l (r.set i .zero)).map (.drop i)
  | a :: l, r => (T.ins r a).bind fun x => (T.compile l (x.2 :: r)).map (.ins x.1)

/-! ### The registers -/

noncomputable section

variable {M : ℕ}

/-- The data of the formal program in the ring of the polynomials of the kernel. -/
structure Tab.Rep (T : Tab) (basis : ℕ → V) (Δ : Data (Lau M)) : Prop where
  dim : Δ.dim = dimV M T.W
  ok : ∀ v, OkDots (T.dots v)
  dots : ∀ v, (∀ e ∈ v, e.1 < 5) → ∀ j < 5, dotsV M (T.dots v) j = Δ.dots v j
  inv : ∀ j, Δ.inv j = invV M (T.key j) (T.ex j)
  basis : ∀ i < 5, basis i = .mk (compOf [(i, 1)]) (T.dots [(i, 1)])

/-- A register of the kernel, what is known about it, and its state. -/
structure RegOk (e : El) (a : Info) (S : State (Lau M)) : Prop where
  ok : OkE a.o.toFinset (· ≤ M) a.l e
  val : staV M e = S
  nodup : a.o.Nodup
  lt : ∀ q ∈ a.o, q < 6

/-- The registers. -/
def EnvOk : Env → List Info → List (State (Lau M)) → Prop
  | .nil, [], [] => True
  | .cons e r, a :: l, S :: L => RegOk e a S ∧ EnvOk r l L
  | _, _, _ => False

/-- The empty list is a correct register zero. -/
theorem regOk_zero : RegOk (M := M) .nil .zero 0 :=
  ⟨trivial, rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- The register `i` of a correct list of registers is correct for the information and the state at
this place. -/
theorem getK_eq {r : Env} {l : List Info} {L : List (State (Lau M))} (h : EnvOk r l L) (i : ℕ) :
    ∃ e, (∀ (α : Type) (f : El → α), r.getK i f = f e) ∧ RegOk e (l.getD i .zero) (L.getD i 0) := by
  induction r generalizing l L i with
  | nil =>
    match l, L, h with
    | [], [], _ => exact ⟨.nil, fun _ _ => rfl, regOk_zero⟩
  | cons e r ih =>
    match l, L, h with
    | a :: l, S :: L, h =>
      cases i with
      | zero => exact ⟨e, fun _ _ => rfl, h.1⟩
      | succ i => exact ih h.2 i

/-- Emptying the register `i` keeps the registers correct, with the register zero and the state zero
at this place. -/
theorem drop_ok {r : Env} {l : List Info} {L : List (State (Lau M))} (h : EnvOk r l L) (i : ℕ) :
    EnvOk (r.drop i) (l.set i .zero) (L.set i 0) := by
  induction r generalizing l L i with
  | nil =>
    match l, L, h with
    | [], [], _ => trivial
  | cons e r ih =>
    match l, L, h with
    | a :: l, S :: L, h =>
      cases i with
      | zero => exact ⟨regOk_zero, h.2⟩
      | succ i => exact ⟨h.1, ih h.2 i⟩

/-- The indices in the list `opOf o` are those of `o`. -/
theorem list_opOf (o : List ℕ) : (opOf o).list.map Prod.fst = o := by
  induction o with
  | nil => rfl
  | cons q o ih =>
    rw [opOf, Comp.list, List.map_cons, ih]

/-- For different indices below `6` the list `opOf o` is a list of the set of these indices. -/
theorem lists_opOf {o : List ℕ} (h : o.Nodup) (hl : ∀ q ∈ o, q < 6) :
    Lists (opOf o) o.toFinset where
  nodup := by rwa [list_opOf]
  mem q := by rw [list_opOf, List.mem_toFinset]
  lt q hq := hl q (List.mem_toFinset.mp hq)

/-- The number of a side is below `2`. -/
theorem sideOf_lt (s : Bool) : sideOf s < 2 := by cases s <;> decide

/-- The number of a side is `1` if and only if the side is the left one. -/
theorem sideOf_beq (s : Bool) : (sideOf s == 1) = s := by cases s <;> rfl

/-- An integer is its sign times its absolute value modulo `M`. -/
theorem natAbs_sign (x : ℤ) :
    (-1 : ZMod M) ^ (if x < 0 then 1 else 0) * (x.natAbs : ZMod M) = x := by
  split_ifs with h
  · rw [pow_one, neg_one_mul, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg h, Int.cast_neg,
      neg_neg]
  · rw [pow_zero, one_mul, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (not_lt.mp h)]

/-- The number `numOf W c` is the value of the polynomial `c` at the dimension `2 ^ W`. -/
theorem numOf_eq (W : ℕ) (c : List ℤ) :
    (.single 0 ((numOf W c : ℤ) : ZMod M) : Lau M) = polyAt c (dimV M W) := by
  induction c with
  | nil => exact (congrArg _ Int.cast_zero).trans (AddMonoidAlgebra.single_zero _)
  | cons a c ih =>
    have h1 : numOf W (a :: c) = a + 2 ^ W * numOf W c := rfl
    have h2 : polyAt (a :: c) (dimV M W) = (a : Lau M) + dimV M W * polyAt c (dimV M W) := rfl
    have h3 : (a : Lau M) = .single 0 (a : ZMod M) := rfl
    rw [h1, h2, ← ih, h3, dimV, AddMonoidAlgebra.single_mul_single, zero_add,
      ← AddMonoidAlgebra.single_add]
    push_cast
    rfl

/-- The state of an instruction after the reduction of the numbers. -/
theorem regOk_norm {N : ℕ} (hM : M = 2 ^ N - 1) (h0 : 0 < M) {e : El} {a : Info}
    {S : State (Lau M)} (hn : a.o.Nodup) (hl : ∀ q ∈ a.o, q < 6)
    (ho : OkE a.o.toFinset (fun _ => True) a.l e) (hv : staV M e = S) :
    RegOk (normS N M e) a S :=
  ⟨okE_normS h0 N ho, by rw [staV_normS hM, hv], hn, hl⟩

variable {T : Tab} {basis : ℕ → V} {Δ : Data (Lau M)}

/-- Tables with the values of the data give the five generators with their scalar products. -/
theorem Tab.Rep.basis_ok (h : T.Rep basis Δ) : Basis M basis Δ.gram := fun i hi =>
  ⟨_, h.basis i hi, h.ok _, fun j hj => by
    rw [h.dots _ (by simpa using hi) j hj, Data.dots, List.map_singleton, List.sum_singleton,
      Int.cast_one, one_mul]⟩

/-- **One instruction.** -/
theorem exec_ok {N : ℕ} (hM : M = 2 ^ N - 1) (h0 : 0 < M) (hT : T.Rep basis Δ) {r : Env}
    {l : List Info} {L : List (State (Lau M))} (h : EnvOk r l L)
    (a : LineTrace.Ins) {x : Ins × Info}
    (hx : T.ins l a = some x) :
    RegOk (normS N M (exec M T.W bitTable gradeTable parityTable gradeList basis r x.1)) x.2
      (LineTrace.exec Δ L a) := by
  cases a with
  | vec i s g v =>
    simp only [Tab.ins] at hx
    split_ifs at hx with hc
    obtain ⟨hg, hv⟩ := hc
    obtain rfl := Option.some.inj hx
    obtain ⟨e, he, hr⟩ := getK_eq h i
    have hop := lists_opOf hr.nodup hr.lt
    have hs := sideOf_lt s
    refine regOk_norm hM h0 hr.nodup hr.lt ?_ ?_
    · change OkE _ _ _ (r.getK i fun a => mergeE (vecm M bitTable gradeTable parityTable _ g _ _ a)
        (cutG gradeTable g a))
      rw [he]
      exact okE_mergeE (fun _ => trivial) (okE_vecm hs hg hv (hT.ok v) hop hr.ok)
        (okE_cutG (by omega) (hr.ok.mono (fun _ _ => trivial) le_rfl))
    · change staV M (r.getK i fun a => mergeE (vecm M bitTable gradeTable parityTable _ g _ _ a)
        (cutG gradeTable g a)) = _
      rw [he, staV_mergeE, staV_vecm hs hg hv (hT.ok v) hop hr.ok, staV_cutG (by omega), hr.val,
        sideOf_beq, vecT_congr s v (hT.dots v fun e he => (hv e he).1), LineTrace.exec, map_add,
        add_comm]
  | opn i s g q =>
    simp only [Tab.ins] at hx
    split_ifs at hx with hc
    obtain ⟨hg, hq, h1⟩ := hc
    obtain rfl := Option.some.inj hx
    obtain ⟨e, he, hr⟩ := getK_eq h i
    have hop := lists_opOf hr.nodup hr.lt
    have hs := sideOf_lt s
    have h1' : q ∉ (l.getD i .zero).o.toFinset := fun e => h1 (List.mem_toFinset.mp e)
    refine regOk_norm hM h0 (List.nodup_cons.mpr ⟨h1, hr.nodup⟩) ?_ ?_ ?_
    · intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact hq
      · exact hr.lt q' hq'
    · change OkE _ _ _ (r.getK i fun a => openm M bitTable gradeTable parityTable _ g q _ a)
      rw [he, List.toFinset_cons]
      exact okE_openm hs hg hq h1' hop hr.ok
    · change staV M (r.getK i fun a => openm M bitTable gradeTable parityTable _ g q _ a) = _
      rw [he, staV_openm hs hg hq h1' hop hr.ok, hr.val, sideOf_beq, LineTrace.exec]
  | cls i s g q =>
    simp only [Tab.ins] at hx
    split_ifs at hx with hc
    obtain ⟨hg, h1⟩ := hc
    obtain rfl := Option.some.inj hx
    obtain ⟨e, he, hr⟩ := getK_eq h i
    have h1' := List.mem_toFinset.mpr h1
    have h2 : ((l.getD i .zero).o.erase q).toFinset = (l.getD i .zero).o.toFinset.erase q := by
      ext q'
      rw [List.mem_toFinset, hr.nodup.mem_erase_iff, mem_erase, List.mem_toFinset]
    have hn := hr.nodup.erase q
    have hl : ∀ q' ∈ (l.getD i .zero).o.erase q, q' < 6 := fun q' hq' =>
      hr.lt q' (List.mem_of_mem_erase hq')
    have hop := lists_opOf hn hl
    rw [h2] at hop
    have hs := sideOf_lt s
    refine regOk_norm hM h0 hn hl ?_ ?_
    · change OkE _ _ _ (r.getK i fun a => closem M T.W bitTable gradeTable parityTable gradeList
        basis _ g q _ a)
      rw [he, h2]
      exact okE_closem hT.basis_ok hs hg (hr.lt q h1) h1' hop hr.ok
    · change staV M (r.getK i fun a => closem M T.W bitTable gradeTable parityTable gradeList
        basis _ g q _ a) = _
      rw [he, staV_closem hT.basis_ok hs hg (hr.lt q h1) h1' hop hr.ok, hr.val, sideOf_beq,
        LineTrace.exec, hT.dim]
  | dia i g q =>
    obtain rfl := Option.some.inj hx
    obtain ⟨e, he, hr⟩ := getK_eq h i
    refine regOk_norm hM h0 hr.nodup hr.lt ?_ ?_
    · change OkE _ _ _ (r.getK i fun a => diag M T.W gradeList g a)
      rw [he]
      exact okE_diag g hr.ok
    · change staV M (r.getK i fun a => diag M T.W gradeList g a) = _
      rw [he, staV_diag g hr.ok, hr.val, LineTrace.exec, hT.dim]
  | lin i c =>
    obtain rfl := Option.some.inj hx
    obtain ⟨e, he, hr⟩ := getK_eq h i
    have hn : (if numOf T.W c < 0 then 1 else 0) < 2 := by split_ifs <;> omega
    refine regOk_norm hM h0 hr.nodup hr.lt ?_ ?_
    · change OkE _ _ _ (r.getK i fun a => lin M _ _ _ a)
      rw [he]
      exact okE_lin _ _ _ hr.ok
    · change staV M (r.getK i fun a => lin M _ _ _ a) = _
      rw [he, staV_lin hn _ _ hr.ok, hr.val, LineTrace.exec, hT.dim, ← numOf_eq, termV, pow_zero,
        mul_one, natAbs_sign, Nat.cast_zero]
  | add i j =>
    simp only [Tab.ins] at hx
    split_ifs at hx with hc
    obtain rfl := Option.some.inj hx
    obtain ⟨e, he, hr⟩ := getK_eq h i
    obtain ⟨e', he', hr'⟩ := getK_eq h j
    have h2 : (l.getD j .zero).o.toFinset = (l.getD i .zero).o.toFinset := by
      ext q
      rw [List.mem_toFinset, List.mem_toFinset]
      exact ⟨hc.2 q, hc.1 q⟩
    have h3 := hr'.ok
    rw [h2] at h3
    refine regOk_norm hM h0 hr.nodup hr.lt ?_ ?_
    · change OkE _ _ _ (r.getK i fun a => r.getK j fun b => mergeE a b)
      rw [he, he']
      exact okE_mergeE (fun _ => trivial) (hr.ok.mono (fun _ _ => trivial) (min_le_left _ _))
        (h3.mono (fun _ _ => trivial) (min_le_right _ _))
    · change staV M (r.getK i fun a => r.getK j fun b => mergeE a b) = _
      rw [he, he', staV_mergeE, hr.val, hr'.val, LineTrace.exec]
  | div i j =>
    simp only [Tab.ins] at hx
    split_ifs at hx with hc
    obtain rfl := Option.some.inj hx
    obtain ⟨e, he, hr⟩ := getK_eq h i
    refine regOk_norm hM h0 hr.nodup hr.lt ?_ ?_
    · change OkE _ _ _ (r.getK i fun a => subk M _ _ a)
      rw [he]
      exact okE_subk _ _ hr.ok
    · change staV M (r.getK i fun a => subk M _ _ a) = _
      rw [he, staV_subk _ hc hr.ok, hr.val, LineTrace.exec, hT.inv]
  | ren i p q =>
    simp only [Tab.ins] at hx
    split_ifs at hx with hc
    obtain ⟨hpq, h1, h3⟩ := hc
    obtain rfl := Option.some.inj hx
    obtain ⟨e, he, hr⟩ := getK_eq h i
    have h1' := List.mem_toFinset.mpr h1
    have h3' : q ∉ (l.getD i .zero).o.toFinset := fun e => h3 (List.mem_toFinset.mp e)
    have h2 : ((l.getD i .zero).o.erase p).toFinset = (l.getD i .zero).o.toFinset.erase p := by
      ext q'
      rw [List.mem_toFinset, hr.nodup.mem_erase_iff, mem_erase, List.mem_toFinset]
    have hn := hr.nodup.erase p
    have hl : ∀ q' ∈ (l.getD i .zero).o.erase p, q' < 6 := fun q' hq' =>
      hr.lt q' (List.mem_of_mem_erase hq')
    have hop := lists_opOf hn hl
    rw [h2] at hop
    refine regOk_norm hM h0 (List.nodup_cons.mpr ⟨fun e => h3 (List.mem_of_mem_erase e), hn⟩)
      ?_ ?_ ?_
    · intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact (names_lt hpq).2
      · exact hl q' hq'
    · change OkE _ _ _ (r.getK i fun a => ren p q _ a)
      rw [he, List.toFinset_cons, h2]
      exact okE_ren hpq h1' h3' _ (fun _ => trivial) (hr.ok.mono (fun _ _ => trivial) le_rfl)
    · change staV M (r.getK i fun a => ren p q _ a) = _
      rw [he, staV_ren hpq h1' hop hr.ok, hr.val, LineTrace.exec]
  | drop i => exact absurd hx (by simp [Tab.ins])

/-- **The program of the kernel has the result of the formal program.** -/
theorem runP_eq {N : ℕ} (hM : M = 2 ^ N - 1) (h0 : 0 < M) (hT : T.Rep basis Δ)
    (p : List LineTrace.Ins) {r : Env} {l : List Info} {L : List (State (Lau M))}
    (h : EnvOk r l L) {q : Prog} (hq : T.compile p l = some q) :
    ∃ r' l', (∀ (β : Type) (f : Env → β), runP N M T.W bitTable gradeTable parityTable
        gradeList basis
      q r f = f r') ∧ EnvOk r' l' (run Δ p L) := by
  induction p generalizing r l L q with
  | nil =>
    obtain rfl := Option.some.inj hq
    exact ⟨r, l, fun _ _ => rfl, h⟩
  | cons a p ih =>
    have key (hd : ∀ i, a ≠ .drop i) : ∃ r' l', (∀ (β : Type) (f : Env → β),
        runP N M T.W bitTable gradeTable parityTable gradeList basis q r f = f r') ∧
          EnvOk r' l' (run Δ (a :: p) L) := by
      have h1 : T.compile (a :: p) l =
          (T.ins l a).bind fun x => (T.compile p (x.2 :: l)).map (.ins x.1) := by
        cases a with
        | drop i => exact absurd rfl (hd i)
        | _ => rfl
      have h2 : run Δ (a :: p) L = run Δ p (LineTrace.exec Δ L a :: L) := by
        cases a with
        | drop i => exact absurd rfl (hd i)
        | _ => rfl
      rw [h1] at hq
      obtain ⟨x, hx, hq⟩ := Option.bind_eq_some_iff.mp hq
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨r', l', h3, h4⟩ := ih (r := .cons _ r) (l := x.2 :: l)
        (L := LineTrace.exec Δ L a :: L) ⟨exec_ok hM h0 hT h a hx, h⟩ hq'
      refine ⟨r', l', fun β f => ?_, h2 ▸ h4⟩
      have h5 : runP N M T.W bitTable gradeTable parityTable gradeList basis (.ins x.1 q') r f =
          normE N M (exec M T.W bitTable gradeTable parityTable gradeList basis r x.1) fun e =>
            runP N M T.W bitTable gradeTable parityTable gradeList basis q' (.cons e r) f := rfl
      rw [h5, normE_eq]
      exact h3 β f
    cases a with
    | drop i =>
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨r', l', h3, h4⟩ := ih (drop_ok h i) hq'
      exact ⟨r', l', h3, h4⟩
    | _ => exact key fun _ => nofun

/-- **A comparison of the last polynomial** gives the coefficient of the unit matrix. -/
theorem result_of_lastP {N : ℕ} (hM : M = 2 ^ N - 1) (h0 : 0 < M) (hT : T.Rep basis Δ)
    {p : List LineTrace.Ins} {k u : ℕ} (hu : u ≤ M) {q : Prog}
    (hq : T.compile p [⟨[], k⟩] = some q) {f : Pol → Bool} {t : Lau M}
    (hf : ∀ p, f p = true → polV M p = t)
    (h : (runP N M T.W bitTable gradeTable parityTable gradeList basis q
      (.cons (.cons 0 (.cons k u .nil) .nil) .nil) fun r => lastP r f) = true) :
    (run Δ p [.single 0 (.single (k : ℤ) (u : ZMod M))]).getD 0 0 0 = t := by
  have h1 : EnvOk (M := M) (.cons (.cons 0 (.cons k u .nil) .nil) .nil) [⟨[], k⟩]
      [.single 0 (.single (k : ℤ) (u : ZMod M))] := by
    refine ⟨⟨⟨⟨0, 0, ⟨by norm_num, fun q hq => ?_⟩, ?_⟩, ⟨le_rfl, hu, trivial⟩, trivial⟩, ?_,
      List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩, trivial⟩
    · exact .inl ⟨by simp, by simp, rfl⟩
    · simp [enc]
    · rw [staV, staV, polV, polV, add_zero, add_zero]
  obtain ⟨r', l', h2, h3⟩ := runP_eq hM h0 hT p h1 hq
  rw [h2] at h
  obtain ⟨e, he, hr⟩ := getK_eq h3 0
  rw [← hr.val]
  have h4 : (r'.getK 0 fun a => El.rec (motive := fun _ => Bool) (f .nil) (fun c p t _ =>
      Bool.rec (motive := fun _ => Bool) false (El.rec (motive := fun _ => Bool) (f p)
        (fun _ _ _ _ => false) t) (Nat.beq c 0)) a) = true := h
  rw [he] at h4
  cases e with
  | nil => exact hf _ h4
  | cons c p t =>
    change Bool.rec (motive := fun _ => Bool) false (El.rec (motive := fun _ => Bool) (f p)
        (fun _ _ _ _ => false) t) (Nat.beq c 0) = true at h4
    rw [cif_beq] at h4
    split_ifs at h4 with h5
    subst h5
    cases t with
    | nil => rw [staV, staV, add_zero, Finsupp.single_eq_same]; exact hf p h4
    | cons => exact absurd h4 Bool.false_ne_true

end

end QED.FourLoop.LineTrace.Kernel

end
