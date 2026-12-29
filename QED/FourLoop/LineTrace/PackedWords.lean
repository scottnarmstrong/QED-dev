/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedKeys
public import QED.FourLoop.LineTrace.PackedPrograms

/-! # The words of a program

The program runs once more on sums of words, without the numbers. `Wd a S` says that the state `S`
has the value of the sum of words `a`, for all scalar products and for every even dimension.

* `wprog`: the run on words; `wprog_spec`: **the registers of a program have the values of its
  words**;
* `part_spec`: the same for the registers that are stored at the end of a part. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.LineTrace renaming Reg → WReg, Holds → LHolds
open QED.FourLoop.LineTrace (Data Geometry Term cutS lift lift_single vecT openT closeT polyAt wexec
    lim near_lim fin_cut
  holds_exec holds_zero exec)
open QED.FourLoop.TraceBlade (Gammas)
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (NL Blk)
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high

/-! ### The run -/

/-- The coefficients of `p - r` as a polynomial in the dimension. -/
def coef (p r : ℕ) : List ℤ :=
  let a : ℤ := (p % 2 ^ 31 : ℕ) - (r % 2 ^ 31 : ℕ)
  let b : ℤ := (p / 2 ^ 31 % 2 ^ 31 : ℕ) - (r / 2 ^ 31 % 2 ^ 31 : ℕ)
  let c : ℤ := (p / 2 ^ 62 : ℕ) - (r / 2 ^ 62 : ℕ)
  [a - 4 * b + 16 * c, b - 8 * c, c]
/-- A sum of words times `p - r`. -/
def wscale (p r : ℕ) (a : WReg) : WReg :=
  if p = 1 ∧ r = 0 then a else ⟨a.o, a.lev, a.ws.map fun t => { t with c := coef p r :: t.c }⟩
/-- One instruction. -/
def wins (g : ℕ) (a : WReg) : PackedTest.Ins → Option WReg
  | .one => some ⟨a.o, lim g a.lev, a.ws⟩
  | .vec v _ => wexec [a] (.vec 0 false g ((nlist v).map fun i => (i, 1)))
  | .opn q _ => wexec [a] (.opn 0 false g q)
  | .cls q _ _ => wexec [a] (.cls 0 false g q)
  | .mon _ _ _ _ => none
/-- A register with words: the sum, and the number of vectors in the words. -/
abbrev WS := WReg × ℕ
/-- One term of a sum. -/
def wterm (L : List WS) (g p r : ℕ) (i : PackedTest.Ins) (j : ℕ) : Option WS :=
  let a := L.getD j (.zero, 0)
  if a.2 ≤ 13 then (wins g a.1 i).map fun b => (wscale p r b, outS a.2 i) else none
/-- The sum of two registers. -/
def wadd (a b : WS) : Option WS :=
  if (∀ q ∈ a.1.o, q ∈ b.1.o) ∧ ∀ q ∈ b.1.o, q ∈ a.1.o then
    some (⟨a.1.o, min a.1.lev b.1.lev, a.1.ws ++ b.1.ws⟩, max a.2 b.2) else none
/-- The sum of a step. -/
def wsum (L : List WS) (g : ℕ) : PackedTest.Sum → Option WS
  | .nil => some (.zero, 0)
  | .cons p r i j tl => (wterm L g p r i j).bind fun a => match tl with
    | .nil => some a
    | .cons _ _ _ _ _ => (wsum L g tl).bind fun b => wadd a b
/-- **The run on words.** -/
def wprog : PackedTest.Prog → List WS → Option (List WS)
  | .nil, L => some L
  | .cons g _ _ _ s _ tl, L => (wsum L g s).bind fun a => wprog tl (a :: L)

/-! ### The values of the words -/

/-- **The state `S` has the value of the words of `a`.** -/
def Wd (a : WS) (S : St) : Prop := S ∈ Sup a.1.o.toFinset a.2 ∧
  ∀ (A : Type) [Ring A] [Algebra ℂ A] (D : ℕ) (G : Gammas ℂ A D) (P : ℕ → Fin D → ℂ) (τ : A →ₗ[ℂ] ℂ)
      (Δ : Data ℂ)
    [Invertible (2 : ℂ)], Geometry G Complex.I P τ Δ → Δ.Symm → Δ.gram 0 0 = 1 →
        LHolds G Complex.I P τ Δ a.1 (Phi Δ S)

theorem wd_zero : Wd (.zero, 0) 0 :=
  ⟨zero_mem _, fun A _ _ D G P τ Δ _ _ _ _ => by rw [map_zero]; exact holds_zero⟩

variable {C : Type*} [CommRing C]

theorem lift_add (T T' : ℕ → State C) (S : State C) : lift (fun c => T c + T' c) S = lift T S +
    lift T' S := by
  rw [← LinearMap.add_apply]
  congr 1
  refine Finsupp.lhom_ext fun c x => ?_
  rw [LinearMap.add_apply, lift_single, lift_single, lift_single, smul_add]
theorem lift_id (S : State C) : lift (fun c => .single c 1) S = S := by
  have : lift (fun c => .single c 1) = (LinearMap.id : State C →ₗ[C] State C) :=
    Finsupp.lhom_ext fun c x => by
      rw [lift_single, Finsupp.smul_single, smul_eq_mul, mul_one, LinearMap.id_apply]
  rw [this, LinearMap.id_apply]

/-- **One instruction.** -/
theorem wins_spec {g : ℕ} {a : WS} {S : St} (h : Wd a S) (hs : a.2 ≤ 13) {i : PackedTest.Ins}
    (hi : InsOk i) {b : WReg}
    (hb : wins g a.1 i = some b) : Wd (b, outS a.2 i) (insS g i S) := by
  obtain ⟨h1, h2⟩ := h
  have key (hO : InO a.1.o.toFinset i) (ho : b.o.toFinset = outO a.1.o.toFinset i)
      (H : ∀ (A : Type) [Ring A] [Algebra ℂ A] (D : ℕ) (G : Gammas ℂ A D) (P : ℕ → Fin D → ℂ)
          (τ : A →ₗ[ℂ] ℂ) (Δ : Data ℂ)
        (T : State ℂ) [Invertible (2 : ℂ)], Geometry G Complex.I P τ Δ → LHolds G Complex.I P τ Δ
            a.1 T →
          LHolds G Complex.I P τ Δ b (cutS g (lift (opT Δ i) T))) : Wd (b, outS a.2 i)
              (insS g i S) :=
    ⟨by rw [ho]; exact insS_mem h1 hs hi hO, fun A _ _ D G P τ Δ _ k1 k2 k3 => by
      rw [insS_phi k2 k3 h1 hs hi hO]; exact H A D G P τ Δ _ k1 (h2 A D G P τ Δ k1 k2 k3)⟩
  cases i with
  | one =>
    obtain rfl := Option.some.inj hb
    refine key trivial rfl fun A _ _ D G P τ Δ T _ k1 k2 => ?_
    have e : lift (opT Δ .one) T = T := lift_id T
    rw [e]
    exact ⟨fin_cut k2.mem g, fun β => near_lim k1 g (k2.near β)⟩
  | vec v ls =>
    refine key trivial ?_ fun A _ _ D G P τ Δ T _ k1 k2 => ?_
    · simp only [wins, wexec] at hb
      split_ifs at hb
      obtain rfl := Option.some.inj hb; rfl
    · have h0 : wexec [a.1] (.vec 0 false g ((nlist v).map fun i => (i, 1))) = some b := hb
      have h3 := holds_exec k1 (.cons k2 .nil) _ h0
      have e : lift (opT Δ (.vec v ls)) T = T + lift (vecT false ((nlist v).map fun i => (i, 1))
          (Δ.dots ((nlist v).map fun i => (i, 1)))) T := by
        conv_rhs => rw [← lift_id T, lift_id T]
        exact (lift_add _ _ T).trans (by rw [lift_id])
      rw [e]; exact h3
  | opn q ls =>
    have h0 : wexec [a.1] (.opn 0 false g q) = some b := hb
    have hb' := hb
    simp only [wins, wexec] at hb'
    split_ifs at hb' with hc
    obtain rfl := Option.some.inj hb'
    refine key (fun e => hc.2.2.1 (List.mem_toFinset.mp e)) (List.toFinset_cons ..) fun A _ _ D G P
        τ Δ T _ k1 k2 =>
      holds_exec k1 (.cons k2 .nil) _ h0
  | cls q ts ls =>
    have h0 : wexec [a.1] (.cls 0 false g q) = some b := hb
    have hb' := hb
    simp only [wins, wexec] at hb'
    split_ifs at hb' with hc
    obtain rfl := Option.some.inj hb'
    refine key (List.mem_toFinset.mpr hc.2.2.1) ?_ fun A _ _ D G P τ Δ T _ k1 k2 =>
      holds_exec k1 (.cons k2 .nil) _ h0
    ext p
    simp [outO, and_comm]
  | mon mask val dn up => cases hb

/-- The polynomial in the dimension. -/
theorem polyAt_coef (Δ : Data C) (p r : ℕ) : polyAt (coef p r) Δ.dim = ev Δ (dif p r) := by
  simp only [polyAt, coef, List.foldr_cons, List.foldr_nil, dif, fac, map_sub, map_add, map_mul, ev,
      coe_eval₂RingHom, eval₂_X,
    eval₂_C, Int.coe_castRingHom]
  push_cast
  ring

theorem wscale_spec {p r : ℕ} {a : WS} {S : St} (h : Wd a S) : Wd (wscale p r a.1, a.2)
    (dif p r • S) := by
  rw [wscale]
  split_ifs with h1
  · obtain ⟨rfl, rfl⟩ := h1
    have : dif 1 0 = 1 := by simp [dif, fac]
    rw [this, one_smul]; exact h
  · refine ⟨Submodule.smul_mem _ _ h.1, fun A _ _ D G P τ Δ _ k1 k2 k3 => ?_⟩
    rw [Phi_smul, ← polyAt_coef]
    exact holds_exec k1 (.cons (h.2 A D G P τ Δ k1 k2 k3) .nil) (.lin 0 (coef p r)) rfl

theorem wadd_spec {a b c : WS} {S T : St} (h : Wd a S) (h' : Wd b T) (hc : wadd a b = some c) : Wd c
    (S + T) := by
  rw [wadd] at hc
  split_ifs at hc with ho
  obtain rfl := Option.some.inj hc
  have he : b.1.o.toFinset = a.1.o.toFinset := by
    ext p
    simp only [List.mem_toFinset]
    exact ⟨ho.2 p, ho.1 p⟩
  refine ⟨add_mem (sup_mono (le_max_left _ _) h.1) (sup_mono (le_max_right _ _) (he ▸ h'.1)),
      fun A _ _ D G P τ Δ _ k1 k2 k3 => ?_⟩
  rw [map_add]
  exact holds_exec k1 (.cons (h.2 A D G P τ Δ k1 k2 k3) (.cons (h'.2 A D G P τ Δ k1 k2 k3) .nil))
      (.add 0 1)
    (by rw [wexec]; exact ite_eq_left ho)

/-! ### Sums and programs -/

/-- The registers have the values of the words. -/
def AllWd (R : List WS) (L : List St) : Prop := ∀ i, Wd (R.getD i (.zero, 0)) (L.getD i 0)

theorem wterm_spec {R : List WS} {L : List St} (h : AllWd R L) {g p r j : ℕ} {i : PackedTest.Ins}
    (hi : InsOk i) {a : WS}
    (ha : wterm R g p r i j = some a) : Wd a (dif p r • insS g i (L.getD j 0)) := by
  have h1 := h j
  rw [wterm] at ha
  generalize R.getD j (.zero, 0) = x at h1 ha
  generalize L.getD j 0 = S at h1
  by_cases hs : x.2 ≤ 13
  · rw [ite_eq_left hs] at ha
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp ha
    rw [← e]
    exact wscale_spec (a := (b, outS x.2 i)) (wins_spec h1 hs hi hb)
  · rw [ite_eq_right hs] at ha; cases ha

theorem wsum_spec {R : List WS} {L : List St} (h : AllWd R L) {g : ℕ} {s : PackedTest.Sum}
    (hi : SumAll InsOk s) {a : WS}
    (ha : wsum R g s = some a) : Wd a (sval insS g L s) := by
  induction s generalizing a with
  | nil => obtain rfl := Option.some.inj ha; exact wd_zero
  | cons p r i j tl ih =>
    rw [wsum] at ha
    obtain ⟨b, hb, ha⟩ := Option.bind_eq_some_iff.mp ha
    have h1 := wterm_spec h hi.1 hb
    rw [sval]
    cases tl with
    | nil => obtain rfl := Option.some.inj ha; rw [sval, add_zero]; exact h1
    | cons _ _ _ _ _ =>
      obtain ⟨c, hc, ha⟩ := Option.bind_eq_some_iff.mp ha
      exact wadd_spec h1 (ih hi.2 hc) ha

/-- **The registers of a program have the values of its words.** -/
theorem wprog_spec {l : PackedTest.Prog} (hi : ProgAll InsOk l) {R R' : List WS} {L : List St}
    (h : AllWd R L)
    (hR : wprog l R = some R') : AllWd R' (vals insS l L) := by
  induction l generalizing R L with
  | nil => obtain rfl := Option.some.inj hR; exact h
  | cons g b D n s hn tl ih =>
    obtain ⟨a, ha, hR⟩ := Option.bind_eq_some_iff.mp hR
    refine ih hi.2 (fun i => ?_) hR
    cases i with
    | zero => exact wsum_spec h hi.1 ha
    | succ i => exact h i

/-! ### Parts of a program -/

/-- A stored register: it can be used in the packed test, and it has the value of the words of `a`.
-/
def Stored (a : WS) (b D : ℕ) (t : Blk) : Prop := (b < 30 ∧ D < 7 ∧ ∃ M, StOk M (2 ^ b) D t) ∧
    Wd a (st t)
/-- The registers at the start of a part. -/
def EnvWd : List WS → PackedTest.Env → Prop
  | [], .nil => True
  | a :: R, .cons b D t r => Stored a b D t ∧ EnvWd R r
  | _, _ => False

theorem EnvWd.from {R : List WS} {e : PackedTest.Env} (h : EnvWd R e) : EnvFrom e := by
  induction e generalizing R with
  | nil => trivial
  | cons b D t r ih =>
    cases R with
    | nil => exact h.elim
    | cons a R => exact ⟨h.1.1, ih h.2⟩
theorem EnvWd.all {R : List WS} {e : PackedTest.Env} (h : EnvWd R e) : AllWd R (sts e) := by
  induction e generalizing R with
  | nil =>
    cases R with
    | nil => exact fun i => wd_zero
    | cons a R => exact h.elim
  | cons b D t r ih =>
    cases R with
    | nil => exact h.elim
    | cons a R =>
      intro i
      cases i with
      | zero => exact h.1.2
      | succ i => exact ih h.2 i

end QED.FourLoop.LineTrace.PackedSound
