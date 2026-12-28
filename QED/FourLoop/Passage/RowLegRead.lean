/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# What the program of the leg test computes

Each part of the program hands its result to a test `c`. The theorems here replace the parts by
plain functions: if the program returns `true`, then `c` is true for the result in plain form, and
the small tests on the way are true. `columns_sound` collects this for all columns.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Finset
open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)
open QED.Quadrature.Residual (test)

noncomputable section

/-! ### Trees -/

theorem ITree.get_map {α γ : Type} (f : α → γ) (i : ℕ) :
    ∀ t : ITree α, (t.map f).get i = f (t.get i)
  | .leaf _ => rfl
  | .node m l r => by
    have h1 : (ITree.node m l r).get i = Bool.rec (r.get i) (l.get i) (Nat.blt i m) := rfl
    have h2 : ((ITree.node m l r).map f).get i =
      Bool.rec ((r.map f).get i) ((l.map f).get i) (Nat.blt i m) := rfl
    rw [h1, h2, ITree.get_map f i l, ITree.get_map f i r]
    cases Nat.blt i m <;> rfl

/-- The function `f`, applied to the polynomials. -/
def Fn.map {α γ : Type} (f : α → γ) (r : Fn α) : Fn γ := ⟨r.a, r.q, r.k, r.o, f r.u⟩

/-- The masks of the leg and the offsets. -/
def LegData.pieces (L : LegData) : List Piece × ℕ := withPieces L.w L.σ 0 0 Prod.mk

/-- The wide numbers of a leg. -/
def LegData.wide (L : LegData) : ITree (Fn (List (List ℕ))) :=
  L.U.map fun r => r.map fun x => withLogs L.pieces.1 r.o L.es.length x id

section Read

variable {β : Type}

theorem withSteps_eq (w a t : ℕ) : ∀ {γ : Type} (n : ℕ) (f : List (ℕ × ℕ × ℕ) → γ),
    withSteps w a t n f = f (withSteps w a t n id) := by
  induction t with
  | zero => exact fun _ _ => rfl
  | succ t ih =>
    intro γ n f
    have h {δ : Type} (g : List (ℕ × ℕ × ℕ) → δ) : withSteps w a (t + 1) n g =
        bindN (Nat.mul a (Nat.pow 2 t)) fun x => bindN (Nat.mul w (Nat.pow 2 t)) fun y =>
          bindN (Nat.mul (Nat.pred (Nat.pow 2 x)) (QED.Quadrature.Residual.ones (Nat.mul 2 y) n))
            fun m => withSteps w a t (Nat.mul 2 n) fun l => g ((m, x, y) :: l) := rfl
    simp only [bindN_eq] at h
    replace h {δ : Type} (g : List (ℕ × ℕ × ℕ) → δ) : withSteps w a (t + 1) n g = _ :=
      (h g).trans (ih _ _)
    rw [h id]
    exact h f

theorem withPieces_eq (w : ℕ) (σ : List (ℕ × ℕ × ℕ)) : ∀ {γ : Type} (p s : ℕ)
    (f : List Piece → ℕ → γ), withPieces w σ p s f =
      f (withPieces w σ p s Prod.mk).1 (withPieces w σ p s Prod.mk).2 := by
  induction σ with
  | nil => exact fun _ _ _ => rfl
  | cons c σ ih =>
    intro γ p s f
    have h {δ : Type} (g : List Piece → ℕ → δ) : withPieces w (c :: σ) p s g =
        withSteps w c.1 c.2.2 1 fun l => bindN (Nat.mul c.1 c.2.1) fun b =>
          bindN (Nat.pow 2 b) fun m => bindN (Nat.add s (Nat.shiftLeft
            (Nat.mul (Nat.add (Nat.pow 2 (Nat.pred c.1)) offset)
              (QED.Quadrature.Residual.ones w c.2.1)) p)) fun s =>
          bindN (Nat.add p (Nat.mul w c.2.1)) fun p' =>
            withPieces w σ p' s fun ps s => g (⟨m, b, p, l⟩ :: ps) s := rfl
    simp only [bindN_eq] at h
    replace h {δ : Type} (g : List Piece → ℕ → δ) : withPieces w (c :: σ) p s g = _ :=
      (h g).trans ((withSteps_eq _ _ _ _ _).trans (ih _ _ _))
    rw [h Prod.mk]
    exact h f

theorem withSpread_eq (l : List (ℕ × ℕ × ℕ)) : ∀ {γ : Type} (x : ℕ) (f : ℕ → γ),
    withSpread l x f = f (withSpread l x id) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons c l ih =>
    intro γ x f
    have h {δ : Type} (g : ℕ → δ) : withSpread (c :: l) x g = bindN (Nat.add (Nat.land x c.1)
        (Nat.shiftLeft (Nat.land (Nat.shiftRight x c.2.1) c.1) c.2.2)) fun x =>
          withSpread l x g := rfl
    simp only [bindN_eq] at h
    replace h {δ : Type} (g : ℕ → δ) : withSpread (c :: l) x g = _ := (h g).trans (ih _ g)
    rw [h id]
    exact h f

theorem withPoly_eq (ps : List Piece) : ∀ {γ : Type} (s x : ℕ) (f : ℕ → ℕ → γ),
    withPoly ps s x f = f (withPoly ps s x Prod.mk).1 (withPoly ps s x Prod.mk).2 := by
  induction ps with
  | nil => exact fun _ _ _ => rfl
  | cons p ps ih =>
    intro γ s x f
    have h {δ : Type} (g : ℕ → ℕ → δ) : withPoly (p :: ps) s x g =
        bindN (Nat.mod x p.m) fun y => withSpread p.l y fun y =>
          bindN (Nat.add s (Nat.shiftLeft y p.p)) fun s => bindN (Nat.shiftRight x p.b) fun x =>
            withPoly ps s x g := rfl
    simp only [bindN_eq] at h
    replace h {δ : Type} (g : ℕ → ℕ → δ) : withPoly (p :: ps) s x g = _ :=
      (h g).trans ((withSpread_eq _ _ _).trans (ih _ _ _))
    rw [h Prod.mk]
    exact h f

theorem withPolys_eq (ps : List Piece) (o : ℕ) : ∀ {γ : Type} (x : ℕ) (f : List ℕ → ℕ → γ),
    withPolys ps o x f = f (withPolys ps o x Prod.mk).1 (withPolys ps o x Prod.mk).2 := by
  induction o with
  | zero => exact fun _ _ => rfl
  | succ o ih =>
    intro γ x f
    have h {δ : Type} (g : List ℕ → ℕ → δ) : withPolys ps (o + 1) x g = _ :=
      (withPoly_eq ps 0 x fun u x => withPolys ps o x fun l x => g (u :: l) x).trans (ih _ _)
    rw [h Prod.mk]
    exact h f

theorem withLogs_eq (ps : List Piece) (o T : ℕ) : ∀ {γ : Type} (x : ℕ) (f : List (List ℕ) → γ),
    withLogs ps o T x f = f (withLogs ps o T x id) := by
  induction T with
  | zero => exact fun _ _ => rfl
  | succ T ih =>
    intro γ x f
    have h {δ : Type} (g : List (List ℕ) → δ) : withLogs ps o (T + 1) x g = _ :=
      (withPolys_eq ps o x fun u x => withLogs ps o T x fun l => g (u :: l)).trans (ih _ _)
    rw [h id]
    exact h f

theorem withWide_eq (ps : List Piece) (T : ℕ) : ∀ (U : ITree (Fn ℕ))
    (f : ITree (Fn (List (List ℕ))) → β), withWide ps T U f =
      f (U.map fun r => r.map fun x => withLogs ps r.o T x id)
  | .leaf r, _ => withLogs_eq ps r.o T r.u _
  | .node _ l r, _ => (withWide_eq ps T l _).trans (withWide_eq ps T r _)

theorem withFun_eq (g : ℕ → ℕ) (n : ℕ) : ∀ (k : ℕ) (f : List ℕ → β),
    withFun g n k f = f ((List.range' k n).map g) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro k f
    have h : withFun g (n + 1) k f = bindN (g k) fun y => withFun g n (k + 1) fun l => f (y :: l) :=
      rfl
    rw [h, bindN_eq, ih]
    rfl

/-- The number of the polynomials of a function is the number of its orders. -/
theorem length_withPolys (ps : List Piece) (o : ℕ) :
    ∀ x, (withPolys ps o x Prod.mk).1.length = o := by
  induction o with
  | zero => exact fun _ => rfl
  | succ o ih =>
    intro x
    have h : withPolys ps (o + 1) x Prod.mk = _ :=
      (withPoly_eq ps 0 x fun u x => withPolys ps o x fun l x => (u :: l, x)).trans
        (withPolys_eq _ _ _ _)
    rw [h]
    exact congrArg (· + 1) (ih _)

theorem length_withLogs (ps : List Piece) (o T : ℕ) :
    ∀ x, ∀ l ∈ withLogs ps o T x id, l.length = o := by
  induction T with
  | zero => intro x l hl; exact absurd hl List.not_mem_nil
  | succ T ih =>
    intro x l hl
    have h : withLogs ps o (T + 1) x id = _ :=
      (withPolys_eq ps o x fun u x => withLogs ps o T x fun l => id (u :: l)).trans
        (withLogs_eq _ _ _ _ _)
    rw [h] at hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact length_withPolys ps o x
    · exact ih _ l hl

end Read

/-! ### The derivatives -/

/-- The digits of a number pass the test. -/
def Lim (lim x : ℕ) : Prop := Nat.beq (Nat.land x lim) x = true

theorem slopesK_sound {ms : List ℕ} {lim : ℕ} : ∀ {us : List ℕ} {c : List ℕ → Bool},
    slopesK ms lim us c = true → (∀ x ∈ us, Lim lim x) ∧
      c (us.map fun x => slopeL x ms x) = true
  | [], _, h => ⟨by simp, h⟩
  | u :: us, c, h => by
    replace h : and (Nat.beq (Nat.land u lim) u) (slopeK u ms u fun s =>
      slopesK ms lim us fun l => c (s :: l)) = true := h
    rw [Bool.and_eq_true, slopeK_eq] at h
    obtain ⟨h1, h2⟩ := slopesK_sound h.2
    exact ⟨List.forall_mem_cons.2 ⟨h.1, h1⟩, h2⟩

theorem logsK_sound {ms : List ℕ} {lim : ℕ} : ∀ {L : List (List ℕ)}
    {c : List (List ℕ × List ℕ) → Bool}, logsK ms lim L c = true →
      (∀ us ∈ L, ∀ x ∈ us, Lim lim x) ∧ c (valsOf ms L) = true
  | [], _, h => ⟨by simp, h⟩
  | us :: L, c, h => by
    replace h : slopesK ms lim us (fun ss => logsK ms lim L fun V => c ((us, ss) :: V)) = true := h
    obtain ⟨h1, h2⟩ := slopesK_sound h
    obtain ⟨h3, h4⟩ := logsK_sound h2
    exact ⟨List.forall_mem_cons.2 ⟨h1, h3⟩, h4⟩

theorem treeK_sound {ms : List ℕ} {lim : ℕ} : ∀ {W : ITree (Fn (List (List ℕ)))}
    {c : ITree Vals → Bool}, treeK ms lim W c = true →
      (∀ i, ∀ us ∈ (W.get i).u, ∀ x ∈ us, Lim lim x) ∧ c (W.map (Fn.map (valsOf ms))) = true
  | .leaf r, _, h => by
    obtain ⟨h1, h2⟩ := logsK_sound (L := r.u) h
    exact ⟨fun _ => h1, h2⟩
  | .node m l r, c, h => by
    replace h : treeK ms lim l (fun a => treeK ms lim r fun b => c (.node m a b)) = true := h
    obtain ⟨h1, h2⟩ := treeK_sound h
    obtain ⟨h3, h4⟩ := treeK_sound h2
    refine ⟨fun i => ?_, h4⟩
    have h5 : (ITree.node m l r).get i = Bool.rec (r.get i) (l.get i) (Nat.blt i m) := rfl
    rw [h5]
    cases Nat.blt i m
    exacts [h3 i, h1 i]

/-! ### Values of polynomials -/

/-- The sum of the products of the coefficients and the numbers `Y`. -/
def dot (l : List ℤ) (Y : List ℕ) : ℤ := ((l.zip Y).map fun x => x.1 * (x.2 : ℤ)).sum

theorem evK_sound : ∀ {l : List ℤ} {Y : List ℕ} {p n : ℕ} {c : ℤ → Bool}, evK l Y p n c = true →
    l.length ≤ Y.length ∧ c (p - n + dot l Y) = true
  | [], Y, p, n, c, h => by
    replace h : bindZ (Int.subNatNat p n) c = true := h
    rw [bindZ_eq, Int.subNatNat_eq_coe] at h
    exact ⟨Nat.zero_le _, by simpa [dot] using h⟩
  | _ :: _, [], _, _, _, h => absurd h Bool.false_ne_true
  | .ofNat k :: l, y :: Y, p, n, c, h => by
    replace h : bindN (p + k * y) (fun p => evK l Y p n c) = true := h
    rw [bindN_eq] at h
    obtain ⟨h1, h2⟩ := evK_sound h
    refine ⟨Nat.succ_le_succ h1, ?_⟩
    rw [← h2]
    congr 1
    simp only [dot, List.zip_cons_cons, List.map_cons, List.sum_cons, Int.ofNat_eq_natCast]
    push_cast; ring
  | .negSucc k :: l, y :: Y, p, n, c, h => by
    replace h : bindN (n + (k + 1) * y) (fun n => evK l Y p n c) = true := h
    rw [bindN_eq] at h
    obtain ⟨h1, h2⟩ := evK_sound h
    refine ⟨Nat.succ_le_succ h1, ?_⟩
    rw [← h2]
    congr 1
    simp only [dot, List.zip_cons_cons, List.map_cons, List.sum_cons, Int.negSucc_eq]
    push_cast; ring

theorem evsK_sound {Y : List ℕ} : ∀ {ls : List (List ℤ)} {c : List ℤ → Bool},
    evsK Y ls c = true → (∀ l ∈ ls, l.length ≤ Y.length) ∧ c (ls.map fun l => dot l Y) = true
  | [], _, h => ⟨by simp, h⟩
  | l :: ls, c, h => by
    replace h : evK l Y 0 0 (fun z => evsK Y ls fun zs => c (z :: zs)) = true := h
    obtain ⟨h1, h2⟩ := evK_sound h
    obtain ⟨h3, h4⟩ := evsK_sound h2
    refine ⟨List.forall_mem_cons.2 ⟨h1, h3⟩, ?_⟩
    simpa using h4

/-- The numbers for the polynomials of the entries, if the multiplier of the function of an entry
has the exponent `q`. -/
def shifted (Y : List ℕ) (d q : ℕ) (ls : List (List ℤ)) : List ℤ :=
  ls.map fun l => dot l (Y.drop (d - q))

theorem entK_sound {W : ITree (Fn (List (List ℕ)))} {ms : List ℕ} {Y : List ℕ} {d : ℕ} :
    ∀ {es : List (ℕ × List (List ℤ))} {c : List (List (List ℕ × List ℕ) × List ℤ) → Bool},
      entK (W.map (Fn.map (valsOf ms))) Y d es c = true →
        (∀ e ∈ es, (W.get e.1).q ≤ d ∧ ∀ l ∈ e.2, l.length ≤ Y.length - (d - (W.get e.1).q)) ∧
        c ((es.map fun e => ((W.get e.1).u, shifted Y d (W.get e.1).q e.2)).map
          fun e => (valsOf ms e.1, e.2)) = true
  | [], _, h => ⟨by simp, h⟩
  | e :: es, c, h => by
    replace h : Fn.rec (motive := fun _ => Bool) (fun _ q _ _ V => and (Nat.ble q d)
      (evsK (dropL (Nat.sub d q) Y) e.2 fun zs =>
        entK (W.map (Fn.map (valsOf ms))) Y d es fun r => c ((V, zs) :: r)))
          ((W.map (Fn.map (valsOf ms))).get e.1) = true := h
    rw [ITree.get_map] at h
    replace h : and (Nat.ble (W.get e.1).q d) (evsK (dropL (Nat.sub d (W.get e.1).q) Y) e.2
      fun zs => entK (W.map (Fn.map (valsOf ms))) Y d es fun r =>
        c ((valsOf ms (W.get e.1).u, zs) :: r)) = true := h
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := evsK_sound h.2
    obtain ⟨h3, h4⟩ := entK_sound h2
    rw [dropL_eq] at h1 h4
    refine ⟨List.forall_mem_cons.2 ⟨⟨Nat.le_of_ble_eq_true h.1, fun l hl => ?_⟩, h3⟩, h4⟩
    exact (h1 l hl).trans_eq (List.length_drop ..)

theorem withScaled_sound {a : ℤ} : ∀ {l : List ℤ} {c : List ℤ → Bool},
    withScaled a l c = true → c (l.map (a * ·)) = true
  | [], _, h => h
  | z :: l, c, h => by
    replace h : bindZ (a * z) (fun z => withScaled a l fun l => c (z :: l)) = true := h
    rw [bindZ_eq] at h
    exact withScaled_sound (c := fun l => c (a * z :: l)) h

theorem withComb_sound {a b : ℤ} {α : Type} (f g : α → ℤ) : ∀ {l : List α} {c : List ℤ → Bool},
    withComb a b (l.map f) (l.map g) c = true → c (l.map fun x => a * f x + b * g x) = true
  | [], _, h => h
  | z :: l, c, h => by
    replace h : bindZ (a * f z + b * g z) (fun z => withComb a b (l.map f) (l.map g)
      fun l => c (z :: l)) = true := h
    rw [bindZ_eq] at h
    exact withComb_sound f g (c := fun l => c ((a * f z + b * g z) :: l)) h

theorem allBelow_sound {f : ℕ → Bool} : ∀ {n : ℕ}, allBelow f n = true → ∀ b < n, f b = true
  | 0, _, _, hb => absurd hb (Nat.not_lt_zero _)
  | n + 1, h, b, hb => by
    replace h : and (f n) (allBelow f n) = true := h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
    exacts [allBelow_sound h.2 b hb, h.1]

theorem comps_sound {P : Par} {hs gs : List ℤ} {u : Vals}
    {r : List (List (List ℕ × List ℕ) × List ℤ)} (h : comps P hs gs u r 0 = true) :
    ∀ t (ht : t < P.es.length), ∀ b < u.o, comp P hs gs (hs.map (((t + 1 : ℕ) : ℤ) * ·)) u.u r
      (P.es[t].1 + u.k.getD b 0) P.es[t].2 t b = true := by
  have key : ∀ (es : List (ℕ × ℕ)) (t₀ : ℕ), (List.rec (fun _ => true) (fun e _ ih t => and
      (withScaled (Int.ofNat (Nat.succ t)) hs fun ls => allBelow (fun b =>
        bindN (Nat.add e.1 (at' 0 u.k b)) fun κ => comp P hs gs ls u.u r κ e.2 t b) u.o)
      (ih (Nat.succ t))) es : ℕ → Bool) t₀ = true → ∀ t (ht : t < es.length), ∀ b < u.o,
        comp P hs gs (hs.map (((t₀ + t + 1 : ℕ) : ℤ) * ·)) u.u r
          (es[t].1 + u.k.getD b 0) es[t].2 (t₀ + t) b = true := by
    intro es
    induction es with
    | nil => intro _ _ t ht; exact absurd ht (Nat.not_lt_zero _)
    | cons e es ih =>
      intro t₀ h t ht b hb
      simp only [Bool.and_eq_true] at h
      cases t with
      | zero =>
        have h1 := allBelow_sound (withScaled_sound h.1) b hb
        rw [bindN_eq, at'_eq] at h1
        exact h1
      | succ t =>
        have h1 := ih (t₀ + 1) h.2 t (Nat.lt_of_succ_lt_succ ht) b hb
        rw [show t₀ + (t + 1) = t₀ + 1 + t by omega]
        exact h1
  intro t ht b hb
  have h1 := key P.es 0 h t ht b hb
  simpa only [zero_add] using h1

/-! ### The columns -/

/-- What the test of the column `j` says, in plain form. -/
structure ColumnOk (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ)
    (W : ITree (Fn (List (List ℕ)))) (ms : List ℕ) (j : ℕ) (c : Col) : Prop where
  q_le : (W.get j).q ≤ D + (W.get j).a + 1
  s_le : (s + (P.h * (W.get j).a : ℕ)).natAbs ≤ s'
  len_e : ∀ l ∈ c.e, l.length ≤ Y.length - (D + (W.get j).a - (W.get j).q)
  len_der : ∀ l ∈ c.e, (T.der ((W.get j).q - (W.get j).a) l).length ≤
    Y.length - (D + (W.get j).a - (W.get j).q)
  ent : ∀ e ∈ c.ent, (W.get e.1).q ≤ D + (W.get j).a + 1 ∧
    ∀ l ∈ e.2, l.length ≤ Y.length - (D + (W.get j).a + 1 - (W.get e.1).q)
  comp : ∀ t (ht : t < P.es.length), ∀ b < (W.get j).o, ∃ p n : ℕ,
    test P.w (P.es[t].1 + (W.get j).k.getD b 0) P.n P.es[t].2 p n = true ∧
      (p : ℤ) - n = compVal P.low ms ((P.bp : ℤ) - P.bn)
        ((shifted Y (D + (W.get j).a) (W.get j).q c.e).map (((T.A * P.h : ℕ) : ℤ) * ·))
        (c.e.map fun l => T.A * (s + (P.h * (W.get j).a : ℕ) - P.h) *
            dot l (Y.drop (D + (W.get j).a - (W.get j).q)) +
          T.B * dot (T.der ((W.get j).q - (W.get j).a) l)
            (Y.drop (D + (W.get j).a - (W.get j).q)))
        (((shifted Y (D + (W.get j).a) (W.get j).q c.e).map (((T.A * P.h : ℕ) : ℤ) * ·)).map
          (((t + 1 : ℕ) : ℤ) * ·)) (W.get j).u
        (c.ent.map fun e => ((W.get e.1).u,
          shifted Y (D + (W.get j).a + 1) (W.get e.1).q e.2)) t b

theorem column_sound {P : Par} {T : Kind} {D : ℕ} {s : ℤ} {s' : ℕ} {Y : List ℕ}
    {W : ITree (Fn (List (List ℕ)))} {ms : List ℕ} {j : ℕ} {c : Col}
    (hl : P.lowS = slopeL P.low ms P.low)
    (h : column P T D s s' Y (W.map (Fn.map (valsOf ms))) j c = true) :
    ColumnOk P T D s s' Y W ms j c := by
  unfold column at h
  rw [ITree.get_map] at h
  replace h : bindN (Nat.add D (W.get j).a) (fun d => and (and (Nat.ble (W.get j).q (Nat.succ d))
    (Nat.ble (Int.natAbs (Int.add s (Int.ofNat (Nat.mul P.h (W.get j).a)))) s'))
    (bindN (Nat.sub d (W.get j).q) fun i => evsK (dropL i Y) c.e fun E =>
      evsK (dropL i Y) (c.e.map (T.der (Nat.sub (W.get j).q (W.get j).a))) fun F =>
        withScaled (Int.ofNat (Nat.mul T.A P.h)) E fun hs =>
          withComb (Int.mul (Int.ofNat T.A) (Int.sub (Int.add s (Int.ofNat (Nat.mul P.h
            (W.get j).a))) (Int.ofNat P.h))) (Int.ofNat T.B) E F fun gs =>
            entK (W.map (Fn.map (valsOf ms))) Y (Nat.succ d) c.ent fun r =>
              comps P hs gs ((W.get j).map (valsOf ms)) r 0)) = true := h
  simp only [bindN_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  obtain ⟨h3, h⟩ := evsK_sound h
  obtain ⟨h4, h⟩ := evsK_sound h
  replace h := withScaled_sound h
  rw [List.map_map] at h
  replace h := withComb_sound _ _ h
  obtain ⟨h5, h⟩ := entK_sound h
  simp only [dropL_eq, List.length_drop] at h3 h4 h
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, h3,
    fun l hl => h4 _ (List.mem_map_of_mem hl), h5, fun t ht b hb => ?_⟩
  exact comp_sound hl (comps_sound h t ht b hb)

theorem columns_sound {P : Par} {T : Kind} {D : ℕ} {s : ℤ} {s' : ℕ} {Y : List ℕ}
    {W : ITree (Fn (List (List ℕ)))} {ms : List ℕ} {S : List Col}
    (hl : P.lowS = slopeL P.low ms P.low)
    (h : columns P T D s s' Y (W.map (Fn.map (valsOf ms))) S 0 = true) :
    ∀ j < S.length, ColumnOk P T D s s' Y W ms j (S.getD j default) := by
  have key : ∀ (S : List Col) (j₀ : ℕ),
      columns P T D s s' Y (W.map (Fn.map (valsOf ms))) S j₀ = true → ∀ j < S.length,
        ColumnOk P T D s s' Y W ms (j₀ + j) (S.getD j default) := by
    intro S
    induction S with
    | nil => intro _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
    | cons c S ih =>
      intro j₀ h j hj
      replace h : and (column P T D s s' Y (W.map (Fn.map (valsOf ms))) j₀ c)
        (columns P T D s s' Y (W.map (Fn.map (valsOf ms))) S (j₀ + 1)) = true := h
      rw [Bool.and_eq_true] at h
      cases j with
      | zero => exact column_sound hl h.1
      | succ j =>
        have h1 := ih _ h.2 j (Nat.lt_of_succ_lt_succ hj)
        rw [show j₀ + (j + 1) = j₀ + 1 + j by omega]
        exact h1
  intro j hj
  simpa only [zero_add] using key S 0 h j hj

end

end QED.FourLoop.Passage.Leg
