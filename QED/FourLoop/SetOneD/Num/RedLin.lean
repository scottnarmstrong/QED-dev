/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Run
public import QED.FourLoop.SetOneD.Num.RedPoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kernel checks of linear combinations with factored coefficients

A combination is a list of items: a multiplier (`Mt`) and a row, that is a list of indices with
polynomials in `d` and `s`. The multiplier is an integer times a polynomial in `d` and `s`, times a
polynomial in `d - 4` and `s`, times powers of given factors. `linK` adds all products in a tree of
indices and tests that all coefficients are zero. `linK_ok`: then the combination vanishes for all
values of the indices.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-- A row: indices with polynomials `(power of d, power of s, coefficient)`. -/
abbrev Row := List (ℕ × List (ℕ × ℕ × ℤ))

/-- The value of a row, if `V` are the values of the indices. -/
noncomputable def Row.val (r : Row) (d s : ℝ) (V : ℕ → ℝ) : ℝ :=
  (r.map fun p => evL p.2 d s * V p.1).sum

/-- **A multiplier.** -/
structure Mt where
  /-- An integer. -/
  c : ℤ
  /-- A polynomial in `d` and `s`. -/
  p : List (ℕ × ℕ × ℤ)
  /-- A polynomial in `d - 4` and `s`. -/
  u : List (List ℤ)
  /-- The powers of the factors. -/
  x : List ℕ

/-- The value of a multiplier. -/
noncomputable def Mt.val (F : List (List (List ℤ))) (m : Mt) (d s : ℝ) : ℝ :=
  m.c * evL m.p d s * pv m.u (d - 4) s * mon F m.x (d - 4) s

/-! ### Numbers for polynomials in `d` and `s` -/

/-- The value of a polynomial at the large point, a bound for the coefficients and a bound for the
degree in `d`. -/
structure Pz where
  /-- The value. -/
  v : ℤ
  /-- The bound for the sum of the absolute values of the coefficients. -/
  n : ℕ
  /-- The bound for the degree in `d`. -/
  e : ℕ

/-- The product. -/
noncomputable def mulZ (p q : Pz) (c : Pz → Bool) : Bool :=
  forceZ (Int.mul p.v q.v) fun v => force (Nat.mul p.n q.n) fun n =>
    force (Nat.add p.e q.e) fun e => c ⟨v, n, e⟩

/-- Multiplies `a` with the power `k` of `p`. -/
noncomputable def powZ (p : Pz) (k : ℕ) : Pz → (Pz → Bool) → Bool :=
  Nat.rec (motive := fun _ => Pz → (Pz → Bool) → Bool) (fun a c => c a)
    (fun _ ih a c => mulZ a p fun a => ih a c) k

/-- Multiplies `a` with powers of the members of a list. -/
noncomputable def monZ (F : List Pz) : List ℕ → Pz → (Pz → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → Pz → (Pz → Bool) → Bool) (fun _ a c => c a)
    (fun p _ ih e a c => List.rec (motive := fun _ => Bool) (c a)
      (fun k e _ => powZ p k a fun a => ih e a c) e) F

/-- The value of a polynomial in the second variable. -/
noncomputable def rowZ (Y : ℕ) (r : List ℤ) : ℤ :=
  List.rec (motive := fun _ => ℤ) (Int.ofNat (nat_lit 0))
    (fun c _ ih => Int.add c (Int.mul (Int.ofNat Y) ih)) r

/-- The sum of the absolute values. -/
noncomputable def rowN (r : List ℤ) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun c _ ih => Nat.add (Int.natAbs c) ih) r

/-- Reads a polynomial in `d - 4` and `s`. The degree in the result is the length. -/
noncomputable def pvZ (t : ℤ) (Y : ℕ) (p : List (List ℤ)) : (Pz → Bool) → Bool :=
  List.rec (motive := fun _ => (Pz → Bool) → Bool)
    (fun c => c ⟨Int.ofNat (nat_lit 0), nat_lit 0, nat_lit 0⟩)
    (fun r _ ih c => ih fun q => forceZ (Int.add (rowZ Y r) (Int.mul t q.v)) fun v =>
      force (Nat.add (rowN r) (Nat.mul (nat_lit 5) q.n)) fun n =>
        force (Nat.succ q.e) fun e => c ⟨v, n, e⟩) p

/-- Reads a polynomial in `d - 4` and `s`, with the degree. -/
noncomputable def loadZ (t : ℤ) (Y : ℕ) (p : List (List ℤ)) (c : Pz → Bool) : Bool :=
  pvZ t Y p fun q => force (Nat.pred q.e) fun e => c ⟨q.v, q.n, e⟩

/-- Reads all members of a list. -/
noncomputable def loadsZ (t : ℤ) (Y : ℕ) (F : List (List (List ℤ))) :
    (List Pz → Bool) → Bool :=
  List.rec (motive := fun _ => (List Pz → Bool) → Bool) (fun c => c [])
    (fun p _ ih c => loadZ t Y p fun q => ih fun l => c (q :: l)) F

/-- Evaluates a multiplier. The degree of the polynomial in `d` and `s` is taken as `D₁`. -/
noncomputable def Mt.run (W D : ℕ) (t : ℤ) (Y : ℕ) (F : List Pz) (D₁ : ℕ) (m : Mt)
    (c : Pz → Bool) : Bool :=
  Bool.and (polyD (Nat.succ D₁) m.p) (loadZ t Y m.u fun q =>
    forceZ (Int.mul m.c (polyZ W D m.p)) fun v =>
      force (Nat.mul (Int.natAbs m.c) (polyN m.p)) fun n =>
        mulZ ⟨v, n, D₁⟩ q fun q => monZ F m.x q c)

/-- Adds a term of a row times a multiplier. -/
noncomputable def addR (W D : ℕ) (q : Pz) (p : ℕ × List (ℕ × ℕ × ℤ)) : Act := fun T c =>
  Bool.and (polyD (Nat.sub D q.e) p.2) (forceZ (Int.mul q.v (polyZ W D p.2)) fun v =>
    force (Nat.mul q.n (polyN p.2)) fun n => T.add p.1 v n c)

/-- The largest power of `d`. -/
noncomputable def topD (l : List (ℕ × ℕ × ℤ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun u _ ih => cif Nat.ble u.1 ih then ih else u.1) l

/-- Adds an item. -/
noncomputable def itemK (W D : ℕ) (t : ℤ) (Y : ℕ) (F : List Pz) (i : Mt × Row) : Act :=
  fun T c => force (topD i.1.p) fun D₁ => i.1.run W D t Y F D₁ fun q => acts (addR W D q) i.2 T c

/-- **The check** that a combination of rows vanishes. -/
noncomputable def linK (W D : ℕ) (T : T) (F : List (List (List ℤ))) (l : List (Mt × Row)) : Bool :=
  Bool.and (Nat.blt (nat_lit 0) D) (Bool.and T.empty
    (force (Nat.add (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1000003)) fun X =>
      force (Nat.pow X D) fun Y =>
        force (Nat.shiftLeft (nat_lit 1) (Nat.pred W)) fun B =>
          forceZ (Int.sub (Int.ofNat X) (Int.ofNat (nat_lit 4))) fun t => loadsZ t Y F fun F =>
            acts (itemK W D t Y F) l T fun T => Bool.and (Nat.blt (nat_lit 0) W) (T.zeros B)))

/-! ### Soundness -/

section Sound

variable {W D : ℕ} {d s : ℝ}

/-- The number represents the polynomial with the value `a`. -/
def Gz (W D : ℕ) (d s : ℝ) (q : Pz) (a : ℝ) : Prop := Good W D q.e d s q.v q.n a

theorem mulZ_ok {p q : Pz} {a b : ℝ} (hp : Gz W D d s p a) (hq : Gz W D d s q b)
    {c : Pz → Bool} (h : mulZ p q c = true) : ∃ r, c r = true ∧ Gz W D d s r (a * b) := by
  rw [mulZ, forceZ_eq, force_eq, force_eq] at h
  exact ⟨_, h, Good.mul hp hq⟩

theorem powZ_ok {p : Pz} {b : ℝ} (hp : Gz W D d s p b) : ∀ (k : ℕ) {q : Pz} {a : ℝ}
    (_ : Gz W D d s q a) {c : Pz → Bool}, powZ p k q c = true →
      ∃ r, c r = true ∧ Gz W D d s r (a * b ^ k)
  | 0, q, a, hq, c, h => ⟨q, h, by simpa using hq⟩
  | k + 1, q, a, hq, c, h => by
    obtain ⟨r, h1, h2⟩ := mulZ_ok hq hp (c := fun a => powZ p k a c) h
    obtain ⟨r', h3, h4⟩ := powZ_ok hp k h2 h1
    exact ⟨r', h3, by rwa [pow_succ', ← mul_assoc]⟩

theorem monZ_ok : ∀ {F : List (List (List ℤ))} {F' : List Pz}
    (_ : List.Forall₂ (fun q p => Gz W D d s q (pv p (d - 4) s)) F' F) (e : List ℕ)
    {q : Pz} {a : ℝ} (_ : Gz W D d s q a) {c : Pz → Bool}, monZ F' e q c = true →
      ∃ r, c r = true ∧ Gz W D d s r (a * mon F e (d - 4) s)
  | [], _, .nil, e, q, a, hq, c, h => ⟨q, h, by simpa [mon] using hq⟩
  | f :: F, _, .cons h1 h2, [], q, a, hq, c, h => ⟨q, h, by simpa [mon] using hq⟩
  | f :: F, q' :: F', .cons h1 h2, k :: e, q, a, hq, c, h => by
    obtain ⟨r, h3, h4⟩ := powZ_ok h1 k hq (c := fun a => monZ F' e a c) h
    obtain ⟨r', h5, h6⟩ := monZ_ok h2 e h4 h3
    exact ⟨r', h5, by rwa [mon, ← mul_assoc]⟩

theorem rowZ_ok (r : List ℤ) :
    Good W D 0 d s (rowZ (bs W ^ D) r) (rowN r) (ev r s) := by
  induction r with
  | nil => exact Good.zero _
  | cons c r ih =>
    have h1 : Good W D 0 d s ((bs W : ℤ) ^ D) 1 s := by
      simpa using Good.intY (W := W) (D := D) (e := 0) (x := d) (y := s) 1
    have h2 := (Good.int (W := W) (D := D) (e := 0) (x := d) (y := s) c).add (h1.mul ih)
    rw [one_mul] at h2
    have h3 : rowZ (bs W ^ D) (c :: r) = c + ((bs W ^ D : ℕ) : ℤ) * rowZ (bs W ^ D) r := rfl
    rw [h3, Nat.cast_pow]
    exact h2

theorem pvZ_ok : ∀ (p : List (List ℤ)) {c : Pz → Bool},
    pvZ ((bs W : ℤ) - 4) (bs W ^ D) p c = true →
      ∃ r, c r = true ∧ Good W D (r.e - 1) d s r.v r.n (pv p (d - 4) s) ∧ r.e = p.length ∧
        (p = [] → r = ⟨0, 0, 0⟩)
  | [], c, h => ⟨_, h, Good.zero _, rfl, fun _ => rfl⟩
  | u :: p, c, h => by
    obtain ⟨q, h1, h2, h3, h0⟩ := pvZ_ok p (c := fun q =>
      forceZ (Int.add (rowZ (bs W ^ D) u) (Int.mul ((bs W : ℤ) - 4) q.v)) fun v =>
        force (Nat.add (rowN u) (Nat.mul 5 q.n)) fun n =>
          force (Nat.succ q.e) fun e => c ⟨v, n, e⟩) h
    rw [forceZ_eq, force_eq, force_eq] at h1
    refine ⟨_, h1, ?_, by simp [h3], fun h => by simp at h⟩
    have h4 : Good W D 1 d s ((bs W : ℤ) - 4) 5 (d - 4) := by
      have h5 := (Good.intX (W := W) (D := D) (x := d) (y := s) 1).add
        (Good.int (W := W) (D := D) (e := 1) (x := d) (y := s) (-4))
      simpa [sub_eq_add_neg] using h5
    rcases p with _ | ⟨u', p⟩
    · obtain rfl := h0 rfl
      have h7 := rowZ_ok (W := W) (D := D) (d := d) (s := s) u
      have h8 : Int.add (rowZ (bs W ^ D) u) (Int.mul ((bs W : ℤ) - 4) 0) = rowZ (bs W ^ D) u := by
        change _ + _ * (0 : ℤ) = _
        rw [mul_zero, add_zero]
      rw [h8, pv_cons, pv_nil, mul_zero, add_zero]
      exact h7
    · have h6 : 1 + (q.e - 1) = q.e := by rw [h3, List.length_cons]; omega
      have h7 := ((rowZ_ok (d := d) (s := s) u).mono (Nat.zero_le _)).add (h4.mul h2)
      rw [h6] at h7
      exact h7

theorem loadZ_ok {p : List (List ℤ)} {c : Pz → Bool}
    (h : loadZ ((bs W : ℤ) - 4) (bs W ^ D) p c = true) :
    ∃ r, c r = true ∧ Gz W D d s r (pv p (d - 4) s) := by
  obtain ⟨q, h1, h2, -⟩ := pvZ_ok (d := d) (s := s) p h
  rw [force_eq] at h1
  exact ⟨_, h1, h2⟩

theorem loadsZ_ok : ∀ (F : List (List (List ℤ))) {c : List Pz → Bool},
    loadsZ ((bs W : ℤ) - 4) (bs W ^ D) F c = true →
      ∃ F', c F' = true ∧ List.Forall₂ (fun q p => Gz W D d s q (pv p (d - 4) s)) F' F
  | [], c, h => ⟨[], h, .nil⟩
  | p :: F, c, h => by
    obtain ⟨q, h1, h2⟩ := loadZ_ok (d := d) (s := s)
      (c := fun q => loadsZ ((bs W : ℤ) - 4) (bs W ^ D) F fun l => c (q :: l)) h
    obtain ⟨F', h3, h4⟩ := loadsZ_ok F h1
    exact ⟨q :: F', h3, .cons h2 h4⟩

theorem run_ok {F : List (List (List ℤ))} {F' : List Pz}
    (hF : List.Forall₂ (fun q p => Gz W D d s q (pv p (d - 4) s)) F' F) {D₁ : ℕ} {m : Mt}
    {c : Pz → Bool} (h : m.run W D ((bs W : ℤ) - 4) (bs W ^ D) F' D₁ c = true) :
    ∃ r, c r = true ∧ Gz W D d s r (m.val F d s) := by
  rw [Mt.run, Bool.and_eq_true] at h
  obtain ⟨q, h1, h2⟩ := loadZ_ok (d := d) (s := s) h.2
  rw [forceZ_eq, force_eq, polyZ_eq, polyN_eq] at h1
  have h3 : Gz W D d s ⟨Int.mul m.c (evL m.p (bs W : ℤ) ((bs W : ℤ) ^ D)),
      Nat.mul (Int.natAbs m.c) (nrm m.p), D₁⟩ (m.c * evL m.p d s) := by
    have h4 := (Good.int (W := W) (D := D) (e := 0) (x := d) (y := s) m.c).mul
      (Good.of_list (x := d) (y := s) m.p (polyD_iff h.1))
    rw [zero_add] at h4
    exact h4
  obtain ⟨r, h5, h6⟩ := mulZ_ok h3 h2 h1
  exact monZ_ok hF m.x h6 h5

theorem addR_ok {q : Pz} {a : ℝ} (hq : Gz W D d s q a) (V : ℕ → ℝ) : ∀ (r : Row) (T : T)
    (c : QED.DimReg.GaussCert.T → Bool) (b : ℝ), acts (addR W D q) r T c = true →
      T.Rep W D (D - 1) d s V b → ∃ T', c T' = true ∧ T'.Rep W D (D - 1) d s V
        (b + a * Row.val r d s V)
  | [], T, _, _, H, hT => ⟨T, H, by simpa [Row.val] using hT⟩
  | p :: r, T, c, b, H, hT => by
    have H' : (polyD (D - q.e) p.2 && forceZ (q.v * polyZ W D p.2) fun v =>
      force (q.n * polyN p.2) fun n =>
        T.add p.1 v n fun T => acts (addR W D q) r T c) = true := H
    rw [Bool.and_eq_true, forceZ_eq, force_eq, polyZ_eq, polyN_eq] at H'
    have h1 : Good W D (D - 1) d s (q.v * evL p.2 (bs W : ℤ) ((bs W : ℤ) ^ D)) (q.n * nrm p.2)
        (a * evL p.2 d s) := by
      rcases hp : p.2 with _ | ⟨u, l⟩
      · simpa using Good.zero (W := W) (D := D) (e := D - 1) (x := d) (y := s) 0
      · have h2 := polyD_iff H'.1
        have h3 : 0 < D - q.e := by
          have h4 := H'.1
          rw [hp] at h4
          have h5 : (Nat.blt u.1 (D - q.e) && polyD (D - q.e) l) = true := h4
          rw [Bool.and_eq_true] at h5
          have h6 : u.1 < D - q.e := by simpa using h5.1
          omega
        rw [← hp]
        exact (Good.mul hq (Good.of_list (x := d) (y := s) p.2 h2)).mono (by omega)
    obtain ⟨T₁, h3, h4⟩ := T.add_sound h1 H'.2 hT
    obtain ⟨T', h5, h6⟩ := addR_ok hq V r _ _ _ h3 h4
    refine ⟨T', h5, ?_⟩
    have h7 : Row.val (p :: r) d s V = evL p.2 d s * V p.1 + Row.val r d s V := rfl
    rw [h7]
    convert h6 using 1
    ring

theorem items_ok {F : List (List (List ℤ))} {F' : List Pz}
    (hF : List.Forall₂ (fun q p => Gz W D d s q (pv p (d - 4) s)) F' F) (V : ℕ → ℝ) :
    ∀ (l : List (Mt × Row)) (T : T) (c : QED.DimReg.GaussCert.T → Bool) (b : ℝ),
      acts (itemK W D ((bs W : ℤ) - 4) (bs W ^ D) F') l T c = true →
        T.Rep W D (D - 1) d s V b → ∃ T', c T' = true ∧ T'.Rep W D (D - 1) d s V
          (b + (l.map fun i => i.1.val F d s * i.2.val d s V).sum)
  | [], T, _, _, H, hT => ⟨T, H, by simpa using hT⟩
  | i :: l, T, c, b, H, hT => by
    have H' : (force (topD i.1.p) fun D₁ => i.1.run W D ((bs W : ℤ) - 4) (bs W ^ D) F' D₁ fun q =>
      acts (addR W D q) i.2 T fun T =>
        acts (itemK W D ((bs W : ℤ) - 4) (bs W ^ D) F') l T c) = true := H
    rw [force_eq] at H'
    obtain ⟨q, h1, h2⟩ := run_ok hF H'
    obtain ⟨T₁, h3, h4⟩ := addR_ok h2 V i.2 T _ b h1 hT
    obtain ⟨T', h5, h6⟩ := items_ok hF V l _ _ _ h3 h4
    exact ⟨T', h5, by rwa [List.map_cons, List.sum_cons, ← add_assoc]⟩

/-- **A combination that passes the check vanishes** for all values of the indices. -/
theorem linK_ok {T : T} {F : List (List (List ℤ))} {l : List (Mt × Row)}
    (h : linK W D T F l = true) (d s : ℝ) (V : ℕ → ℝ) :
    (l.map fun i => i.1.val F d s * i.2.val d s V).sum = 0 := by
  have h' : (Nat.blt 0 D && (T.empty && force (1 <<< W + 1000003) fun X =>
      force (X ^ D) fun Y => force (1 <<< (W - 1)) fun B => forceZ ((X : ℤ) - 4) fun t =>
        loadsZ t Y F fun F => acts (itemK W D t Y F) l T fun T =>
          (Nat.blt 0 W && T.zeros B))) = true := h
  simp only [force_eq, forceZ_eq, Nat.one_shiftLeft, bs_eq, Bool.and_eq_true] at h'
  obtain ⟨h0, h1, h2⟩ := h'
  have hD : 0 < D := by simpa using h0
  obtain ⟨F', h3, h4⟩ := loadsZ_ok (d := d) (s := s) F h2
  obtain ⟨T₂, h5, h6⟩ := items_ok h4 V l T _ 0 h3 (T.start_sound (T.start_of_empty h1))
  rw [Bool.and_eq_true] at h5
  have hW : 0 < W := by simpa using h5.1
  have h7 := T₂.zeros_sound (b := 2 ^ (W - 1)) (by rw [← pow_succ', Nat.sub_add_cancel hW])
    (by omega) h5.2 h6
  rwa [zero_add] at h7

end Sound

end QED.FourLoop.QuenchedLoop.Num.Red
