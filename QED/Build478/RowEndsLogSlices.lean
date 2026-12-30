/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RowEndsWideCache

/-! # Separate logarithmic components of a residual column -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)

noncomputable section

abbrev ResidualEntries := List (List (List ℕ × List ℕ) × List ℤ)

/-- Evaluate the common data of a column for a given residual test. -/
def columnWith (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ)
    (U : ITree Vals) (j : ℕ) (c : Col)
    (f : List ℤ → List ℤ → Vals → ResidualEntries → Bool) : Bool :=
  Fn.rec (fun a q k o V => bindN (Nat.add D a) fun d =>
    and (and (Nat.ble q (Nat.succ d)) (Nat.ble (Int.natAbs (Int.add s (Int.ofNat (Nat.mul P.h a))))
      s')) (bindN (Nat.sub d q) fun i =>
    evsK (dropL i Y) c.e fun E => evsK (dropL i Y) (c.e.map (T.der (Nat.sub q a))) fun F =>
    withScaled (Int.ofNat (Nat.mul T.A P.h)) E fun hs =>
    withComb (Int.mul (Int.ofNat T.A) (Int.sub (Int.add s (Int.ofNat (Nat.mul P.h a)))
      (Int.ofNat P.h))) (Int.ofNat T.B) E F fun gs =>
    bindN (Nat.mul (Nat.succ j) 65536) fun τ =>
    entT U Y (Nat.succ d) c.ent τ fun r => f hs gs ⟨a, q, k, o, V⟩ r)) (U.get j)

private theorem evK_and (l : List ℤ) (Y : List ℕ) (p n : ℕ) (f g : ℤ → Bool) :
    evK l Y p n (fun z => f z && g z) = (evK l Y p n f && evK l Y p n g) := by
  induction l generalizing Y p n with
  | nil =>
    simp only [evK, bindZ_eq]
  | cons a l ih =>
    cases Y with
    | nil => rfl
    | cons y Y =>
      cases a with
      | ofNat k =>
        change bindN (p + k * y) (fun p => evK l Y p n (fun z => f z && g z)) =
          (bindN (p + k * y) (fun p => evK l Y p n f) &&
            bindN (p + k * y) (fun p => evK l Y p n g))
        simp only [bindN_eq, ih]
      | negSucc k =>
        change bindN (n + (k + 1) * y) (fun n => evK l Y p n (fun z => f z && g z)) =
          (bindN (n + (k + 1) * y) (fun n => evK l Y p n f) &&
            bindN (n + (k + 1) * y) (fun n => evK l Y p n g))
        simp only [bindN_eq, ih]

private theorem evsK_and (Y : List ℕ) (ls : List (List ℤ)) (f g : List ℤ → Bool) :
    evsK Y ls (fun z => f z && g z) = (evsK Y ls f && evsK Y ls g) := by
  induction ls generalizing f g with
  | nil => rfl
  | cons l ls ih =>
    change evK l Y 0 0 (fun z => evsK Y ls (fun zs => f (z :: zs) && g (z :: zs))) = _
    simp only [ih, evK_and]
    rfl

private theorem scaled_and (a : ℤ) (l : List ℤ) (f g : List ℤ → Bool) :
    withScaled a l (fun z => f z && g z) = (withScaled a l f && withScaled a l g) := by
  induction l generalizing f g with
  | nil => rfl
  | cons z l ih =>
    change bindZ (Int.mul a z) (fun z => withScaled a l (fun zs => f (z :: zs) && g (z :: zs))) =
      (bindZ (Int.mul a z) (fun z => withScaled a l (fun zs => f (z :: zs))) &&
        bindZ (Int.mul a z) (fun z => withScaled a l (fun zs => g (z :: zs))))
    simp only [bindZ_eq, ih]

private theorem comb_and (a b : ℤ) (l l' : List ℤ) (f g : List ℤ → Bool) :
    withComb a b l l' (fun z => f z && g z) = (withComb a b l l' f && withComb a b l l' g) := by
  induction l generalizing l' f g with
  | nil => rfl
  | cons x l ih =>
    cases l' with
    | nil => rfl
    | cons y l' =>
      change bindZ (Int.add (Int.mul a x) (Int.mul b y))
        (fun z => withComb a b l l' (fun zs => f (z :: zs) && g (z :: zs))) =
        (bindZ (Int.add (Int.mul a x) (Int.mul b y))
          (fun z => withComb a b l l' (fun zs => f (z :: zs))) &&
        bindZ (Int.add (Int.mul a x) (Int.mul b y))
          (fun z => withComb a b l l' (fun zs => g (z :: zs))))
      simp only [bindZ_eq, ih]

private theorem entK_and (U : ITree Vals) (Y : List ℕ) (d : ℕ)
    (es : List (ℕ × List (List ℤ))) (f g : ResidualEntries → Bool) :
    entK U Y d es (fun r => f r && g r) = (entK U Y d es f && entK U Y d es g) := by
  induction es generalizing f g with
  | nil => rfl
  | cons e es ih =>
    change (Nat.ble (U.get e.1).q d && evsK (dropL (Nat.sub d (U.get e.1).q) Y) e.2
      (fun zs => entK U Y d es (fun r => f (((U.get e.1).u, zs) :: r) &&
        g (((U.get e.1).u, zs) :: r)))) =
      ((Nat.ble (U.get e.1).q d && evsK (dropL (Nat.sub d (U.get e.1).q) Y) e.2
        (fun zs => entK U Y d es (fun r => f (((U.get e.1).u, zs) :: r)))) &&
      (Nat.ble (U.get e.1).q d && evsK (dropL (Nat.sub d (U.get e.1).q) Y) e.2
        (fun zs => entK U Y d es (fun r => g (((U.get e.1).u, zs) :: r)))))
    simp only [ih, evsK_and]
    cases Nat.ble (U.get e.1).q d <;> rfl

/-- The column test at a conjunction is the conjunction of its two tests. -/
theorem columnWith_and (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ)
    (U : ITree Vals) (j : ℕ) (c : Col)
    (f g : List ℤ → List ℤ → Vals → ResidualEntries → Bool) :
    columnWith P T D s s' Y U j c (fun hs gs u r => f hs gs u r && g hs gs u r) =
      (columnWith P T D s s' Y U j c f && columnWith P T D s s' Y U j c g) := by
  unfold columnWith
  cases U.get j
  simp only [bindN_eq, entT_eq, entK_and, comb_and, scaled_and, evsK_and]
  cases Nat.ble _ _ <;> cases Nat.ble _ _ <;> rfl

/-- The residual test for one logarithmic power with its specified bound. -/
def logComp (P : Par) (hs gs : List ℤ) (u : Vals) (r : ResidualEntries)
    (e : ℕ × ℕ) (t : ℕ) : Bool :=
  withScaled (Int.ofNat (Nat.succ t)) hs fun ls => allBelow (fun b =>
      bindN (Nat.add e.1 (at' 0 u.k b)) fun κ => compT P hs gs ls u.u r κ e.2 t b) u.o

/-- The residual checks over a specified list of logarithmic powers. -/
def compsList (P : Par) (hs gs : List ℤ) (u : Vals) (r : ResidualEntries)
    (es : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (fun _ => true) (fun e _ ih t => and (logComp P hs gs u r e t) (ih (t + 1))) es

private theorem compsT_list (P : Par) (hs gs : List ℤ) (u : Vals) (r : ResidualEntries)
    (es : List (ℕ × ℕ)) (t : ℕ) :
    compsT ({P with es := es}) hs gs u r t = compsList P hs gs u r es t := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    change (logComp P hs gs u r e t && compsT ({P with es := es}) hs gs u r (t+1)) =
      (logComp P hs gs u r e t && compsList P hs gs u r es (t+1))
    rw [ih]

private theorem compsList_append (P : Par) (hs gs : List ℤ) (u : Vals) (r : ResidualEntries)
    (es fs : List (ℕ × ℕ)) (t : ℕ) :
    compsList P hs gs u r (es ++ fs) t =
      (compsList P hs gs u r es t && compsList P hs gs u r fs (t + es.length)) := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    change (logComp P hs gs u r e t && compsList P hs gs u r (es ++ fs) (t + 1)) =
      ((logComp P hs gs u r e t && compsList P hs gs u r es (t + 1)) &&
        compsList P hs gs u r fs (t + (es.length + 1)))
    rw [ih, Bool.and_assoc, Nat.add_right_comm, Nat.add_assoc]

/-- Check consecutive powers of the logarithm of one column. -/
def cachedLogPart (L : LegData) (U : ITree Vals) (j : ℕ) (c : Col) (start count : ℕ) : Bool :=
  let P := finiteResidualPar L
  columnWith P (finiteResidualKind L) L.D L.s L.s' (headPowers L) U j c fun hs gs u r =>
    compsList P hs gs u r ((P.es.drop start).take count) start

/-- Checks over two adjacent logarithmic ranges give the check over their union. -/
theorem cachedLogPart_join {L : LegData} {U : ITree Vals} {j : ℕ} {c : Col}
    {a n m : ℕ} (hBound : a + n ≤ L.es.length)
    (h : cachedLogPart L U j c a n = true)
    (h' : cachedLogPart L U j c (a + n) m = true) :
    cachedLogPart L U j c a (n + m) = true := by
  have hn : (((finiteResidualPar L).es.drop a).take n).length = n := by
    apply List.length_take_of_le
    rw [List.length_drop]
    change n ≤ L.es.length - a
    omega
  unfold cachedLogPart at h h' ⊢
  simp only [List.take_add, compsList_append, hn, List.drop_drop, columnWith_and, h, h']
  rfl

/-- The checks for all logarithmic powers give the full residual check of a single column. -/
theorem cachedLogPart_sound {L : LegData} {U : ITree Vals} {j : ℕ} {c : Col} {n : ℕ}
    (hN : L.es.length = n) (h : cachedLogPart L U j c 0 n = true) :
    cachedResidualPart [c] L U j = true := by
  have hT : ((finiteResidualPar L).es.take n) = (finiteResidualPar L).es :=
    List.take_of_length_le (by change L.es.length ≤ n; rw [hN])
  unfold cachedLogPart at h
  simp only [List.drop_zero, hT] at h
  have hList (hs gs : List ℤ) (u : Vals) (r : ResidualEntries) :
      compsList (finiteResidualPar L) hs gs u r (finiteResidualPar L).es 0 =
      compsT (finiteResidualPar L) hs gs u r 0 := by
    exact (compsT_list (finiteResidualPar L) hs gs u r (finiteResidualPar L).es 0).symm
  simp only [hList] at h
  change (columnT (finiteResidualPar L) (finiteResidualKind L) L.D L.s L.s'
      (headPowers L) U j c && true) = true
  change columnT (finiteResidualPar L) (finiteResidualKind L) L.D L.s L.s'
      (headPowers L) U j c = true at h
  rw [h]
  rfl

/-- Full logarithmic checks of the sole column imply the residual slice. -/
theorem cachedLogSlice_sound {L : LegData} {U : ITree Vals} {j n : ℕ} {S : List Col}
    (hS : S.length = 1) (hN : L.es.length = n)
    (h : cachedLogPart L U j (S.getD 0 default) 0 n = true) :
    CachedResidualSlice L U j 1 S := by
  refine ⟨hS, ?_⟩
  cases S with
  | nil => simp at hS
  | cons c cs =>
    cases cs with
    | nil => exact cachedLogPart_sound hN h
    | cons d ds => simp at hS

/-- Check a range of logarithmic powers of consecutive columns. -/
def cachedLogColumnsPart (L : LegData) (U : ITree Vals) (S : List Col)
    (a start count : ℕ) : Bool :=
  List.rec (fun _ => true) (fun c _ ih j => and
    (cachedLogPart L U j c start count) (ih (Nat.succ j))) S a

/-- Adjacent logarithmic ranges of the same columns can be joined. -/
theorem cachedLogColumnsPart_join {L : LegData} {U : ITree Vals} {S : List Col}
    {a start n m : ℕ} (hBound : start + n ≤ L.es.length)
    (h : cachedLogColumnsPart L U S a start n = true)
    (h' : cachedLogColumnsPart L U S a (start+n) m = true) :
    cachedLogColumnsPart L U S a start (n+m) = true := by
  induction S generalizing a with
  | nil => rfl
  | cons c S ih =>
    change (cachedLogPart L U a c start n && cachedLogColumnsPart L U S (a+1) start n) = true at h
    change (cachedLogPart L U a c (start+n) m &&
      cachedLogColumnsPart L U S (a+1) (start+n) m) = true at h'
    obtain ⟨hc, hs⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨hc', hs'⟩ := (Bool.and_eq_true _ _).mp h'
    change (cachedLogPart L U a c start (n+m) &&
      cachedLogColumnsPart L U S (a+1) start (n+m)) = true
    rw [cachedLogPart_join hBound hc hc', ih hs hs']
    rfl

/-- A complete set of logarithmic checks implies the original residual slice. -/
theorem cachedLogColumnsPart_sound {L : LegData} {U : ITree Vals} {S : List Col}
    {a n m : ℕ} (hS : S.length = m) (hN : L.es.length = n)
    (h : cachedLogColumnsPart L U S a 0 n = true) : CachedResidualSlice L U a m S := by
  refine ⟨hS, ?_⟩
  clear hS m
  induction S generalizing a with
  | nil => rfl
  | cons c S ih =>
    change (cachedLogPart L U a c 0 n && cachedLogColumnsPart L U S (a+1) 0 n) = true at h
    obtain ⟨hc, hs⟩ := (Bool.and_eq_true _ _).mp h
    have hCol := cachedLogPart_sound hN hc
    change (columnT (finiteResidualPar L) (finiteResidualKind L) L.D L.s L.s'
      (headPowers L) U a c && true) = true at hCol
    change (columnT (finiteResidualPar L) (finiteResidualKind L) L.D L.s L.s'
      (headPowers L) U a c && cachedResidualPart S L U (a+1)) = true
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mp hCol |>.1, ih hs⟩

end

end QED.FourLoop.GroupV.LegsGraded.Feed478
