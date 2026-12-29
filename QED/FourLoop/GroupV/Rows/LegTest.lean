/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCheck

/-!
# The test of a leg, with separated partial sums

The test is the one of `QED.FourLoop.Passage.RowLegCore`, with one difference: the sums `p` and `n`,
of which only the difference matters, start with the same number instead of `0`, and so do the sums
in the derivatives of the polynomials. This number depends on the column, the entry, or the
polynomial.

The reason is the time of the kernel. The numbers of the test have some `10 ^ 5` binary digits, and
very many of them can agree in the last `64` digits: all partial sums are multiples of `2 ^ 64` if
the centre of the leg is zero, on the last leg, or if the denominator `Q` is even, and all
polynomials with the first coefficient zero begin with the same digits. The measured time then grew
like the square of the number of such numbers: one part with 43 000 coefficients took 1336 s, and
21 s with the different starting numbers. For the polynomials, the last digits of the numbers are
made different.

`QED.FourLoop.GroupV.Rows.LegTestEq` proves that both tests have the same value, so all theorems
about the test in `RowLegCore` can be used.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN bindZ)
open QED.Quadrature.Residual (test)

noncomputable section

/-- A number and its mark. Lists of numbers that agree in the last digits are different terms, also
in
their last digits, if the marks are different. -/
abbrev MarkedNat := ℕ × ℕ

/-- As `Vals`, with marks. -/
abbrev MarkedFn := Fn (List (List MarkedNat × List MarkedNat))

/-- As `evsK`, but the sums start with `r`, and `r` is added to the numbers `k` of the results
`Int.ofNat k` and `Int.negSucc k`. -/
def evsFrom (r : ℕ) (Y : List ℕ) (ls : List (List ℤ)) : (List ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℤ → Bool) → Bool) (fun c => c [])
    (fun l _ ih c => evK l Y r r fun z => Int.rec (motive := fun _ => Bool)
      (fun k => bindN (Nat.add k r) fun k => ih fun zs => c (Int.ofNat k :: zs))
      (fun k => bindN (Nat.add k r) fun k => ih fun zs => c (Int.negSucc k :: zs)) z) ls

/-- As `entK`; the starting number `r` is the number of the function of the entry, plus one. It is
kept with the values. -/
def entsFrom (U : ITree MarkedFn) (Y : List ℕ) (d : ℕ) (es : List (ℕ × List (List ℤ))) :
    (List (List (List MarkedNat × List MarkedNat) × ℕ × List ℤ) → Bool) → Bool :=
  List.rec (motive := fun _ =>
      (List (List (List MarkedNat × List MarkedNat) × ℕ × List ℤ) → Bool) → Bool) (fun c => c [])
    (fun e _ ih c => Fn.rec (fun _ q _ _ V => and (Nat.ble q d) (bindN (Nat.succ e.1) fun r =>
      evsFrom r (dropL (Nat.sub d q) Y) e.2 fun zs => ih fun l => c ((V, r, zs) :: l)))
        (U.get e.1)) es

/-- As `conv`, for factors to which `evsFrom` has added `r`. In this form the products are different
terms also in their last digits. In each step `r` is added also to the sums that change; `e` is the
number that has been added to `p` and `s`, and `f` the number that has been added to `n` and `t`. -/
def convFrom (r : ℕ) (us : List MarkedNat) : List ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    (ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
      (ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun _ p n s t e f c => c p n s t e f)
    (fun u _ ih zs p n s t e f c => List.rec (motive := fun _ => Bool) (c p n s t e f)
      (fun z zs' _ => Int.rec (motive := fun _ => Bool)
        (fun k => bindN (Nat.add p (Nat.add (Nat.mul u.1 (Nat.sub k r)) r)) fun p =>
          bindN (Nat.add s k) fun s => bindN (Nat.add e r) fun e => ih zs' p n s t e f c)
        (fun k => bindN (Nat.add n (Nat.add (Nat.mul u.1 (Nat.succ (Nat.sub k r))) r)) fun n =>
          bindN (Nat.add t (Nat.succ k)) fun t => bindN (Nat.add f r) fun f =>
            ih zs' p n s t e f c) z) zs) us

/-- As `sumK`. -/
def sumFrom (b t : ℕ) (l : List (List (List MarkedNat × List MarkedNat) × ℕ × List ℤ)) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun p n s t e f c => c p n s t e f)
    (fun a _ ih p n s t' e f c => convFrom a.2.1 (dropL b (at' ([], []) a.1 t).1) a.2.2 p n s t' e f
      fun p n s t' e f => ih p n s t' e f c) l

/-- As `comp`, all sums start with `z`. -/
def compFrom (P : Par) (z : ℕ) (hs gs ls : List ℤ) (V : List (List MarkedNat × List MarkedNat))
    (l : List (List (List MarkedNat × List MarkedNat) × ℕ × List ℤ)) (κ e t b : ℕ) : Bool :=
  convFrom 0 (dropL b (at' ([], []) V t).2) hs z z z z 0 0 fun p₁ n₁ s₁ t₁ _ _ =>
  convFrom 0 (dropL b (at' ([], []) V t).1) gs z z z z 0 0 fun p₂ n₂ s₂ t₂ _ _ =>
  convFrom 0 (dropL b (at' ([], []) V (Nat.succ t)).1) ls p₂ n₂ s₂ t₂ 0 0 fun p₂ n₂ s₂ t₂ _ _ =>
  sumFrom b t l z z z z 0 0 fun p₃ n₃ s₃ t₃ x y =>
  bindN (Nat.sub p₃ x) fun p₃ => bindN (Nat.sub n₃ y) fun n₃ =>
  bindN (Nat.sub s₃ x) fun s₃ => bindN (Nat.sub t₃ y) fun t₃ =>
  bindN (Nat.add p₃ (Nat.mul P.low t₃)) fun p₃ => bindN (Nat.add n₃ (Nat.mul P.low s₃)) fun n₃ =>
  bindN (Nat.add (Nat.add (Nat.add p₁ (Nat.mul P.lowS t₁)) (Nat.add p₂ (Nat.mul P.low t₂)))
    (Nat.add (Nat.mul P.bp p₃) (Nat.mul P.bn n₃))) fun p =>
  bindN (Nat.add (Nat.add (Nat.add n₁ (Nat.mul P.lowS s₁)) (Nat.add n₂ (Nat.mul P.low s₂)))
    (Nat.add (Nat.mul P.bp n₃) (Nat.mul P.bn p₃))) fun n => test P.w κ P.n e p n

/-- As `comps`. -/
def compsFrom (P : Par) (z : ℕ) (hs gs : List ℤ) (u : MarkedFn)
    (l : List (List (List MarkedNat × List MarkedNat) × ℕ × List ℤ)) : ℕ → Bool :=
  List.rec (fun _ => true) (fun e _ ih t => and
    (withScaled (Int.ofNat (Nat.succ t)) hs fun ls => allBelow (fun b =>
      bindN (Nat.add e.1 (at' 0 u.k b)) fun κ => compFrom P z hs gs ls u.u l κ e.2 t b) u.o)
    (ih (Nat.succ t))) P.es

/-- As `column`; the starting number is the number of the column, plus one. -/
def columnFrom (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ) (U : ITree MarkedFn)
    (j : ℕ) (c : Col) : Bool :=
  Fn.rec (fun a q k o V => bindN (Nat.add D a) fun d =>
    and (and (Nat.ble q (Nat.succ d)) (Nat.ble (Int.natAbs (Int.add s (Int.ofNat (Nat.mul P.h a))))
      s')) (bindN (Nat.sub d q) fun i =>
    evsK (dropL i Y) c.e fun E => evsK (dropL i Y) (c.e.map (T.der (Nat.sub q a))) fun F =>
    withScaled (Int.ofNat (Nat.mul T.A P.h)) E fun hs =>
    withComb (Int.mul (Int.ofNat T.A) (Int.sub (Int.add s (Int.ofNat (Nat.mul P.h a)))
      (Int.ofNat P.h))) (Int.ofNat T.B) E F fun gs =>
    entsFrom U Y (Nat.succ d) c.ent fun l =>
      compsFrom P (Nat.succ j) hs gs ⟨a, q, k, o, V⟩ l 0)) (U.get j)

/-- As `columns`. -/
def columnsFrom (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ) (U : ITree MarkedFn)
    (S : List Col) : ℕ → Bool :=
  List.rec (fun _ => true) (fun c _ ih j => and (columnFrom P T D s s' Y U j c) (ih (Nat.succ j))) S

/-! ### The polynomials

All numbers get `32` more digits at the lower end, which contain a remainder `r` of the number of
the polynomial. The steps of `withSpread` and `slopeK` do not change them. -/

/-- As `withSpread`, for a number `2 ^ 32 * x + r`. -/
def spreadMarked (l : List (ℕ × ℕ × ℕ)) : ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun x f => f x) (fun c _ ih x f =>
    bindN (Nat.add (Nat.land x (Nat.add (Nat.mul 4294967296 c.1) 4294967295)) (Nat.shiftLeft
      (Nat.land (Nat.shiftRight x c.2.1) (Nat.mul 4294967296 c.1)) c.2.2)) fun x => ih x f) l

/-- As `withPoly`; the sum of the pieces is larger by `r`. -/
def polyMarked (ps : List Piece) (r : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → Bool) → Bool)
    (fun s x f => bindN (Nat.sub s r) fun s => f s x)
    (fun p _ ih s x f => bindN (Nat.add (Nat.mul 4294967296 (Nat.mod x p.m)) r) fun y =>
      spreadMarked p.l y fun y =>
        bindN (Nat.add s (Nat.shiftLeft (Nat.shiftRight y 32) p.p)) fun s =>
          bindN (Nat.shiftRight x p.b) fun x => ih s x f) ps

/-- As `withPolys`. -/
def polysMarked (ps : List Piece) (o : ℕ) : ℕ → (List ℕ → ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → (List ℕ → ℕ → Bool) → Bool) (fun x f => f [] x)
    (fun _ ih x f => bindN (Nat.mod x 1000000007) fun r => polyMarked ps r r x fun u x =>
      ih x fun l x => f (u :: l) x) o

/-- As `withLogs`. -/
def logsMarked (ps : List Piece) (o T : ℕ) : ℕ → (List (List ℕ) → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → (List (List ℕ) → Bool) → Bool) (fun _ f => f [])
    (fun _ ih x f => polysMarked ps o x fun l x => ih x fun L => f (l :: L)) T

/-- As `withWide`. -/
def wideMarked (ps : List Piece) (T : ℕ) (U : ITree (Fn ℕ)) :
    (ITree (Fn (List (List ℕ))) → Bool) → Bool :=
  ITree.rec (motive := fun _ => (ITree (Fn (List (List ℕ))) → Bool) → Bool)
    (fun r f => logsMarked ps r.o T r.u fun L => f (.leaf ⟨r.a, r.q, r.k, r.o, L⟩))
    (fun m _ _ l r f => l fun a => r fun b => f (.node m a b)) U

/-- The masks for the longer numbers. -/
def masksMarked (ms : List ℕ) : (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun c => c [])
    (fun m _ ih c => bindN (Nat.mul 4294967296 m) fun m => ih fun ms => c (m :: ms)) ms

/-- As `slopesK`, with the masks of `masksMarked`. The test gets both lists, with the remainders as
marks. -/
def slopesMarked (ms : List ℕ) (lim : ℕ) (us : List ℕ) :
    (List MarkedNat → List MarkedNat → Bool) → Bool :=
  List.rec (motive := fun _ => (List MarkedNat → List MarkedNat → Bool) → Bool)
    (fun c => c [] []) (fun u _ ih c =>
    and (Nat.beq (Nat.land u lim) u) (bindN (Nat.mod u 1000000007) fun r =>
      bindN (Nat.add (Nat.mul 4294967296 u) r) fun v => slopeK v ms v fun a =>
        bindN (Nat.shiftRight a 32) fun s => ih fun l l' => c ((u, r) :: l) ((s, r) :: l'))) us

/-- As `logsK`. -/
def slopeLogsMarked (ms : List ℕ) (lim : ℕ) (L : List (List ℕ)) :
    (List (List MarkedNat × List MarkedNat) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (List MarkedNat × List MarkedNat) → Bool) → Bool)
    (fun c => c [])
    (fun us _ ih c => slopesMarked ms lim us fun l l' => ih fun V => c ((l, l') :: V)) L

/-- As `treeK`. -/
def treeMarked (ms : List ℕ) (lim : ℕ) (W : ITree (Fn (List (List ℕ)))) :
    (ITree MarkedFn → Bool) → Bool :=
  ITree.rec (motive := fun _ => (ITree MarkedFn → Bool) → Bool)
    (fun r c => slopeLogsMarked ms lim r.u fun V => c (.leaf ⟨r.a, r.q, r.k, r.o, V⟩))
    (fun m _ _ l r c => l fun a => r fun b => c (.node m a b)) W

/-! ### The test -/

/-- As `legTest`, for some consecutive columns, the first with the number `j₀`. -/
def legPart (S : List Col) (L : LegData) (bp bn : ℕ) (T : Kind) (g : ℕ → ℕ) (j₀ : ℕ) : Bool :=
  bindN bp fun bp => bindN bn fun bn =>
  withPieces L.w L.σ 0 0 fun ps low => withMasks L.w L.M L.T fun ms =>
  bindN (digSum L.w (fun _ => Nat.pred (Nat.pow 2 L.v)) L.M) fun lim =>
  and (Nat.beq (Nat.land low lim) low) (slopeK low ms low fun lowS =>
  withFun g (Nat.succ L.D) 0 fun Y => wideMarked ps L.es.length L.U fun W =>
    masksMarked ms fun ms => treeMarked ms lim W fun U =>
      columnsFrom ⟨L.w, L.n, L.h, bp, bn, low, lowS, L.es⟩ T L.D L.s L.s' Y U S j₀)

/-- The test of a leg at finite `x` for some consecutive columns, the first with the number `j₀`. -/
def finPart (S : List Col) (L : LegData) (j₀ : ℕ) : Bool :=
  bindN (Nat.mul L.h L.R) fun r => bindN (Nat.add L.C (Nat.mul L.R (Nat.pow 2 L.w))) fun X =>
  bindN (Nat.mul r (Nat.pow 2 L.w)) fun B => legPart S L B 0 ⟨L.Q, B, fun _ => derL⟩
    (fun k => Nat.mul (Nat.pow X k) (Nat.pow L.Q (Nat.sub L.D k))) j₀

/-- The part of the test at finite `x` that does not depend on the columns. -/
def finSizes (L : LegData) (m₁ m₂ : ℕ) : Bool :=
  bindN (Nat.mul L.h L.R) fun r => bindN (Nat.mul r (Nat.pow 2 L.w)) fun B =>
    sizes L ⟨L.Q, B, fun _ => derL⟩ r (Nat.pow (Nat.max (Nat.add L.C L.R) L.Q) L.D) m₁ m₂

/-- The test of the last leg for some consecutive columns, the first with the number `j₀`. -/
def farPart (S : List Col) (L : LegData) (j₀ : ℕ) : Bool :=
  bindN (Nat.mul L.R (Nat.pow 2 L.w)) fun X =>
    legPart S L 0 L.h ⟨1, L.h, revL⟩
      (fun k => Nat.mul (Nat.pow X (Nat.sub L.D k)) (Nat.pow L.Q k)) j₀

/-- The part of the test of the last leg that does not depend on the columns. -/
def farSizes (L : LegData) (m₁ m₂ : ℕ) : Bool :=
  sizes L ⟨1, L.h, revL⟩ L.h (Nat.pow (Nat.max L.R L.Q) L.D) m₁ m₂

end

end QED.FourLoop.GroupV.Rows
