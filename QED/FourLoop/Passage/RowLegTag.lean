/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCheck
public import QED.FourLoop.Passage.RowStored

/-!
# The test of a leg for large systems

The kernel finds a term again in its cache by a number which depends only on the lowest `64` bits of
the numerals in it. In the tests `finCheck` and `farCheck` of a leg on which most polynomials begin
with several zeros, very many different large numbers agree in these bits, and the time grows with
the square of the number of the entries of the system.

Here the same tests are written so that this does not happen. A large number `n` is computed as `n +
τ`, with a small number `τ` that is different for different `n`, and used as `(n + τ) - τ`
(`bindT`). The running sums of the products have no addend. They are bound by `bindS`, which hands
over the numeral itself and not a successor; the kernel stores nothing for a numeral. Every part of
the new program has the same value as the old part, therefore the new tests `Block.finCheckT` and
`Block.farCheckT` are equal to the old ones.

* `Block.finCheckT_eq`, `Block.farCheckT_eq`: the new tests are equal to the old ones.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)

noncomputable section

variable {β : Type}

/-! ### Numbers with an addend -/

/-- The value of `f` at `n`, where `n + τ` is computed first. -/
def bindT (τ n : ℕ) (f : ℕ → β) : β := bindN (Nat.add n τ) fun x => f (Nat.sub x τ)

theorem bindT_eq (τ n : ℕ) (f : ℕ → β) : bindT τ n f = f n :=
  (bindN_eq _ _).trans (congrArg f (Nat.add_sub_cancel n τ))

/-- The value of `f` at `n`, where `n` is computed first and `f` gets the numeral itself. -/
def bindS (n : ℕ) (f : ℕ → β) : β := Nat.rec (f 0) (fun p _ => f p) (Nat.succ n)

theorem bindS_eq (n : ℕ) (f : ℕ → β) : bindS n f = f n := rfl

/-- `bindT` for an integer. -/
def bindZT (τ : ℕ) (z : ℤ) (f : ℤ → β) : β :=
  Int.rec (motive := fun _ => β) (fun k => bindT τ k fun k => f (Int.ofNat k))
    (fun k => bindT τ k fun k => f (Int.negSucc k)) z

theorem bindZT_eq (τ : ℕ) (f : ℤ → β) : ∀ z : ℤ, bindZT τ z f = f z
  | .ofNat k => bindT_eq τ k fun k => f (Int.ofNat k)
  | .negSucc k => bindT_eq τ k fun k => f (Int.negSucc k)

/-- The value of `f` at the integer `p - n`, whose absolute value is computed with the addend `τ`.
(The kernel would meet the numeral without an addend if it computed the integer first.) -/
def bindDT (τ p n : ℕ) (f : ℤ → β) : β :=
  Bool.rec (bindT τ (Nat.sub (Nat.sub n p) 1) fun k => f (Int.negSucc k))
    (bindT τ (Nat.sub p n) fun k => f (Int.ofNat k)) (Nat.ble n p)

theorem bindDT_eq (τ p n : ℕ) (f : ℤ → β) : bindDT τ p n f = f (Int.subNatNat p n) := by
  unfold bindDT
  rcases Nat.lt_or_ge p n with h | h
  · rw [Bool.eq_false_iff.2 fun e => absurd (Nat.le_of_ble_eq_true e) (Nat.not_le.2 h)]
    exact (bindT_eq _ _ _).trans (congrArg f (Int.subNatNat_of_lt h).symm)
  · rw [Nat.ble_eq_true_of_le h]
    exact (bindT_eq _ _ _).trans (congrArg f (Int.subNatNat_of_le h).symm)

/-! ### Reading the polynomials -/

/-- `withSpread` for a number to which `τ` has been added. -/
def withSpreadT (τ : ℕ) (l : List (ℕ × ℕ × ℕ)) : ℕ → (ℕ → β) → β :=
  List.rec (motive := fun _ => ℕ → (ℕ → β) → β) (fun x f => f (Nat.sub x τ)) (fun c _ ih x f =>
    bindN (Nat.add (Nat.add (Nat.land (Nat.sub x τ) c.1)
      (Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.sub x τ) c.2.1) c.1) c.2.2)) τ)
        fun x => ih x f) l

theorem withSpreadT_eq (τ : ℕ) (f : ℕ → β) : ∀ (l : List (ℕ × ℕ × ℕ)) (x : ℕ),
    withSpreadT τ l (Nat.add x τ) f = withSpread l x f
  | [], x => congrArg f (Nat.add_sub_cancel x τ)
  | c :: l, x => by
    have h1 : withSpreadT τ (c :: l) (Nat.add x τ) f =
        bindN (Nat.add (Nat.add (Nat.land (Nat.sub (Nat.add x τ) τ) c.1) (Nat.shiftLeft
          (Nat.land (Nat.shiftRight (Nat.sub (Nat.add x τ) τ) c.2.1) c.1) c.2.2)) τ)
            fun x => withSpreadT τ l x f := rfl
    have h2 : withSpread (c :: l) x f = bindN (Nat.add (Nat.land x c.1)
        (Nat.shiftLeft (Nat.land (Nat.shiftRight x c.2.1) c.1) c.2.2)) fun x =>
          withSpread l x f := rfl
    have h3 : Nat.sub (Nat.add x τ) τ = x := Nat.add_sub_cancel x τ
    rw [h1, h2, h3, bindN_eq, bindN_eq]
    exact withSpreadT_eq τ f l _

/-- `withPoly` with the addend `τ`. -/
def withPolyT (τ : ℕ) (ps : List Piece) : ℕ → ℕ → (ℕ → ℕ → β) → β :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → β) → β) (fun s x f => f s x)
    (fun p _ ih s x f => bindN (Nat.add (Nat.mod x p.m) τ) fun y => withSpreadT τ p.l y fun y =>
      bindN (Nat.add s (Nat.shiftLeft y p.p)) fun s => bindN (Nat.shiftRight x p.b) fun x =>
        ih s x f) ps

theorem withPolyT_eq (τ : ℕ) (f : ℕ → ℕ → β) : ∀ (ps : List Piece) (s x : ℕ),
    withPolyT τ ps s x f = withPoly ps s x f
  | [], _, _ => rfl
  | p :: ps, s, x => by
    have h1 : withPolyT τ (p :: ps) s x f = bindN (Nat.add (Nat.mod x p.m) τ) fun y =>
        withSpreadT τ p.l y fun y => bindN (Nat.add s (Nat.shiftLeft y p.p)) fun s =>
          bindN (Nat.shiftRight x p.b) fun x => withPolyT τ ps s x f := rfl
    have h2 : withPoly (p :: ps) s x f = bindN (Nat.mod x p.m) fun y =>
        withSpread p.l y fun y => bindN (Nat.add s (Nat.shiftLeft y p.p)) fun s =>
          bindN (Nat.shiftRight x p.b) fun x => withPoly ps s x f := rfl
    have h3 : (fun s x => withPolyT τ ps s x f) = fun s x => withPoly ps s x f :=
      funext fun s => funext fun x => withPolyT_eq τ f ps s x
    rw [h1, h2, bindN_eq, bindN_eq, withSpreadT_eq]
    refine congrArg (withSpread p.l _) (funext fun y => ?_)
    simp only [bindN_eq]
    exact congrFun (congrFun h3 _) _

/-- `withPolys`: the addend of a polynomial is the rest of the stored number modulo a prime. -/
def withPolysT (ps : List Piece) (o : ℕ) : ℕ → (List ℕ → ℕ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List ℕ → ℕ → β) → β) (fun x f => f [] x)
    (fun _ ih x f => bindN (Nat.mod x 2305843009213693951) fun τ => withPolyT τ ps 0 x fun u x =>
      bindT τ u fun u => ih x fun l x => f (u :: l) x) o

theorem withPolysT_eq (ps : List Piece) : ∀ (o x : ℕ) (f : List ℕ → ℕ → β),
    withPolysT ps o x f = withPolys ps o x f
  | 0, _, _ => rfl
  | o + 1, x, f => by
    have h1 : withPolysT ps (o + 1) x f = bindN (Nat.mod x 2305843009213693951) fun τ =>
        withPolyT τ ps 0 x fun u x => bindT τ u fun u =>
          withPolysT ps o x fun l x => f (u :: l) x := rfl
    have h2 : withPolys ps (o + 1) x f = withPoly ps 0 x fun u x =>
        withPolys ps o x fun l x => f (u :: l) x := rfl
    rw [h1, h2, bindN_eq, withPolyT_eq]
    refine congrArg (withPoly ps 0 x) (funext fun u => funext fun x => ?_)
    rw [bindT_eq]
    exact withPolysT_eq ps o x _

/-- `withLogs` with these parts. -/
def withLogsT (ps : List Piece) (o T : ℕ) : ℕ → (List (List ℕ) → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (List ℕ) → β) → β) (fun _ f => f [])
    (fun _ ih x f => withPolysT ps o x fun l x => ih x fun L => f (l :: L)) T

theorem withLogsT_eq (ps : List Piece) (o : ℕ) : ∀ (T x : ℕ) (f : List (List ℕ) → β),
    withLogsT ps o T x f = withLogs ps o T x f
  | 0, _, _ => rfl
  | T + 1, x, f => by
    have h1 : withLogsT ps o (T + 1) x f = withPolysT ps o x fun l x =>
        withLogsT ps o T x fun L => f (l :: L) := rfl
    have h2 : withLogs ps o (T + 1) x f = withPolys ps o x fun l x =>
        withLogs ps o T x fun L => f (l :: L) := rfl
    rw [h1, h2, withPolysT_eq]
    exact congrArg (withPolys ps o x) (funext fun l => funext fun x => withLogsT_eq ps o T x _)

/-- `withWide` with these parts. -/
def withWideT (ps : List Piece) (T : ℕ) (U : ITree (Fn ℕ)) :
    (ITree (Fn (List (List ℕ))) → β) → β :=
  ITree.rec (motive := fun _ => (ITree (Fn (List (List ℕ))) → β) → β)
    (fun r f => withLogsT ps r.o T r.u fun L => f (.leaf ⟨r.a, r.q, r.k, r.o, L⟩))
    (fun m _ _ l r f => l fun a => r fun b => f (.node m a b)) U

theorem withWideT_eq (ps : List Piece) (T : ℕ) : ∀ (U : ITree (Fn ℕ))
    (f : ITree (Fn (List (List ℕ))) → β), withWideT ps T U f = withWide ps T U f
  | .leaf r, _ => withLogsT_eq ps r.o T r.u _
  | .node m l r, f => by
    have h1 : withWideT ps T (.node m l r) f = withWideT ps T l fun a =>
        withWideT ps T r fun b => f (.node m a b) := rfl
    have h2 : withWide ps T (.node m l r) f = withWide ps T l fun a =>
        withWide ps T r fun b => f (.node m a b) := rfl
    rw [h1, h2, withWideT_eq ps T l]
    exact congrArg (withWide ps T l) (funext fun a => withWideT_eq ps T r _)

/-! ### The entries of the system -/

/-- `evK`, where the result is computed with the addend `τ`. -/
def evT (τ : ℕ) (l : List ℤ) : List ℕ → ℕ → ℕ → (ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → (ℤ → Bool) → Bool)
    (fun _ p n c => bindDT τ p n c)
    (fun a _ ih Y p n c => List.rec (motive := fun _ => Bool) false (fun y Y' _ =>
      Int.rec (motive := fun _ => Bool)
        (fun k => bindN (Nat.add p (Nat.mul k y)) fun p => ih Y' p n c)
        (fun k => bindN (Nat.add n (Nat.mul (Nat.succ k) y)) fun n => ih Y' p n c) a) Y) l

/-- Both sums may begin with the same addend. -/
theorem evT_eq (τ : ℕ) (c : ℤ → Bool) : ∀ (l : List ℤ) (Y : List ℕ) (p n : ℕ),
    evT τ l Y (p + τ) (n + τ) c = evK l Y p n c
  | [], _, p, n => by
    have h : Int.subNatNat (p + τ) (n + τ) = Int.subNatNat p n := by
      rw [Int.subNatNat_eq_coe, Int.subNatNat_eq_coe]
      push_cast
      omega
    have h1 : evT τ [] ‹List ℕ› (p + τ) (n + τ) c =
        bindDT τ (p + τ) (n + τ) c := rfl
    have h2 : evK [] ‹List ℕ› p n c = bindZ (Int.subNatNat p n) c := rfl
    rw [h1, h2, bindDT_eq, h, bindZ_eq]
  | _ :: _, [], _, _ => rfl
  | .ofNat k :: l, y :: Y, p, n => by
    have h1 : evT τ (.ofNat k :: l) (y :: Y) (p + τ) (n + τ) c =
        bindN (p + τ + k * y) fun p => evT τ l Y p (n + τ) c := rfl
    have h2 : evK (.ofNat k :: l) (y :: Y) p n c =
        bindN (p + k * y) fun p => evK l Y p n c := rfl
    rw [h1, h2, bindN_eq, bindN_eq, Nat.add_right_comm]
    exact evT_eq τ c l Y _ _
  | .negSucc k :: l, y :: Y, p, n => by
    have h1 : evT τ (.negSucc k :: l) (y :: Y) (p + τ) (n + τ) c =
        bindN (n + τ + (k + 1) * y) fun n => evT τ l Y (p + τ) n c := rfl
    have h2 : evK (.negSucc k :: l) (y :: Y) p n c =
        bindN (n + (k + 1) * y) fun n => evK l Y p n c := rfl
    rw [h1, h2, bindN_eq, bindN_eq, Nat.add_right_comm]
    exact evT_eq τ c l Y _ _

/-- `evsK` with the addend `τ`. -/
def evsT (τ : ℕ) (Y : List ℕ) (ls : List (List ℤ)) : (List ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℤ → Bool) → Bool) (fun c => c [])
    (fun l _ ih c => evT τ l Y τ τ fun z => ih fun zs => c (z :: zs)) ls

theorem evsT_eq (τ : ℕ) (Y : List ℕ) : ∀ (ls : List (List ℤ)) (c : List ℤ → Bool),
    evsT τ Y ls c = evsK Y ls c
  | [], _ => rfl
  | l :: ls, c => by
    have h1 : evsT τ Y (l :: ls) c = evT τ l Y τ τ fun z =>
        evsT τ Y ls fun zs => c (z :: zs) := rfl
    have h2 : evsK Y (l :: ls) c = evK l Y 0 0 fun z => evsK Y ls fun zs => c (z :: zs) := rfl
    have h3 (c : ℤ → Bool) : evT τ l Y τ τ c = evK l Y 0 0 c := by
      simpa only [Nat.zero_add] using evT_eq τ c l Y 0 0
    rw [h1, h2, h3]
    exact congrArg (evK l Y 0 0) (funext fun z => evsT_eq τ Y ls _)

/-- `entK`, where the entries have the addends `τ`, `τ + 1`, .... -/
def entT (U : ITree Vals) (Y : List ℕ) (d : ℕ) (es : List (ℕ × List (List ℤ))) :
    ℕ → (List (List (List ℕ × List ℕ) × List ℤ) → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (List (List (List ℕ × List ℕ) × List ℤ) → Bool) → Bool)
    (fun _ c => c [])
    (fun e _ ih τ c => Fn.rec (fun _ q _ _ V => and (Nat.ble q d)
      (evsT τ (dropL (Nat.sub d q) Y) e.2 fun zs => bindN (Nat.succ τ) fun τ =>
        ih τ fun r => c ((V, zs) :: r))) (U.get e.1)) es

theorem entT_eq (U : ITree Vals) (Y : List ℕ) (d : ℕ) : ∀ (es : List (ℕ × List (List ℤ))) (τ : ℕ)
    (c : List (List (List ℕ × List ℕ) × List ℤ) → Bool), entT U Y d es τ c = entK U Y d es c
  | [], _, _ => rfl
  | e :: es, τ, c => by
    have h1 : entT U Y d (e :: es) τ c = and (Nat.ble (U.get e.1).q d)
        (evsT τ (dropL (Nat.sub d (U.get e.1).q) Y) e.2 fun zs => bindN (Nat.succ τ) fun τ =>
          entT U Y d es τ fun r => c (((U.get e.1).u, zs) :: r)) := rfl
    have h2 : entK U Y d (e :: es) c = and (Nat.ble (U.get e.1).q d)
        (evsK (dropL (Nat.sub d (U.get e.1).q) Y) e.2 fun zs =>
          entK U Y d es fun r => c (((U.get e.1).u, zs) :: r)) := rfl
    rw [h1, h2, evsT_eq]
    refine congrArg (fun f => and _ (evsK _ e.2 f)) (funext fun zs => ?_)
    rw [bindN_eq]
    exact entT_eq U Y d es _ _

/-! ### The sums of products -/

/-- `conv`, where the sums are bound by `bindS`. -/
def convT (us : List ℕ) : List ℤ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℤ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun _ p n s t c => c p n s t)
    (fun u _ ih zs p n s t c => List.rec (motive := fun _ => Bool) (c p n s t) (fun z zs' _ =>
      Int.rec (motive := fun _ => Bool)
        (fun k => bindS (Nat.add p (Nat.mul u k)) fun p => bindS (Nat.add s k) fun s =>
          ih zs' p n s t c)
        (fun k => bindS (Nat.add n (Nat.mul u (Nat.succ k))) fun n =>
          bindS (Nat.add t (Nat.succ k)) fun t => ih zs' p n s t c) z) zs) us

theorem convT_eq (c : ℕ → ℕ → ℕ → ℕ → Bool) : ∀ (us : List ℕ) (zs : List ℤ) (p n s t : ℕ),
    convT us zs p n s t c = conv us zs p n s t c
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | u :: us, .ofNat k :: zs, p, n, s, t => by
    have h : conv (u :: us) (.ofNat k :: zs) p n s t c = bindN (Nat.add p (Nat.mul u k)) fun p =>
        bindN (Nat.add s k) fun s => conv us zs p n s t c := rfl
    rw [h, bindN_eq, bindN_eq]
    exact convT_eq c us zs _ _ _ _
  | u :: us, .negSucc k :: zs, p, n, s, t => by
    have h : conv (u :: us) (.negSucc k :: zs) p n s t c = bindN (Nat.succ k) fun k =>
        bindN (Nat.add n (Nat.mul u k)) fun n => bindN (Nat.add t k) fun t =>
          conv us zs p n s t c := rfl
    rw [h, bindN_eq, bindN_eq, bindN_eq]
    exact convT_eq c us zs _ _ _ _

/-- `sumK` with `convT`. -/
def sumT (b t : ℕ) (r : List (List (List ℕ × List ℕ) × List ℤ)) :
    ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun p n s t c => c p n s t)
    (fun e _ ih p n s t' c => convT (dropL b (logOf t e.1).1) e.2 p n s t' fun p n s t' =>
      ih p n s t' c) r

theorem sumT_eq (b t : ℕ) (c : ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ (r : List (List (List ℕ × List ℕ) × List ℤ)) (p n s t' : ℕ),
      sumT b t r p n s t' c = sumK b t r p n s t' c
  | [], _, _, _, _ => rfl
  | e :: r, p, n, s, t' => by
    have h1 : sumT b t (e :: r) p n s t' c = convT (dropL b (logOf t e.1).1) e.2 p n s t'
        fun p n s t' => sumT b t r p n s t' c := rfl
    have h2 : sumK b t (e :: r) p n s t' c = conv (dropL b (logOf t e.1).1) e.2 p n s t'
        fun p n s t' => sumK b t r p n s t' c := rfl
    rw [h1, h2, convT_eq]
    refine congrArg (conv _ _ _ _ _ _) ?_
    funext p n s t'
    exact sumT_eq b t c r p n s t'

/-- `comp` with `sumT`. -/
def compT (P : Par) (hs gs ls : List ℤ) (V : List (List ℕ × List ℕ))
    (r : List (List (List ℕ × List ℕ) × List ℤ)) (κ e t b : ℕ) : Bool :=
  conv (dropL b (logOf t V).2) hs 0 0 0 0 fun p₁ n₁ s₁ t₁ =>
  conv (dropL b (logOf t V).1) gs 0 0 0 0 fun p₂ n₂ s₂ t₂ =>
  conv (dropL b (logOf (Nat.succ t) V).1) ls p₂ n₂ s₂ t₂ fun p₂ n₂ s₂ t₂ =>
  sumT b t r 0 0 0 0 fun p₃ n₃ s₃ t₃ =>
  bindN (Nat.add p₃ (Nat.mul P.low t₃)) fun p₃ => bindN (Nat.add n₃ (Nat.mul P.low s₃)) fun n₃ =>
  bindN (Nat.add (Nat.add (Nat.add p₁ (Nat.mul P.lowS t₁)) (Nat.add p₂ (Nat.mul P.low t₂)))
    (Nat.add (Nat.mul P.bp p₃) (Nat.mul P.bn n₃))) fun p =>
  bindN (Nat.add (Nat.add (Nat.add n₁ (Nat.mul P.lowS s₁)) (Nat.add n₂ (Nat.mul P.low s₂)))
    (Nat.add (Nat.mul P.bp n₃) (Nat.mul P.bn p₃))) fun n =>
      QED.Quadrature.Residual.test P.w κ P.n e p n

theorem compT_eq (P : Par) (hs gs ls : List ℤ) (V : List (List ℕ × List ℕ))
    (r : List (List (List ℕ × List ℕ) × List ℤ)) (κ e t b : ℕ) :
    compT P hs gs ls V r κ e t b = comp P hs gs ls V r κ e t b := by
  unfold compT comp
  simp only [sumT_eq]

/-- `comps` with `compT`. -/
def compsT (P : Par) (hs gs : List ℤ) (u : Vals)
    (r : List (List (List ℕ × List ℕ) × List ℤ)) : ℕ → Bool :=
  List.rec (fun _ => true) (fun e _ ih t => and
    (withScaled (Int.ofNat (Nat.succ t)) hs fun ls => allBelow (fun b =>
      bindN (Nat.add e.1 (at' 0 u.k b)) fun κ => compT P hs gs ls u.u r κ e.2 t b) u.o)
    (ih (Nat.succ t))) P.es

theorem compsT_eq (P : Par) (hs gs : List ℤ) (u : Vals)
    (r : List (List (List ℕ × List ℕ) × List ℤ)) (t : ℕ) :
    compsT P hs gs u r t = comps P hs gs u r t := by
  unfold compsT comps
  simp only [compT_eq]

/-! ### The columns -/

/-- `column`, where the entries of the column `j` have addends of their own. -/
def columnT (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ) (U : ITree Vals) (j : ℕ)
    (c : Col) : Bool :=
  Fn.rec (fun a q k o V => bindN (Nat.add D a) fun d =>
    and (and (Nat.ble q (Nat.succ d)) (Nat.ble (Int.natAbs (Int.add s (Int.ofNat (Nat.mul P.h a))))
      s')) (bindN (Nat.sub d q) fun i =>
    evsK (dropL i Y) c.e fun E => evsK (dropL i Y) (c.e.map (T.der (Nat.sub q a))) fun F =>
    withScaled (Int.ofNat (Nat.mul T.A P.h)) E fun hs =>
    withComb (Int.mul (Int.ofNat T.A) (Int.sub (Int.add s (Int.ofNat (Nat.mul P.h a)))
      (Int.ofNat P.h))) (Int.ofNat T.B) E F fun gs =>
    bindN (Nat.mul (Nat.succ j) 65536) fun τ =>
    entT U Y (Nat.succ d) c.ent τ fun r => compsT P hs gs ⟨a, q, k, o, V⟩ r 0)) (U.get j)

theorem columnT_eq (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ) (U : ITree Vals)
    (j : ℕ) (c : Col) : columnT P T D s s' Y U j c = column P T D s s' Y U j c := by
  unfold columnT column
  simp only [entT_eq, compsT_eq, bindN_eq]

/-- The tests of all columns. -/
def columnsT (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ) (U : ITree Vals)
    (S : List Col) : ℕ → Bool :=
  List.rec (fun _ => true) (fun c _ ih j => and (columnT P T D s s' Y U j c) (ih (Nat.succ j))) S

theorem columnsT_eq (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ) (U : ITree Vals) :
    ∀ (S : List Col) (j : ℕ), columnsT P T D s s' Y U S j = columns P T D s s' Y U S j
  | [], _ => rfl
  | c :: S, j => congrArg₂ and (columnT_eq P T D s s' Y U j c) (columnsT_eq P T D s s' Y U S _)

/-! ### The tests -/

/-- `legTest` with these parts. -/
def legTestT (S : List Col) (L : LegData) (bp bn : ℕ) (T : Kind) (g : ℕ → ℕ) : Bool :=
  bindN bp fun bp => bindN bn fun bn =>
  withPieces L.w L.σ 0 0 fun ps low => withMasks L.w L.M L.T fun ms =>
  bindN (digSum L.w (fun _ => Nat.pred (Nat.pow 2 L.v)) L.M) fun lim =>
  and (Nat.beq (Nat.land low lim) low) (slopeK low ms low fun lowS =>
  withFun g (Nat.succ L.D) 0 fun Y => withWideT ps L.es.length L.U fun W => treeK ms lim W fun U =>
    columnsT ⟨L.w, L.n, L.h, bp, bn, low, lowS, L.es⟩ T L.D L.s L.s' Y U S 0)

theorem legTestT_eq (S : List Col) (L : LegData) (bp bn : ℕ) (T : Kind) (g : ℕ → ℕ) :
    legTestT S L bp bn T g = legTest S L bp bn T g := by
  unfold legTestT legTest
  simp only [withWideT_eq, columnsT_eq]

/-- `finTest` with these parts. -/
def finTestT (S : List Col) (L : LegData) (m₁ m₂ : ℕ) : Bool :=
  bindN (Nat.mul L.h L.R) fun r => bindN (Nat.add L.C (Nat.mul L.R (Nat.pow 2 L.w))) fun X =>
  bindN (Nat.mul r (Nat.pow 2 L.w)) fun B =>
  and (sizes L ⟨L.Q, B, fun _ => derL⟩ r (Nat.pow (Nat.max (Nat.add L.C L.R) L.Q) L.D) m₁ m₂)
    (legTestT S L B 0 ⟨L.Q, B, fun _ => derL⟩
      fun k => Nat.mul (Nat.pow X k) (Nat.pow L.Q (Nat.sub L.D k)))

/-- `farTest` with these parts. -/
def farTestT (S : List Col) (L : LegData) (m₁ m₂ : ℕ) : Bool :=
  bindN (Nat.mul L.R (Nat.pow 2 L.w)) fun X =>
  and (sizes L ⟨1, L.h, revL⟩ L.h (Nat.pow (Nat.max L.R L.Q) L.D) m₁ m₂)
    (legTestT S L 0 L.h ⟨1, L.h, revL⟩
      fun k => Nat.mul (Nat.pow X (Nat.sub L.D k)) (Nat.pow L.Q k))

/-- `Block.finCheck` with these parts. -/
def Block.finCheckT (B : Block) (N : ℕ) (os : List ℕ) (S : List Col) (m₁ m₂ : ℕ) : Bool :=
  and (and (B.head N os S) (and (B.pow 0)
    (B.L.U.all fun r => and (Nat.beq r.a 0) (Nat.beq r.q (Nat.succ B.L.D)))))
    (finTestT S B.L m₁ m₂)

/-- `Block.farCheck` with these parts. -/
def Block.farCheckT (B : Block) (A N : ℕ) (os : List ℕ) (S : List Col) (m₁ m₂ : ℕ) : Bool :=
  and (and (B.head N os S) (and (B.pow A) (B.L.U.all fun r => Nat.ble r.q (Nat.add B.L.D r.a))))
    (farTestT S B.L m₁ m₂)

theorem Block.finCheckT_eq (B : Block) (N : ℕ) (os : List ℕ) (S : List Col) (m₁ m₂ : ℕ) :
    B.finCheckT N os S m₁ m₂ = B.finCheck N os S m₁ m₂ := by
  unfold Block.finCheckT Block.finCheck finTestT finTest
  simp only [legTestT_eq]

theorem Block.farCheckT_eq (B : Block) (A N : ℕ) (os : List ℕ) (S : List Col) (m₁ m₂ : ℕ) :
    B.farCheckT A N os S m₁ m₂ = B.farCheck A N os S m₁ m₂ := by
  unfold Block.farCheckT Block.farCheck farTestT farTest
  simp only [legTestT_eq]

end

end QED.FourLoop.Passage.Leg
