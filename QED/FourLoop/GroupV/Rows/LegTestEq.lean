/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.LegTest

/-!
# Both tests of a leg have the same value

The starting numbers of `QED.FourLoop.GroupV.Rows.LegTest` cancel. So `finPart` and `farPart` are
parts of the tests `finTest` and `farTest`, and the parts together give the checks `Block.finCheck`
and `Block.farCheck`.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN bindZ bindN_eq bindZ_eq)
open QED.Quadrature.Residual (test)

noncomputable section

/-! ### The starting numbers -/

/-- The same number added to both sums does not change the value. -/
theorem evK_add (r : ℕ) : ∀ (l : List ℤ) (Y : List ℕ) (p n : ℕ) (c : ℤ → Bool),
    evK l Y (p + r) (n + r) c = evK l Y p n c
  | [], Y, p, n, c => by
    change bindZ (Int.subNatNat (p + r) (n + r)) c = bindZ (Int.subNatNat p n) c
    rw [Int.subNatNat_add_add]
  | _ :: _, [], _, _, _ => rfl
  | .ofNat k :: l, y :: Y, p, n, c => by
    change bindN (p + r + k * y) (fun p => evK l Y p (n + r) c) =
      bindN (p + k * y) fun p => evK l Y p n c
    rw [bindN_eq, bindN_eq, add_right_comm, evK_add r l]
  | .negSucc k :: l, y :: Y, p, n, c => by
    change bindN (n + r + (k + 1) * y) (fun n => evK l Y (p + r) n c) =
      bindN (n + (k + 1) * y) fun n => evK l Y p n c
    rw [bindN_eq, bindN_eq, add_right_comm, evK_add r l]

/-- What `evsFrom` does with a result. -/
def addToAbs (r : ℕ) : ℤ → ℤ
  | .ofNat k => .ofNat (k + r)
  | .negSucc k => .negSucc (k + r)

/-- `evsFrom` gives the values of `evsK`, with `r` added to the absolute values. -/
theorem evsFrom_eq (r : ℕ) (Y : List ℕ) : ∀ (ls : List (List ℤ)) (c : List ℤ → Bool),
    evsFrom r Y ls c = evsK Y ls fun zs => c (zs.map (addToAbs r))
  | [], _ => rfl
  | l :: ls, c => by
    have h (z : ℤ) : Int.rec (motive := fun _ => Bool)
        (fun k => bindN (Nat.add k r) fun k => evsFrom r Y ls fun zs => c (Int.ofNat k :: zs))
        (fun k => bindN (Nat.add k r) fun k => evsFrom r Y ls fun zs => c (Int.negSucc k :: zs)) z =
          evsK Y ls fun zs => c (addToAbs r z :: zs.map (addToAbs r)) := by
      cases z <;> simp only [bindN_eq, evsFrom_eq r Y ls] <;> rfl
    change evK l Y r r (fun z => Int.rec (motive := fun _ => Bool)
        (fun k => bindN (Nat.add k r) fun k => evsFrom r Y ls fun zs => c (Int.ofNat k :: zs))
        (fun k => bindN (Nat.add k r) fun k =>
          evsFrom r Y ls fun zs => c (Int.negSucc k :: zs)) z) =
      evK l Y 0 0 fun z => evsK Y ls fun zs => c (addToAbs r z :: zs.map (addToAbs r))
    simp only [h]
    simpa using evK_add r l Y 0 0 _

/-- The values without the marks. -/
def dropMarks (V : List (List MarkedNat × List MarkedNat)) : List (List ℕ × List ℕ) :=
  V.map fun a => (a.1.map Prod.fst, a.2.map Prod.fst)

/-- The coefficients of a power of the logarithm, without the marks. -/
theorem logOf_dropMarks (t b : ℕ) (V : List (List MarkedNat × List MarkedNat)) :
    dropL b (logOf t (dropMarks V)).1 = (dropL b (at' ([], []) V t).1).map Prod.fst ∧
      dropL b (logOf t (dropMarks V)).2 = (dropL b (at' ([], []) V t).2).map Prod.fst := by
  have h : logOf t (dropMarks V) =
      ((at' ([], []) V t).1.map Prod.fst, (at' ([], []) V t).2.map Prod.fst) := by
    rw [logOf, at'_eq, at'_eq, dropMarks]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases V[t]? <;> rfl
  rw [h]
  simp only [dropL_eq, List.map_drop, and_self]

/-- `convFrom` gives the sums of `conv`, together with the numbers that have been added to them. -/
theorem convFrom_eq (r : ℕ) {c' : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {c : ℕ → ℕ → ℕ → ℕ → Bool}
    (h : ∀ p n s t e f, c' (p + e) (n + f) (s + e) (t + f) e f = c p n s t) :
    ∀ (us : List MarkedNat) (zs : List ℤ) (p n s t e f : ℕ), convFrom r us (zs.map (addToAbs r))
      (p + e) (n + f) (s + e) (t + f) e f c' = conv (us.map Prod.fst) zs p n s t c
  | [], _, _, _, _, _, _, _ => h ..
  | _ :: _, [], _, _, _, _, _, _ => h ..
  | u :: us, .ofNat k :: zs, p, n, s, t, e, f => by
    change bindN (p + e + (u.1 * (k + r - r) + r)) (fun p => bindN (s + e + (k + r)) fun s =>
        bindN (e + r) fun e => convFrom r us (zs.map (addToAbs r)) p (n + f) s (t + f) e f c') =
      bindN (p + u.1 * k) fun p => bindN (s + k) fun s => conv (us.map Prod.fst) zs p n s t c
    rw [Nat.add_sub_cancel, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq,
      ← convFrom_eq r h us zs _ n _ t (e + r) f]
    congr 1 <;> omega
  | u :: us, .negSucc k :: zs, p, n, s, t, e, f => by
    change bindN (n + f + (u.1 * (k + r - r + 1) + r)) (fun n =>
        bindN (t + f + (k + r + 1)) fun t =>
          bindN (f + r) fun f => convFrom r us (zs.map (addToAbs r)) (p + e) n (s + e) t e f c') =
      bindN (k + 1) fun k => bindN (n + u.1 * k) fun n => bindN (t + k) fun t =>
        conv (us.map Prod.fst) zs p n s t c
    rw [Nat.add_sub_cancel, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq,
      ← convFrom_eq r h us zs p _ s _ e (f + r)]
    congr 1 <;> omega

/-- If nothing is added, `convFrom` is `conv`. -/
theorem convFrom_zero (c' : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : ∀ (us : List MarkedNat) (zs : List ℤ)
    (p n s t : ℕ), convFrom 0 us zs p n s t 0 0 c' =
      conv (us.map Prod.fst) zs p n s t fun p n s t => c' p n s t 0 0
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | u :: us, .ofNat k :: zs, p, n, s, t => by
    change bindN (p + (u.1 * k + 0)) (fun p => bindN (s + k) fun s => bindN 0 fun e =>
        convFrom 0 us zs p n s t e 0 c') = bindN (p + u.1 * k) fun p => bindN (s + k) fun s =>
          conv (us.map Prod.fst) zs p n s t fun p n s t => c' p n s t 0 0
    simp only [bindN_eq, add_zero, convFrom_zero c' us]
  | u :: us, .negSucc k :: zs, p, n, s, t => by
    change bindN (n + (u.1 * (k + 1) + 0)) (fun n => bindN (t + (k + 1)) fun t => bindN 0 fun f =>
        convFrom 0 us zs p n s t 0 f c') = bindN (k + 1) fun k => bindN (n + u.1 * k) fun n =>
          bindN (t + k) fun t => conv (us.map Prod.fst) zs p n s t fun p n s t => c' p n s t 0 0
    simp only [bindN_eq, add_zero, convFrom_zero c' us]

/-- The entries of `entsFrom` and the entries of `entK`. -/
def SameEntries : List (List (List MarkedNat × List MarkedNat) × ℕ × List ℤ) →
    List (List (List ℕ × List ℕ) × List ℤ) → Prop :=
  List.Forall₂ fun a b => b.1 = dropMarks a.1 ∧ a.2.2 = b.2.map (addToAbs a.2.1)

/-- The function with its values without the marks. -/
def dropMarksFn (r : MarkedFn) : Vals := r.map dropMarks

/-- `entsFrom` gives the entries of `entK`. -/
theorem entsFrom_eq (U : ITree MarkedFn) (Y : List ℕ) (d : ℕ) : ∀ (es : List (ℕ × List (List ℤ)))
    (c' : List (List (List MarkedNat × List MarkedNat) × ℕ × List ℤ) → Bool)
    (c : List (List (List ℕ × List ℕ) × List ℤ) → Bool), (∀ l' l, SameEntries l' l → c' l' = c l) →
      entsFrom U Y d es c' = entK (U.map dropMarksFn) Y d es c
  | [], _, _, h => h _ _ .nil
  | e :: es, c', c, h => by
    have h0 : entK (U.map dropMarksFn) Y d (e :: es) c =
        and (Nat.ble ((U.map dropMarksFn).get e.1).q d)
        (evsK (dropL (Nat.sub d ((U.map dropMarksFn).get e.1).q) Y) e.2 fun zs =>
          entK (U.map dropMarksFn) Y d es fun r =>
            c ((((U.map dropMarksFn).get e.1).u, zs) :: r)) := rfl
    rw [h0, ITree.get_map]
    change and (Nat.ble (U.get e.1).q d) (bindN (e.1 + 1) fun r =>
        evsFrom r (dropL (Nat.sub d (U.get e.1).q) Y) e.2 fun zs => entsFrom U Y d es fun l =>
          c' (((U.get e.1).u, r, zs) :: l)) =
      and (Nat.ble (U.get e.1).q d) (evsK (dropL (Nat.sub d (U.get e.1).q) Y) e.2
        fun zs => entK (U.map dropMarksFn) Y d es fun r => c ((dropMarks (U.get e.1).u, zs) :: r))
    rw [bindN_eq, evsFrom_eq]
    refine congrArg _ (congrArg _ (funext fun zs => entsFrom_eq U Y d es _ _ fun l' l h' => ?_))
    exact h _ _ (.cons ⟨rfl, rfl⟩ h')

/-- `sumFrom` gives the sums of `sumK`, together with the numbers that have been added to them. -/
theorem sumFrom_eq (b t : ℕ) {l' : List (List (List MarkedNat × List MarkedNat) × ℕ × List ℤ)}
    {l : List (List (List ℕ × List ℕ) × List ℤ)} (hl : SameEntries l' l)
    {c' : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {c : ℕ → ℕ → ℕ → ℕ → Bool}
    (h : ∀ p n s t e f, c' (p + e) (n + f) (s + e) (t + f) e f = c p n s t) :
    ∀ p n s t' e f, sumFrom b t l' (p + e) (n + f) (s + e) (t' + f) e f c' =
      sumK b t l p n s t' c := by
  induction hl with
  | nil => exact h
  | @cons a a' l' l h1 _ ih =>
    intro p n s t' e f
    change convFrom a.2.1 (dropL b (at' ([], []) a.1 t).1) a.2.2 _ _ _ _ e f (fun p n s t' e f =>
        sumFrom b t l' p n s t' e f c') =
      conv (dropL b (logOf t a'.1).1) a'.2 p n s t' fun p n s t' => sumK b t l p n s t' c
    rw [h1.1, h1.2, (logOf_dropMarks t b a.1).1]
    exact convFrom_eq a.2.1 ih _ _ p n s t' e f

/-- Numbers added to the sums at the beginning stay in the results of `conv`. -/
theorem conv_add (a b : ℕ) : ∀ (us : List ℕ) (zs : List ℤ) (p n s t : ℕ)
    (c : ℕ → ℕ → ℕ → ℕ → Bool), conv us zs (p + a) (n + a) (s + b) (t + b) c =
      conv us zs p n s t fun p n s t => c (p + a) (n + a) (s + b) (t + b)
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _ => rfl
  | u :: us, .ofNat k :: zs, p, n, s, t, c => by
    change bindN (p + a + u * k) (fun p => bindN (s + b + k) fun s =>
        conv us zs p (n + a) s (t + b) c) = bindN (p + u * k) fun p => bindN (s + k) fun s =>
          conv us zs p n s t fun p n s t => c (p + a) (n + a) (s + b) (t + b)
    simp only [bindN_eq]
    rw [add_right_comm p, add_right_comm s, conv_add a b us]
  | u :: us, .negSucc k :: zs, p, n, s, t, c => by
    change bindN (k + 1) (fun k => bindN (n + a + u * k) fun n => bindN (t + b + k) fun t =>
        conv us zs (p + a) n (s + b) t c) = bindN (k + 1) fun k => bindN (n + u * k) fun n =>
          bindN (t + k) fun t => conv us zs p n s t fun p n s t => c (p + a) (n + a) (s + b) (t + b)
    simp only [bindN_eq]
    rw [add_right_comm n, add_right_comm t, conv_add a b us]

/-- Numbers added to the sums at the beginning stay in the results of `sumK`. -/
theorem sumK_add (a b₀ b t : ℕ) : ∀ (r : List (List (List ℕ × List ℕ) × List ℤ)) (p n s t' : ℕ)
    (c : ℕ → ℕ → ℕ → ℕ → Bool), sumK b t r (p + a) (n + a) (s + b₀) (t' + b₀) c =
      sumK b t r p n s t' fun p n s t' => c (p + a) (n + a) (s + b₀) (t' + b₀)
  | [], _, _, _, _, _ => rfl
  | e :: r, p, n, s, t', c => by
    change conv (dropL b (logOf t e.1).1) e.2 (p + a) (n + a) (s + b₀) (t' + b₀)
        (fun p n s t' => sumK b t r p n s t' c) =
      conv (dropL b (logOf t e.1).1) e.2 p n s t' fun p n s t' => sumK b t r p n s t'
        fun p n s t' => c (p + a) (n + a) (s + b₀) (t' + b₀)
    rw [conv_add a b₀]
    simp only [sumK_add a b₀ b t r]

/-- The last test depends only on the difference of the two numbers. -/
theorem test_add (w κ n e p q a : ℕ) : test w κ n e (p + a) (q + a) = test w κ n e p q := by
  have h (E : ℕ) : Nat.sub (Nat.add (p + a) E) (q + a) = Nat.sub (Nat.add p E) q := by
    simp only [Nat.add_eq, Nat.sub_eq]; omega
  have h' (E : ℕ) : Nat.ble (q + a) (Nat.add (p + a) E) = Nat.ble q (Nat.add p E) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq, Nat.add_eq, Nat.add_eq]; omega
  simp only [test, h, h']

/-- The test of one coefficient does not depend on the starting number. -/
theorem compFrom_eq (P : Par) (z : ℕ) (hs gs ls : List ℤ)
    (V : List (List MarkedNat × List MarkedNat))
    {l' : List (List (List MarkedNat × List MarkedNat) × ℕ × List ℤ)}
    {r : List (List (List ℕ × List ℕ) × List ℤ)} (h : SameEntries l' r) (κ e t b : ℕ) :
    compFrom P z hs gs ls V l' κ e t b = comp P hs gs ls (dropMarks V) r κ e t b := by
  have h1 (us : List ℕ) (zs : List ℤ) (c : ℕ → ℕ → ℕ → ℕ → Bool) : conv us zs z z z z c =
      conv us zs 0 0 0 0 fun p n s t => c (p + z) (n + z) (s + z) (t + z) := by
    simpa using conv_add z z us zs 0 0 0 0 c
  have h2 (c : ℕ → ℕ → ℕ → ℕ → Bool) : sumK b t r z z z z c =
      sumK b t r 0 0 0 0 fun p n s t => c (p + z) (n + z) (s + z) (t + z) := by
    simpa using sumK_add z z b t r 0 0 0 0 c
  have h3 (c : ℕ → ℕ → ℕ → ℕ → Bool) : (sumFrom b t l' z z z z 0 0 fun p n s t x y =>
      bindN (Nat.sub p x) fun p => bindN (Nat.sub n y) fun n => bindN (Nat.sub s x) fun s =>
        bindN (Nat.sub t y) fun t => c p n s t) = sumK b t r z z z z c := by
    refine sumFrom_eq b t h (fun p n s t e f => ?_) z z z z 0 0
    simp only [bindN_eq, Nat.sub_eq, Nat.add_sub_cancel]
  unfold compFrom comp
  simp only [h3, convFrom_zero, logOf_dropMarks]
  simp only [h1, h2, conv_add, bindN_eq]
  refine congrArg _ (funext fun p₁ => funext fun n₁ => funext fun s₁ => funext fun t₁ => ?_)
  refine congrArg _ (funext fun p₂ => funext fun n₂ => funext fun s₂ => funext fun t₂ => ?_)
  refine congrArg _ (funext fun p₃ => funext fun n₃ => funext fun s₃ => funext fun t₃ => ?_)
  refine congrArg _ (funext fun p₄ => funext fun n₄ => funext fun s₄ => funext fun t₄ => ?_)
  refine Eq.trans ?_ (test_add _ _ _ _ _ _
    (z + P.lowS * z + (z + P.low * z) + (P.bp + P.bn) * (z + P.low * z)))
  congr 1 <;> simp only [Nat.add_eq, Nat.mul_eq] <;> ring

/-- The test of all coefficients of one function does not depend on the starting number. -/
theorem compsFrom_eq (P : Par) (z : ℕ) (hs gs : List ℤ) (u : MarkedFn)
    {l' : List (List (List MarkedNat × List MarkedNat) × ℕ × List ℤ)}
    {r : List (List (List ℕ × List ℕ) × List ℤ)}
    (h : SameEntries l' r) : compsFrom P z hs gs u l' = comps P hs gs (dropMarksFn u) r := by
  unfold compsFrom comps
  simp only [compFrom_eq P z _ _ _ _ h]
  rfl

/-- The test of a column does not depend on the starting number. -/
theorem columnFrom_eq (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ)
    (U : ITree MarkedFn) (j : ℕ) (c : Col) :
    columnFrom P T D s s' Y U j c = column P T D s s' Y (U.map dropMarksFn) j c := by
  unfold columnFrom column
  rw [ITree.get_map]
  simp only [entsFrom_eq U Y _ _ _ _ fun l' l h => congrFun (compsFrom_eq P _ _ _ _ h) 0]
  rfl

/-- The test of consecutive columns does not depend on the starting numbers. -/
theorem columnsFrom_eq (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ)
    (U : ITree MarkedFn)
    (S : List Col) : columnsFrom P T D s s' Y U S = columns P T D s s' Y (U.map dropMarksFn) S := by
  unfold columnsFrom columns
  simp only [columnFrom_eq]

/-! ### The polynomials -/

/-- A mask for a number with `32` more digits at the lower end which keeps these digits. -/
theorem land_marked (y c r : ℕ) (h : r < 2 ^ 32) : Nat.land (4294967296 * y + r)
    (Nat.add (Nat.mul 4294967296 c) 4294967295) = 4294967296 * Nat.land y c + r := by
  change (2 ^ 32 * y + r) &&& (2 ^ 32 * c + (2 ^ 32 - 1)) = 2 ^ 32 * (y &&& c) + r
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul_add _ h,
    Nat.testBit_two_pow_mul_add _ (by norm_num), Nat.testBit_and]
  split_ifs with h1
  · rw [Nat.testBit_two_pow_sub_one]; simp [h1]
  · rfl

/-- A shift and a mask for a number with `32` more digits which remove these digits. -/
theorem land_shiftRight_marked (y c r s : ℕ) (h : r < 2 ^ 32) :
    Nat.land (Nat.shiftRight (4294967296 * y + r) s)
      (Nat.mul 4294967296 c) = 4294967296 * Nat.land (Nat.shiftRight y s) c := by
  change ((2 ^ 32 * y + r) >>> s) &&& (2 ^ 32 * c) = 2 ^ 32 * ((y >>> s) &&& c)
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_mul_add _ h,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h1 : 32 ≤ i
  · rw [ite_eq_right (by omega), show s + i - 32 = s + (i - 32) by omega]
    simp [h1]
  · simp [h1]

/-- The `32` lower digits stay as they are when the digits of a polynomial are spread. -/
theorem spreadMarked_eq (r : ℕ) (h : r < 2 ^ 32) : ∀ (l : List (ℕ × ℕ × ℕ)) (x : ℕ) (f : ℕ → Bool),
    spreadMarked l (4294967296 * x + r) f = withSpread l x fun x => f (4294967296 * x + r)
  | [], _, _ => rfl
  | c :: l, x, f => by
    change bindN (Nat.add (Nat.land (4294967296 * x + r) (Nat.add (Nat.mul 4294967296 c.1)
      4294967295)) (Nat.shiftLeft (Nat.land (Nat.shiftRight (4294967296 * x + r) c.2.1)
        (Nat.mul 4294967296 c.1)) c.2.2)) (fun x => spreadMarked l x f) =
      bindN (Nat.add (Nat.land x c.1) (Nat.shiftLeft (Nat.land (Nat.shiftRight x c.2.1) c.1) c.2.2))
        fun x => withSpread l x fun x => f (4294967296 * x + r)
    rw [land_marked _ _ _ h, land_shiftRight_marked _ _ _ _ h, bindN_eq, bindN_eq,
      ← spreadMarked_eq r h l]
    refine congrArg (spreadMarked l · f) ?_
    simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.add_eq]
    ring

/-- `polyMarked` gives the polynomial of `withPoly`. -/
theorem polyMarked_eq (r : ℕ) (h : r < 2 ^ 32) : ∀ (ps : List Piece) (s x : ℕ) (f : ℕ → ℕ → Bool),
    polyMarked ps r (s + r) x f = withPoly ps s x f
  | [], s, x, f => by
    change bindN (s + r - r) (fun s => f s x) = f s x
    rw [bindN_eq, Nat.add_sub_cancel]
  | p :: ps, s, x, f => by
    change bindN (4294967296 * Nat.mod x p.m + r) (fun y => spreadMarked p.l y fun y =>
        bindN (s + r + Nat.shiftLeft (Nat.shiftRight y 32) p.p) fun s =>
          bindN (Nat.shiftRight x p.b) fun x => polyMarked ps r s x f) =
      bindN (Nat.mod x p.m) fun y => withSpread p.l y fun y => bindN (s + Nat.shiftLeft y p.p)
        fun s => bindN (Nat.shiftRight x p.b) fun x => withPoly ps s x f
    rw [bindN_eq, bindN_eq, spreadMarked_eq r h]
    refine congrArg _ (funext fun y => ?_)
    have h1 : Nat.shiftRight (4294967296 * y + r) 32 = y := by
      change (4294967296 * y + r) >>> 32 = y
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [h1, bindN_eq, bindN_eq, bindN_eq, bindN_eq, add_right_comm, polyMarked_eq r h ps]

/-- A remainder modulo `1000000007` has at most `32` binary digits. -/
theorem mod_lt_two_pow (x : ℕ) : Nat.mod x 1000000007 < 2 ^ 32 :=
  (Nat.mod_lt x (by norm_num)).trans (by norm_num)

/-- `polysMarked` gives the polynomials of `withPolys`. -/
theorem polysMarked_eq (ps : List Piece) : ∀ (o x : ℕ) (f : List ℕ → ℕ → Bool),
    polysMarked ps o x f = withPolys ps o x f
  | 0, _, _ => rfl
  | o + 1, x, f => by
    change bindN (Nat.mod x 1000000007) (fun r => polyMarked ps r r x fun u x =>
      polysMarked ps o x fun l x =>
        f (u :: l) x) = withPoly ps 0 x fun u x => withPolys ps o x fun l x => f (u :: l) x
    simp only [bindN_eq, polysMarked_eq ps o]
    simpa using polyMarked_eq _ (mod_lt_two_pow x) ps 0 x _

/-- `logsMarked` gives the polynomials of `withLogs`. -/
theorem logsMarked_eq (ps : List Piece) (o : ℕ) : ∀ (T x : ℕ) (f : List (List ℕ) → Bool),
    logsMarked ps o T x f = withLogs ps o T x f
  | 0, _, _ => rfl
  | T + 1, x, f => by
    change polysMarked ps o x (fun l x => logsMarked ps o T x fun L => f (l :: L)) =
      withPolys ps o x fun l x => withLogs ps o T x fun L => f (l :: L)
    simp only [polysMarked_eq, logsMarked_eq ps o T]

/-- `wideMarked` gives the polynomials of `withWide`. -/
theorem wideMarked_eq (ps : List Piece) (T : ℕ) : ∀ (U : ITree (Fn ℕ))
    (f : ITree (Fn (List (List ℕ))) → Bool), wideMarked ps T U f = withWide ps T U f
  | .leaf r, _ => logsMarked_eq ps r.o T r.u _
  | .node m l r, f => by
    change wideMarked ps T l (fun a => wideMarked ps T r fun b => f (.node m a b)) =
      withWide ps T l fun a => withWide ps T r fun b => f (.node m a b)
    simp only [wideMarked_eq ps T l, wideMarked_eq ps T r]

/-- `masksMarked` multiplies all masks by `2 ^ 32`. -/
theorem masksMarked_eq : ∀ (ms : List ℕ) (c : List ℕ → Bool),
    masksMarked ms c = c (ms.map (4294967296 * ·))
  | [], _ => rfl
  | m :: ms, c => by
    change bindN (4294967296 * m) (fun m => masksMarked ms fun ms => c (m :: ms)) = _
    rw [bindN_eq, masksMarked_eq ms]
    rfl

/-- The steps of `slopeK` do not change the `32` lower digits. -/
theorem slopeK_marked (u r : ℕ) (h : r < 2 ^ 32) : ∀ (ms : List ℕ) (a : ℕ) (c : ℕ → Bool), u ≤ a →
    slopeK (4294967296 * u + r) (ms.map (4294967296 * ·)) (4294967296 * a + r) c =
      slopeK u ms a fun a => c (4294967296 * a + r)
  | [], _, _, _ => rfl
  | m :: ms, a, c, ha => by
    change bindN (2 * (4294967296 * a + r) + Nat.land (4294967296 * u + r) (4294967296 * m) -
        (4294967296 * u + r)) (fun a => slopeK (4294967296 * u + r) (ms.map (4294967296 * ·)) a c) =
      bindN (2 * a + Nat.land u m - u) fun a => slopeK u ms a fun a => c (4294967296 * a + r)
    have h1 : Nat.land (4294967296 * u + r) (4294967296 * m) = 4294967296 * Nat.land u m :=
      land_shiftRight_marked u m r 0 h
    rw [bindN_eq, bindN_eq, ← slopeK_marked u r h ms _ c (by omega), h1]
    congr 1
    omega

/-- `slopesMarked` gives the derivatives of `slopesK`, and the marks can be dropped. -/
theorem slopesMarked_eq (ms : List ℕ) (lim : ℕ) : ∀ (us : List ℕ)
    (c' : List MarkedNat → List MarkedNat → Bool)
    (c : List ℕ → Bool), (∀ l l', l.map Prod.fst = us → c' l l' = c (l'.map Prod.fst)) →
      slopesMarked (ms.map (4294967296 * ·)) lim us c' = slopesK ms lim us c
  | [], _, _, h => h [] [] rfl
  | u :: us, c', c, h => by
    change and _ (bindN (Nat.mod u 1000000007) fun r => bindN (4294967296 * u + r) fun v =>
      slopeK v _ v fun a => bindN (Nat.shiftRight a 32) fun s =>
        slopesMarked (ms.map (4294967296 * ·)) lim us fun l l' => c' ((u, r) :: l) ((s, r) :: l')) =
      and _ (slopeK u ms u fun s => slopesK ms lim us fun l => c (s :: l))
    rw [bindN_eq, bindN_eq, slopeK_marked u _ (mod_lt_two_pow u) ms u _ le_rfl]
    refine congrArg _ (congrArg _ (funext fun a => ?_))
    have h1 : Nat.shiftRight (4294967296 * a + Nat.mod u 1000000007) 32 = a := by
      have := mod_lt_two_pow u
      change (4294967296 * a + Nat.mod u 1000000007) >>> 32 = a
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [bindN_eq, h1]
    refine slopesMarked_eq ms lim us _ _ fun l l' hl => ?_
    exact h _ _ (by rw [List.map_cons, hl])

/-- `slopeLogsMarked` gives the values of `logsK`, with marks. -/
theorem slopeLogsMarked_eq (ms : List ℕ) (lim : ℕ) : ∀ (L : List (List ℕ))
    (c : List (List ℕ × List ℕ) → Bool),
    slopeLogsMarked (ms.map (4294967296 * ·)) lim L (fun V => c (dropMarks V)) = logsK ms lim L c
  | [], _ => rfl
  | us :: L, c => by
    change slopesMarked _ lim us (fun l l' =>
        slopeLogsMarked _ lim L fun V => c (dropMarks ((l, l') :: V))) =
      slopesK ms lim us fun ss => logsK ms lim L fun V => c ((us, ss) :: V)
    refine slopesMarked_eq ms lim us _ _ fun l l' hl => ?_
    rw [← slopeLogsMarked_eq ms lim L]
    simp only [dropMarks, List.map_cons, hl]

/-- `treeMarked` gives the values of `treeK`, with marks. -/
theorem treeMarked_eq (ms : List ℕ) (lim : ℕ) : ∀ (W : ITree (Fn (List (List ℕ))))
    (c : ITree Vals → Bool),
    treeMarked (ms.map (4294967296 * ·)) lim W (fun U => c (U.map dropMarksFn)) = treeK ms lim W c
  | .leaf r, c => slopeLogsMarked_eq ms lim r.u fun V => c (.leaf ⟨r.a, r.q, r.k, r.o, V⟩)
  | .node m l r, c => by
    change treeMarked _ lim l (fun a => treeMarked _ lim r fun b =>
        c (.node m (a.map dropMarksFn) (b.map dropMarksFn))) =
      treeK ms lim l fun a => treeK ms lim r fun b => c (.node m a b)
    rw [← treeMarked_eq ms lim l]
    refine congrArg _ (funext fun a => ?_)
    exact treeMarked_eq ms lim r fun b => c (.node m (a.map dropMarksFn) b)

/-! ### The whole test -/

/-- The test of `RowLegCore` for some consecutive columns, the first with the number `j₀`. -/
def legColumns (S : List Col) (L : LegData) (bp bn : ℕ) (T : Kind) (g : ℕ → ℕ) (j₀ : ℕ) : Bool :=
  bindN bp fun bp => bindN bn fun bn =>
  withPieces L.w L.σ 0 0 fun ps low => withMasks L.w L.M L.T fun ms =>
  bindN (digSum L.w (fun _ => Nat.pred (Nat.pow 2 L.v)) L.M) fun lim =>
  and (Nat.beq (Nat.land low lim) low) (slopeK low ms low fun lowS =>
  withFun g (Nat.succ L.D) 0 fun Y => withWide ps L.es.length L.U fun W => treeK ms lim W fun U =>
    columns ⟨L.w, L.n, L.h, bp, bn, low, lowS, L.es⟩ T L.D L.s L.s' Y U S j₀)

/-- **Both tests have the same value.** -/
theorem legPart_eq : legPart = legColumns := by
  funext S L bp bn T g j₀
  have h (P : Par) (T : Kind) (Y : List ℕ) (ms : List ℕ) (lim : ℕ)
      (W : ITree (Fn (List (List ℕ)))) :
      treeMarked (ms.map (4294967296 * ·)) lim W
          (fun U => columns P T L.D L.s L.s' Y (U.map dropMarksFn) S j₀) =
        treeK ms lim W fun U => columns P T L.D L.s L.s' Y U S j₀ :=
    treeMarked_eq ms lim W fun U => columns P T L.D L.s L.s' Y U S j₀
  unfold legPart legColumns
  simp only [wideMarked_eq, masksMarked_eq, columnsFrom_eq, h]

end

end QED.FourLoop.GroupV.Rows
