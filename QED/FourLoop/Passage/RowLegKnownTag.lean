/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegLowTag
public import QED.FourLoop.Passage.RowLegKnown
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The test of the first coefficients for large systems

`Block.knownTest` compares the first coefficients of the row on the last leg with multiples of the
equations. It computes with integers in two bases. If most polynomials begin with several zeros,
very many of these integers agree in their lowest `64` bits, and the kernel is slow (see
`RowLegTag`). Here the same test is written with pairs `p`, `n` of natural numbers instead of the
integers `p - n`, and every number is computed with an addend, which is subtracted where the number
is used. The sums of products use `convT`.

The addends depend on the column and on the power of the logarithm. No proof uses that they are
different: if two of them agree, only the running time grows.

* `Block.knownTestT_eq`: the new test is equal to the old one, for all arguments;
* `knownTest_of_tag`: the old test is true if the new one is.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)

noncomputable section

/-! ### Digits and values -/

/-- `withBal` for the pair `p`, `n`. The numbers of the step with the number `i` have the addend
`τ + i`. The digit is `r - H` with the remainder `r` of `p + H - n`; the borrowed `1` goes to the
second number of the quotient. -/
def withBalT (τ B H : ℕ) (k : ℕ) : ℕ → ℕ → (List ℤ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → (List ℤ → Bool) → Bool) (fun _ _ c => c [])
    (fun i ih p n c =>
      bindT (Nat.add τ i) (Nat.add p H) fun p =>
      bindT (Nat.add τ i) (Nat.mod p B) fun r => bindT (Nat.add τ i) (Nat.mod n B) fun s =>
      bindT (Nat.add τ i) (Nat.div p B) fun p => bindT (Nat.add τ i) (Nat.div n B) fun n =>
        Bool.rec
          (bindDT (Nat.add τ i) (Nat.sub (Nat.add r B) s) H fun d =>
            ih p (Nat.succ n) fun l => c (d :: l))
          (bindDT (Nat.add τ i) (Nat.sub r s) H fun d => ih p n fun l => c (d :: l))
          (Nat.ble s r)) k

/-- The digit and the quotient of one step. -/
theorem bal_step {B H r s : ℕ} {z q : ℤ} (hB : 0 < B)
    (hr : (r : ℤ) + B * q = z + H) (h : r < B) (hs : s = r) :
    Int.sub (Int.emod (Int.add z H) B) H = Int.subNatNat s H ∧
      Int.ediv (Int.sub z (Int.subNatNat s H)) B = q := by
  subst hs
  have h1 : (z + H) % (B : ℤ) = s := by
    rw [← hr, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg s) (by exact_mod_cast h)
  rw [Int.subNatNat_eq_coe]
  refine ⟨congrArg (· - (H : ℤ)) h1, ?_⟩
  change (z - (s - H)) / (B : ℤ) = q
  rw [show z - (s - H) = B * q by linarith]
  exact Int.mul_ediv_cancel_left q (by exact_mod_cast hB.ne')

theorem withBalT_eq (τ : ℕ) {B : ℕ} (H : ℕ) (hB : 0 < B) : ∀ (k p n : ℕ) (c : List ℤ → Bool),
    withBalT τ B H k p n c = withBal (Int.ofNat B) (Int.ofNat H) k ((p : ℤ) - n) c
  | 0, _, _, _ => rfl
  | k + 1, p, n, c => by
    have h1 : withBalT τ B H (k + 1) p n c =
        bindT (Nat.add τ k) (Nat.add p H) fun p =>
        bindT (Nat.add τ k) (Nat.mod p B) fun r => bindT (Nat.add τ k) (Nat.mod n B) fun s =>
        bindT (Nat.add τ k) (Nat.div p B) fun p => bindT (Nat.add τ k) (Nat.div n B) fun n =>
          Bool.rec
            (bindDT (Nat.add τ k) (Nat.sub (Nat.add r B) s) H fun d =>
              withBalT τ B H k p (Nat.succ n) fun l => c (d :: l))
            (bindDT (Nat.add τ k) (Nat.sub r s) H fun d =>
              withBalT τ B H k p n fun l => c (d :: l))
            (Nat.ble s r) := rfl
    have h2 (z : ℤ) : withBal (Int.ofNat B) (Int.ofNat H) (k + 1) z c =
        bindZ (Int.sub (Int.emod (Int.add z H) B) H) fun d =>
          bindZ (Int.ediv (Int.sub z d) B) fun z =>
            withBal (Int.ofNat B) (Int.ofNat H) k z fun l => c (d :: l) := rfl
    have h3 : ((p + H : ℕ) : ℤ) = ((p + H) % B : ℕ) + (B : ℤ) * ((p + H) / B : ℕ) := by
      exact_mod_cast (Nat.mod_add_div (p + H) B).symm
    have h4 : (n : ℤ) = (n % B : ℕ) + (B : ℤ) * (n / B : ℕ) := by
      exact_mod_cast (Nat.mod_add_div n B).symm
    have h5 : (p + H) % B < B := Nat.mod_lt _ hB
    have h6 : n % B < B := Nat.mod_lt _ hB
    rw [Nat.cast_add] at h3
    rw [h1, h2]
    simp only [bindT_eq, bindDT_eq, bindZ_eq]
    change Bool.rec (motive := fun _ => Bool) (withBalT τ B H k ((p + H) / B) (n / B + 1) fun l =>
        c (Int.subNatNat ((p + H) % B + B - n % B) H :: l))
      (withBalT τ B H k ((p + H) / B) (n / B) fun l =>
        c (Int.subNatNat ((p + H) % B - n % B) H :: l)) (Nat.ble (n % B) ((p + H) % B)) = _
    rcases Nat.lt_or_ge ((p + H) % B) (n % B) with h | h
    · rw [Bool.eq_false_iff.2 fun e => absurd (Nat.le_of_ble_eq_true e) (Nat.not_le.2 h)]
      obtain ⟨a, b⟩ := bal_step (H := H) (r := (p + H) % B + B - n % B)
        (q := ((p + H) / B : ℕ) - ((n / B + 1 : ℕ) : ℤ)) (z := (p : ℤ) - n) hB
        (by rw [Nat.cast_sub (by omega)]; push_cast at h3 h4 ⊢; linarith) (by omega) rfl
      rw [a, b]
      exact withBalT_eq τ H hB k _ _ _
    · rw [Nat.ble_eq_true_of_le h]
      obtain ⟨a, b⟩ := bal_step (H := H) (r := (p + H) % B - n % B)
        (q := ((p + H) / B : ℕ) - ((n / B : ℕ) : ℤ)) (z := (p : ℤ) - n) hB
        (by rw [Nat.cast_sub h]; push_cast at h3 h4 ⊢; linarith) (by omega) rfl
      rw [a, b]
      exact withBalT_eq τ H hB k _ _ _

/-- `sumL` for pairs. The numbers of the function with the number `i` have the addend `τ + i`. -/
def sumLT (τ B V t : ℕ) (r : List (List (List ℤ) × ℤ)) :
    ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (fun _ p n c => c p n)
    (fun e _ ih i p n c => hornT (Nat.add τ i) B V (at' [] e.1 t) 0 fun h h' =>
      Int.rec (motive := fun _ => Bool)
        (fun k => bindT (Nat.add τ i) (Nat.add p (Nat.mul h k)) fun p =>
          bindT (Nat.add τ i) (Nat.add n (Nat.mul h' k)) fun n => ih (Nat.succ i) p n c)
        (fun k => bindT (Nat.add τ i) (Nat.add p (Nat.mul h' (Nat.succ k))) fun p =>
          bindT (Nat.add τ i) (Nat.add n (Nat.mul h (Nat.succ k))) fun n =>
            ih (Nat.succ i) p n c) e.2) r

theorem sumLT_eq (τ B V t : ℕ) (c : ℤ → Bool) : ∀ (r : List (List (List ℤ) × ℤ)) (i p n : ℕ),
    sumLT τ B V t r i p n (fun p n => c ((p : ℤ) - n)) =
      sumL (Int.ofNat B) V t r ((p : ℤ) - n) c
  | [], _, _, _ => rfl
  | e :: r, i, p, n => by
    have h1 (d : ℕ → ℕ → Bool) : sumLT τ B V t (e :: r) i p n d =
        hornT (Nat.add τ i) B V (at' [] e.1 t) 0 fun h h' => Int.rec (motive := fun _ => Bool)
          (fun k => bindT (Nat.add τ i) (Nat.add p (Nat.mul h k)) fun p =>
            bindT (Nat.add τ i) (Nat.add n (Nat.mul h' k)) fun n =>
              sumLT τ B V t r (Nat.succ i) p n d)
          (fun k => bindT (Nat.add τ i) (Nat.add p (Nat.mul h' (Nat.succ k))) fun p =>
            bindT (Nat.add τ i) (Nat.add n (Nat.mul h (Nat.succ k))) fun n =>
              sumLT τ B V t r (Nat.succ i) p n d) e.2 := rfl
    have h2 (z : ℤ) : sumL (Int.ofNat B) V t (e :: r) z c =
        hornK (Int.ofNat B) V (at' [] e.1 t) fun h =>
          bindZ (Int.add z (Int.mul h e.2)) fun z => sumL (Int.ofNat B) V t r z c := rfl
    rw [h1, h2, ← hornT_eq (Nat.add τ i) B V _ 0]
    refine congrArg (hornT _ B V _ 0) (funext fun h => funext fun h' => ?_)
    rw [bindZ_eq]
    rcases e with ⟨u, k | k⟩
    · simp only [bindT_eq, sumLT_eq τ B V t c r]
      refine congrArg (fun z => sumL _ V t r z c) ?_
      change ((p + h * k : ℕ) : ℤ) - (n + h' * k : ℕ) = p - n + (h - h') * (k : ℤ)
      push_cast; ring
    · simp only [bindT_eq, sumLT_eq τ B V t c r]
      refine congrArg (fun z => sumL _ V t r z c) ?_
      change ((p + h' * (k + 1) : ℕ) : ℤ) - (n + h * (k + 1) : ℕ) =
        p - n + (h - h') * Int.negSucc k
      rw [Int.negSucc_eq]; push_cast; ring

/-! ### The columns -/

/-- `labK`, where the values of the entries have the addend `τ`. -/
def labKT (τ : ℕ) (U : ITree LabFn) (Y : List ℕ) (d b : ℕ) (es : List (ℕ × List (List ℤ))) :
    (List (List (List ℤ) × ℤ) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (List (List ℤ) × ℤ) → Bool) → Bool) (fun c => c [])
    (fun e _ ih c => LabFn.rec (fun _ _ q u => List.rec (motive := fun _ => Bool) (ih c)
      (fun _ _ _ => and (Nat.ble (Nat.add q b) d) (evT τ (at' [] e.2 0)
        (dropL (Nat.sub d (Nat.add q b)) Y) τ τ fun z => ih fun r => c ((u, z) :: r))) u)
          (U.get e.1)) es

theorem labKT_eq (τ : ℕ) (U : ITree LabFn) (Y : List ℕ) (d b : ℕ)
    (es : List (ℕ × List (List ℤ))) : labKT τ U Y d b es = labK U Y d b es := by
  have h (l : List ℤ) (L : List ℕ) (c : ℤ → Bool) : evT τ l L τ τ c = evK l L 0 0 c := by
    simpa only [Nat.zero_add] using evT_eq τ c l L 0 0
  unfold labKT labK
  simp only [h]

/-- `mixComp` for pairs, with the addend `τ`. -/
def mixCompT (τ B m low B' m' V f b t : ℕ) (us : List ℕ) (E l : List ℤ)
    (r : List (List (List ℤ) × ℤ)) : Bool :=
  convT us E 0 0 0 0 fun p n s s' =>
    bindT τ (Nat.add p (Nat.mul low s')) fun p => bindT τ (Nat.add n (Nat.mul low s)) fun n =>
      withBalT τ B (Nat.div B 2) (Nat.sub l.length b) p n fun ds =>
        and (Nat.ble l.length (Nat.add ds.length b)) (and
          (hornT τ B m ds 0 fun h h' =>
            eqModT τ (Nat.pow B ds.length) (Nat.add p h') (Nat.add n h))
          (sumLT τ B' V t r 0 0 0 fun y y' => hornT τ B' m' l 0 fun h h' =>
            hornT τ B' m ds 0 fun d d' => bindN (Nat.mul f (Nat.pow B' b)) fun f =>
              eqModT τ (Nat.pow B' l.length) (Nat.add (Nat.add (Nat.mul f d) y') h')
                (Nat.add (Nat.add (Nat.mul f d') y) h)))

theorem dvdPow_eqModT (τ : ℕ) {B k a b : ℕ} {z : ℤ} (hz : z = (a : ℤ) - b) :
    dvdPow B k z = eqModT τ (Nat.pow B k) a b := by
  unfold dvdPow
  rw [bindZ_eq]
  exact eqModT_eq τ hz

theorem mixCompT_eq (τ : ℕ) {B : ℕ} (hB : 0 < B) (m low B' m' V f b t : ℕ) (us : List ℕ)
    (E l : List ℤ) (r : List (List (List ℤ) × ℤ)) :
    mixCompT τ B m low B' m' V f b t us E l r = mixComp B m low B' m' V f b t us E l r := by
  unfold mixCompT mixComp
  simp only [convT_eq, bindT_eq, withBalT_eq τ _ hB]
  refine congrArg (conv us E 0 0 0 0) ?_
  funext p n s s'
  rw [bindZ_eq]
  refine congrArg (withBal _ _ _ _) (funext fun ds => ?_)
  refine congrArg₂ (fun x y => and _ (and x y)) ?_ ?_
  · rw [← hornT_eq τ B m ds 0]
    refine congrArg (hornT τ B m ds 0) (funext fun h => funext fun h' => ?_)
    refine (dvdPow_eqModT τ ?_).symm
    change ((p + low * s' : ℕ) : ℤ) - (n + low * s : ℕ) - (h - h') =
      ((p + low * s' + h' : ℕ) : ℤ) - (n + low * s + h : ℕ)
    push_cast; ring
  · have e : (0 : ℤ) = ((0 : ℕ) : ℤ) - (0 : ℕ) := rfl
    conv_rhs => rw [e]
    rw [← sumLT_eq τ B' V t _ r 0 0 0]
    refine congrArg (sumLT τ B' V t r 0 0 0) (funext fun y => funext fun y' => ?_)
    rw [← hornT_eq τ B' m' l 0]
    refine congrArg (hornT τ B' m' l 0) (funext fun h => funext fun h' => ?_)
    rw [← hornT_eq τ B' m ds 0]
    refine congrArg (hornT τ B' m ds 0) (funext fun d => funext fun d' => ?_)
    rw [bindN_eq]
    refine (dvdPow_eqModT τ ?_).symm
    change ((f * B' ^ b : ℕ) : ℤ) * (d - d') - (y - y') - (h - h') =
      ((f * B' ^ b * d + y' + h' : ℕ) : ℤ) - (f * B' ^ b * d' + y + h : ℕ)
    push_cast; ring

/-- `mixCol`, where the entries of the column `j` have the addend `j + 1` and the component for the
power `t` of the logarithm has the addend `4096 * j + 128 * t + 1`. -/
def mixColT (B m low D B' m' T : ℕ) (Y Y' : List ℕ) (f : ℕ → ℕ) (U : ITree Vals) (F : LabData)
    (tgt : ℕ → ℕ → List ℤ) (j : ℕ) (c : Col) : Bool :=
  Fn.rec (fun a q _ _ V => bindN (F.b.get j) fun b => and (Nat.ble (Nat.add D b) F.D)
    (bindN (Nat.mul F.den (f b)) fun f =>
      evsT (Nat.succ j) (dropL (Nat.sub (Nat.add D a) q) Y) c.e fun E =>
      labKT (Nat.succ j) F.U Y' (Nat.add F.D a) b c.ent fun r => allBelow (fun t =>
        mixCompT (Nat.succ (Nat.add (Nat.mul j 4096) (Nat.mul t 128))) B m low B' m' F.V f b t
          (logOf t V).1 E (tgt j t) r) T)) (U.get j)

theorem mixColT_eq {B : ℕ} (hB : 0 < B) (m low D B' m' T : ℕ) (Y Y' : List ℕ) (f : ℕ → ℕ)
    (U : ITree Vals) (F : LabData) (tgt : ℕ → ℕ → List ℤ) (j : ℕ) (c : Col) :
    mixColT B m low D B' m' T Y Y' f U F tgt j c = mixCol B m low D B' m' T Y Y' f U F tgt j c := by
  unfold mixColT mixCol
  simp only [evsT_eq, labKT_eq, mixCompT_eq _ hB, bindN_eq]

/-- The tests of all columns. -/
def mixColsT (B m low D B' m' T : ℕ) (Y Y' : List ℕ) (f : ℕ → ℕ) (U : ITree Vals) (F : LabData)
    (tgt : ℕ → ℕ → List ℤ) (S : List Col) : ℕ → Bool :=
  List.rec (fun _ => true) (fun c _ ih j =>
    and (mixColT B m low D B' m' T Y Y' f U F tgt j c) (ih (Nat.succ j))) S

theorem mixColsT_eq {B : ℕ} (hB : 0 < B) (m low D B' m' T : ℕ) (Y Y' : List ℕ) (f : ℕ → ℕ)
    (U : ITree Vals) (F : LabData) (tgt : ℕ → ℕ → List ℤ) : ∀ (S : List Col) (j : ℕ),
    mixColsT B m low D B' m' T Y Y' f U F tgt S j = mixCols B m low D B' m' T Y Y' f U F tgt S j
  | [], _ => rfl
  | c :: S, j => congrArg₂ and (mixColT_eq hB m low D B' m' T Y Y' f U F tgt j c)
      (mixColsT_eq hB m low D B' m' T Y Y' f U F tgt S _)

/-! ### The tests -/

/-- `mixTest` with these parts. -/
def mixTestT (S : List Col) (L : LegData) (F : LabData) (m₁ m₂ y y' y₁ : ℕ) (g g' f : ℕ → ℕ)
    (tgt : ℕ → ℕ → List ℤ) (n : ℕ → ℕ → ℕ → ℕ → ℕ) (ls : List (ℕ × ℕ × ℕ)) : Bool :=
  bindN (Nat.mul (Nat.pow 2 L.v) (Nat.mul y m₁)) fun m => bindN (Nat.pow 2 L.w) fun B =>
  bindN (Nat.add (Nat.mul (Nat.mul F.den y₁) m) (Nat.mul F.V (Nat.mul y' (Nat.add m₁ m₂))))
    fun m' => bindN (Nat.pow 2 F.w) fun B' =>
  and (and (and (Nat.ble L.v L.w) (Nat.blt (Nat.mul 2 m) B)) (Nat.blt (Nat.mul 2 m') B'))
    (withPieces L.w L.σ 0 0 fun ps low =>
      bindN (digSum L.w (fun _ => Nat.pred (Nat.pow 2 L.v)) L.M) fun lim =>
      and (Nat.beq (Nat.land low lim) low) (withFun g (Nat.succ L.D) 0 fun Y =>
        withFun g' (Nat.succ F.D) 0 fun Y' => and (leadRows B' F.D L.es.length Y' S F n ls)
        (withWideT ps L.es.length L.U fun W => treeK [] lim W fun U =>
          mixColsT B m low L.D B' m' L.es.length Y Y' f U F tgt S 0)))

theorem mixTestT_eq (S : List Col) (L : LegData) (F : LabData) (m₁ m₂ y y' y₁ : ℕ) (g g' f : ℕ → ℕ)
    (tgt : ℕ → ℕ → List ℤ) (n : ℕ → ℕ → ℕ → ℕ → ℕ) (ls : List (ℕ × ℕ × ℕ)) :
    mixTestT S L F m₁ m₂ y y' y₁ g g' f tgt n ls = mixTest S L F m₁ m₂ y y' y₁ g g' f tgt n ls := by
  unfold mixTestT mixTest
  simp only [withWideT_eq, bindN_eq,
    mixColsT_eq (B := Nat.pow 2 L.w) (Nat.two_pow_pos L.w)]

/-- `Block.knownTest` with these parts. -/
def Block.knownTestT (B : Block) (F : LabData) (N : ℕ) (S : List Col) (m₁ m₂ : ℕ)
    (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ) (v : ℤ) (ks : List (ℕ × ℕ)) (vs : List ℤ)
    (ls : List (ℕ × ℕ × ℕ)) : Bool :=
  and (and (and (Nat.blt 0 F.den) (Nat.ble B.L.D F.D)) (and (labSupp N ls F.U)
    (B.knownB F ((j₀, m) :: ks))))
  (bindN (Nat.mul B.L.R (Nat.pow 2 B.L.w)) fun X => bindN (Nat.mul B.L.R (Nat.pow 2 F.w)) fun X' =>
    mixTestT S B.L F m₁ m₂ (Nat.pow (Nat.max B.L.R B.L.Q) B.L.D)
      (Nat.pow (Nat.max B.L.R B.L.Q) F.D) (Nat.pow (Nat.max B.L.R B.L.Q) (Nat.sub F.D B.L.D))
      (fun k => Nat.mul (Nat.pow X (Nat.sub B.L.D k)) (Nat.pow B.L.Q k))
      (fun k => Nat.mul (Nat.pow X' (Nat.sub F.D k)) (Nat.pow B.L.Q k)) (B.labFac F)
      (B.knownFirsts F dec j₀ m v ks vs) (fun p q a b => zeros B.s (Nat.add B.a b) a p q) ls)

theorem Block.knownTestT_eq (B : Block) (F : LabData) (N : ℕ) (S : List Col) (m₁ m₂ : ℕ)
    (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ) (v : ℤ) (ks : List (ℕ × ℕ)) (vs : List ℤ)
    (ls : List (ℕ × ℕ × ℕ)) :
    B.knownTestT F N S m₁ m₂ dec j₀ m v ks vs ls = B.knownTest F N S m₁ m₂ dec j₀ m v ks vs ls := by
  unfold knownTestT knownTest
  simp only [mixTestT_eq]

/-- **The test of the first coefficients** follows from the new test. -/
theorem knownTest_of_tag {B : Block} {F : LabData} {N m₁ m₂ j₀ m : ℕ} {cs : List ℕ}
    {dec : ℕ → ℕ → ℕ × ℕ} {v : ℤ} {ks : List (ℕ × ℕ)} {vs : List ℤ} {ls : List (ℕ × ℕ × ℕ)}
    (h : withColsT 1 cs (fun S => B.knownTestT F N S m₁ m₂ dec j₀ m v ks vs ls) = true) :
    withCols 1 cs (fun S => B.knownTest F N S m₁ m₂ dec j₀ m v ks vs ls) = true := by
  rw [withColsT_eq, withCols_eq] at h
  rw [withCols_eq]
  rwa [Block.knownTestT_eq] at h

end

end QED.FourLoop.Passage.Leg

