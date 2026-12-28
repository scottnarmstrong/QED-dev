/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceCheck
public import QED.FourLoop.SetFour.TraceColsRel

/-!
# Runs of the trace program with long polynomials

In `TraceKernel.run` the evaluation of a polynomial by `forceP` is nested as deep as the polynomial
is long. The kernel stops at about eight thousand terms. Here every term is one more unfolding, so
nothing is nested. The functions are the same as those of `TraceKernel`; only the evaluation in the
kernel is different.

* `forceP2`, `forceE2`, `seqC`, `mapQ2`: evaluation without nesting;
* `rmvG`, `rcloseG`, `letterG`, `propG`: the letters and the lines with a given evaluation;
* `run2`: the program for lists of steps with sites and lines without insertions only;
* `joined`: the sum of the values of lists; `checkRun2`: the comparison of a run with its lists;
* `run_of_run2`: **a run of `run2` is a run of `run`**; `checkRun2_eq`: **the comparison**.
-/

@[expose] public section

open Finset
open QED.FourLoop.TraceKernel (Pol El Dot Vec Tab Tabs Col Steps Read step force sum5 wt hasA openA
  mergeE wedgeA dotA tagA rgam parT two bl sdim bit digit smul cutG)

namespace QED.FourLoop.TraceModel

noncomputable section

/-! ### The program -/

/-- `f p`; the kernel computes the list `p` first. -/
def forceP2 {α : Type} (p : Pol) : (Pol → α) → α :=
  Pol.rec (motive := fun _ => (Pol → α) → α) (fun f => f .nil)
    (fun k c _ ih f => step (ih fun t => step (f (.cons k c t)))) p

/-- `f e`; the kernel computes `e` first. -/
def forceE2 {α : Type} (e : El) : (El → α) → α :=
  El.rec (motive := fun _ => (El → α) → α) (fun f => f .nil)
    (fun s p _ ih f => force s fun s => forceP2 p fun p => ih fun t => f (.cons s p t)) e

/-- `f c`; the kernel computes the list `c` first. Its states are values already. -/
def seqC {α : Type} (c : Col) : (Col → α) → α :=
  Col.rec (motive := fun _ => (Col → α) → α) (fun f => f .nil)
    (fun r a _ ih f => step (ih fun t => step (f (.cons r a t)))) c

/-- A map on all four. -/
def mapQ2 (h : ℕ → Col → Col) (s : TraceKernel.Quad) (f : TraceKernel.Quad → Bool) : Bool :=
  TraceKernel.Quad.rec (motive := fun _ => Bool) (fun s0 s1 s2 s3 =>
  seqC (h (nat_lit 2) s0) fun a0 => seqC (h (nat_lit 1) s1) fun a1 =>
  seqC (h (nat_lit 1) s2) fun a2 => seqC (h (nat_lit 0) s3) fun a3 => f (.mk a0 a1 a2 a3)) s

/-! ### Letters and lines

These are the functions `rmv`, `rclose`, `letter`, `prop` with an evaluation `F` of the states as
an argument. -/

section Letters

variable (F : (α : Type) → El → (El → α) → α)
  (ad : ℕ → ℕ → ℕ) (sc : ℕ → ℕ → ℕ → ((ℕ → ℕ) → Pol) → Pol) (dm : ℕ → ℕ → ℕ → ℕ)

/-- `TraceKernel.rmv` with the evaluation `F`. -/
def rmvG (g n : ℕ) (v : Vec) (a : El) : El := Vec.rec (motive := fun _ => El) (fun w d =>
  let co : (ℕ → ℕ → El) → El := fun f => sum5 ad fun i => force (wt w i)
    fun x => Bool.rec (motive := fun _ => El)
      (f i (Nat.add n (Nat.shiftRight x (nat_lit 1)))) .nil (Nat.beq x (nat_lit 0))
  let op : ℕ → ℕ → El := fun j o => F El (hasA j a) fun b => El.rec (motive :=
    fun _ => El) .nil
    (fun _ _ _ _ => co fun i n => openA sc g n j i o b) b
  mergeE ad (mergeE ad (co fun i n => wedgeA sc g n i a) (sum5 ad
    fun j => dotA ad sc g n j (d j) a))
    (mergeE ad (op (nat_lit 5) (nat_lit 7)) (op (nat_lit 6) (nat_lit 10)))) v

/-- `TraceKernel.rclose` with the evaluation `F`. -/
def rcloseG (basis : ℕ → Vec) (g q : ℕ) (a : El) : El :=
  force (Nat.add (nat_lit 7) (Nat.mul (nat_lit 3) q)) fun o =>
  force (Nat.add (nat_lit 5) q) fun j =>
  F El (tagA o (nat_lit 0) a) fun b =>
  mergeE ad (sum5 ad fun i => F El (tagA o (Nat.succ i) a) fun b => El.rec (motive :=
    fun _ => El) .nil
      (fun _ _ _ _ => rmvG F ad sc g (nat_lit 0) (basis i) b) b)
    (mergeE ad (F El (hasA (nat_lit 13) b) fun b => El.rec (motive :=
      fun _ => El) .nil (fun _ _ _ _ =>
        rgam ad sc g (Nat.sub (nat_lit 1) q) (El.rec (motive :=
          fun _ => El) .nil (fun c p _ ih => .cons (Nat.sub c (nat_lit 8192)) p ih) b)) b)
      (force (Nat.shiftRight parT (Nat.mul (nat_lit 128) (Nat.add j (nat_lit 1)))) fun pt =>
        El.rec (motive := fun _ => El) .nil (fun c p _ ih => Bool.rec (motive := fun _ => El)
          (force (Nat.sub (TraceKernel.grade c) (nat_lit 1)) fun m =>
            Bool.rec (motive := fun _ => El)
            (step ih) (force (Nat.sub c (two j)) fun s =>
              force (Nat.land (Nat.add (nat_lit 1) (Nat.shiftRight pt (bl c))) (nat_lit 1))
                fun n => .cons s (sdim dm n m p) ih) (Nat.ble m g))
          (step ih) (Nat.beq (bit c (nat_lit 13)) (nat_lit 1))) b))

/-- `TraceKernel.insertC` with the evaluation `F`. -/
def insertG {α : Type} (r : ℕ) (b : El) (t : Col) : (Col → α) → α :=
  Col.rec (motive := fun _ => (Col → α) → α) (fun f => f (.cons r b .nil))
    (fun s p t ih f => Bool.rec (motive := fun _ => α) (ih fun t => f (.cons s p t))
      (Bool.rec (motive := fun _ => α) (f (.cons r b (.cons s p t)))
        (F α (mergeE ad b p) fun p => f (.cons r p t)) (Nat.beq r s)) (Nat.ble r s)) t

/-- `TraceKernel.each` with the evaluation `F`. -/
def eachG (s : ℕ) (f : ℕ → El → El) (a : Col) : Col := Col.rec (motive := fun _ => Col → Col)
  (fun t => t)
  (fun r a _ ih t => force (digit r s) fun z => force (TraceKernel.pass r s z) fun r =>
    F Col (f z a) fun b =>
    El.rec (motive := fun _ => Col) (step (ih t)) (fun _ _ _ _ =>
      insertG F ad r b t fun t => step (ih t)) b) a .nil

/-- `TraceKernel.mapC` with the evaluation `F`. -/
def mapG (f : El → El) (a : Col) : Col := Col.rec (motive := fun _ => Col) .nil (fun r a _ ih =>
  F Col (f a) fun b => El.rec (motive := fun _ => Col) (step ih) (fun _ _ _ _ => .cons r b ih) b) a

/-- `TraceKernel.letter` with the evaluation `F`. -/
def letterG (basis : ℕ → Vec) (k1 k3 pv : Vec) (g s : ℕ) : Col → Col := eachG F ad s fun z a =>
  Bool.rec (motive := fun _ => El) (Bool.rec (motive := fun _ => El)
    (Bool.rec (motive := fun _ => El) (Bool.rec (motive := fun _ => El)
      (rgam ad sc g (Nat.sub z (nat_lit 8)) a)
      (rcloseG F ad sc dm basis g (Nat.sub z (nat_lit 6)) a) (Nat.ble z (nat_lit 7)))
      (rmvG F ad sc g (nat_lit 0) pv a) (Nat.ble z (nat_lit 5)))
      (rmvG F ad sc g (nat_lit 0) k3 a) (Nat.ble z (nat_lit 3)))
      (rmvG F ad sc g (nat_lit 0) k1 a) (Nat.ble z (nat_lit 1))

/-- `TraceKernel.prop` with the evaluation `F`. -/
def propG (mk mh : ℕ) (lineV : ℕ → Vec) (g i : ℕ) : Col → Col := mapG F fun a =>
  mergeE ad (El.rec (motive := fun _ => El) .nil (fun c p _ ih => .cons c (smul sc
    (nat_lit 0) mk (nat_lit 1) mh p) ih) (cutG g a)) (rmvG F ad sc g (nat_lit 1) (lineV i) a)

end Letters

section Run

variable (ad : ℕ → ℕ → ℕ) (sc : ℕ → ℕ → ℕ → ((ℕ → ℕ) → Pol) → Pol) (dm : ℕ → ℕ → ℕ → ℕ)
  (basis : ℕ → Vec) (k1 k3 pv : Vec) (mk mh : ℕ) (lineV : ℕ → Vec) (lineD : ℕ → ℕ → Dot)
  (kx sx : ℕ → ℕ)

/-- **A list of steps** with sites and with lines without insertions. For other steps the result is
`false`. -/
def run2 (l : Steps) : TraceKernel.Quad → (Pol → Bool) → Bool :=
  Steps.rec (motive := fun _ => TraceKernel.Quad → (Pol → Bool) → Bool)
    (fun s f => TraceKernel.lastC s f) (fun _ _ _ _ _ => false)
    (fun i t ih s f => force (Steps.factors t) fun g =>
      mapQ2 (fun n => propG @forceE2 ad sc mk mh lineV (Nat.add g n) i) s fun s => ih s f)
    (fun q t ih s f => force (Steps.factors t) fun g =>
      mapQ2 (fun n => letterG @forceE2 ad sc dm basis k1 k3 pv (Nat.add g n) q) s
        fun s => ih s f)
    (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ _ => false) l

end Run

/-- The sum of the values of lists. -/
def joined (g : Tab → Pol) (ad : ℕ → ℕ → ℕ) (l : Tabs) : Pol :=
  Tabs.rec (motive := fun _ => Pol) .nil (fun t _ ih => TraceKernel.merge ad (g t) ih) l

/-- **The comparison of a run with its lists.** -/
def checkRun2 (M b u : ℕ) (r : Read) (loop : (Pol → Bool) → Bool) (l : Tabs) : Bool :=
  loop fun p => TraceKernel.same p (joined (TraceKernel.readTab M b u r) (TraceKernel.adM M) l)

/-! ### The functions are the same -/

theorem forceP2_eq {α : Type} (p : Pol) (f : Pol → α) : forceP2 p f = f p := by
  induction p generalizing f with
  | nil => rfl
  | cons k c t ih => exact ih _

theorem forceE2_eq {α : Type} (e : El) (f : El → α) : forceE2 e f = f e := by
  induction e generalizing f with
  | nil => rfl
  | cons s p t ih =>
    change forceP2 p (fun p => forceE2 t fun t => f (.cons s p t)) = _
    rw [forceP2_eq, ih]

theorem seqC_eq {α : Type} (c : Col) (f : Col → α) : seqC c f = f c := by
  induction c generalizing f with
  | nil => rfl
  | cons r a t ih => exact ih _

theorem mapQ2_eq (h : ℕ → Col → Col) (s : TraceKernel.Quad) (f : TraceKernel.Quad → Bool) :
    mapQ2 h s f = TraceKernel.mapQ h s f := by
  cases s
  simp only [mapQ2, TraceKernel.mapQ, seqC_eq, forceC_eq]

theorem forceE2_fun : @forceE2 = @TraceKernel.forceE := by
  funext α e f
  rw [forceE2_eq, forceE_eq]

section Same

variable (ad : ℕ → ℕ → ℕ) (sc : ℕ → ℕ → ℕ → ((ℕ → ℕ) → Pol) → Pol) (dm : ℕ → ℕ → ℕ → ℕ)

theorem rmvG_eq : rmvG @TraceKernel.forceE ad sc = TraceKernel.rmv ad sc := rfl

theorem rcloseG_eq (basis : ℕ → Vec) (g q : ℕ) (a : El) :
    rcloseG @TraceKernel.forceE ad sc dm basis g q a = TraceKernel.rclose ad sc dm basis g q a := by
  unfold rcloseG TraceKernel.rclose
  rw [rmvG_eq]

theorem eachG_eq (s : ℕ) (f : ℕ → El → El) (a : Col) :
    eachG @TraceKernel.forceE ad s f a = TraceKernel.each ad s f a := by
  unfold eachG TraceKernel.each
  rfl

theorem letterG_eq (basis : ℕ → Vec) (k1 k3 pv : Vec) (g s : ℕ) :
    letterG @TraceKernel.forceE ad sc dm basis k1 k3 pv g s =
      TraceKernel.letter ad sc dm basis k1 k3 pv g s := by
  funext a
  unfold letterG TraceKernel.letter
  rw [eachG_eq]
  simp only [rcloseG_eq, rmvG_eq]

theorem propG_eq (mk mh : ℕ) (lineV : ℕ → Vec) (g i : ℕ) :
    propG @TraceKernel.forceE ad sc mk mh lineV g i = TraceKernel.prop ad sc mk mh lineV g i := by
  funext a
  unfold propG TraceKernel.prop
  rw [rmvG_eq]
  rfl

end Same

variable {ad : ℕ → ℕ → ℕ} {sc : ℕ → ℕ → ℕ → ((ℕ → ℕ) → Pol) → Pol} {dm : ℕ → ℕ → ℕ → ℕ}
  {basis : ℕ → Vec} {k1 k3 pv : Vec} {mk mh : ℕ} {lineV : ℕ → Vec} {lineD : ℕ → ℕ → Dot}
  {kx sx : ℕ → ℕ}

/-- **A run of `run2` is a run of `run`.** -/
theorem run_of_run2 {l : Steps} {s : TraceKernel.Quad} {f : Pol → Bool}
    (h : run2 ad sc dm basis k1 k3 pv mk mh lineV l s f = true) :
    TraceKernel.run ad sc dm basis k1 k3 pv mk mh lineV lineD kx sx l s f = true := by
  induction l generalizing s with
  | done => exact h
  | line i t ih => exact absurd h (by simp [run2])
  | prop i t ih =>
    change force (Steps.factors t) (fun g => mapQ2 (fun n => propG @forceE2 ad sc mk mh lineV
      (Nat.add g n) i) s
      fun s => run2 ad sc dm basis k1 k3 pv mk mh lineV t s f) = true at h
    change force (Steps.factors t) (fun g => TraceKernel.mapQ (fun n =>
      TraceKernel.prop ad sc mk mh lineV
      (Nat.add g n) i) s
      fun s => TraceKernel.run ad sc dm basis k1 k3 pv mk mh lineV lineD kx sx t s f) = true
    rw [force_eq] at h ⊢
    rw [mapQ2_eq, forceE2_fun] at h
    simp only [propG_eq] at h
    cases s
    simp only [TraceKernel.mapQ, forceC_eq] at h ⊢
    exact ih h
  | site q t ih =>
    change force (Steps.factors t) (fun g => mapQ2 (fun n => letterG @forceE2 ad sc dm basis
      k1 k3 pv (Nat.add g n) q) s
      fun s => run2 ad sc dm basis k1 k3 pv mk mh lineV t s f) = true at h
    change force (Steps.factors t) (fun g => TraceKernel.mapQ (fun n =>
      TraceKernel.letter ad sc dm basis
      k1 k3 pv (Nat.add g n) q) s
      fun s => TraceKernel.run ad sc dm basis k1 k3 pv mk mh lineV lineD kx sx t s f) = true
    rw [force_eq] at h ⊢
    rw [mapQ2_eq, forceE2_fun] at h
    simp only [letterG_eq] at h
    cases s
    simp only [TraceKernel.mapQ, forceC_eq] at h ⊢
    exact ih h
  | photon t ih => exact absurd h (by simp [run2])
  | flip t ih => exact absurd h (by simp [run2])
  | square i t ih => exact absurd h (by simp [run2])

/-! ### The comparison -/

/-- The sum of the values of lists represents the sum. -/
theorem joined_rel {M b : ℕ} (hM : 0 < M) {g : Tab → Pol}
    {W : Tab → AddMonoidAlgebra (ZMod M) ℕ} (hg : ∀ t, PolRel (RepMod M) (g t) (W t)) (l : Tabs) :
    PolRel (RepMod M) (joined g (TraceKernel.adM M) l) ((tabs l).map W).sum := by
  induction l with
  | nil => exact .nil
  | cons t l ih => exact merge_rel (arith_mod hM b) (hg t) ih

/-- **The comparison.** `P₀` is what the program computes. -/
theorem checkRun2_eq {M b u : ℕ} (hM : 0 < M) {r : Read} {loop : (Pol → Bool) → Bool} {l : Tabs}
    {P₀ : AddMonoidAlgebra (ZMod M) ℕ}
    (hl : ∀ f, loop f = true → ∃ p, PolRel (RepMod M) p P₀ ∧ f p = true)
    (h : checkRun2 M b u r loop l = true) :
    P₀ = (((tabs l).flatMap entries).map fun e => AddMonoidAlgebra.single (r.key e.1)
      ((u : ZMod M) * 2 ^ r.pos e.1 * (((poly e.2).eval (b : ℤ) : ℤ) : ZMod M))).sum := by
  obtain ⟨p, hp, h1⟩ := hl _ h
  have hv : ∀ k c, ((((c <<< r.pos k) % M) * u : ℕ) : ZMod M) =
      (u : ZMod M) * 2 ^ r.pos k * c := fun k c => by
    rw [Nat.cast_mul, ZMod.natCast_mod, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    ring
  have h3 := joined_rel (b := b) hM (g := TraceKernel.readTab M b u r)
    (W := fun t => value b r.key (fun k => (u : ZMod M) * 2 ^ r.pos k) (entries t))
    (fun t => evalTab_rel hM hv t) l
  rw [value_flatMap] at h3
  exact polRel_unique hp (eq_of_same h1 ▸ h3)

end

end QED.FourLoop.TraceModel

end
