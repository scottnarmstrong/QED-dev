/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Basic
public import QED.FourLoop.SetThree.Num.CutRow
public import QED.FourLoop.SetThree.Num.PackedBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the masters of a certificate to the 87 independent integrals

A certificate gives a function as `rightComb B q s k ms`: a combination of the labels in the list
`ms`, with coefficients packed in numbers, divided by the polynomial `q`. A table `tab`, for
example `lev`, has the reduction of each of these labels to the integrals `cols`. `certOk` is a
computation in the kernel which checks that the two together give the combination `r` of the
integrals `cols`, up to a power of `d - 4`. `bigO_cert` is the conclusion, for any function that has
such a certificate.

* `sumC`: adds the products of the coefficients and the reductions.
* `certOk`, `bigO_cert`: the check and the theorem.
-/

@[expose] public section

open Filter Topology
open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.FourLoop.QuenchedLoop.Num.Red
open QED.FourLoop.SetThree.Num.System (key)
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.SetThree.Num.FinStep

/-! ### The common denominator as a list of coefficients -/

/-- Adds `c s ^ i` to a polynomial in `s`. -/
def addS (c : ℤ) : ℕ → List ℤ → List ℤ
  | 0, [] => [c]
  | 0, a :: r => (a + c) :: r
  | i + 1, [] => 0 :: addS c i []
  | i + 1, a :: r => a :: addS c i r

/-- Adds `c s ^ i t ^ j` to a polynomial in `t` and `s`. -/
def addT (c : ℤ) (i : ℕ) : ℕ → List (List ℤ) → List (List ℤ)
  | 0, [] => [addS c i []]
  | 0, r :: p => addS c i r :: p
  | j + 1, [] => [] :: addT c i j []
  | j + 1, r :: p => r :: addT c i j p

/-- The lists of the coefficients of a polynomial in `T` and `d - 4`. -/
def listOf : Poly3 → List (List ℤ)
  | [] => []
  | u :: p => addT u.2.2.2 u.1 u.2.1 (listOf p)

theorem ev_addS (c : ℤ) (s : ℝ) : ∀ (i : ℕ) (r : List ℤ), ev (addS c i r) s = ev r s + c * s ^ i
  | 0, [] => by simp [addS, ev_cons, ev_nil]
  | 0, a :: r => by simp [addS, ev_cons]; ring
  | i + 1, [] => by rw [addS, ev_cons, ev_addS c s i, ev_nil, pow_succ]; push_cast; ring
  | i + 1, a :: r => by rw [addS, ev_cons, ev_addS c s i, ev_cons, pow_succ]; ring

theorem pv_addT (c : ℤ) (i : ℕ) (t s : ℝ) : ∀ (j : ℕ) (p : List (List ℤ)),
    pv (addT c i j p) t s = pv p t s + c * s ^ i * t ^ j
  | 0, [] => by simp [addT, pv_cons, ev_addS, ev_nil]
  | 0, r :: p => by rw [addT, pv_cons, ev_addS, pv_cons, pow_zero]; ring
  | j + 1, [] => by rw [addT, pv_cons, pv_addT c i t s j, pv_nil, ev_nil, pow_succ]; ring
  | j + 1, r :: p => by rw [addT, pv_cons, pv_addT c i t s j, pv_cons, pow_succ]; ring

theorem pv_listOf (t s : ℝ) : ∀ p : Poly3, pv (listOf p) t s = p.eval s t 1
  | [] => rfl
  | u :: p => by
    rw [listOf, pv_addT, pv_listOf t s p]
    simp only [Poly3.eval, List.map_cons, List.sum_cons, one_pow, mul_one]
    ring

/-! ### The computation -/

/-- Multiplies by an integer. -/
noncomputable def mulZ (M N : ℕ) (z : ℤ) (p : Po) (c : Po → Bool) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun n => mulK M p (.nat n) c)
    (fun n => force (Nat.succ n) fun n => mulK M p (.nat n) fun p => negK N p c) z

/-- Finds the entry with the label `κ` in a list and continues with it. -/
noncomputable def findK (κ : ℕ) (c : ℕ → PRow → Bool) (l : List (ℕ × ℕ × PRow)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a _ ih => cif Nat.beq κ a.1 then c a.2.1 a.2.2 else ih) l

/-- The entry with the label `κ`. -/
noncomputable def look (κ : ℕ) : List (ℕ × ℕ × PRow) → ℕ × PRow
  | [] => (0, PRow.o)
  | a :: l => if κ = a.1 then a.2 else look κ l

/-- The denominator of a row divides the common denominator. -/
noncomputable def rowOk (K : ℕ) (E : List ℕ) (r : PRow) : Bool :=
  Ent.ok K E ⟨[], r.con, r.exp⟩

/-- Adds `p` times the row `r`, times the common denominator `K * mon F E`, to the row `u`. -/
noncomputable def addR (X Y M N : ℕ) (F : List Po) (K : ℕ) (E : List ℕ) (p : Po) (r : PRow)
    (u : List Po) (c : List Po → Bool) : Bool :=
  Bool.and (rowOk K E r) (force (Nat.div K r.con) fun k => mulK M p (.nat k) fun p =>
    monK M F (subE E r.exp) (.nat (nat_lit 1)) fun q => mulK M p q fun q =>
      mapK (loadN X Y M N) r.num fun r => axpyK M q r u c)

/-- Adds the products of the coefficients of the masters `ms` and their reductions in the table
`tab`. The number `w` minus the order of a reduction is the order that the coefficient must have. -/
noncomputable def sumC (tab : List (ℕ × ℕ × PRow)) (X Y M N S D J : ℕ) (F : List Po) (K : ℕ)
    (E : List ℕ) (B : Box) (s : ℤ) (k w : ℕ) (ms : List (List ℤ × ℕ)) :
    List Po → (List Po → Bool) → Bool :=
  List.rec (motive := fun _ => List Po → (List Po → Bool) → Bool) (fun u c => c u)
    (fun a _ ih u c => force (packLab k a.1) fun κ => findK κ (fun o r => force a.2 fun g =>
      loadB X Y M N B g fun p => force (Nat.sub w o) fun i =>
        Bool.and (Bool.and (Nat.ble i J) (testK S D (Nat.pred X) [i] [p]))
          (forceZ (s * powSign a.1) fun z => mulZ M N z p fun p =>
            addR X Y M N F K E p r u fun u => ih u c)) tab) ms

/-- **The check** that the certificate with the box `B`, the denominator `q`, the sign `s` and the
masters `ms` in the sector `k`, with the reductions of the masters in the table `tab`, gives the
combination `r` of the integrals `cols` up to the order `w`.
The denominator `q` has a zero of order `v` at `d = 4`. `K` and `E`: the common denominator of the
reductions, `W`, `D`, `J`: the sizes. -/
noncomputable def certOk (tab : List (ℕ × ℕ × PRow)) (W D J K : ℕ) (E : List ℕ) (B : Box)
    (q : Poly3) (v : ℕ) (s : ℤ) (k : ℕ) (ms : List (List ℤ × ℕ)) (w : ℕ) (r : PRow) : Bool :=
  (B.ok && Nat.beq B.F 1 && K != 0 && ords.all fun p => decide (p + (w + v) + E.headD 0 ≤ J)) &&
  force (Nat.succ (Nat.shiftLeft (nat_lit 1) W)) fun X => force (Nat.mul W D) fun S =>
  force (Nat.shiftLeft (nat_lit 1) S) fun Y =>
  force (Nat.shiftLeft (nat_lit 1) (Nat.mul S J)) fun M => force (Nat.sub M (nat_lit 1)) fun N =>
  mapK (loadK X Y M N) facs fun F =>
  sumC tab X Y M N S D J F K E B s k (Nat.add w v) ms [] fun u =>
  loadK X Y M N (listOf q) fun p => negK N p fun p => addR X Y M N F K E p r u fun u =>
  testK S D (Nat.pred X) (ords.map fun p => p + (w + v) + E.headD 0) u

/-! ### What the computation proves -/

theorem findK_ok {κ : ℕ} {c : ℕ → PRow → Bool} : ∀ {l : List (ℕ × ℕ × PRow)},
    findK κ c l = true → (κ, look κ l) ∈ l ∧ c (look κ l).1 (look κ l).2 = true
  | [], h => absurd h (by exact Bool.false_ne_true)
  | a :: l, h => by
    rcases QED.DimReg.GaussCert.cond_true h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : κ = a.1 := Nat.eq_of_beq_eq_true h1
      rw [look, ite_eq_left h3]
      exact ⟨by rw [h3]; exact List.mem_cons_self, h2⟩
    · have h3 : κ ≠ a.1 := Nat.ne_of_beq_eq_false h1
      rw [look, ite_eq_right h3]
      exact ⟨List.mem_cons_of_mem _ (findK_ok h2).1, (findK_ok h2).2⟩

section

variable {W D J : ℕ}

theorem mulZ_ok {p : Po} {a : ℝ → ℝ → ℝ} (hp : Rp W D J p a) : ∀ z : ℤ,
    Gives W D J (mulZ (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) z p) fun t s => z * a t s
  | .ofNat n => fun c h => by
    obtain ⟨q, h1, h2⟩ := QuenchedLoop.Num.Red.mulK_ok hp (nat_ok n) c h
    exact ⟨q, h1, h2.of_eq fun t s => by simp [mul_comm]⟩
  | .negSucc n => fun c h => by
    obtain ⟨q, h1, h2⟩ := QuenchedLoop.Num.Red.mulK_ok hp (nat_ok (n + 1))
      (fun p => negK (2 ^ (W * D * J) - 1) p c) h
    obtain ⟨q', h3, h4⟩ := negK_ok h2 c h1
    exact ⟨q', h3, h4.of_eq fun t s => by
      simp only [Pi.neg_apply, Pi.mul_apply, Int.cast_negSucc]
      ring⟩

variable {F : List (List (List ℤ))} {Fq : List Po} {K : ℕ} {E : List ℕ} {tab : List (ℕ × ℕ × PRow)}

/-- The value of a row, times the common denominator. -/
noncomputable def cofR (F : List (List (List ℤ))) (K : ℕ) (E : List ℕ) (r : PRow) (b : ℕ)
    (t s : ℝ) : ℝ := Ent.cof F K E ⟨r.red.num.getD b [], r.con, r.exp⟩ t s

theorem cofR_eq {r : PRow} (h : rowOk K E r = true) (hK : K ≠ 0) {t s : ℝ} (h0 : mon F E t s ≠ 0)
    (b : ℕ) : r.red.val F b t s = cofR F K E r b t s / (K * mon F E t s) :=
  Ent.val_eq (E := ⟨r.red.num.getD b [], r.con, r.exp⟩) h hK h0

theorem addR_ok (hF : List.Forall₂ (fun q f => Rp W D J q (pv f)) Fq F) {p : Po} {a : ℝ → ℝ → ℝ}
    (hp : Rp W D J p a) (r : PRow) {u : List Po} {h : ℕ → ℝ → ℝ → ℝ} (hu : RowRp W D J u h)
    (c : List Po → Bool)
    (H : addR (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) Fq K E p r u c =
      true) :
    rowOk K E r = true ∧ ∃ v, c v = true ∧
      RowRp W D J v fun b t s => h b t s + a t s * cofR F K E r b t s := by
  rw [addR, Bool.and_eq_true] at H
  obtain ⟨h0, H⟩ := H
  rw [force_eq] at H
  obtain ⟨p', H, h1⟩ := mulK_ok hp (nat_ok _) _ H
  obtain ⟨q, H, h2⟩ := monK_ok hF _ (nat_ok _) _ H
  obtain ⟨g, H, h3⟩ := mulK_ok h1 h2 _ H
  obtain ⟨ρ, H, h4⟩ := loadN_list _ _ H
  obtain ⟨v, H, h5⟩ := axpyK_ok h3 _ _ h4 hu _ H
  refine ⟨h0, v, H, fun b => (h5 b).of_eq fun t s => ?_⟩
  simp only [Pi.add_apply, Pi.mul_apply, cofR, Ent.cof, PRow.red]
  change _ + _ * ((K / r.con : ℕ) : ℝ) * (((1 : ℕ) : ℝ) * _) * _ = _
  push_cast
  ring

/-- The product for one master. -/
noncomputable def termC (tab : List (ℕ × ℕ × PRow)) (F : List (List (List ℤ))) (K : ℕ)
    (E : List ℕ) (B : Box) (s : ℤ) (k b : ℕ) (t x : ℝ) (a : List ℤ × ℕ) : ℝ :=
  ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 x t 1 * cofR F K E (look (packLab k a.1) tab).2 b t x

/-- What the check shows for each master: its label is in the table `tab`, the denominator of the
reduction is a divisor, and the coefficient has a power of `d - 4` as a factor. -/
def MasterOk (tab : List (ℕ × ℕ × PRow)) (K : ℕ) (E : List ℕ) (B : Box) (k w : ℕ)
    (a : List ℤ × ℕ) : Prop :=
  (packLab k a.1, look (packLab k a.1) tab) ∈ tab ∧
    rowOk K E (look (packLab k a.1) tab).2 = true ∧
    ∃ l : List (ℕ × ℕ × ℤ), ∀ t x : ℝ, B.val a.2 x t 1 =
      t ^ (w - (look (packLab k a.1) tab).1) * evL l (x - 1) t

theorem sumC_ok (hF : List.Forall₂ (fun q f => Rp W D J q (pv f)) Fq F) {B : Box}
    (hB : B.ok = true) (hB' : B.F = 1) {s : ℤ} {k w : ℕ} : ∀ (ms : List (List ℤ × ℕ)) {u : List Po}
    {h : ℕ → ℝ → ℝ → ℝ}, RowRp W D J u h → ∀ c,
      sumC tab (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) (W * D) D J Fq K E
        B s k w ms u c = true →
      (∀ a ∈ ms, MasterOk tab K E B k w a) ∧ ∃ v, c v = true ∧
        RowRp W D J v fun b t x => h b t x + (ms.map (termC tab F K E B s k b t x)).sum
  | [], u, h, hu, c, H => ⟨by simp, u, H, fun b => (hu b).of_eq fun t s => by simp⟩
  | a :: ms, u, h, hu, c, H => by
    have H' : (force (packLab k a.1) fun κ => findK κ (fun o r => force a.2 fun g =>
      loadB (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) B g fun p =>
        force (Nat.sub w o) fun i =>
        Bool.and (Bool.and (Nat.ble i J) (testK (W * D) D (Nat.pred (2 ^ W + 1)) [i] [p]))
          (forceZ (s * powSign a.1) fun z => mulZ (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) z p
            fun p => addR (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) Fq K E
              p r u fun u => sumC tab (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J))
                (2 ^ (W * D * J) - 1) (W * D) D J Fq K E B s k w ms u c)) tab) = true := H
    rw [force_eq] at H'
    obtain ⟨h1, H'⟩ := findK_ok H'
    rw [force_eq] at H'
    obtain ⟨p, H', h2⟩ := loadB_ok hB hB' _ _ H'
    rw [force_eq, Bool.and_eq_true, Bool.and_eq_true] at H'
    obtain ⟨⟨h3, h4⟩, H'⟩ := H'
    obtain ⟨l, hl⟩ := testK_ok (f := fun b t x => if b = 0 then B.val a.2 x t 1 else 0) h4
      (fun b => by
        cases b with
        | zero => simpa using h2
        | succ b => simpa using (Rp.zero.of_eq fun t s => rfl : Rp W D J .o fun _ _ => 0))
      (fun i hi => by
        rw [List.mem_singleton] at hi
        rw [hi]; exact Nat.le_of_ble_eq_true h3) 0 (by simp)
    rw [forceZ_eq] at H'
    obtain ⟨p', H', h5⟩ := mulZ_ok h2 _ _ H'
    obtain ⟨h6, v, H', h7⟩ := addR_ok hF h5 _ hu _ H'
    obtain ⟨h8, v', H', h9⟩ := sumC_ok hF hB hB' ms h7 _ H'
    refine ⟨List.forall_mem_cons.2 ⟨⟨h1, h6, l, fun t x => by simpa using hl t x⟩, h8⟩, v', H',
      fun b => (h9 b).of_eq fun t s => ?_⟩
    simp only [List.map_cons, List.sum_cons, termC]
    ring

end

/-! ### The conclusion -/

theorem near_eval {q : Poly3} {v : ℕ} (hq : q.low v = [])
    (h0 : ∀ T : ℝ, 0 < T → T ∉ badSet → (q.high v).eval T 0 1 ≠ 0) :
    Near badSet (fun d T => q.eval T (d - 4) 1 ≠ 0) ∧
      BigO badSet (-(v : ℤ)) fun d T => (q.eval T (d - 4) 1)⁻¹ := by
  have h1 : RegOn badSet fun d T => pv (listOf (q.high v)) (d - 4) T := regOn_pv _ _
  have h2 : ∀ T : ℝ, 0 < T → T ∉ badSet → pv (listOf (q.high v)) (4 - 4) T ≠ 0 := fun T h h' => by
    rw [sub_self, pv_listOf]; exact h0 T h h'
  have e : ∀ d T : ℝ, q.eval T (d - 4) 1 = (d - 4) ^ v * pv (listOf (q.high v)) (d - 4) T :=
    fun d T => by
      rw [q.eval_split v T (d - 4) 1, hq, pv_listOf]
      simp [Poly3.eval]
  constructor
  · intro T₀ h h'
    filter_upwards [h1.ne h2 T₀ h h', near_ne badSet T₀ h h'] with p e1 e2
    rw [e]; exact mul_ne_zero (pow_ne_zero _ e2) e1
  · refine ((regOn_const badSet 1).div h1 h2).bigO_zpow fun T₀ h h' => ?_
    filter_upwards with p
    rw [e, mul_inv, zpow_neg, zpow_natCast, one_div]

theorem sum_swap {α ι : Type*} [Fintype ι] (A : α → ℝ) (ρ : α → ι → ℝ) (x : ι → ℝ) :
    ∀ l : List α, ∑ b, (l.map fun a => A a * ρ a b).sum * x b =
      (l.map fun a => A a * ∑ b, ρ a b * x b).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, sum_swap A ρ x l,
      Finset.mul_sum, mul_assoc]

/-- **From a certificate to the integrals `cols`.** Let `f` be the combination of labels of a
certificate up to the order `w₀`. If the reductions of the labels in the table `tab` hold and the
check gives the combination `r` of the integrals `cols`, then `f` is this combination up to the
order `w`. -/
theorem bigO_cert {tab : List (ℕ × ℕ × PRow)} {W D J K : ℕ} {E : List ℕ} {B : Box} {q : Poly3}
    {v : ℕ} {s : ℤ} {k : ℕ} {ms : List (List ℤ × ℕ)} {w : ℕ} {r : PRow}
    (H : certOk tab W D J K E B q v s k ms w r = true) {f : ℝ → ℝ → ℝ} {w₀ : ℤ}
    (hf : BigO badSet w₀ fun d T => f d T - (rightComb B q s k ms).val prob d T) (hw : (w : ℤ) ≤ w₀)
    (hL : ∀ u ∈ tab, LabHolds u.1 u.2.1 u.2.2) (hq : q.low v = [])
    (h0 : ∀ T : ℝ, 0 < T → T ∉ badSet → (q.high v).eval T 0 1 ≠ 0) :
    BigO badSet w fun d T => f d T - colSum r d T := by
  obtain ⟨hne, hinv⟩ := near_eval hq h0
  rw [certOk, Bool.and_eq_true] at H
  obtain ⟨H1, H⟩ := H
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, Nat.beq_eq] at H1
  obtain ⟨⟨⟨hB, hB'⟩, hK⟩, hJ⟩ := H1
  simp only [force_eq] at H
  simp only [Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.mul_eq, Nat.sub_eq, Nat.add_eq,
    Nat.succ_eq_add_one] at H
  obtain ⟨F', H, hF⟩ := mapK_ok (S := fun q p => Rp W D J q (pv p))
    (fun a _ c h => loadK_ok a c h) _ H
  obtain ⟨hM, u, H, hu⟩ := sumC_ok hF hB hB' ms (h := fun _ => 0) (u := [])
    (fun b => by simpa using Rp.zero) _ H
  obtain ⟨p, H, hp⟩ := loadK_ok _ _ H
  obtain ⟨p', H, hp'⟩ := negK_ok hp _ H
  obtain ⟨hr, u', H, hu'⟩ := addR_ok hF hp' r hu _ H
  have hlen : (ords.map fun p => p + (w + v) + E.headD 0).length = 87 := by
    rw [List.length_map, length_ords]
  -- The combination of the coefficients for each integral.
  let R (b : ℕ) (t x : ℝ) : ℝ := (ms.map fun a => ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 x t 1 *
    (look (packLab k a.1) tab).2.red.val facs b t x).sum - q.eval x t 1 * r.red.val facs b t x
  have hR (m : Fin 87) : BigO badSet ((ords.getD m 0 + (w + v) : ℕ) : ℤ)
      fun d T => R m (d - 4) T := by
    have hm : (m : ℕ) < (ords.map fun p => p + (w + v) + E.headD 0).length := by
      rw [hlen]; exact m.2
    have hm' : (m : ℕ) < ords.length := by rw [length_ords]; exact m.2
    obtain ⟨g, hg⟩ := testK_ok H hu' (fun i hi => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
      exact hJ p hp) m hm
    refine bigO_of_identity factors hK (E := E) (g := g) (fun t x hx => ?_) (n := ords.getD m 0 + (w + v))
      (i := (ords.map fun p => p + (w + v) + E.headD 0).getD m 0) (by
        rw [List.getD_eq_getElem _ _ hm, List.getElem_map, List.getD_eq_getElem _ _ hm']
        omega)
    have hx : mon facs E t x ≠ 0 := hx
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    rw [← hg t x]
    refine (eq_div_iff (mul_ne_zero hK' hx)).2 ?_
    have h1 : (ms.map fun a => ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 x t 1 *
        (look (packLab k a.1) tab).2.red.val facs m t x).sum * (K * mon facs E t x) =
        (ms.map (termC tab facs K E B s k m t x)).sum := by
      rw [← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
      rw [termC, cofR_eq (hM a ha).2.1 hK hx, mul_assoc,
        div_mul_cancel₀ _ (mul_ne_zero hK' hx)]
    have h2 : r.red.val facs m t x * (K * mon facs E t x) = cofR facs K E r m t x := by
      rw [cofR_eq hr hK hx, div_mul_cancel₀ _ (mul_ne_zero hK' hx)]
    change (_ - _) * (K * mon facs E t x) = _
    rw [sub_mul, h1, mul_assoc, h2]
    simp only [Pi.zero_apply, zero_add, Pi.neg_apply, pv_listOf]
    ring
  -- The remainders of the reductions of the labels.
  have hS : BigO badSet w fun d T => (ms.map fun a => ((s * powSign a.1 : ℤ) : ℝ) *
      B.val a.2 T (d - 4) 1 * (q.eval T (d - 4) 1)⁻¹ * (labelVal prob d T (packLab k a.1) -
        colSum (look (packLab k a.1) tab).2 d T)).sum := by
    refine BigO.list_sum fun a ha => ?_
    obtain ⟨h1, -, l, h2⟩ := hM a ha
    have h3 : BigO badSet (((w + v - (look (packLab k a.1) tab).1 : ℕ)) : ℤ) fun d T =>
        ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 T (d - 4) 1 :=
      ((regOn_const badSet ((s * powSign a.1 : ℤ) : ℝ)).mul (regOn_evL badSet l)).bigO_zpow
        (Near.of_forall fun d _ T _ => by rw [h2, zpow_natCast]; ring)
    exact ((h3.mul hinv).mul (hL _ h1)).le (by push_cast; omega)
  have hC : BigO badSet w fun d T => (q.eval T (d - 4) 1)⁻¹ *
      ∑ m : Fin 87, R m (d - 4) T * labelVal prob d T (cols.getD m 0) := by
    refine (hinv.mul (l := (w + v : ℕ)) (BigO.sum fun m _ => ?_)).le (by push_cast; omega)
    exact ((hR m).mul (cols_order m)).le (by push_cast; omega)
  refine ((hf.le hw).add (hS.add hC)).congr fun T₀ h h' => ?_
  filter_upwards [hne T₀ h h'] with y hy
  have h1 := sum_swap
    (fun a : List ℤ × ℕ => ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 y.2 (y.1 - 4) 1)
    (fun a (m : Fin 87) => (look (packLab k a.1) tab).2.red.val facs m (y.1 - 4) y.2)
    (fun m => labelVal prob y.1 y.2 (cols.getD m 0)) ms
  have h2 : ∑ m : Fin 87, R m (y.1 - 4) y.2 * labelVal prob y.1 y.2 (cols.getD m 0) =
      (ms.map fun a => ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 y.2 (y.1 - 4) 1 *
        colSum (look (packLab k a.1) tab).2 y.1 y.2).sum -
      q.eval y.2 (y.1 - 4) 1 * colSum r y.1 y.2 := by
    simp only [R, sub_mul, Finset.sum_sub_distrib]
    rw [h1]
    simp only [colSum, Finset.mul_sum, mul_assoc]
  have h3 : (rightComb B q s k ms).val prob y.1 y.2 = (q.eval y.2 (y.1 - 4) 1)⁻¹ *
      (ms.map fun a => ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 y.2 (y.1 - 4) 1 *
        labelVal prob y.1 y.2 (packLab k a.1)).sum := by
    rw [rightComb, Comb.val, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    simp only [Function.comp_apply]
    push_cast
    ring
  have h4 : (ms.map fun a => ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 y.2 (y.1 - 4) 1 *
      (q.eval y.2 (y.1 - 4) 1)⁻¹ * (labelVal prob y.1 y.2 (packLab k a.1) -
        colSum (look (packLab k a.1) tab).2 y.1 y.2)).sum = (q.eval y.2 (y.1 - 4) 1)⁻¹ *
      ((ms.map fun a => ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 y.2 (y.1 - 4) 1 *
        labelVal prob y.1 y.2 (packLab k a.1)).sum -
      (ms.map fun a => ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 y.2 (y.1 - 4) 1 *
        colSum (look (packLab k a.1) tab).2 y.1 y.2).sum) := by
    rw [← list_sum_sub, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun a _ => by ring)
  rw [h2, h3, h4]
  field_simp
  ring

/-- The sign of a certificate and a factor. -/
theorem val_rightComb_mul (P : Prob) (B : Box) (q : Poly3) (c s : ℤ) (k : ℕ)
    (ms : List (List ℤ × ℕ)) (d T : ℝ) :
    (rightComb B q (c * s) k ms).val P d T = c * (rightComb B q s k ms).val P d T := by
  rw [rightComb, rightComb, Comb.val, Comb.val, List.map_map, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply]
  push_cast
  ring

/-- **From a row to the integrals `cols`**, for the integer `c` times the label of the row. -/
theorem bigO_label {tab : List (ℕ × ℕ × PRow)} {W D J K : ℕ} {E : List ℕ} {B : Box} {q : Poly3}
    {v : ℕ} {c s : ℤ} {k κ : ℕ} {ms : List (List ℤ × ℕ)} {w : ℕ} {r : PRow}
    (H : certOk tab W D J K E B q v (c * s) k ms w r = true) {S : Finset ℝ} {w₀ : ℤ}
    (hf : BigO S w₀ fun d T => labelVal prob d T κ - (rightComb B q s k ms).val prob d T)
    (hS : S ⊆ badSet) (hw : (w : ℤ) ≤ w₀) (hL : ∀ u ∈ tab, LabHolds u.1 u.2.1 u.2.2)
    (hq : q.low v = [])
    (h0 : ∀ T : ℝ, 0 < T → T ∉ S → (q.high v).eval T 0 1 ≠ 0) :
    BigO badSet w fun d T => c * labelVal prob d T κ - colSum r d T := by
  refine bigO_cert H (w₀ := w₀) ?_ hw hL hq fun T h h' => h0 T h fun h'' => h' (hS h'')
  have h1 := ((regOn_const badSet (c : ℝ)).bigO_zpow (f := fun _ _ => (c : ℝ)) (k := 0)
    (Near.of_forall fun d _ T _ => by simp)).mul (hf.superset hS)
  rw [zero_add] at h1
  exact h1.congr (Near.of_forall fun d _ T _ => by rw [val_rightComb_mul]; ring)


/-! ### The masters and their derivatives -/

/-- The reduction of a master that is a multiple of a label. -/
theorem redHolds_of {b : Fin 91} {c' : ℝ} {c : ℤ} {κ k : ℕ} {n : List ℤ}
    (hb : keyTab.getD b (.inr 0) = .inl (c', κ)) (hc : (c : ℝ) = c') (hκ : packLab k n = κ)
    (h : BigO badSet (prec.getD b 0 : ℕ) fun d T =>
      c * labelVal prob d T (packLab k n) - colSum (red.getD b PRow.o) d T) : RedHolds b := by
  refine h.congr (Near.of_forall fun d _ T _ => ?_)
  have h1 : key b = [(fun _ _ => c', κ)] := by
    have h2 := List.getD_eq_getElem keyTab (.inr 0) (b.2.trans_eq length_keyTab.symm)
    rw [key_eq, ← h2, hb]
    rfl
  rw [h1, Comb.val_cons, Comb.val_nil, hκ, hc, add_zero]

/-- The reduction of the derivative of a master that is a multiple of a label. The derivative is a
multiple of the label with the power of the massive line increased by one. -/
theorem slopeHolds_of {a : Fin 91} {c' : ℝ} {c e : ℤ} {κ k : ℕ} {n : List ℤ}
    (ha : keyTab.getD a (.inr 0) = .inl (c', κ)) (he : (dgt κ (massLine κ) : ℤ) - 6 = e)
    (hc : (c : ℝ) = -(e : ℝ) * c') (hκ : packLab k n = κ + 16 ^ massLine κ)
    (h : BigO badSet (System.depths.getD a 0 + 1 : ℕ) fun d T =>
      c * labelVal prob d T (packLab k n) - colSum (slope.getD a PRow.o) d T) : SlopeHolds a := by
  refine h.congr (Near.of_forall fun d _ T _ => ?_)
  rw [masterSlope, ha, slopeOf, Comb.val_cons, Comb.val_nil, hκ, hc, add_zero, he]

end QED.FourLoop.SetThree.Num.FinStep

end
