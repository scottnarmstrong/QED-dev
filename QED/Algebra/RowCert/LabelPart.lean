/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelJoin
public import QED.Algebra.RowCert.Template

/-!
# The finite checks of single templates

The table of terms of a certificate by labels contains the terms of the template `o` one after the
other. Here they are compared with the source from which the template is made. The kernel does this
once for each template, not for each row.

* `ByLabel.sideOk`, `sideOk_sound`: the comparison with a block of the target, that is with a list
  of labels with polynomials. Every entry of the list has its term, in the same order, and there
  are no further terms, so a label which is left out in the table is refused;
* `ByLabel.partOk`, `partOk_sound`: the comparison with a list of `Tm`, the terms of a relation of
  integration by parts for all seeds. The weights are counted as well: there are `c` terms with the
  weight one, and the others have the weight `|n - 6|` with a digit `n` of the seed.

The conclusions have the form `IsTpl`.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (force force_eq rec_eq dgt digit_eq dgt_lt)

namespace ByLabel

noncomputable section

/-! ### Functions for the kernel: blocks -/

/-- The values and the sums of the coefficients of the positive and of the negative part of `p`,
added to `v`, `n` and `v'`, `n'`. The powers of `x` are at most `r`. -/
def polyRun (c : Cfg) (r : Nat) (k : Nat → Nat → Nat → Nat → Bool) (p : Poly) :
    Nat → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) k
    (fun u _ ih v n v' n' => cif Nat.ble u.1 r then
      Int.rec (motive := fun _ => Bool)
        (fun a => ih (Nat.add v (Nat.mul a (Nat.mul (Nat.pow c.X u.1) (Nat.pow c.Y u.2.1))))
          (Nat.add n a) v' n')
        (fun a => ih v n (Nat.add v' (Nat.mul (Nat.succ a)
          (Nat.mul (Nat.pow c.X u.1) (Nat.pow c.Y u.2.1)))) (Nat.add n' (Nat.succ a))) u.2.2
      else false) p

/-- The term `x` has the label and the polynomial `u`. The number `b` is that of the shift zero.
Continues with the weight of the term. -/
def bkRun (c : Cfg) (r b : Nat) (u : Nat × Poly) (x : Term) (k : Nat → Bool) : Bool :=
  Term.rec (motive := fun _ => Bool) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ => false)
    (fun d p q p' q' => cif Nat.beq d (Nat.add b u.1) then
      cif Nat.blt u.1 (nat_lit 4611686018427387904) then
        polyRun c r (fun v n v' n' =>
          cif Nat.beq (Nat.shiftRight p (nat_lit 64)) v then
            cif Nat.beq q n then
              cif Nat.beq (Nat.shiftRight p' (nat_lit 64)) v' then
                cif Nat.beq q' n' then
                  cif Nat.ble (Nat.add q q') (nat_lit 68719476736) then
                    force (Nat.succ (Nat.shiftRight (Nat.add q q') (nat_lit 12))) k
                  else false else false else false else false else false)
          u.2 (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) else false else false) false x

/-- The terms from `q` on are those of the list `s`, and end before `q₁`. Their weights are added
to `m` and give `w`. -/
def sideRun (c : Cfg) (r b : Nat) (look : Nat → Term) (q₁ w : Nat) (s : Side) :
    Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool)
    (fun q m => cif Nat.beq q q₁ then Nat.beq m w else false)
    (fun u _ ih q m => bkRun c r b u (look q) fun n => force (Nat.succ q) fun q =>
      force (Nat.add m n) fun m => step (ih q m)) s

/-- **The comparison of the template `o` with a block.** It has the `n` terms with the numbers
`q, q + 1, …`, and the sum of their weights is `w`. -/
def sideOk (P : Box) (look : Nat → Term) (o q n w : Nat) (s : Side) : Bool :=
  cif Nat.blt o (nat_lit 1048576) then cif Nat.ble P.D P.S then
    force (Nat.mul (Nat.sub (nat_lit 1048576) o) R0) fun b => force (Nat.add q n) fun q₁ =>
      force (Nat.sub P.S P.D) fun r => sideRun P.cfg r b look q₁ w s q (nat_lit 0)
    else false else false

/-! ### Functions for the kernel: relations of integration by parts -/

/-- The linear form with the parts `f` of the entries which are not zero. -/
def digsL (f : Int × Int × Int → Nat) (l : List (Nat × Int × Int × Int)) : Digs :=
  List.rec .nil (fun u _ ih => cif Nat.beq (f u.2) (nat_lit 0) then ih
    else .cons (Nat.mul (nat_lit 4) u.1) (f u.2) ih) l

/-- The two forms are the same. -/
def Digs.same (A : Digs) : Digs → Bool :=
  Digs.rec (motive := fun _ => Digs → Bool)
    (fun B => Digs.rec (motive := fun _ => Bool) true (fun _ _ _ _ => false) B)
    (fun b x _ ih B => Digs.rec (motive := fun _ => Bool) false
      (fun b' x' r _ => cif Nat.beq b b' then cif Nat.beq x x' then ih r else false else false) B) A

/-- The coefficient does not contain the variables. -/
def constC (c : Int × Int × Int) : Bool :=
  Bool.and (Int.beq' c.2.1 0) (Int.beq' c.2.2 0)

/-- The coefficients of the term do not contain the variables. -/
def constTm (m : Tm) : Bool :=
  Bool.and (constC m.c) (List.rec true (fun u _ ih => Bool.and (constC u.2) ih) m.l)

/-- The coefficient of the term is `x (n - 6)` with the digit `n` at the bit `b`. -/
def oneDig (m : Tm) (b : Nat) (x : Int) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun u l _ => List.rec (motive := fun _ => Bool)
    (cif Nat.beq b (Nat.mul (nat_lit 4) u.1) then
      cif Int.beq' u.2.1 x then Int.beq' m.c.1 (Int.mul (-6) x) else false else false)
    (fun _ _ _ => false) l) m.l

/-- The sum of the factors. -/
def Digs.cap (A : Digs) : Nat := Digs.rec (nat_lit 0) (fun _ x _ ih => Nat.add x ih) A

/-- The entry `x` of the table is the term `m`. The number `b` is that of the shift zero, and `fr`
is true if the first variable is allowed. Continues with `0` for a term with the weight one, and
with one plus the number of the bit for a term which is the multiple of a digit. -/
def tmRun (fr : Bool) (b U : Nat) (m : Tm) (x : Term) (k : Nat → Bool) : Bool :=
  let sh : Nat → Bool := fun d => Nat.beq (Nat.add d U) (Nat.add b m.s)
  Term.rec (motive := fun _ => Bool) (fun _ _ => false) (fun _ _ => false)
    (fun d a => cif sh d then cif constTm m then cif Nat.ble a (nat_lit 4096) then
      cif Int.beq' m.c.1 (Int.ofNat a) then
        List.rec (motive := fun _ => Bool) (k (nat_lit 0)) (fun _ _ _ => false) m.l
      else false else false else false else false)
    (fun _ _ => false)
    (fun d b x => cif sh d then cif constTm m then cif Nat.ble x (nat_lit 4096) then
      cif oneDig m b (Int.ofNat x) then k (Nat.succ b) else false else false else false else false)
    (fun d b x => cif sh d then cif constTm m then cif Nat.ble x (nat_lit 4096) then
      cif oneDig m b (Int.neg (Int.ofNat x)) then k (Nat.succ b)
        else false else false else false else false)
    (fun d A B p n => cif sh d then cif constTm m then
      cif Bool.and (Nat.beq p (Int.toNat m.c.1)) (Nat.beq n (Int.toNat (Int.neg m.c.1))) then
        cif Bool.and (A.same (digsL (fun c => Int.toNat c.1) m.l))
            (B.same (digsL (fun c => Int.toNat (Int.neg c.1)) m.l)) then
          cif Bool.and (Nat.ble (Nat.add p (Nat.mul (nat_lit 15) A.cap)) (nat_lit 4096))
              (Nat.ble (Nat.add n (Nat.mul (nat_lit 15) B.cap)) (nat_lit 4096)) then k (nat_lit 0)
          else false else false else false else false else false)
    (fun d w A B => cif sh d then
      cif Nat.beq w (Int.toNat (Int.add (Int.ofNat zeroW) (num3 m.c))) then
        cif Bool.and (A.same (digsL (fun c => Int.toNat (num3 c)) m.l))
            (B.same (digsL (fun c => Int.toNat (Int.neg (num3 c))) m.l)) then
          cif Bool.and (Nat.ble (Nat.add (m.size 0) (Nat.add (m.size 1) (m.size 2)))
              (nat_lit 4096)) (Bool.or fr (Nat.beq (m.size 2) (nat_lit 0))) then k (nat_lit 0)
          else false else false else false else false)
    (fun _ _ _ _ _ => false) false x

/-- The coefficients of the term fit into a word. -/
def sizeTm (m : Tm) : Bool :=
  Bool.and (Nat.blt m.s (nat_lit 2305843009213693952)) (Bool.and (Nat.blt (m.size 0) (2 ^ 30))
    (Bool.and (Nat.blt (m.size 1) (2 ^ 15)) (Nat.blt (m.size 2) (2 ^ 15))))

/-- Continues with the form from which one digit at the bit `b` has been taken. -/
def Digs.take (b : Nat) (A : Digs) : (Digs → Bool) → Bool :=
  Digs.rec (motive := fun _ => (Digs → Bool) → Bool) (fun _ => false)
    (fun b' x r ih k => cif Nat.beq b' b then
      Nat.rec (motive := fun _ => Bool) false (fun x' _ => k (.cons b' x' r)) x
      else ih fun r' => k (.cons b' x r')) A

/-- All factors are zero. -/
def Digs.isZero (A : Digs) : Bool :=
  Digs.rec true (fun _ x _ ih => cif Nat.beq x (nat_lit 0) then ih else false) A

/-- The terms from `q` on are those of the list `t`, and end before `q₁`. There are `c` terms with
the weight one, and `w` counts the others for each digit. -/
def partRun (fr : Bool) (b U : Nat) (look : Nat → Term) (q₁ : Nat) (t : List Tm) :
    Nat → Nat → Digs → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Digs → Bool)
    (fun q c w => cif Nat.beq q q₁ then cif Nat.beq c (nat_lit 0) then w.isZero
      else false else false)
    (fun m _ ih q c w => cif sizeTm m then tmRun fr b U m (look q) fun i =>
      Nat.rec (motive := fun _ => Bool)
        (Nat.rec (motive := fun _ => Bool) false
          (fun c _ => force (Nat.succ q) fun q => ih q c w) c)
        (fun i _ => w.take i fun w => force (Nat.succ q) fun q => ih q c w) i else false) t

/-- **The comparison of the template `o` with a relation of integration by parts.** It has the `n`
terms with the numbers `q, q + 1, …`. -/
def partOk (fr : Bool) (U : Nat) (look : Nat → Term) (o q n c : Nat) (w : Digs) (t : List Tm) :
    Bool :=
  cif Nat.blt o (nat_lit 1048576) then
    cif Nat.ble U (nat_lit 2305843009213693952) then
      force (Nat.mul (Nat.sub (nat_lit 1048576) o) R0) fun b => force (Nat.add q n) fun q₁ =>
        partRun fr b U look q₁ t q c w else false else false

/-- The sum of the weights at the seed `κ`. -/
def wDigs (c : Nat) (w : Digs) (κ : Nat) : Nat :=
  Digs.rec (motive := fun _ => Nat) c (fun b x _ ih => force (dg κ b) fun n =>
    Nat.add ih (Nat.mul x (Nat.add (Nat.sub n (nat_lit 6)) (Nat.sub (nat_lit 6) n)))) w

end

theorem of_cif {p q : Bool} (h : (cif p then q else false) = true) : p = true ∧ q = true := by
  cases p with
  | true => exact ⟨rfl, h⟩
  | false => exact absurd h Bool.false_ne_true

/-! ### Soundness: blocks -/

theorem polyRun_sound {c : Cfg} {r : ℕ} {k : Nat → Nat → Nat → Nat → Bool} :
    ∀ {p : Poly} {v n v' n' : ℕ}, polyRun c r k p v n v' n' = true → (∀ u ∈ p, u.1 ≤ r) ∧
      k (v + c.value posI p) (n + normP posI p) (v' + c.value negI p) (n' + normP negI p) = true
  | [], _, _, _, _, h => ⟨fun _ hu => absurd hu List.not_mem_nil, h⟩
  | (i, j, a) :: p, v, n, v', n', h => by
    obtain ⟨h1, h⟩ := of_cif h
    have hv (f : Int → Nat) : c.value f ((i, j, a) :: p) = f a * (c.X ^ i * c.Y ^ j) +
      c.value f p := rfl
    have hn (f : Int → Nat) : normP f ((i, j, a) :: p) = f a + normP f p := rfl
    have hi : i ≤ r := Nat.le_of_ble_eq_true h1
    rw [hv, hv, hn, hn]
    cases a with
    | ofNat a =>
      obtain ⟨h2, h3⟩ := polyRun_sound (p := p) h
      refine ⟨List.forall_mem_cons.2 ⟨hi, h2⟩, ?_⟩
      have e1 : posI (Int.ofNat a) = a := rfl
      have e2 : negI (Int.ofNat a) = 0 := rfl
      rw [e1, e2, zero_mul, zero_add, zero_add, ← add_assoc, ← add_assoc]
      exact h3
    | negSucc a =>
      obtain ⟨h2, h3⟩ := polyRun_sound (p := p) h
      refine ⟨List.forall_mem_cons.2 ⟨hi, h2⟩, ?_⟩
      have e1 : posI (Int.negSucc a) = 0 := rfl
      have e2 : negI (Int.negSucc a) = a + 1 := rfl
      rw [e1, e2, zero_mul, zero_add, zero_add, ← add_assoc, ← add_assoc]
      exact h3

end ByLabel

open ByLabel

variable {P : Box} {o b : ℕ}

/-- The description of the entry `u` of a block. -/
noncomputable def bkD (P : Box) (o : ℕ) (u : ℕ × Poly) : TermD := TermD.blk P o (u.1 : ℤ) u.2

/-- The number in the table for a shift. -/
theorem shift_toNat (ho : o < 2 ^ 20) {s : ℕ} {d : ℕ} (hd : d = (2 ^ 20 - o) * R0 + s) :
    ((s : ℤ) + (2 ^ 20 - o) * R0).toNat = d := by
  have h : ((2 ^ 20 - o : ℕ) : ℤ) = 2 ^ 20 - o := by rw [Nat.cast_sub ho.le]; push_cast; rfl
  rw [hd, ← h, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast, add_comm]

theorem bkRun_sound (hP : P.ok = true) (hD : P.D ≤ P.S) (ho : o < 2 ^ 20)
    (hb : b = (2 ^ 20 - o) * R0) {u : ℕ × Poly} {x : Term} {k : Nat → Bool}
    (h : bkRun P.cfg (P.S - P.D) b u x k = true) :
    (bkD P o u).d = x.d ∧ (bkD P o u).Runs P.cfg x ∧ (bkD P o u).Good P ∧
      k ((bkD P o u).wt 0) = true := by
  cases x with
  | bk d v q v' q' =>
    obtain ⟨h1, h⟩ := of_cif h
    obtain ⟨h2, h⟩ := of_cif h
    obtain ⟨h3, h⟩ := polyRun_sound h
    obtain ⟨h4, h⟩ := of_cif h
    obtain ⟨h5, h⟩ := of_cif h
    obtain ⟨h6, h⟩ := of_cif h
    obtain ⟨h7, h⟩ := of_cif h
    obtain ⟨h8, h⟩ := of_cif h
    have h4 : v >>> 64 = P.cfg.value posI u.2 :=
      (Nat.eq_of_beq_eq_true h4).trans (Nat.zero_add _)
    have h5 : q = normP posI u.2 :=
      (Nat.eq_of_beq_eq_true h5).trans (Nat.zero_add _)
    have h6 : v' >>> 64 = P.cfg.value negI u.2 :=
      (Nat.eq_of_beq_eq_true h6).trans (Nat.zero_add _)
    have h7 : q' = normP negI u.2 :=
      (Nat.eq_of_beq_eq_true h7).trans (Nat.zero_add _)
    have h8 : q + q' ≤ 68719476736 := Nat.le_of_ble_eq_true h8
    have h2 : u.1 < 4611686018427387904 := Nat.le_of_ble_eq_true h2
    have h1 : d = b + u.1 := Nat.eq_of_beq_eq_true h1
    have hd : (bkD P o u).d = d := shift_toNat ho (hb ▸ h1)
    refine ⟨hd, runs_bk hd h4 h5 h6 h7, good_blk hP ho ?_ (fun w hw => ?_) ?_, ?_⟩
    · rw [Nat.abs_cast]
      exact_mod_cast h2
    · have := h3 w hw
      omega
    · rw [← h5, ← h7]
      exact h8
    · rw [force_eq] at h
      have e : (bkD P o u).wt 0 = ((q + q') >>> 12).succ := by
        change 1 + (normP posI u.2 + normP negI u.2) / 4096 = _
        rw [← h5, ← h7, Nat.shiftRight_eq_div_pow, add_comm]
      rw [e]
      exact h
  | _ => exact absurd h Bool.false_ne_true

theorem sideRun_sound (hP : P.ok = true) (hD : P.D ≤ P.S) (ho : o < 2 ^ 20)
    (hb : b = (2 ^ 20 - o) * R0) {look : ℕ → Term} {q₁ w : ℕ} : ∀ {s : Side} {q m : ℕ},
      sideRun P.cfg (P.S - P.D) b look q₁ w s q m = true → q₁ = q + s.length ∧
        (∀ i < s.length, (bkD P o (s.getD i (0, []))).d = (look (q + i)).d ∧
          (bkD P o (s.getD i (0, []))).Runs P.cfg (look (q + i)) ∧
          (bkD P o (s.getD i (0, []))).Good P) ∧
        m + ∑ i ∈ range s.length, (bkD P o (s.getD i (0, []))).wt 0 = w
  | [], _, _, h => by
    obtain ⟨h1, h2⟩ := of_cif h
    exact ⟨(Nat.eq_of_beq_eq_true h1).symm, fun i hi => absurd hi (Nat.not_lt_zero i),
      Nat.eq_of_beq_eq_true h2⟩
  | u :: s, q, m, h => by
    obtain ⟨h1, h2, h3, h⟩ := bkRun_sound hP hD ho hb h
    rw [force_eq, force_eq] at h
    obtain ⟨h4, h5, h6⟩ := sideRun_sound (s := s) hP hD ho hb h
    refine ⟨by rw [h4, List.length_cons]; omega, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact ⟨h1, h2, h3⟩
      · have h7 := h5 i (Nat.lt_of_succ_lt_succ hi)
        rw [show q.succ + i = q + (i + 1) by omega] at h7
        exact h7
    · rw [List.length_cons, sum_range_succ', ← h6]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      change _ = m + (bkD P o u).wt 0 + _
      omega

/-- The polynomials of the labels in a block, without its multiplier. -/
noncomputable def sideF (s : Side) : ℕ →₀ Pol2 :=
  (s.map fun u => Finsupp.single u.1 (polP posI u.2 - polP negI u.2)).sum

theorem blockF_single (P : Box) (g : ℕ) (s : Side) : blockF P [(g, s)] = P.pol g • sideF s := by
  rw [blockF, List.map_singleton, List.sum_singleton, sideF]

/-- **An accepted comparison with a block.** The template is the whole block, for the seed `0`. -/
theorem sideOk_sound (hP : P.ok = true) {look : ℕ → Term} {q n w : ℕ} {s : Side}
    (h : sideOk P look o q n w s = true) :
    n = s.length ∧ o < 2 ^ 20 ∧
      IsTpl P look o q n (fun _ => 0) (fun _ => w) (fun κ => κ = 0) fun _ => sideF s := by
  obtain ⟨h1, h⟩ := of_cif h
  obtain ⟨h2, h⟩ := of_cif h
  rw [force_eq, force_eq, force_eq] at h
  have ho : o < 2 ^ 20 := Nat.le_of_ble_eq_true h1
  obtain ⟨h3, h4, h5⟩ := sideRun_sound hP (Nat.le_of_ble_eq_true h2) ho rfl h
  have hn : n = s.length := Nat.add_left_cancel h3
  subst hn
  refine ⟨rfl, ho, fun i => bkD P o (s.getD i (0, [])), fun i hi => ⟨rfl, h4 i hi⟩, ?_⟩
  rintro κ rfl
  refine ⟨?_, (Nat.zero_add _).symm.trans h5⟩
  rw [sideF, list_sum_range _ (0, [])]
  refine sum_congr rfl fun i _ => ?_
  simp [bkD, TermD.lab, TermD.blk]

end QED.Algebra.RowCert

end
