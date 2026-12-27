/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Pass
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact certificates: the reduction

`QED.Algebra.CompactCert.Checks.reduction` is the theorem for the use of a certificate. Let `I` be a
function on index vectors with values in a commutative ring, such that

* `I` satisfies the relation of every row at its index vector (`rowSum = 0`), and
* `I` vanishes at the index vectors of the rows' terms which lie in a listed sector (`ZeroAt`).

If the checks pass, then `q Σ t_l I(l) = Σ N_m I(M_m)`, with the polynomials `q`, `t_l`, `N_m` which
are written in the statement. The checks are computed by the kernel. The multipliers of the
relations, and the way in which they are found, do not enter the statement.
-/

@[expose] public section

namespace QED.Algebra.CompactCert

/-! ### Polynomials as lists of monomials -/

section Poly

variable {K : Type*} [CommRing K]

/-- The value of a polynomial at a point. -/
def Poly3.eval (p : Poly3) (x y z : K) : K :=
  (p.map fun u => (u.2.2.2 : K) * x ^ u.1 * y ^ u.2.1 * z ^ u.2.2.1).sum

/-- The coefficient of a monomial. -/
def Poly3.coef (p : Poly3) (i j k : ℕ) : ℤ :=
  (p.map fun u => if u.1 = i ∧ u.2.1 = j ∧ u.2.2.1 = k then u.2.2.2 else 0).sum

/-- The product. -/
def Poly3.mul (q p : Poly3) : Poly3 :=
  q.flatMap fun u => p.map fun w =>
    (u.1 + w.1, u.2.1 + w.2.1, u.2.2.1 + w.2.2.1, u.2.2.2 * w.2.2.2)

theorem Poly3.eval_mul (q p : Poly3) (x y z : K) :
    (q.mul p).eval x y z = q.eval x y z * p.eval x y z := by
  rw [Poly3.mul, Poly3.eval, sum_flatMap, Poly3.eval, Poly3.eval, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
  simp only [Function.comp_apply]
  push_cast
  ring

theorem Poly3.norm_cons (u : ℕ × ℕ × ℕ × ℤ) (p : Poly3) :
    Poly3.norm (u :: p) = u.2.2.2.natAbs + Poly3.norm p := rfl

theorem Poly3.norm_append : ∀ p q : Poly3, Poly3.norm (p ++ q) = Poly3.norm p + Poly3.norm q
  | [], q => by rw [List.nil_append, show Poly3.norm [] = 0 from rfl, zero_add]
  | u :: p, q => by rw [List.cons_append, norm_cons, norm_cons, norm_append p q, add_assoc]

theorem Poly3.norm_mul (q p : Poly3) : (q.mul p).norm = q.norm * p.norm := by
  induction q with
  | nil => simp [Poly3.mul, Poly3.norm]
  | cons u q ih =>
    have e : Poly3.mul (u :: q) p = (p.map fun w =>
      (u.1 + w.1, u.2.1 + w.2.1, u.2.2.1 + w.2.2.1, u.2.2.2 * w.2.2.2)) ++
        Poly3.mul q p := rfl
    rw [e, norm_append, ih, norm_cons, add_mul]
    refine congrArg (· + _) ?_
    clear e ih
    induction p with
    | nil => rfl
    | cons w p ih => rw [List.map_cons, norm_cons, norm_cons, ih, Int.natAbs_mul, mul_add]

theorem Poly3.abs_coef_le (i j k : ℕ) : ∀ p : Poly3, |p.coef i j k| ≤ p.norm
  | [] => by simp [Poly3.coef, Poly3.norm]
  | u :: p => by
    have ih := abs_coef_le i j k p
    have e : Poly3.coef (u :: p) i j k =
      (if u.1 = i ∧ u.2.1 = j ∧ u.2.2.1 = k then u.2.2.2 else 0) + Poly3.coef p i j k := by
        simp [Poly3.coef]
    rw [e, norm_cons]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs <;> simp

theorem Poly3.degLe_iff {a b c : ℕ} : ∀ p : Poly3, p.degLe a b c = true ↔
    ∀ u ∈ p, u.1 ≤ a ∧ u.2.1 ≤ b ∧ u.2.2.1 ≤ c
  | [] => by simp [Poly3.degLe]
  | u :: p => by
    have e : Poly3.degLe a b c (u :: p) = ((Nat.ble u.1 a && (Nat.ble u.2.1 b &&
      Nat.ble u.2.2.1 c)) && Poly3.degLe a b c p) := rfl
    rw [e, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, degLe_iff p, Nat.ble_eq,
      Nat.ble_eq, Nat.ble_eq, List.forall_mem_cons]

theorem Poly3.boxSum_coef {D E F : ℕ} (x y z : K) : ∀ p : Poly3,
    (∀ u ∈ p, u.1 < D ∧ u.2.1 < E ∧ u.2.2.1 < F) →
      boxSum D E F p.coef x y z = p.eval x y z
  | [], _ => boxSum_zero D E F x y z
  | u :: p, h => by
    have ih := boxSum_coef x y z p fun v hv => h v (List.mem_cons_of_mem _ hv)
    obtain ⟨h1, h2, h3⟩ := h u List.mem_cons_self
    have e : Poly3.coef (u :: p) = fun i j k =>
      (if u.1 = i ∧ u.2.1 = j ∧ u.2.2.1 = k then u.2.2.2 else 0) + Poly3.coef p i j k := by
        funext i j k; simp [Poly3.coef]
    have e2 : Poly3.eval (u :: p) x y z =
      (u.2.2.2 : K) * x ^ u.1 * y ^ u.2.1 * z ^ u.2.2.1 + Poly3.eval p x y z := by simp [Poly3.eval]
    rw [e, boxSum_add, ih, e2]
    refine congrArg (· + _) ?_
    unfold boxSum
    rw [Finset.sum_eq_single_of_mem u.2.2.1 (Finset.mem_range.2 h3),
      Finset.sum_eq_single_of_mem u.2.1 (Finset.mem_range.2 h2),
      Finset.sum_eq_single_of_mem u.1 (Finset.mem_range.2 h1)]
    · simp
    · intro i _ hi; simp [hi.symm]
    · intro j _ hj; simp [hj.symm]
    · intro k _ hk; simp [hk.symm]

theorem Poly3.at2_eq (a b c : ℕ) : ∀ p : Poly3,
    p.at2 a b c = p.eval ((2 : ℤ) ^ a) (2 ^ b) (2 ^ c)
  | [] => rfl
  | u :: p => by
    have e : Poly3.at2 a b c (u :: p) = u.2.2.2 *
      ((1 <<< (a * u.1 + b * u.2.1 + c * u.2.2.1) : ℕ) : ℤ) + Poly3.at2 a b c p := rfl
    rw [e, at2_eq a b c p, Nat.one_shiftLeft]
    simp only [Poly3.eval, List.map_cons, List.sum_cons, Int.cast_id]
    push_cast
    rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul]
    ring

theorem boxSum_diff {P : Box} (g : ℕ) {q p : Poly3}
    (hdeg : ∀ u ∈ q.mul p, u.1 < P.D ∧ u.2.1 < P.E ∧ u.2.2.1 < P.F) (x y z : K) :
    boxSum P.D P.E P.F (fun i j k => P.coeff g i j k + -1 * (q.mul p).coef i j k) x y z =
      P.val g x y z - q.eval x y z * p.eval x y z := by
  rw [boxSum_add, boxSum_smul, Poly3.boxSum_coef x y z _ hdeg, Poly3.eval_mul, Box.val]
  push_cast; ring

/-- The check `prodOk` identifies the polynomial read off from `g`. -/
theorem prodOk_sound {P : Box} (hP : P.ok = true) {q p : Poly3} {a b c g : ℕ}
    (hq : q.degLe a b c = true)
    (h : prodOk P (q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E)) q.norm a b c p g = true)
    (x y z : K) : P.val g x y z = q.eval x y z * p.eval x y z := by
  have h' : ((Nat.blt a P.D && (Nat.blt b P.E && Nat.blt c P.F)) &&
    (p.degLe (P.D - 1 - a) (P.E - 1 - b) (P.F - 1 - c) &&
      (Nat.blt (4 * (q.norm * p.norm)) (1 <<< P.W) &&
        izero ((P.cfg.norm g : ℤ) - (q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E) *
          p.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E) + (P.cfg.M : ℤ)))))) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq, Poly3.degLe_iff, Nat.one_shiftLeft] at h'
  obtain ⟨⟨ha, hb, hc⟩, hp, hn, hz⟩ := h'
  rw [Poly3.degLe_iff] at hq
  have hz : (P.cfg.norm g : ℤ) - (q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E) *
      p.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E) + (P.cfg.M : ℤ)) = 0 := by
    revert hz
    generalize (P.cfg.norm g : ℤ) - _ = w
    intro hz
    cases w with
    | ofNat n => rw [Nat.eq_of_beq_eq_true (show Nat.beq n 0 = true from hz)]; rfl
    | negSucc n => exact absurd (show false = true from hz) (by simp)
  have hdeg : ∀ u ∈ q.mul p, u.1 < P.D ∧ u.2.1 < P.E ∧ u.2.2.1 < P.F := by
    intro u hu
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    have := hq v hv
    have := hp w hw
    simp only
    omega
  set d : ℕ → ℕ → ℕ → ℤ := fun i j k => P.coeff g i j k + -1 * (q.mul p).coef i j k with hd
  have hsum := fun x y z : ℤ => boxSum_diff (P := P) g hdeg x y z
  have hbig : (2 : ℤ) ^ (P.W * (P.D + 1) * (P.E + 1) * (P.F + 1)) ∣
      boxSum (P.D + 1) (P.E + 1) (P.F + 1) (ext P.D P.E P.F d) ((2 : ℤ) ^ P.W)
        (2 ^ (P.W * (P.D + 1))) (2 ^ (P.W * (P.D + 1) * (P.E + 1))) := by
    rw [boxSum_ext, hsum]
    have h1 := Box.norm_eq hP g
    rw [Poly3.at2_eq, Poly3.at2_eq, h1, Box.M_eq] at hz
    have h2 : P.val g ((2 : ℤ) ^ P.W) (2 ^ str1 P.W P.D) (2 ^ str2 P.W P.D P.E) -
      q.eval ((2 : ℤ) ^ P.W) (2 ^ str1 P.W P.D) (2 ^ str2 P.W P.D P.E) *
      p.eval ((2 : ℤ) ^ P.W) (2 ^ str1 P.W P.D) (2 ^ str2 P.W P.D P.E) = 0 := by linarith
    exact h2 ▸ dvd_zero _
  obtain ⟨hH, hHW⟩ := Box.pos hP
  have hsmall : ∀ i j k, 2 * |ext P.D P.E P.F d i j k| < 2 ^ P.W := by
    intro i j k
    unfold ext
    split_ifs
    · have h1 := Box.abs_coeff_le hP g i j k
      have h2 := Poly3.abs_coef_le i j k (q.mul p)
      rw [Poly3.norm_mul] at h2
      have h3 : (4 : ℤ) * ((q.norm * p.norm : ℕ) : ℤ) < 2 ^ P.W := by exact_mod_cast hn
      have h4 : (2 : ℤ) ^ (P.H - 1 + 16) ≤ 2 ^ P.W := pow_le_pow_right₀ one_le_two (by omega)
      rw [pow_add] at h4
      norm_num at h4
      have h5 : |d i j k| ≤ |P.coeff g i j k| + |(q.mul p).coef i j k| := by
        rw [hd]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [neg_one_mul, abs_neg]
      have h6 : (0 : ℤ) < 2 ^ (P.H - 1) := pow_pos two_pos _
      linarith
    · simp
  have h0 := eq_zero_of_dvd (fun i _ j _ k _ => hsmall i j k) hbig
  have h1 := boxSum_diff (P := P) g hdeg x y z
  rw [← boxSum_ext, boxSum_congr x y z h0, boxSum_zero] at h1
  exact (sub_eq_zero.1 h1.symm)

end Poly

/-! ### The rows of the two sides -/

theorem zeroLab_eq : ∀ N, zeroLab N = 6 * onesN N
  | 0 => rfl
  | N + 1 => by rw [zeroLab_succ, zeroLab_eq N, onesN]; ring

theorem dgt_six : ∀ (N j : ℕ), j < N → dgt (6 * onesN N) j = 6
  | 0, j, hj => absurd hj j.not_lt_zero
  | N + 1, j, hj => by
    rw [onesN]
    rcases j with _ | j
    · rw [dgt_zero]; omega
    · rw [dgt_succ, show 6 * (1 + 16 * onesN N) / 16 = 6 * onesN N by omega]
      exact dgt_six N j (by omega)

theorem dgt_add_mul (o : ℕ) : ∀ (N p j : ℕ), j < N → dgt (o * 16 ^ N + p) j = dgt p j
  | 0, _, j, hj => absurd hj j.not_lt_zero
  | N + 1, p, j, hj => by
    have e : o * 16 ^ (N + 1) + p = 16 * (o * 16 ^ N) + p := by rw [pow_succ']; ring
    rw [e]
    rcases j with _ | j
    · rw [dgt_zero, dgt_zero]; omega
    · rw [dgt_succ, dgt_succ, show (16 * (o * 16 ^ N) + p) / 16 = o * 16 ^ N + p / 16 by omega]
      exact dgt_add_mul o N _ j (by omega)

/-- The row of the relation `o` at a listed index vector. -/
theorem key_eq {N o : ℕ} {sh : List ℤ} (h : shOk 6 N sh = true) :
    opOf N (o * lim N + shPack sh) = o ∧ idx N (o * lim N + shPack sh) = vec N sh := by
  obtain ⟨l, hl, e, hd⟩ := shift_exists le_rfl N sh (zeroLab N) h fun j hj => by
    rw [zeroLab_eq, dgt_six N j hj]; norm_num
  have h1 : zeroLab N < 16 ^ N := by rw [zeroLab_eq, onesN_eq]; omega
  rw [Nat.mod_eq_of_lt h1] at e
  obtain rfl : l = shPack sh := by omega
  rw [lim_eq]
  refine ⟨?_, ?_⟩
  · rw [opOf, add_comm, Nat.add_mul_div_right _ _ (pow_pos (by norm_num) N), Nat.div_eq_of_lt hl,
      zero_add]
  · funext j
    have := (hd j j.2).1
    rw [zeroLab_eq, dgt_six N j j.2] at this
    simp only [idx, vec]
    rw [dgt_add_mul o N _ j j.2, this]
    push_cast; ring

section Use

variable {K : Type*} [CommRing K]

theorem opsOk_iff : ∀ ts : List Term, opsOk ts = true → ∀ t ∈ ts, 2 ≤ t.op
  | [], _ => by simp
  | t :: ts, h => by
    have h' : (Nat.ble 2 t.op && opsOk ts) = true := h
    rw [Bool.and_eq_true, Nat.ble_eq] at h'
    exact List.forall_mem_cons.2 ⟨h'.1, opsOk_iff ts h'.2⟩

theorem vec_replicate (N : ℕ) : vec N (List.replicate N 0) = 0 := by
  funext j
  simp [vec, List.getD_eq_getElem?_getD]

/-- The rows of number 0 and 1. -/
theorem rowSum_units {N : ℕ} {rels : List Term} (h : opsOk rels = true) (I : (Fin N → ℤ) → K)
    (x y z : K) (n : Fin N → ℤ) :
    rowSum (units N ++ rels) 0 I x y z n = I n ∧
      rowSum (units N ++ rels) 1 I x y z n = -I n := by
  have h0 := opsOk_iff rels h
  have f : ∀ o < 2, (rels.filter fun t => t.op = o) = [] := fun o ho =>
    List.filter_eq_nil_iff.2 fun t ht => by have := h0 t ht; simp; omega
  constructor <;>
    simp [rowSum, f, units, Term.coeff, var, comp, vec_replicate]

/-- The contribution of the rows of one side. -/
theorem sideOk_sound {P : Box} (hP : P.ok = true) {N o : ℕ} {keys v : ℕ → ℕ} {q : Poly3}
    {a b c : ℕ} (hq : q.degLe a b c = true) (ts : List Term) (I : (Fin N → ℤ) → K) (x y z : K) :
    ∀ (l : List (List ℤ × Poly3)) (i : ℕ), sideOk P N o keys v
        (q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E)) q.norm a b c l i = true →
      ((List.range l.length).map fun j => P.val (v (i + j)) x y z *
          rowSum ts (opOf N (keys (i + j))) I x y z (idx N (keys (i + j)))).sum =
        (l.map fun u => q.eval x y z * u.2.eval x y z * rowSum ts o I x y z (vec N u.1)).sum
  | [], _, _ => by simp
  | u :: l, i, h => by
    have h' : (((shOk 6 N u.1 && Nat.beq (keys i) (o * lim N + shPack u.1)) &&
      prodOk P (q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E)) q.norm a b c u.2 (v i)) &&
      sideOk P N o keys v (q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E)) q.norm a b c l
        (i + 1)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    have ih := sideOk_sound hP hq ts I x y z l (i + 1) h4
    obtain ⟨e1, e2⟩ := key_eq (o := o) h1
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons, ← ih, List.map_map, add_zero, h2, e1, e2, prodOk_sound hP hq h3]
    refine congrArg₂ (· + ·) rfl (congrArg List.sum (List.map_congr_left fun j _ => ?_))
    simp only [Function.comp_apply, Nat.succ_eq_add_one, show i + (j + 1) = i + 1 + j from
      Nat.add_right_comm i j 1]

theorem unitOk_sound {N o : ℕ} {keys : ℕ → ℕ} (ts : List Term) (I : (Fin N → ℤ) → K) (x y z : K) :
    ∀ (l : List (List ℤ)) (i : ℕ), unitOk N o keys l i = true → ∀ j < l.length,
      rowSum ts (opOf N (keys (i + j))) I x y z (idx N (keys (i + j))) =
        rowSum ts o I x y z (vec N (l.getD j []))
  | [], _, _, j, hj => absurd hj j.not_lt_zero
  | u :: l, i, h, j, hj => by
    have h' : ((shOk 6 N u && Nat.beq (keys i) (o * lim N + shPack u)) &&
      unitOk N o keys l (i + 1)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    rcases j with _ | j
    · obtain ⟨e1, e2⟩ := key_eq (o := o) h1
      rw [add_zero, h2, e1, e2, List.getD_cons_zero]
    · rw [show i + (j + 1) = i + 1 + j from Nat.add_right_comm i j 1, List.getD_cons_succ]
      exact unitOk_sound ts I x y z l (i + 1) h3 j (by simpa using hj)

theorem packOk_sound (P : Box) {N o : ℕ} {keys v : ℕ → ℕ} (ts : List Term)
    (I : (Fin N → ℤ) → K) (x y z : K) :
    ∀ (l : List (List ℤ × ℕ)) (i : ℕ), packOk N o keys v l i = true →
      ((List.range l.length).map fun j => P.val (v (i + j)) x y z *
          rowSum ts (opOf N (keys (i + j))) I x y z (idx N (keys (i + j)))).sum =
        (l.map fun u => P.val u.2 x y z * rowSum ts o I x y z (vec N u.1)).sum
  | [], _, _ => by simp
  | u :: l, i, h => by
    have h' : (((shOk 6 N u.1 && Nat.beq (keys i) (o * lim N + shPack u.1)) &&
      Nat.beq (v i) u.2) && packOk N o keys v l (i + 1)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    obtain ⟨e1, e2⟩ := key_eq (o := o) h1
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
      List.map_cons, List.sum_cons, ← packOk_sound P ts I x y z l (i + 1) h4]
    refine congrArg₂ _ (by rw [add_zero, h2, e1, e2, h3]) (congrArg List.sum ?_)
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one]
    rw [show i + (j + 1) = i + 1 + j from Nat.add_right_comm i j 1]

/-- A check of all entries may be split between the subtrees. -/
theorem and_all {p : ℕ → Bool} {m : ℕ} {a b : Tree} (ha : a.all p = true) (hb : b.all p = true) :
    (Tree.node m a b).all p = true := by
  rw [Tree.all_node, ha, hb]; rfl

/-- The rows of a certificate: the relation and the packed index vector. -/
noncomputable def keysOf (rows : Tree) : ℕ → ℕ := rows.get fun k => k

/-- What the kernel checks for a certificate.

* `P` is the box, `N` the number of indices, `m` a bound for the shifts;
* `rels` are the templates of the relations, with numbers from 2 on, and `zs` the sectors which
  vanish;
* `codes`, `rows` and the columns `ls`, `rest` are the matrix, and the numbers `f w`, for the
  entries `w` of `an`, are the first multipliers;
* `q` and `tg` are the left side of the result, `a, b, c` bound the exponents of `q`, `M` is the
  number of masters, and `ms` is the check of the right side;
* `R` is the number of rows and `n` the number of entries of the matrix.

The check `ms` is `sideOk` for a right side with explicit coefficients (`Checks.reduction`), and
`unitOk` if only the index vectors of the masters are listed (`Checks.reduction_exists`), and
`packOk` if the coefficients are packed in numbers (`Checks.reduction_packed`). -/
structure Checks (P : Box) (m N : ℕ) (rels : List Term) (zs : List ℕ) (codes rows : Tree)
    (f : ℕ → ℕ) (an : Tree) (ls : Layers) (rest : Tree) (q : Poly3) (a b c : ℕ)
    (tg : List (List ℤ × Poly3)) (M R n : ℕ) (ms : (ℕ → ℕ) → Bool) : Prop where
  /-- The sizes and the templates. -/
  small : smallOk P m N rels codes rows q a b c tg.length M R = true
  /-- The columns cancel, and the first rows carry the two sides of the result. -/
  arith : arithOk P codes f an ls rest R (fun v => sideOk P N 1 (rows.get fun k => k) v
    (q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E)) q.norm a b c tg 0 && ms v) = true
  /-- The entries of the columns are entries of the relations. -/
  link : (colsOf ls rest).all (linkCol N (units N ++ rels) zs (rows.get fun k => k)
    (codes.get fun a => a) R) = true
  /-- The number of entries of the columns. -/
  count_cols : (colsOf ls rest).sum cLen = n
  /-- The number of entries of the relations. -/
  count_rows : rows.sum (kept N (units N ++ rels) zs) = n
  /-- The labels of the columns differ. -/
  labels : sortedL (CompactCert.labels (colsOf ls rest)) 0 = true

/-- The function `I` satisfies the relations at the rows from `i₀` to `R`, and vanishes at the index
vectors of their terms which lie in a listed sector. -/
structure Solves {N : ℕ} (rels : List Term) (zs : List ℕ) (rows : Tree) (i₀ R : ℕ)
    (I : (Fin N → ℤ) → K) (x y z : K) : Prop where
  /-- The relations. -/
  rel : ∀ i < R, i₀ ≤ i →
    rowSum (units N ++ rels) (opOf N (keysOf rows i)) I x y z (idx N (keysOf rows i)) = 0
  /-- The zeros. -/
  zero : ∀ i < R, ∀ t ∈ units N ++ rels, t.op = opOf N (keysOf rows i) →
    ZeroAt zs (idx N (keysOf rows i) + vec N t.sh) → I (idx N (keysOf rows i) + vec N t.sh) = 0

theorem relRows_sound {N : ℕ} {keys : ℕ → ℕ} {i : ℕ} : ∀ r, relRows N keys i r = true →
    ∀ j < r, 2 ≤ opOf N (keys (i + j))
  | 0, _, j, hj => absurd hj j.not_lt_zero
  | r + 1, h, j, hj => by
    have h' : (bif Nat.ble (2 * lim N) (keys (i + r)) then relRows N keys i r else false) = true :=
      h
    rw [Bool.cond_eq_ite] at h'
    split_ifs at h' with h1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact relRows_sound r h' j hj
    · rw [Nat.ble_eq, lim_eq] at h1
      exact (Nat.le_div_iff_mul_le (pow_pos (by norm_num) N)).2 h1

section

variable {P : Box} {m N : ℕ} {rels : List Term} {zs : List ℕ} {codes rows : Tree} {f : ℕ → ℕ}
  {an : Tree} {ls : Layers} {rest : Tree} {q : Poly3} {a b c : ℕ}
  {tg : List (List ℤ × Poly3)} {M R n : ℕ} {ms : (ℕ → ℕ) → Bool}

/-- The checks of the sizes and of the columns say that the matrix is the matrix of the
relations. -/
theorem linked_of (hs : smallOk P m N rels codes rows q a b c tg.length M R = true)
    (hlink : (colsOf ls rest).all (linkCol N (units N ++ rels) zs (rows.get fun k => k)
      (codes.get fun a => a) R) = true)
    (hc1 : (colsOf ls rest).sum cLen = n) (hc2 : rows.sum (kept N (units N ++ rels) zs) = n)
    (hlab : sortedL (CompactCert.labels (colsOf ls rest)) 0 = true) :
    Linked m N (units N ++ rels) zs (keysOf rows) (codes.get fun a => a) R
      (colsOf ls rest).toList := by
  simp only [smallOk, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hm⟩, hts⟩, -⟩, hcodes⟩, hrows⟩, hwf⟩, hR⟩, -⟩, -⟩, -⟩ := hs
  have hRlen : rows.toList.length = R := by rw [← Tree.size_eq]; exact hR
  exact
    { hm := hm
      terms := hts
      inner := fun i => by
        obtain ⟨w, hw, e⟩ := rows.get_of_all hrows i; rw [keysOf, e]; exact hw
      codes := fun i => by
        obtain ⟨w, hw, e⟩ := codes.get_of_all hcodes i; rw [e]; exact hw
      link := (Tree.all_iff _ _).1 hlink
      nodup := ((labels_perm _).nodup_iff).1 (sortedL_sound _ _ hlab).2
      count := by
        rw [← Tree.sum_eq, hc1, ← hc2, Tree.sum_eq, ← hRlen]
        have h1 := rows.map_get (fun k => k) hwf
        have h2 := congrArg (List.map (kept N (units N ++ rels) zs)) h1
        rw [List.map_map, List.map_map] at h2
        exact congrArg List.sum h2.symm }

theorem Checks.ops (h : Checks P m N rels zs codes rows f an ls rest q a b c tg M R n ms) :
    opsOk rels = true ∧ P.ok = true := by
  have hs := h.small
  simp only [smallOk, Bool.and_eq_true] at hs
  exact ⟨hs.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.1.1.1.1⟩

theorem solves_of_small (hs : smallOk P m N rels codes rows q a b c tg.length M R = true)
    {I : (Fin N → ℤ) → K} {x y z : K} (hrel : ∀ o, 2 ≤ o → ∀ n, rowSum rels o I x y z n = 0)
    (hzero : ∀ n, ZeroAt zs n → I n = 0) : Solves rels zs rows (tg.length + M) R I x y z := by
  refine ⟨fun i hi hj => ?_, fun i _ t _ _ hz => hzero _ hz⟩
  simp only [smallOk, Bool.and_eq_true] at hs
  have h1 := relRows_sound _ hs.2 (i - (tg.length + M)) (by omega)
  rw [Nat.add_sub_cancel' hj] at h1
  have h2 : opOf N (keysOf rows i) ≠ 0 := by unfold keysOf; omega
  have h3 : opOf N (keysOf rows i) ≠ 1 := by unfold keysOf; omega
  have h4 := hrel (opOf N (keysOf rows i)) h1 (idx N (keysOf rows i))
  rw [rowSum] at h4 ⊢
  rw [List.filter_append, show ((units N).filter fun t => t.op = opOf N (keysOf rows i)) = [] by
    simp [units, h2.symm, h3.symm], List.nil_append]
  exact h4

/-- A function which satisfies the relations at **all** index vectors, and vanishes at all index
vectors in the listed sectors, may be used in the certificate. -/
theorem Checks.solves (h : Checks P m N rels zs codes rows f an ls rest q a b c tg M R n ms)
    {I : (Fin N → ℤ) → K} {x y z : K} (hrel : ∀ o, 2 ≤ o → ∀ n, rowSum rels o I x y z n = 0)
    (hzero : ∀ n, ZeroAt zs n → I n = 0) : Solves rels zs rows (tg.length + M) R I x y z :=
  solves_of_small h.small hrel hzero

/-- The left side of the result is the sum over the rows of the masters. The multipliers `v` do not
depend on `I`. -/
theorem Checks.reduction_rows
    (h : Checks P m N rels zs codes rows f an ls rest q a b c tg M R n ms) :
    ∃ v : ℕ → ℕ, ms v = true ∧ ∀ {K : Type*} [CommRing K] (I : (Fin N → ℤ) → K) (x y z : K),
      Solves rels zs rows (tg.length + M) R I x y z →
      q.eval x y z * (tg.map fun u => u.2.eval x y z * I (vec N u.1)).sum =
        ((List.range M).map fun j => P.val (v (tg.length + j)) x y z *
          rowSum (units N ++ rels) (opOf N (keysOf rows (tg.length + j))) I x y z
            (idx N (keysOf rows (tg.length + j)))).sum := by
  obtain ⟨hs, harith, hlink, hc1, hc2, hlab⟩ := h
  have hL := linked_of hs hlink hc1 hc2 hlab
  simp only [smallOk, Bool.and_eq_true, Nat.ble_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP, -⟩, -⟩, hops⟩, -⟩, -⟩, -⟩, -⟩, hlen⟩, hdeg⟩, -⟩ := hs
  have hcode := hL.codes
  have hlink' := hL.link
  obtain ⟨vals, harith, hside⟩ := arithOk_sound harith fun a ha =>
    ⟨dec_of_link (hlink' a ha), fun u hu => (hL.entry ha hu).1⟩
  rw [Bool.and_eq_true] at hside
  obtain ⟨htg, hms⟩ := hside
  refine ⟨vals, hms, fun {K} _ I x y z hI => ?_⟩
  obtain ⟨hrel, hzero⟩ := hI
  have h1 := hL.transpose I x y z hzero fun i => P.val (vals i) x y z
  have hT : codes.get P.cfg.fn = fun i => P.cfg.fn (codes.get (fun a => a) i) := by
    funext i; exact codes.get_map _ i
  rw [hT] at harith
  rw [List.sum_eq_zero (l := (colsOf ls rest).toList.map _)] at h1
  · -- split the rows
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlen
    rw [List.range_add, List.range_add, List.map_append, List.map_append, List.sum_append,
      List.sum_append, List.map_map, List.map_map] at h1
    have e1 := sideOk_sound hP hdeg (units N ++ rels) I x y z tg 0 htg
    simp only [zero_add] at e1
    have e3 : (List.map ((fun i => P.val (vals i) x y z * rowSum (units N ++ rels)
        (opOf N (keysOf rows i)) I x y z (idx N (keysOf rows i))) ∘
        fun j => tg.length + M + j) (List.range r)).sum = 0 := by
      refine List.sum_eq_zero fun w hw => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
      have hj := List.mem_range.1 hj
      simp only [Function.comp_apply]
      rw [hrel _ (by omega) (by omega), mul_zero]
    have e5 : (List.map (fun i => P.val (vals i) x y z * rowSum (units N ++ rels)
        (opOf N (keysOf rows i)) I x y z (idx N (keysOf rows i))) (List.range tg.length)).sum = _ :=
      e1
    rw [e3, e5, add_zero] at h1
    simp only [(rowSum_units hops I x y z _).2] at h1
    have h2 : (tg.map fun u => q.eval x y z * u.2.eval x y z * -I (vec N u.1)).sum =
        -(q.eval x y z * (tg.map fun u => u.2.eval x y z * I (vec N u.1)).sum) := by
      rw [← neg_mul, ← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun u _ => by ring)
    rw [h2] at h1
    exact neg_add_eq_zero.1 h1.symm
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    rw [colOk_sound hP hcode vals (harith a ha) x y z, zero_mul]

/-- **Use of a certificate, with explicit coefficients.** If the checks pass, and `I` satisfies the
relations at the rows of the certificate and vanishes in the listed sectors, then
`q Σ t_l I(l) = Σ N_m I(M_m)`, with the polynomials written in `tg` and `ms`. -/
theorem Checks.reduction {ms : List (List ℤ × Poly3)}
    (h : Checks P m N rels zs codes rows f an ls rest q a b c tg ms.length R n fun v =>
      sideOk P N 0 (rows.get fun k => k) v (Poly3.at2 P.W (str1 P.W P.D)
        (str2 P.W P.D P.E) [(0, 0, 0, 1)]) (Poly3.norm [(0, 0, 0, 1)]) 0 0 0 ms tg.length)
    (I : (Fin N → ℤ) → K) (x y z : K)
    (hI : Solves rels zs rows (tg.length + ms.length) R I x y z) :
    q.eval x y z * (tg.map fun u => u.2.eval x y z * I (vec N u.1)).sum =
      (ms.map fun u => u.2.eval x y z * I (vec N u.1)).sum := by
  obtain ⟨v, hms, h1⟩ := h.reduction_rows
  rw [h1 I x y z hI]
  have hone : Poly3.degLe 0 0 0 [(0, 0, 0, 1)] = true := rfl
  refine (sideOk_sound h.ops.2 hone (units N ++ rels) I x y z ms tg.length hms).trans ?_
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [(rowSum_units h.ops.1 I x y z _).1]
  simp [Poly3.eval]

/-- **Use of a certificate, with packed coefficients.** The coefficient of the master `u.1` is the
polynomial `P.val u.2`, whose coefficients are the digits of the number `u.2` (`Box.coeff`). -/
theorem Checks.reduction_packed {ms : List (List ℤ × ℕ)}
    (h : Checks P m N rels zs codes rows f an ls rest q a b c tg ms.length R n fun v =>
      packOk N 0 (rows.get fun k => k) v ms tg.length)
    (I : (Fin N → ℤ) → K) (x y z : K)
    (hI : Solves rels zs rows (tg.length + ms.length) R I x y z) :
    q.eval x y z * (tg.map fun u => u.2.eval x y z * I (vec N u.1)).sum =
      (ms.map fun u => P.val u.2 x y z * I (vec N u.1)).sum := by
  obtain ⟨v, hms, h1⟩ := h.reduction_rows
  rw [h1 I x y z hI]
  refine (packOk_sound P (units N ++ rels) I x y z ms tg.length hms).trans ?_
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [(rowSum_units h.ops.1 I x y z _).1]

/-- **Use of a certificate, without the coefficients of the masters.** If the checks pass, there are
integer polynomials `N_m` (read off from the numbers `v (T + m)`, where `T` is the length of `tg`)
such that `q Σ t_l I(l) = Σ N_m I(M_m)` for every `I` which satisfies the relations and vanishes in
the listed sectors. -/
theorem Checks.reduction_exists {ms : List (List ℤ)}
    (h : Checks P m N rels zs codes rows f an ls rest q a b c tg ms.length R n fun _ =>
      unitOk N 0 (rows.get fun k => k) ms tg.length) :
    ∃ v : ℕ → ℕ, ∀ {K : Type*} [CommRing K] (I : (Fin N → ℤ) → K) (x y z : K),
      Solves rels zs rows (tg.length + ms.length) R I x y z →
      q.eval x y z * (tg.map fun u => u.2.eval x y z * I (vec N u.1)).sum =
        ((List.range ms.length).map fun j => P.val (v (tg.length + j)) x y z *
          I (vec N (ms.getD j []))).sum := by
  obtain ⟨v, hms, h1⟩ := h.reduction_rows
  refine ⟨v, fun {K} _ I x y z hI => ?_⟩
  rw [h1 I x y z hI]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have e := unitOk_sound (units N ++ rels) I x y z ms tg.length hms j (List.mem_range.1 hj)
  rw [keysOf, e, (rowSum_units h.ops.1 I x y z _).1]

end

end Use

end QED.Algebra.CompactCert
