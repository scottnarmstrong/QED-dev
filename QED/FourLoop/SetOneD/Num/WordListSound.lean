/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordTreeSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomials as lists and with numbers for the monomials

The operations on polynomials of `WordWick` and `WordData`, in terms of the values `V` of the
encoded polynomials: products, derivatives, the monomials without `s` and `wick`.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop

open Sparse

namespace Cod

noncomputable section

/-- The value of a polynomial, if the monomial `l` has the value `g l`. -/
def lin (g : List ℕ → ℝ) (p : Sparse) : ℝ := (p.map fun m => (m.1 : ℝ) * g m.2).sum

@[simp] theorem lin_nil (g : List ℕ → ℝ) : lin g [] = 0 := rfl

@[simp] theorem lin_cons (g : List ℕ → ℝ) (m : ℤ × List ℕ) (p : Sparse) :
    lin g (m :: p) = m.1 * g m.2 + lin g p := by simp [lin]

@[simp] theorem lin_append (g : List ℕ → ℝ) (p q : Sparse) :
    lin g (p ++ q) = lin g p + lin g q := by
  simp [lin]

theorem lin_congr {g g' : List ℕ → ℝ} {p : Sparse} (h : ∀ m ∈ p, g m.2 = g' m.2) :
    lin g p = lin g' p := by
  unfold lin
  congr 1
  exact List.map_congr_left fun m hm => by rw [h m hm]

theorem lin_mul_left (c : ℝ) (g : List ℕ → ℝ) (p : Sparse) :
    lin (fun l => c * g l) p = c * lin g p := by
  induction p with
  | nil => simp
  | cons m p ih => simp only [lin_cons, ih]; ring

theorem lin_add (g g' : List ℕ → ℝ) (p : Sparse) :
    lin (fun l => g l + g' l) p = lin g p + lin g' p := by
  induction p with
  | nil => simp
  | cons m p ih => simp only [lin_cons, ih]; ring

theorem lin_map (g : List ℕ → ℝ) (n : ℤ) (v : List ℕ) (p : Sparse) :
    lin g (p.map fun m => (n * m.1, v ++ m.2)) = n * lin (fun l => g (v ++ l)) p := by
  induction p with
  | nil => simp
  | cons m p ih => simp only [List.map_cons, lin_cons, ih]; push_cast; ring

theorem lin_scale (g : List ℕ → ℝ) (n : ℤ) (v : List ℕ) (p : Sparse) :
    lin g (scale n v p) = n * lin (fun l => g (v ++ l)) p := by
  unfold scale
  split
  · next h => simp [h]
  · exact lin_map g n v p

theorem lin_mul (g : List ℕ → ℝ) (p q : Sparse) :
    lin g (mul p q) = lin (fun a => lin (fun b => g (a ++ b)) q) p := by
  induction p with
  | nil => simp [mul]
  | cons m p ih =>
    have e : mul (m :: p) q = (q.map fun b => (m.1 * b.1, m.2 ++ b.2)) ++ mul p q := rfl
    rw [e, lin_append, ih, lin_map, lin_cons]

theorem lin_swap (g : List ℕ → List ℕ → ℝ) (p q : Sparse) :
    lin (fun a => lin (fun b => g a b) q) p = lin (fun b => lin (fun a => g a b) p) q := by
  induction p with
  | nil =>
    induction q with
    | nil => rfl
    | cons m q ih => simp only [lin_nil, lin_cons, mul_zero, zero_add] at ih ⊢; exact ih
  | cons m p ih => rw [lin_cons, ih, ← lin_mul_left, ← lin_add]; simp only [lin_cons]

theorem lin_flat (g : List ℕ → ℝ) (F : List ℕ → Sparse) (p : Sparse) :
    lin g (p.flatMap fun m => scale m.1 [] (F m.2)) = lin (fun v => lin g (F v)) p := by
  induction p with
  | nil => simp
  | cons m p ih => rw [List.flatMap_cons, lin_append, ih, lin_scale, lin_cons]; rfl

theorem val_lin (x : ℕ → ℝ) (p : Sparse) : val x p = lin (fun l => (l.map x).prod) p := rfl

theorem V_enc (w : ℕ → ℝ) (p : Sparse) : V w (enc p) = lin (fun l => w (cod l)) p := by
  simp only [V, enc, lin, List.map_map]
  rfl

theorem enc_append (p q : Sparse) : enc (p ++ q) = enc p ++ enc q := by simp [enc]

theorem V_enc_mul (w : ℕ → ℝ) (p q : Sparse) :
    V w (enc (mul p q)) = V (fun k => V (fun j => w (k + j)) (enc q)) (enc p) := by
  simp only [V_enc, lin_mul, cod_append]

theorem V_enc_mul' (w : ℕ → ℝ) (p q : Sparse) :
    V w (enc (mul p q)) = V (fun k => V (fun j => w (k + j)) (enc p)) (enc q) := by
  simp only [V_enc, lin_mul, cod_append]
  rw [lin_swap]
  simp only [add_comm]

theorem V_enc_scale (w : ℕ → ℝ) (n : ℤ) (v : List ℕ) (p : Sparse) :
    V w (enc (scale n v p)) = n * V (fun k => w (cod v + k)) (enc p) := by
  simp only [V_enc, lin_scale, cod_append]

/-! ### Lengths -/

/-- All monomials have at most `n` variables. -/
def Len (n : ℕ) (p : Sparse) : Prop := ∀ m ∈ p, m.2.length ≤ n

theorem Len.mono {n n' : ℕ} {p : Sparse} (h : Len n p) (hn : n ≤ n') : Len n' p :=
  fun m hm => (h m hm).trans hn

theorem Len.append {n : ℕ} {p q : Sparse} (h : Len n p) (h' : Len n q) : Len n (p ++ q) :=
  fun m hm => (List.mem_append.1 hm).elim (h m) (h' m)

theorem Len.nil {n : ℕ} : Len n [] := fun _ h => by cases h

theorem Len.scale {n : ℕ} {p : Sparse} (h : Len n p) (c : ℤ) (v : List ℕ) :
    Len (v.length + n) (scale c v p) := by
  unfold Sparse.scale
  split
  · exact .nil
  · intro m hm
    obtain ⟨m', h1, rfl⟩ := List.mem_map.1 hm
    rw [List.length_append]
    exact Nat.add_le_add_left (h m' h1) _

theorem Len.mul {n n' : ℕ} {p q : Sparse} (h : Len n p) (h' : Len n' q) :
    Len (n + n') (mul p q) := by
  intro m hm
  obtain ⟨a, h1, h2⟩ := List.mem_flatMap.1 hm
  obtain ⟨b, h3, rfl⟩ := List.mem_map.1 h2
  rw [List.length_append]
  exact add_le_add (h a h1) (h' b h3)

theorem Len.atZero {n : ℕ} {p : Sparse} (h : Len n p) : Len n (atZero p) :=
  fun m hm => h m (List.mem_filter.1 hm).1

theorem Len.total {n : ℕ} {A : Type} {l : List A} {f : A → Sparse} (h : ∀ a ∈ l, Len n (f a)) :
    Len n (total l f) := fun m hm => by
  obtain ⟨a, h1, h2⟩ := List.mem_flatMap.1 hm
  exact h a h1 m h2

/-- The variables of the monomials of a derivative. -/
theorem mem_diffMon {δ : ℕ → Sparse} : ∀ {v : List ℕ} {m : ℤ × List ℕ}, m ∈ Num.diffMon δ v →
    ∃ i ∈ v, ∃ u ∈ δ i, m.2.length + 1 = u.2.length + v.length ∧ ∀ j ∈ m.2, j ∈ u.2 ∨ j ∈ v
  | [], m, h => by cases h
  | i :: v, m, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨u, h1, h2⟩ := List.mem_flatMap.1 h
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
      subst h2
      refine ⟨i, List.mem_cons_self, u, h1, ?_, fun j hj => ?_⟩
      · simp only [List.length_append, List.length_cons]
        omega
      · exact (List.mem_append.1 hj).imp id (List.mem_cons_of_mem _)
    · rw [scale, ite_eq_right one_ne_zero] at h
      obtain ⟨m', h1, rfl⟩ := List.mem_map.1 h
      obtain ⟨i', h2, u, h3, h4, h5⟩ := mem_diffMon h1
      refine ⟨i', List.mem_cons_of_mem _ h2, u, h3, ?_, fun j hj => ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · rcases List.mem_append.1 hj with h6 | h6
        · rw [List.mem_singleton.1 h6]
          exact .inr List.mem_cons_self
        · exact (h5 j h6).imp id (List.mem_cons_of_mem _)

theorem mem_scale {c : ℤ} {v : List ℕ} {p : Sparse} {m : ℤ × List ℕ} (h : m ∈ scale c v p) :
    ∃ m' ∈ p, m.2 = v ++ m'.2 := by
  unfold scale at h
  split at h
  · cases h
  · obtain ⟨m', h1, rfl⟩ := List.mem_map.1 h
    exact ⟨m', h1, rfl⟩

theorem mem_mul {p q : Sparse} {m : ℤ × List ℕ} (h : m ∈ mul p q) :
    ∃ a ∈ p, ∃ b ∈ q, m.2 = a.2 ++ b.2 := by
  obtain ⟨a, h1, h2⟩ := List.mem_flatMap.1 h
  obtain ⟨b, h3, rfl⟩ := List.mem_map.1 h2
  exact ⟨a, h1, b, h3, rfl⟩

theorem mem_diffS {δ : ℕ → Sparse} {p : Sparse} {m : ℤ × List ℕ} (h : m ∈ Num.diffS δ p) :
    ∃ a ∈ p, ∃ i ∈ a.2, ∃ u ∈ δ i, m.2.length + 1 = u.2.length + a.2.length ∧
      ∀ j ∈ m.2, j ∈ u.2 ∨ j ∈ a.2 := by
  obtain ⟨a, h1, h2⟩ := List.mem_flatMap.1 h
  obtain ⟨m', h3, h4⟩ := mem_scale h2
  obtain ⟨i, h5, u, h6, h7, h8⟩ := mem_diffMon h3
  rw [List.nil_append] at h4
  rw [h4]
  exact ⟨a, h1, i, h5, u, h6, h7, h8⟩

theorem Len.diffS {δ : ℕ → Sparse} {n n' : ℕ} (hδ : ∀ i, Len (n' + 1) (δ i)) {p : Sparse}
    (h : Len n p) : Len (n + n') (Num.diffS δ p) := by
  intro m hm
  obtain ⟨a, h1, i, -, u, h2, h3, -⟩ := mem_diffS hm
  have := h a h1
  have := hδ i u h2
  omega

/-! ### Derivatives -/

theorem V_diffMon {δ : ℕ → Sparse} : ∀ (v : List ℕ) (w : ℕ → ℝ), V w (enc (Num.diffMon δ v)) =
    (v.map fun i => V (fun j => w (cod v - pw i + j)) (enc (δ i))).sum
  | [], _ => rfl
  | i :: v, w => by
    have e : Num.diffMon δ (i :: v) = mul (δ i) [(1, v)] ++ scale 1 [i] (Num.diffMon δ v) := rfl
    have e1 (j : ℕ) : pw i + cod v - pw i + j = cod v + j := by rw [Nat.add_sub_cancel_left]
    rw [e, enc_append, V_append, V_enc_mul', V_enc_scale, V_diffMon v, List.map_cons,
      List.sum_cons]
    congr 1
    · change ((1 : ℤ) : ℝ) * V (fun j => w (cod v + j)) (enc (δ i)) + 0 =
        V (fun j => w (pw i + cod v - pw i + j)) (enc (δ i))
      simp only [e1]
      simp
    · rw [Int.cast_one, one_mul]
      refine congrArg List.sum (List.map_congr_left fun j hj => V_congr fun m _ => ?_)
      have h1 := pw_le hj
      change w (pw i + 0 + (cod v - pw j + m.2)) = w (pw i + cod v - pw j + m.2)
      congr 1
      omega

theorem sum_single {F : ℕ → ℝ} (a : ℕ) : ∀ I : List ℕ, I.Nodup →
    (I.map fun i => (if a = i then 1 else 0 : ℝ) * F i).sum = if a ∈ I then F a else 0
  | [], _ => by simp
  | i :: I, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons, sum_single a I h.2]
    by_cases h1 : a = i
    · subst h1
      simp [h.1]
    · simp [h1]

/-- A sum over the variables of a monomial, from the powers. -/
theorem sum_count {F : ℕ → ℝ} {I : List ℕ} (hI : I.Nodup) : ∀ v : List ℕ,
    (∀ i ∈ v, i ∉ I → F i = 0) →
      (v.map F).sum = (I.map fun i => (v.count i : ℝ) * F i).sum
  | [], _ => by simp
  | a :: v, h => by
    rw [List.map_cons, List.sum_cons, sum_count hI v fun i hi => h i (List.mem_cons_of_mem _ hi)]
    have e : (I.map fun i => ((a :: v).count i : ℝ) * F i) = I.map fun i =>
        (v.count i : ℝ) * F i + (if a = i then 1 else 0 : ℝ) * F i := by
      refine List.map_congr_left fun i _ => ?_
      rw [List.count_cons]
      by_cases h1 : a = i
      · simp [h1]
        ring
      · simp [h1]
    rw [e, List.sum_map_add, sum_single a I hI]
    split
    · ring
    · next h1 => rw [h a List.mem_cons_self h1]; ring

theorem V_diffS {δ : ℕ → Sparse} {I : List ℕ} (hI : I.Nodup) {p : Sparse} (hp : Len 65535 p)
    (h : ∀ m ∈ p, ∀ i ∈ m.2, i ∉ I → δ i = []) (w : ℕ → ℝ) : V w (enc (Num.diffS δ p)) =
      V (fun k => diffV (I.map fun i => (hi i, pw i, enc (δ i))) k w) (enc p) := by
  rw [V_enc, V_enc, Num.diffS, lin_flat]
  refine lin_congr fun m hm => ?_
  rw [← V_enc, V_diffMon, sum_count hI _ fun i h1 h2 => by rw [h m hm i h1 h2]; rfl, diffV,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  rw [← cod_dig (Nat.lt_succ_of_le (hp m hm)) i]
  rfl

/-! ### The monomials without the variable `9` -/

theorem atZero_append (p q : Sparse) : atZero (p ++ q) = atZero p ++ atZero q :=
  List.filter_append ..

theorem mem_atZero {p : Sparse} {m : ℤ × List ℕ} : m ∈ atZero p ↔ m ∈ p ∧ 9 ∉ m.2 := by
  simp [atZero, List.mem_filter]

theorem atZero_eq_nil {p : Sparse} (h : ∀ m ∈ p, 9 ∈ m.2) : atZero p = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun m hm => (mem_atZero.1 hm).2 (h m (mem_atZero.1 hm).1)

theorem atZero_eq_self {p : Sparse} (h : ∀ m ∈ p, 9 ∉ m.2) : atZero p = p :=
  List.filter_eq_self.2 fun m hm => by simpa using h m hm

theorem atZero_map {v : List ℕ} (h : 9 ∉ v) (c : ℤ) (p : Sparse) :
    atZero (p.map fun m => (c * m.1, v ++ m.2)) = (atZero p).map fun m => (c * m.1, v ++ m.2) := by
  rw [atZero, List.filter_map]
  congr 1
  refine List.filter_congr fun m _ => ?_
  simp [h]

theorem atZero_scale {v : List ℕ} (h : 9 ∉ v) (c : ℤ) (p : Sparse) :
    atZero (scale c v p) = scale c v (atZero p) := by
  unfold scale
  split
  · rfl
  · exact atZero_map h c p

theorem atZero_mul {q : Sparse} (h : ∀ m ∈ q, 9 ∉ m.2) (p : Sparse) :
    atZero (mul q p) = mul q (atZero p) := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    have e (p : Sparse) : mul (a :: q) p =
      (p.map fun b => (a.1 * b.1, a.2 ++ b.2)) ++ mul q p := rfl
    rw [e, e, atZero_append, atZero_map (h a List.mem_cons_self),
      ih fun m hm => h m (List.mem_cons_of_mem _ hm)]

theorem atZero_diffMon {δ : ℕ → Sparse} (h9 : δ 9 = []) (h : ∀ i, ∀ m ∈ δ i, 9 ∉ m.2) :
    ∀ v : List ℕ, atZero (Num.diffMon δ v) = if 9 ∈ v then [] else Num.diffMon δ v
  | [] => rfl
  | i :: v => by
    have e : Num.diffMon δ (i :: v) = mul (δ i) [(1, v)] ++ scale 1 [i] (Num.diffMon δ v) := rfl
    by_cases hi : i = 9
    · subst hi
      rw [ite_eq_left List.mem_cons_self]
      refine atZero_eq_nil fun m hm => ?_
      rw [e, h9] at hm
      obtain ⟨m', -, h2⟩ := mem_scale (List.mem_append.1 hm |>.resolve_left fun h => by cases h)
      rw [h2]
      exact List.mem_append_left _ (List.mem_singleton.2 rfl)
    · have h9i : 9 ∉ [i] := fun h => hi (List.mem_singleton.1 h).symm
      rw [e, atZero_append, atZero_mul (h i), atZero_scale h9i, atZero_diffMon h9 h v]
      by_cases hv : 9 ∈ v
      · rw [ite_eq_left hv, ite_eq_left (List.mem_cons_of_mem _ hv), atZero_eq_nil fun m hm => by
          rw [List.mem_singleton.1 hm]
          exact hv]
        simp [mul, scale]
      · rw [ite_eq_right hv,
          ite_eq_right fun h => (List.mem_cons.1 h).elim (fun h => hi h.symm) hv,
          atZero_eq_self fun m hm => by
            rw [List.mem_singleton.1 hm]
            exact hv]

theorem atZero_diffS {δ : ℕ → Sparse} (h9 : δ 9 = []) (h : ∀ i, ∀ m ∈ δ i, 9 ∉ m.2) (p : Sparse) :
    atZero (Num.diffS δ p) = Num.diffS δ (atZero p) := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    have e (m : ℤ × List ℕ) (p : Sparse) :
      Num.diffS δ (m :: p) = scale m.1 [] (Num.diffMon δ m.2) ++ Num.diffS δ p := rfl
    have e1 : atZero (m :: p) = if 9 ∈ m.2 then atZero p else m :: atZero p := by
      rw [atZero, List.filter_cons]
      by_cases h1 : 9 ∈ m.2 <;> simp [h1, atZero]
    rw [e, atZero_append, atZero_scale (by simp), atZero_diffMon h9 h, ih, e1]
    split
    · simp [scale]
    · rw [e]

theorem V_atZero {p : Sparse} (hp : Len 65535 p) (w : ℕ → ℝ) : V w (enc (atZero p)) =
    V (fun k => if dig k 9 = 0 then w k else 0) (enc p) := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    have h1 := cod_dig (Nat.lt_succ_of_le (hp m List.mem_cons_self)) 9
    have ih := ih fun m hm => hp m (List.mem_cons_of_mem _ hm)
    have e2 (m : ℤ × List ℕ) (p : Sparse) : enc (m :: p) = (m.1, cod m.2) :: enc p := rfl
    by_cases h2 : 9 ∈ m.2
    · have e : atZero (m :: p) = atZero p := by rw [atZero, List.filter_cons]; simp [h2, atZero]
      rw [e, ih, e2, V_cons]
      have h3 : dig (cod m.2) 9 ≠ 0 := by
        rw [h1]
        exact (List.count_pos_iff.2 h2).ne'
      simp [h3]
    · have e : atZero (m :: p) = m :: atZero p := by
        rw [atZero, List.filter_cons]
        simp [h2, atZero]
      rw [e, e2, e2, V_cons, V_cons, ih]
      have h3 : dig (cod m.2) 9 = 0 := by
        rw [h1]
        exact List.count_eq_zero.2 h2
      simp [h3]

/-! ### The polynomial of a list of scalar products -/

open Num

theorem covV_mem {L a b : ℕ} (hL : L ≤ 3) {m : ℤ × List ℕ} (h : m ∈ covV L a b) :
    ∃ i ≤ 5, m.2 = [i] := by
  unfold covV at h
  split at h
  · next h1 =>
    rw [List.mem_singleton.1 h]
    obtain ⟨h1, h2⟩ := h1
    refine ⟨covIx a b, ?_, rfl⟩
    have h1 : a < 3 := by omega
    have h2 : b < 3 := by omega
    interval_cases a <;> interval_cases b <;> decide
  · cases h

theorem meanV_mem {L a : ℕ} (hL : L ≤ 3) {m : ℤ × List ℕ} (h : m ∈ meanV L a) :
    m.2 = [] ∨ ∃ i, i ≤ 8 ∧ m.2 = [i] := by
  unfold meanV at h
  split at h
  · next h1 =>
    rw [List.mem_singleton.1 h]
    exact .inr ⟨6 + a, by omega, rfl⟩
  · rw [List.mem_singleton.1 h]
    exact .inl rfl

theorem covD_mem {L a b c e : ℕ} (hL : L ≤ 3) {m : ℤ × List ℕ} (h : m ∈ covD L a b c e) :
    ∃ i ≤ 5, ∃ j ≤ 5, m.2 = [i, j] := by
  rcases List.mem_append.1 h with h | h <;>
  · obtain ⟨u, h1, v, h2, h3⟩ := mem_mul h
    obtain ⟨i, hi, e1⟩ := covV_mem hL h1
    obtain ⟨j, hj, e2⟩ := covV_mem hL h2
    exact ⟨i, hi, j, hj, by rw [h3, e1, e2]; rfl⟩

theorem meanD_mem {L a b c : ℕ} (hL : L ≤ 3) {m : ℤ × List ℕ} (h : m ∈ meanD L a b c) :
    m.2.length ≤ 2 ∧ 9 ∉ m.2 := by
  rcases List.mem_append.1 h with h | h <;>
  · obtain ⟨u, h1, v, h2, h3⟩ := mem_mul h
    obtain ⟨i, hi, e1⟩ := covV_mem hL h1
    rcases meanV_mem hL h2 with e2 | ⟨j, hj, e2⟩
    · rw [h3, e1, e2]
      simp
      omega
    · rw [h3, e1, e2]
      simp
      omega

theorem varD_mem {L a b i : ℕ} (hL : L ≤ 3) {m : ℤ × List ℕ} (h : m ∈ varD L a b i) :
    m.2.length ≤ 2 ∧ 9 ∉ m.2 ∧ (i ≤ 5 → ∀ j ∈ m.2, j ≤ 5) := by
  have key {c e : ℕ} (h : m ∈ covD L a b c e) :
      m.2.length ≤ 2 ∧ 9 ∉ m.2 ∧ (i ≤ 5 → ∀ j ∈ m.2, j ≤ 5) := by
    obtain ⟨i, hi, j, hj, e⟩ := covD_mem hL h
    rw [e]
    refine ⟨le_rfl, by simp; omega, fun _ k hk => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  unfold varD at h
  split at h
  iterate 6 exact key h
  iterate 3 exact ⟨(meanD_mem hL h).1, (meanD_mem hL h).2, fun h => by omega⟩
  · obtain ⟨m', h1, e⟩ := mem_scale h
    obtain ⟨u, h2, v, h3, e1⟩ := mem_mul h1
    rw [e, e1]
    rcases meanV_mem hL h2 with e2 | ⟨j, hj, e2⟩ <;>
    rcases meanV_mem hL h3 with e3 | ⟨k, hk, e3⟩ <;>
    · rw [e2, e3]
      refine ⟨by simp, by simp; try omega, fun h => by omega⟩
  · cases h

theorem varD_nil {L a b i : ℕ} (h : i ∉ [0, 1, 2, 3, 4, 5, 6, 7, 8, 11]) : varD L a b i = [] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold varD
  split
  all_goals first | omega | rfl

theorem covV_len {L a b : ℕ} : Len 1 (covV L a b) := by
  unfold covV
  split
  · exact fun m hm => by rw [List.mem_singleton.1 hm]; rfl
  · exact .nil

theorem meanV_len {L a : ℕ} : Len 1 (meanV L a) := by
  unfold meanV
  split
  · exact fun m hm => by rw [List.mem_singleton.1 hm]; rfl
  · exact fun m hm => by rw [List.mem_singleton.1 hm]; exact Nat.zero_le _

theorem wick_len {L : ℕ} (hL : L ≤ 3) : ∀ l : List (ℕ × ℕ), Len (3 * l.length) (wick L l)
  | [] => fun m hm => by rw [List.mem_singleton.1 hm]; exact Nat.zero_le _
  | p :: l => by
    have ih := wick_len hL l
    refine ((((covV_len.scale 1 [10]).mul ih).mono ?_).append
      ((((meanV_len.mul meanV_len).scale 2 [9]).mul ih).mono ?_)).append
      ((ih.diffS (n' := 1) fun i m hm => (varD_mem hL hm).1).mono ?_) <;>
    · simp only [List.length_cons, List.length_nil]
      omega

/-- **A step of `wick`.** -/
theorem V_wickOne {L a b : ℕ} {p : Sparse} (hp : Len 65535 p) (w : ℕ → ℝ) :
    V w (enc (wickOne L a b p)) = V (fun k => V (fun j => w (k + j)) (stepG L a b).1 +
      diffV (stepG L a b).2 k w) (enc p) := by
  rw [V_add, wickOne, enc_append, V_append, stepG]
  congr 1
  · rw [enc_append, V_append, V_enc_mul', V_enc_mul', ← V_add]
    simp only [enc_append, V_append]
  · exact V_diffS (by decide) hp (fun m _ i _ h => varD_nil h) w

theorem Gives.wick {L : ℕ} (hL : L ≤ 3) : ∀ {l : List (ℕ × ℕ)}, l.length ≤ 1000 →
    Gives (wickC (stepG L) (prods.map fun p => stepG L p.1 p.2) l) fun w => V w (enc (wick L l))
  | [], _ => ⟨[(1, 0)], fun _ => rfl, fun _ => rfl⟩
  | p :: l, h => by
    rw [List.length_cons] at h
    refine (Gives.wick hL (l := l) (by omega)).comp fun q hq => ?_
    rw [look_eq]
    refine (bindF_eq (wickS_op _) q).congr fun w => ?_
    rw [hq]
    exact (V_wickOne ((wick_len hL l).mono (by omega)) w).symm

/-- A step of `wick` at rest. -/
def wickR (L a b : ℕ) (p : Sparse) : Sparse :=
  mul (scale 1 [10] (covV L a b)) p ++ diffS (varD L a b) p

theorem atZero_wickOne {L a b : ℕ} (hL : L ≤ 3) (p : Sparse) :
    atZero (wickOne L a b p) = wickR L a b (atZero p) := by
  have h1 : ∀ m ∈ scale 1 [10] (covV L a b), 9 ∉ m.2 := fun m hm => by
    obtain ⟨m', h1, e⟩ := mem_scale hm
    obtain ⟨i, hi, e1⟩ := covV_mem hL h1
    rw [e, e1]
    simp
    omega
  have h2 : atZero (mul (scale 2 [9] (mul (meanV L a) (meanV L b))) p) = [] := by
    refine atZero_eq_nil fun m hm => ?_
    obtain ⟨u, h3, v, -, e⟩ := mem_mul hm
    obtain ⟨m', -, e1⟩ := mem_scale h3
    rw [e, e1]
    simp
  rw [wickOne, atZero_append, atZero_append, atZero_mul h1, h2, List.append_nil, wickR,
    atZero_diffS rfl fun i m hm => (varD_mem hL hm).2.1]

/-- The variables at rest. -/
theorem wick_low {L : ℕ} (hL : L ≤ 3) : ∀ (l : List (ℕ × ℕ)), ∀ m ∈ atZero (wick L l),
    ∀ i ∈ m.2, i ≤ 5 ∨ i = 10
  | [], m, hm, i, hi => by
    rw [List.mem_singleton.1 (mem_atZero.1 hm).1] at hi
    cases hi
  | p :: l, m, hm, i, hi => by
    have ih := wick_low hL l
    rw [wick, atZero_wickOne hL] at hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨u, h1, v, h2, e⟩ := mem_mul hm
      obtain ⟨u', h3, e1⟩ := mem_scale h1
      obtain ⟨k, hk, e2⟩ := covV_mem hL h3
      rw [e, e1, e2] at hi
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hi
      rcases hi with rfl | rfl | hi
      · exact .inr rfl
      · exact .inl hk
      · exact ih v h2 i hi
    · obtain ⟨u, h1, j, h2, v, h3, -, h4⟩ := mem_diffS hm
      rcases h4 i hi with h5 | h5
      · rcases ih u h1 j h2 with h6 | rfl
        · exact .inl ((varD_mem hL h3).2.2 h6 i h5)
        · cases h3
      · exact ih u h1 i h5

theorem Gives.wickR {L : ℕ} (hL : L ≤ 3) : ∀ {l : List (ℕ × ℕ)}, l.length ≤ 1000 →
    Gives (wickC (stepR L) (prods.map fun p => stepR L p.1 p.2) l) fun w =>
      V w (enc (atZero (Num.wick L l)))
  | [], _ => ⟨[(1, 0)], fun _ => rfl, fun _ => rfl⟩
  | p :: l, h => by
    rw [List.length_cons] at h
    refine (Gives.wickR hL (l := l) (by omega)).comp fun q hq => ?_
    rw [look_eq]
    refine (bindF_eq (wickS_op _) q).congr fun w => ?_
    rw [hq, V_add, Num.wick, atZero_wickOne hL, Cod.wickR, enc_append, V_append, V_enc_mul']
    congr 1
    refine (V_diffS (I := [0, 1, 2, 3, 4, 5]) (by decide)
      (((wick_len hL l).mono (by omega)).atZero) (fun m hm i hi h => ?_) w).symm
    have h1 := wick_low hL l m hm i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    have h2 : i = 10 := by omega
    subst h2
    rfl

end

end Cod

end QED.FourLoop.QuenchedLoop
end
