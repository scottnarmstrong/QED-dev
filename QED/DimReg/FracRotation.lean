/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracDiv
public import QED.DimReg.FormalTraceTurn
import all QED.DimReg.FracDiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The rotation of the external momentum in values

The derivative of an open line in the external momentum `p` inserts a letter `γ` in each propagator
with `p`. The sum over the directions orthogonal to `p` of this open line, closed with `γ`, has
`d - 1` times the value of the open line without insertion, closed with `p`. The reason is that the
difference is a total derivative: the rotation of all loop momenta in the plane of `p` and of the
open index.

In detail: let `C a` be the components of the function with an open index in front of the word, and
`X v` its product with `v`. The total derivative is the sum over the loop momenta `k i` of
`∑ a, ∂ i a ((p · k i) C a) - ∂ i p (X (k i))`, where `∂ i a` moves `k i` in the direction `k a`.
The derivatives of the propagators give the insertions with the opposite sign. The derivatives of
the trace give a sum over its vectors, and `wordTrace_turn` reduces it to `(d - 1) X p` and to the
vectors which contain `p`; these are a part of the insertions.

* `rot`: the rotation of all loop momenta, as derivations of the field; `rot_dotV`: scalar products
  of vectors without `p` do not change, and `still` is the ring of functions that do not change;
* `sum_insertsC`: the sum over the insertions with any coefficients;
* `value_rotation`: **the identity of the values**, with a factor that does not change.
-/

public section

open Set QED.DimReg.FormalTrace QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.Frac

variable {L N : ℕ} {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {d M : ℝ}

/-- The external momentum as a combination of the generators. -/
@[expose] def extV (L : ℕ) : Fin (L + 1) → ℤ := gen (Fin.last L)

theorem dotV_gram (v w : Fin (L + 1) → ℤ) : dotV v w = gramB dot v w := by
  rw [dotV, gramB]

theorem genV_gram (a : Fin (L + 1)) (v : Fin (L + 1) → ℤ) : genV a v = gramG dot a v := by
  rw [genV, gramG]

theorem genV_gen (a b : Fin (L + 1)) : genV a (gen b) = dot a b := by
  rw [genV_gram, gramG_gen]

theorem dotV_genV (a : Fin (L + 1)) (v : Fin (L + 1) → ℤ) : dotV (gen a) v = genV a v := by
  rw [dotV_gram, gramB_gen, genV_gram]

/-! ### The rotation -/

/-- **The rotation of all loop momenta** in the plane of the external momentum and `k a`. -/
@[expose] noncomputable def rot (a : Fin (L + 1)) : Derivation ℝ (Fld L) (Fld L) :=
  ∑ i : Fin L, dot (Fin.last L) i.castSucc • shift i a -
    ∑ i : Fin L, dot a i.castSucc • shift i (Fin.last L)

theorem rot_apply (a : Fin (L + 1)) (x : Fld L) : rot a x =
    ∑ i : Fin L, dot (Fin.last L) i.castSucc * shift i a x -
      ∑ i : Fin L, dot a i.castSucc * shift i (Fin.last L) x := by
  rw [rot, Derivation.sub_apply, sum_deriv, sum_deriv]

theorem sum_loops (a : Fin (L + 1)) (v : Fin (L + 1) → ℤ) :
    ∑ i : Fin L, dot a i.castSucc * (v i.castSucc : Fld L) =
      genV a v - (v (Fin.last L) : Fld L) * dot a (Fin.last L) := by
  rw [genV, Fin.sum_univ_castSucc, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The rotation of a scalar product. -/
theorem rot_dotV (a : Fin (L + 1)) (v w : Fin (L + 1) → ℤ) : rot a (dotV v w) =
    (v (Fin.last L) : Fld L) * (genV a w + dot a (Fin.last L) * genV (Fin.last L) w) +
      (w (Fin.last L) : Fld L) * (genV a v + dot a (Fin.last L) * genV (Fin.last L) v) := by
  have h (b c : Fin (L + 1)) : ∑ i : Fin L, dot b i.castSucc * shift i c (dotV v w) =
      (genV b v - (v (Fin.last L) : Fld L) * dot b (Fin.last L)) * genV c w +
        (genV b w - (w (Fin.last L) : Fld L) * dot b (Fin.last L)) * genV c v := by
    rw [← sum_loops, ← sum_loops, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [shift_dotV]; ring
  rw [rot_apply, h, h, dot_last]
  ring

theorem rot_lineV (a : Fin (L + 1)) (v : Fin (L + 1) → ℤ) : rot a (lineV M v) =
    2 * ((v (Fin.last L) : Fld L) *
      (genV a v + dot a (Fin.last L) * genV (Fin.last L) v)) := by
  rw [lineV, map_add, rot_dotV, ← map_pow, Derivation.map_algebraMap]
  ring

/-- The rotation of the product of the lines. -/
theorem rot_denom (a : Fin (L + 1)) {s : List (Factor (Fin (L + 1) → ℤ))} (hs : denom M s ≠ 0) :
    rot a (denom M s) = denom M s * overP (fun v => 2 * (v (Fin.last L) : Fld L) *
      (lineV M v)⁻¹ * (genV a v + dot a (Fin.last L) * genV (Fin.last L) v)) s := by
  induction s with
  | nil => simp [denom, overP]
  | cons y s ih =>
    rcases y with y | v
    · rw [denom_site] at hs ⊢
      exact ih hs
    · rw [denom_prop] at hs ⊢
      have h1 := left_ne_zero_of_mul hs
      rw [Derivation.leibniz, ih (right_ne_zero_of_mul hs), rot_lineV, overP, smul_eq_mul,
        smul_eq_mul]
      field_simp
      ring

/-- **The functions that do not change** if all loop momenta are rotated. -/
@[expose] noncomputable def still (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) :
    Subring (Fld L) where
  carrier := {x | x ∈ reg u m univ ∧ ∀ a, rot a x = 0}
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, fun a => by
    rw [Derivation.leibniz, hx.2, hy.2, smul_zero, smul_zero, add_zero]⟩
  one_mem' := ⟨one_mem _, fun _ => Derivation.map_one_eq_zero _⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun a => by rw [map_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun _ => map_zero _⟩
  neg_mem' hx := ⟨neg_mem hx.1, fun a => by rw [map_neg, hx.2, neg_zero]⟩

theorem still_real (r : ℝ) : algebraMap ℝ (Fld L) r ∈ still u m :=
  ⟨(reg u m univ).algebraMap_mem r, fun _ => Derivation.map_algebraMap _ _⟩

/-- The scalar product of two vectors without the external momentum. -/
theorem still_dotV {v w : Fin (L + 1) → ℤ} (hv : v (Fin.last L) = 0) (hw : w (Fin.last L) = 0) :
    dotV v w ∈ still u m :=
  ⟨dotV_mem v w, fun a => by rw [rot_dotV, hv, hw, Int.cast_zero, zero_mul, zero_mul, add_zero]⟩

theorem still_inv {x : Fld L} (hx : x ∈ still u m) (h : x⁻¹ ∈ reg u m univ) :
    x⁻¹ ∈ still u m :=
  ⟨h, fun a => by rw [deriv_inv, hx.2, mul_zero, neg_zero]⟩

/-! ### The insertions -/

theorem overP_add (f g : (Fin (L + 1) → ℤ) → Fld L) (s) :
    overP (fun v => f v + g v) s = overP f s + overP g s := by
  induction s with
  | nil => simp only [overP, add_zero]
  | cons y s ih =>
    rcases y with y | v <;> simp only [overP, ih]
    ring

/-- **The sum over the insertions** with the coefficients `c`, see `sum_inserts`. -/
theorem sum_insertsC (c : (Fin (L + 1) → ℤ) → Fld L) (z : Letter (Fin (L + 1) → ℤ))
    (X : (Fin (L + 1) → ℤ) → Fld L)
    (K : List (Factor (Fin (L + 1) → ℤ)) → Fld L) (s : List (Factor (Fin (L + 1) → ℤ)))
    (hs : denom M s ≠ 0) (hv : ∀ v, .site (.vec v) ∈ s → c v = 0)
    (hK : ∀ a v b, s = a ++ .prop v :: b → K (a ++ .prop v :: .site z :: .prop v :: b) =
      lineV M v * K (a ++ .site z :: b) + 2 * X v) :
    ((inserts z s).map fun t => c t.1 * ((lineV M t.1)⁻¹ * K t.2)).sum =
      -slots c z K s + overP (fun v => 2 * c v * (lineV M v)⁻¹ * X v) s := by
  induction s generalizing K with
  | nil => simp [inserts, slots, overP]
  | cons y s ih =>
    rcases y with y | v
    · rw [denom_site] at hs
      have h1 : coe c y = 0 := by
        rcases y with v | r
        · rw [coe, hv v (by simp)]
        · rfl
      rw [inserts, slots, overP, h1, zero_mul, zero_add, List.map_map]
      exact ih (fun n => K (.site y :: n)) hs (fun v h => hv v (by simp [h]))
        fun a v b h => hK (.site y :: a) v b (by rw [h]; rfl)
    · rw [denom_prop] at hs
      have h1 := left_ne_zero_of_mul hs
      have h2 := hK [] v s rfl
      have h3 := ih (fun n => K (.prop v :: n)) (right_ne_zero_of_mul hs)
        (fun v h => hv v (by simp [h])) fun a w b h => hK (.prop v :: a) w b (by rw [h]; rfl)
      simp only [List.nil_append] at h2
      rw [inserts, slots, overP, List.map_cons, List.sum_cons, List.map_map]
      refine (congrArg₂ (· + ·) (congrArg _ (congrArg _ h2)) h3).trans ?_
      field_simp
      ring

/-- The insertions of `z` in the propagators with the external momentum, closed with `z`. -/
@[expose] noncomputable def closedSum (d M : ℝ) (z : Letter (Fin (L + 1) → ℤ))
    (s : List (Factor (Fin (L + 1) → ℤ))) : Fld L :=
  ((inserts z s).map fun t => (t.1 (Fin.last L) : Fld L) * wordQ d M (.site z :: t.2)).sum

theorem closedSum_eq (z : Letter (Fin (L + 1) → ℤ)) (s : List (Factor (Fin (L + 1) → ℤ))) :
    closedSum d M z s = (denom M s)⁻¹ * ((inserts z s).map fun t =>
      (t.1 (Fin.last L) : Fld L) * ((lineV M t.1)⁻¹ * trW d M (.site z :: t.2))).sum := by
  rw [closedSum, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun t ht => ?_)
  rw [wordQ, denom_site, denom_inserts z s t ht, mul_inv]
  ring

/-! ### The identity -/

/-- **The rotation of the external momentum.** The factor `x` does not change if all loop momenta
are rotated, and the vectors of the word `s` outside of its propagators do not contain the external
momentum. The insertions of the directions orthogonal to the external momentum in all propagators
with this momentum, closed with the same direction, have `d - 1` times the value of the word closed
with the external momentum. -/
theorem value_rotation (hu : Shell u m) (hd : Irr d) {x : Fld L} (hx : x ∈ reg u m univ)
    (hr : ∀ a, rot a x = 0) (q : ℕ) (s : List (Factor (Fin (L + 1) → ℤ)))
    (hp : PairedF (.site (.idx q) :: .site (.idx q) :: s))
    (hv : ∀ v, .site (.vec v) ∈ s → v (Fin.last L) = 0)
    (hs : ∀ v, .prop v ∈ s → (lineV M v)⁻¹ ∈ reg u m univ) (h0 : denom M s ≠ 0) :
    value u m d (x * (closedSum d M (.idx q) s + closedSum d M (.vec (extV L)) s)) =
      (d - 1) • value u m d (x * wordQ d M (.site (.vec (extV L)) :: s)) := by
  classical
  have hq : countF q s = 0 := by
    have := hp q
    simp only [countF_idx, ite_true] at this
    omega
  have hp2 : PairedF s := fun r => by
    have := hp r
    simp only [countF_idx] at this
    split_ifs at this with e
    · subst e; exact .inl hq
    · simpa using this
  have hB : (dotV : (Fin (L + 1) → ℤ) → (Fin (L + 1) → ℤ) → Fld L) = gramB dot :=
    funext fun v => funext fun w => dotV_gram v w
  set p := Fin.last L with hpl
  set e := extV L with he
  set y : Fld L := x * (denom M s)⁻¹ with hy
  set d' : Fld L := algebraMap ℝ (Fld L) d with hd'
  set M' : Fld L := algebraMap ℝ (Fld L) M with hM'
  -- the traces with a letter in front, and the components of the open index
  set K := trW (L := L) d M with hK
  let X (v : Fin (L + 1) → ℤ) : Fld L := K (.site (.vec v) :: s)
  let C (a : Fin (L + 1)) : Fld L :=
    (openT d' M' dotV (fun v a => v a) q (.site (.idx q) :: s)).snd a
  let S1 (b : Fin (L + 1)) : Fld L :=
    slots (fun v => (v b : Fld L)) (.idx q) (fun n => K (.site (.idx q) :: n)) s
  let S2 (b : Fin (L + 1)) : Fld L :=
    slots (fun v => (v b : Fld L)) (.vec e) (fun n => K (.site (.vec (gen b)) :: n)) s
  have h1 (i : Fin L) : ∑ a, shift i a (C a) + d' * C i.castSucc = S1 i.castSucc := by
    have := div_wordTrace (j := i.castSucc) (dotV_comm (L := L)) (β := genV) dotV_gen
      (fun a => shift_real i a d) (fun a => shift_real i a M) (fun a v w => shift_dotV i a v w) hp
    rw [slots, coe, zero_mul, zero_add] at this
    exact this
  have h2 (v : Fin (L + 1) → ℤ) : ∑ a, genV a v * C a = X v :=
    (contract_wordTrace (dotV_comm (L := L)) (β := genV) dotV_gen v hp).trans (ev_put _ hq)
  have h3 (i : Fin L) : shift i p (X (gen i.castSucc)) = X e + S2 i.castSucc := by
    have := deriv_wordTrace (c := fun v => (v i.castSucc : Fld L)) (e := e)
      (s := .site (.vec (gen i.castSucc)) :: s) (dotV_comm (L := L)) (shift i p)
      (shift_real i p d) (shift_real i p M) (fun v w => by
        rw [he, extV, dotV_genV, dotV_genV, shift_dotV])
      (fun r => by rw [countF_vec]; exact hp2 r)
    refine this.trans ?_
    rw [slots, coe, gen_apply, ite_eq_left rfl, one_mul]
  have h4 : ∑ b, dot p b * S1 b = ∑ b, S2 b + (d' - 1) * X e := by
    have := wordTrace_turn (dot_comm (L := L)) d' M' p hp
    simp only [← hB] at this
    exact this
  -- the sums over the insertions
  have h5 : closedSum d M (.idx q) s = (denom M s)⁻¹ * (-S1 p +
      overP (fun v => 2 * (v p : Fld L) * (lineV M v)⁻¹ * X v) s) := by
    rw [closedSum_eq]
    refine congrArg _ (sum_insertsC (M := M) (fun v => (v p : Fld L)) (.idx q) X
      (fun n => K (.site (.idx q) :: n)) s h0 (fun v h => by rw [hv v h, Int.cast_zero])
      fun a v b hab => ?_)
    have h : PairedF (.site (.idx q) :: ((.site (.idx q) :: a) ++ b)) := fun r => by
      have := hp r
      rw [hab] at this
      simpa only [countF_idx, List.cons_append, countF_append, countF_prop] using this
    refine (wordTrace_insert_idx (d := d') (M := M') dotV_comm v h).trans ?_
    have h' := ev_put (d := d') (M := M') (B := dotV) (.vec v) hq
    rw [hab] at h'
    rw [List.cons_append, List.cons_append, h']
    simp only [X, hab]
    rfl
  have h6 : closedSum d M (.vec e) s = (denom M s)⁻¹ * (-S2 p +
      overP (fun v => 2 * (v p : Fld L) * (lineV M v)⁻¹ * (genV p v * X e)) s) := by
    rw [closedSum_eq]
    refine congrArg _ (sum_insertsC (M := M) (fun v => (v p : Fld L)) (.vec e)
      (fun v => genV p v * X e) (fun n => K (.site (.vec e) :: n)) s h0
      (fun v h => by rw [hv v h, Int.cast_zero]) fun a v b hab => ?_)
    have h : PairedF ((.site (.vec e) :: a) ++ b) := fun r => by
      have := hp2 r
      rw [hab] at this
      simpa only [countF_vec, List.cons_append, countF_append, countF_prop] using this
    refine (wordTrace_insert_vec (d := d') (M := M') dotV_comm v e h).trans ?_
    rw [dotV_comm v e, he, extV, dotV_genV]
    simp only [X, hab]
    rfl
  have hC (a) : C a ∈ reg u m univ := openT_mem (S := (reg u m univ).toSubring)
    ((reg u m univ).algebraMap_mem d) ((reg u m univ).algebraMap_mem M) dotV_mem a
  have hXm (v) : X v ∈ reg u m univ := by
    rw [← h2 v]
    exact sum_mem fun a _ => mul_mem
      (sum_mem fun b _ => mul_mem (intCast_mem _ _) (dot_mem _ _)) (hC a)
  have hW : wordQ d M (.site (.vec e) :: s) = (denom M s)⁻¹ * X e := by
    rw [wordQ, denom_site]
  have hXg (b : Fin (L + 1)) : ∑ a, dot b a * C a = X (gen b) := by
    rw [← h2]
    exact Finset.sum_congr rfl fun a _ => by rw [genV_gen, dot_comm]
  have hXp : ∑ a, dot p a * C a = X e := hXg p
  clear_value C X S1 S2 K
  have hym : y ∈ reg u m univ := mul_mem hx (denom_inv_mem s hs)
  -- the rotation of the lines
  have h7 (a) : rot a y = -y * overP (fun v => 2 * (v p : Fld L) * (lineV M v)⁻¹ *
      (genV a v + dot a p * genV p v)) s := by
    rw [hy, Derivation.leibniz, hr, smul_zero, add_zero, deriv_inv, rot_denom a h0, smul_eq_mul,
      ← hpl]
    field_simp
  have h8 : ∑ a, C a * rot a y = -y * (overP (fun v => 2 * (v p : Fld L) * (lineV M v)⁻¹ * X v) s +
      overP (fun v => 2 * (v p : Fld L) * (lineV M v)⁻¹ * (genV p v * X e)) s) := by
    have h9 : ∑ a, C a * rot a y = -y * ∑ a, C a * overP (fun v => 2 * (v p : Fld L) *
        (lineV M v)⁻¹ * (genV a v + dot a p * genV p v)) s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [h7]; ring
    rw [h9, ← overP_add]
    simp only [← overP_mul, ← overP_sum]
    congr 2
    funext v
    rw [← h2 v, ← hXp]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [dot_comm p a]; ring
  -- the total derivative
  let Z (i : Fin L) : Fld L := ∑ a, shift i a (dot p i.castSucc * (y * C a)) +
    d' * (dot p i.castSucc * (y * C i.castSucc)) - shift i p (X (gen i.castSucc) * y)
  have h10 (i : Fin L) : Z i = y * (dot p i.castSucc * S1 i.castSucc - S2 i.castSucc) +
      (∑ a, C a * (dot p i.castSucc * shift i a y) -
        ∑ a, C a * (dot a i.castSucc * shift i p y)) := by
    have e1 (a) : shift i a (dot p i.castSucc * (y * C a)) = y * (dot p a * C a) +
        dot p i.castSucc * y * shift i a (C a) + C a * (dot p i.castSucc * shift i a y) := by
      rw [Derivation.leibniz, Derivation.leibniz, shift_dot, ite_eq_left rfl,
        ite_eq_right (Fin.castSucc_lt_last i).ne', zero_add]
      simp only [smul_eq_mul]
      ring
    have e2 : shift i p (X (gen i.castSucc) * y) = y * (X e + S2 i.castSucc) +
        ∑ a, C a * (dot a i.castSucc * shift i p y) := by
      rw [Derivation.leibniz, h3, smul_eq_mul, smul_eq_mul, ← hXg, Finset.sum_mul, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [dot_comm a]; ring
    simp only [Z, e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum, hXp]
    rw [← h1 i]
    ring
  have h11 : ∑ i, Z i = (d' - 1) * (y * X e) -
      x * (closedSum d M (.idx q) s + closedSum d M (.vec e) s) := by
    have e1 : ∑ i : Fin L, (∑ a, C a * (dot p i.castSucc * shift i a y) -
        ∑ a, C a * (dot a i.castSucc * shift i p y)) = ∑ a, C a * rot a y := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (γ := Fin L) (s := Finset.univ)
        (f := fun i a => C a * (dot a i.castSucc * shift i p y)), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [rot_apply, mul_sub, Finset.mul_sum, Finset.mul_sum]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ← hpl, hpl, dot_last, ← hpl] at h4
    have e2 : ∑ i : Fin L, (dot p i.castSucc * S1 i.castSucc - S2 i.castSucc) =
        S1 p + S2 p + (d' - 1) * X e := by
      rw [Finset.sum_sub_distrib]
      linear_combination h4
    simp only [h10, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [e1, e2, h8, h5, h6, hy]
    ring
  have h12 (i : Fin L) : value u m d (Z i) = 0 := by
    have m1 (a) : dot p i.castSucc * (y * C a) ∈ reg u m univ :=
      mul_mem (dot_mem _ _) (mul_mem hym (hC a))
    simp only [Z]
    rw [map_sub, map_add, map_sum, value_shift hu hd i p (mul_mem (hXm _) hym),
      ite_eq_right (Fin.castSucc_lt_last i).ne', zero_smul, neg_zero, sub_zero]
    simp only [fun a => value_shift hu hd i a (m1 a)]
    rw [hd', ← Algebra.smul_def, map_smul, Finset.sum_neg_distrib,
      Finset.sum_eq_single i.castSucc (fun a _ ha => by rw [ite_eq_right ha, zero_smul])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, neg_add_cancel]
  have h13 := congrArg (value u m d) h11
  rw [map_sum, Finset.sum_eq_zero fun i _ => h12 i, map_sub, eq_comm, sub_eq_zero] at h13
  rw [← h13, hW, ← map_smul, Algebra.smul_def, map_sub, map_one, ← mul_assoc x, ← hy]

end QED.DimReg.Frac

end
