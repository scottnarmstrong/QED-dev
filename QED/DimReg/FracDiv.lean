/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracWord
public import QED.DimReg.FormalTraceDiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Insertions in all propagators are a total derivative

The derivative of a propagator `S(v)` is `-S(v) z S(v)`. So the sum over the propagators of a closed
loop of the words with a letter `z` inserted in one of them, with the coefficient of the loop
momentum `j` as a factor, is the divergence of a function in the momentum `j`. Its value is zero.

* `sum_inserts`: the sum over the insertions as sums over the slots and over the lines;
* `shift_denom`: the derivative of the product of the lines;
* `value_inserts`: **the value of the sum of the insertions is zero**, for a vector without the
  momentum `j`, and for an index that occurs once in the word.
-/

public section

open Set QED.DimReg.FormalTrace QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.Frac

variable {L N : ℕ} {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {d M : ℝ}

/-! ### The scalar products and their derivatives -/

/-- The scalar product of a generator with a combination. -/
noncomputable def genV (a : Fin (L + 1)) (v : Fin (L + 1) → ℤ) : Fld L :=
  ∑ b, (v b : Fld L) * dot a b

theorem dotV_gen (v w : Fin (L + 1) → ℤ) : dotV v w = ∑ a, (v a : Fld L) * genV a w := by
  rw [dotV]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [genV, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _

theorem shift_dotV (j : Fin L) (a : Fin (L + 1)) (v w : Fin (L + 1) → ℤ) : shift j a (dotV v w) =
    (v j.castSucc : Fld L) * genV a w + (w j.castSucc : Fld L) * genV a v := by
  have h (b c : Fin (L + 1)) : shift j a ((v b : Fld L) * (w c : Fld L) * dot b c) =
      (if b = j.castSucc then (v b : Fld L) * (w c * dot a c) else 0) +
        if c = j.castSucc then (w c : Fld L) * (v b * dot a b) else 0 := by
    rw [← Int.cast_mul, Derivation.leibniz, Derivation.map_intCast, smul_zero, add_zero,
      smul_eq_mul, shift_dot, dot_comm b a, Int.cast_mul]
    split_ifs <;> ring
  simp only [dotV, map_sum, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  congr 1
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [genV, Finset.mul_sum]
  · rw [genV, Finset.mul_sum]

theorem shift_real (j : Fin L) (a : Fin (L + 1)) (r : ℝ) :
    shift j a (algebraMap ℝ (Fld L) r) = 0 := Derivation.map_algebraMap _ _

theorem shift_lineV (j : Fin L) (a : Fin (L + 1)) (v : Fin (L + 1) → ℤ) :
    shift j a (lineV M v) = 2 * ((v j.castSucc : Fld L) * genV a v) := by
  rw [lineV, map_add, shift_dotV, ← map_pow, shift_real]
  ring

/-! ### Sums over the propagators -/

/-- The sum of a function over the momenta of the propagators. -/
noncomputable def overP (f : (Fin (L + 1) → ℤ) → Fld L) : List (Factor (Fin (L + 1) → ℤ)) → Fld L
  | [] => 0
  | .site _ :: s => overP f s
  | .prop v :: s => f v + overP f s

theorem overP_mul (r : Fld L) (f : (Fin (L + 1) → ℤ) → Fld L) (s) :
    overP (fun v => r * f v) s = r * overP f s := by
  induction s with
  | nil => rw [overP, overP, mul_zero]
  | cons y s ih => rcases y with y | v <;> simp only [overP, ih, mul_add]

theorem overP_sum {ι : Type*} (S : Finset ι) (f : ι → (Fin (L + 1) → ℤ) → Fld L) (s) :
    overP (fun v => ∑ i ∈ S, f i v) s = ∑ i ∈ S, overP (f i) s := by
  induction s with
  | nil => simp only [overP, Finset.sum_const_zero]
  | cons y s ih => rcases y with y | v <;> simp only [overP, ih, Finset.sum_add_distrib]

/-- **The derivative of the product of the lines.** -/
theorem shift_denom (j : Fin L) (a : Fin (L + 1)) {s : List (Factor (Fin (L + 1) → ℤ))}
    (hs : denom M s ≠ 0) : shift j a (denom M s) = denom M s *
      overP (fun v => 2 * (v j.castSucc : Fld L) * (lineV M v)⁻¹ * genV a v) s := by
  induction s with
  | nil => simp [denom, overP]
  | cons y s ih =>
    rcases y with y | v
    · rw [denom_site] at hs ⊢
      exact ih hs
    · rw [denom_prop] at hs ⊢
      have h1 := left_ne_zero_of_mul hs
      rw [Derivation.leibniz, ih (right_ne_zero_of_mul hs), shift_lineV, overP, smul_eq_mul,
        smul_eq_mul]
      field_simp
      ring

theorem denom_inserts (z : Letter (Fin (L + 1) → ℤ)) (s : List (Factor (Fin (L + 1) → ℤ))) :
    ∀ t ∈ inserts z s, denom M t.2 = denom M s * lineV M t.1 := by
  induction s with
  | nil => intro t ht; simp [inserts] at ht
  | cons y s ih =>
    intro t ht
    rcases y with y | v
    · rw [inserts, List.mem_map] at ht
      obtain ⟨t, h, rfl⟩ := ht
      rw [denom_site, denom_site, ih t h]
    · rw [inserts, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨t, h, rfl⟩
      · simp only [denom_prop, denom_site]; ring
      · rw [denom_prop, denom_prop, ih t h, mul_assoc]

/-- **The sum over the insertions.** `K` is the trace, and an insertion in `S(v)` gives the line
times the word without the propagator, and the additional term `2 * X v`. -/
theorem sum_inserts (j : Fin L) (z : Letter (Fin (L + 1) → ℤ)) (X : (Fin (L + 1) → ℤ) → Fld L)
    (K : List (Factor (Fin (L + 1) → ℤ)) → Fld L) (s : List (Factor (Fin (L + 1) → ℤ)))
    (hs : denom M s ≠ 0) (hv : ∀ v, .site (.vec v) ∈ s → v j.castSucc = 0)
    (hK : ∀ a v c, s = a ++ .prop v :: c → K (a ++ .prop v :: .site z :: .prop v :: c) =
      lineV M v * K (a ++ .site z :: c) + 2 * X v) :
    ((inserts z s).map fun t => (t.1 j.castSucc : Fld L) * ((lineV M t.1)⁻¹ * K t.2)).sum =
      -slots (fun v => (v j.castSucc : Fld L)) z K s +
        overP (fun v => 2 * (v j.castSucc : Fld L) * (lineV M v)⁻¹ * X v) s := by
  induction s generalizing K with
  | nil => simp [inserts, slots, overP]
  | cons y s ih =>
    rcases y with y | v
    · rw [denom_site] at hs
      have h1 : coe (fun v : Fin (L + 1) → ℤ => (v j.castSucc : Fld L)) y = 0 := by
        rcases y with v | r
        · rw [coe, hv v (by simp), Int.cast_zero]
        · rfl
      rw [inserts, slots, overP, h1, zero_mul, zero_add, List.map_map]
      exact ih (fun n => K (.site y :: n)) hs (fun v h => hv v (by simp [h]))
        fun a v c h => hK (.site y :: a) v c (by rw [h]; rfl)
    · rw [denom_prop] at hs
      have h1 := left_ne_zero_of_mul hs
      have h2 := hK [] v s rfl
      have h3 := ih (fun n => K (.prop v :: n)) (right_ne_zero_of_mul hs)
        (fun v h => hv v (by simp [h])) fun a w c h => hK (.prop v :: a) w c (by rw [h]; rfl)
      simp only [List.nil_append] at h2
      rw [inserts, slots, overP, List.map_cons, List.sum_cons, List.map_map]
      refine (congrArg₂ (· + ·) (congrArg _ (congrArg _ h2)) h3).trans ?_
      field_simp
      ring

/-! ### The traces -/

/-- The trace of a word. -/
noncomputable abbrev trW (d M : ℝ) (s : List (Factor (Fin (L + 1) → ℤ))) : Fld L :=
  wordTrace (algebraMap ℝ (Fld L) d) dotV (algebraMap ℝ (Fld L) M) s

theorem mass_shift (j : Fin L) (a : Fin (L + 1)) (t : Fld L) :
    shift j a (algebraMap ℝ (Fld L) M * t) = algebraMap ℝ (Fld L) M * shift j a t := by
  rw [Derivation.leibniz, shift_real, smul_zero, add_zero, smul_eq_mul]

theorem dotV_mem (v w : Fin (L + 1) → ℤ) : dotV v w ∈ reg u m univ :=
  sum_mem fun _ _ => sum_mem fun _ _ =>
    mul_mem (mul_mem (intCast_mem _ _) (intCast_mem _ _)) (dot_mem _ _)

/-- The terms with the insertion over their lines. -/
theorem sum_wordQ (j : Fin L) (z : Letter (Fin (L + 1) → ℤ))
    (s : List (Factor (Fin (L + 1) → ℤ))) :
    ((inserts z s).map fun t => ((t.1 j.castSucc : ℤ) : Fld L) * wordQ d M t.2).sum =
      (denom M s)⁻¹ * ((inserts z s).map fun t =>
        (t.1 j.castSucc : Fld L) * ((lineV M t.1)⁻¹ * trW d M t.2)).sum := by
  rw [← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun t ht => ?_)
  rw [wordQ, denom_inserts z s t ht, mul_inv]
  ring

theorem denom_inv_mem (s : List (Factor (Fin (L + 1) → ℤ)))
    (hs : ∀ v, .prop v ∈ s → (lineV M v)⁻¹ ∈ reg u m univ) : (denom M s)⁻¹ ∈ reg u m univ := by
  induction s with
  | nil => simp [denom]
  | cons y s ih =>
    have h1 := ih fun v h => hs v (by simp [h])
    rcases y with y | v
    · rwa [denom_site]
    · rw [denom_prop, mul_inv]
      exact mul_mem (hs v (by simp)) h1

/-- The derivative of a function over the product of the lines. -/
theorem shift_over (j : Fin L) (a : Fin (L + 1)) {x : Fld L} (hx : x ∈ Free u m j)
    {s : List (Factor (Fin (L + 1) → ℤ))} (hs : denom M s ≠ 0) :
    shift j a (x * (denom M s)⁻¹) = -(x * (denom M s)⁻¹) *
      overP (fun v => 2 * (v j.castSucc : Fld L) * (lineV M v)⁻¹ * genV a v) s := by
  rw [Derivation.leibniz, shift_free a hx, smul_zero, add_zero, deriv_inv, shift_denom j a hs,
    smul_eq_mul]
  field_simp

/-- **The insertion of a vector** without the loop momentum. -/
theorem value_inserts_vec (hu : Shell u m) (hd : Irr d) (j : Fin L) {x : Fld L}
    (hx : x ∈ Free u m j) (e : Fin (L + 1) → ℤ) (he : e j.castSucc = 0)
    (s : List (Factor (Fin (L + 1) → ℤ))) (hp : PairedF s)
    (hv : ∀ v, .site (.vec v) ∈ s → v j.castSucc = 0)
    (hs : ∀ v, .prop v ∈ s → (lineV M v)⁻¹ ∈ reg u m univ) (h0 : denom M s ≠ 0) :
    value u m d (x * ((inserts (.vec e) s).map fun t =>
      ((t.1 j.castSucc : ℤ) : Fld L) * wordQ d M t.2).sum) = 0 := by
  classical
  set c : (Fin (L + 1) → ℤ) → Fld L := fun v => (v j.castSucc : Fld L) with hc
  set y : Fld L := x * (denom M s)⁻¹ with hy
  set T : Fld L := trW d M s with hT
  have h1 := sum_inserts (M := M) j (.vec e) (fun v => dotV v e * T) (trW d M) s h0 hv
    fun a v b hab => by
      have h2 : PairedF (a ++ b) := fun q => by
        have := hp q
        rwa [hab, countF_append, countF_prop, ← countF_append] at this
      rw [trW, wordTrace_insert_vec dotV_comm v e h2, hT, hab]
      rfl
  -- the derivative in the direction of `e`
  let D : Derivation ℝ (Fld L) (Fld L) := ∑ a, (e a : Fld L) • shift j a
  have hD (f : Fld L) : D f = ∑ a, (e a : Fld L) * shift j a f := sum_deriv _ _ _ f
  have h2 : D T = slots c (.vec e) (trW d M) s := by
    have h3 : D T = ev (fun l => D (letterTrace (algebraMap ℝ (Fld L) d) dotV l))
        (algebraMap ℝ (Fld L) M) s := map_ev_add D.toLinearMap.toAddMonoidHom (fun t => by
      change D _ = _ * D t
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]) _ s
    have h4 : slots c (.vec e) (trW d M) s = ev (rep c (.vec e)
        (letterTrace (algebraMap ℝ (Fld L) d) dotV)) (algebraMap ℝ (Fld L) M) s :=
      (ev_rep _ _ _).symm
    rw [h3, h4]
    refine ev_congr fun l hl => ?_
    refine deriv_letterTrace (c := c) dotV_comm D (Derivation.map_algebraMap _ _) (fun v w => ?_) l
      fun q => by rw [hl]; exact hp q
    rw [hD, dotV_gen e w, dotV_gen e v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [shift_dotV, hc]; ring
  have h3 : D y = -y *
      overP (fun v => 2 * (v j.castSucc : Fld L) * (lineV M v)⁻¹ * dotV v e) s := by
    have h4 (v : Fin (L + 1) → ℤ) : 2 * (v j.castSucc : Fld L) * (lineV M v)⁻¹ * dotV v e =
        ∑ a, (e a : Fld L) * (2 * (v j.castSucc : Fld L) * (lineV M v)⁻¹ * genV a v) := by
      rw [dotV_comm, dotV_gen, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [h4, overP_sum, overP_mul]
    rw [hD, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hy, shift_over j a hx h0]; ring
  have h4 : (fun v => 2 * (v j.castSucc : Fld L) * (lineV M v)⁻¹ * (dotV v e * T)) =
      fun v => T * (2 * (v j.castSucc : Fld L) * (lineV M v)⁻¹ * dotV v e) := by
    funext v; ring
  have h5 : x * ((inserts (.vec e) s).map fun t =>
      ((t.1 j.castSucc : ℤ) : Fld L) * wordQ d M t.2).sum = -D (y * T) := by
    rw [sum_wordQ, h1, h4, overP_mul, Derivation.leibniz, h2, h3, smul_eq_mul, smul_eq_mul, hy]
    ring
  have hyT : y * T ∈ reg u m univ := by
    refine mul_mem (mul_mem (free_le hu.on hx) (denom_inv_mem s hs)) ?_
    exact ev_mem (S := (reg u m univ).toSubring) ((reg u m univ).algebraMap_mem M) (fun l =>
      letterTrace_mem (P := fun _ => True) ⟨(reg u m univ).algebraMap_mem d,
        fun v w _ _ => dotV_mem v w⟩ l fun _ _ => trivial) s
  rw [h5, map_neg, hD, map_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h6 : (e a : Fld L) * shift j a (y * T) = (e a : ℝ) • shift j a (y * T) := by
    rw [Algebra.smul_def, map_intCast]
  rw [h6, map_smul, value_shift hu hd j a hyT]
  split_ifs with h7
  · rw [h7, he, Int.cast_zero, zero_smul]
  · rw [zero_smul, neg_zero, smul_zero]

/-- **The insertion of an index** which occurs once in the word. -/
theorem value_inserts_idx (hu : Shell u m) (hd : Irr d) (j : Fin L) {x : Fld L}
    (hx : x ∈ Free u m j) (q : ℕ) (s : List (Factor (Fin (L + 1) → ℤ)))
    (hp : PairedF (.site (.idx q) :: s))
    (hv : ∀ v, .site (.vec v) ∈ s → v j.castSucc = 0)
    (hs : ∀ v, .prop v ∈ s → (lineV M v)⁻¹ ∈ reg u m univ) (h0 : denom M s ≠ 0) :
    value u m d (x * ((inserts (.idx q) s).map fun t =>
      ((t.1 j.castSucc : ℤ) : Fld L) * wordQ d M t.2).sum) = 0 := by
  classical
  set c : (Fin (L + 1) → ℤ) → Fld L := fun v => (v j.castSucc : Fld L) with hc
  set y : Fld L := x * (denom M s)⁻¹ with hy
  set d' : Fld L := algebraMap ℝ (Fld L) d with hd'
  set M' : Fld L := algebraMap ℝ (Fld L) M with hM'
  -- the trace with the index replaced by a vector
  let X (v : Fin (L + 1) → ℤ) : Fld L :=
    ev (fun l => letterTrace d' dotV (l.map (Letter.put q (.vec v)))) M' s
  have h1 := sum_inserts (M := M) j (.idx q) X (trW d M) s h0 hv fun a v b hab => by
    have h2 : PairedF (.site (.idx q) :: (a ++ b)) := fun r => by
      have := hp r
      rw [hab, countF_idx, countF_append, countF_prop, ← countF_append] at this
      rwa [countF_idx]
    rw [trW, wordTrace_insert_idx dotV_comm v h2]
    simp only [X, hab]
    rfl
  -- the components of the trace with an open index
  let C (a : Fin (L + 1)) : Fld L := (openT d' M' dotV (fun v a => v a) q s).snd a
  have h2 : ∑ a, shift j a (C a) + d' * C j.castSucc = slots c (.idx q) (trW d M) s :=
    div_wordTrace dotV_comm (β := genV) dotV_gen (fun a => shift_real j a d)
      (fun a => shift_real j a M) (fun a v w => shift_dotV j a v w) hp
  have h3 (v : Fin (L + 1) → ℤ) : X v = ∑ a, genV a v * C a :=
    (contract_wordTrace dotV_comm (β := genV) dotV_gen v hp).symm
  have hC (a) : C a ∈ reg u m univ := openT_mem (S := (reg u m univ).toSubring)
    ((reg u m univ).algebraMap_mem d) ((reg u m univ).algebraMap_mem M) dotV_mem a
  clear_value C X
  have h4 : overP (fun v => 2 * (v j.castSucc : Fld L) * (lineV M v)⁻¹ * X v) s =
      ∑ a, C a * overP (fun v => 2 * (v j.castSucc : Fld L) * (lineV M v)⁻¹ * genV a v) s := by
    simp only [← overP_mul, ← overP_sum]
    congr 1
    funext v
    rw [h3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h5 : x * ((inserts (.idx q) s).map fun t =>
      ((t.1 j.castSucc : ℤ) : Fld L) * wordQ d M t.2).sum =
        -(∑ a, shift j a (y * C a) + d' * (y * C j.castSucc)) := by
    have h6 : ∑ a, shift j a (y * C a) = y * ∑ a, shift j a (C a) -
        y * ∑ a, C a *
          overP (fun v => 2 * (v j.castSucc : Fld L) * (lineV M v)⁻¹ * genV a v) s := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Derivation.leibniz, hy, shift_over j a hx h0, smul_eq_mul, smul_eq_mul]
      ring
    rw [sum_wordQ, h1, h4, h6, ← h2, hy]
    ring
  have hyP (a) : y * C a ∈ reg u m univ :=
    mul_mem (mul_mem (free_le hu.on hx) (denom_inv_mem s hs)) (hC a)
  rw [h5, map_neg, map_add, map_sum, neg_eq_zero]
  simp only [fun a => value_shift hu hd j a (hyP a)]
  rw [hd', ← Algebra.smul_def, map_smul, Finset.sum_neg_distrib,
    Finset.sum_eq_single j.castSucc (fun a _ ha => by rw [ite_eq_right ha, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, neg_add_cancel]

/-- **The insertions of a letter in all propagators of a closed loop are a total derivative.** The
loop momentum `j` is only in the propagators; `z` is a vector without `j`, or an index that
occurs once in `s`. -/
theorem value_inserts (hu : Shell u m) (hd : Irr d) (j : Fin L) {x : Fld L} (hx : x ∈ Free u m j)
    (z : Letter (Fin (L + 1) → ℤ)) (s : List (Factor (Fin (L + 1) → ℤ)))
    (hp : PairedF (.site z :: s))
    (hz : ∀ v, z = .vec v → v j.castSucc = 0)
    (hv : ∀ v, .site (.vec v) ∈ s → v j.castSucc = 0)
    (hs : ∀ v, .prop v ∈ s → (lineV M v)⁻¹ ∈ reg u m univ) :
    value u m d (x * ((inserts z s).map fun t =>
      ((t.1 j.castSucc : ℤ) : Fld L) * wordQ d M t.2).sum) = 0 := by
  by_cases h0 : denom M s = 0
  · rw [sum_wordQ, h0, inv_zero, zero_mul, mul_zero, map_zero]
  rcases z with e | q
  · exact value_inserts_vec hu hd j hx e (hz e rfl) s
      (fun q => by have := hp q; rwa [countF_vec] at this) hv hs h0
  · exact value_inserts_idx hu hd j hx q s hp hv hs h0

end QED.DimReg.Frac

end
