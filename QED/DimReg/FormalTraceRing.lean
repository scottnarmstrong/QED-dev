/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceRules
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The rules for traces of slashed vectors in any dimension

The trace of a word of slashed vectors is a function of the dimension and the scalar products. Over
any commutative ring:

* `letterTrace_swap`, `letterTrace_swap_idx`, `letterTrace_swap_idx_idx`: exchange of
  neighbours;
* `letterTrace_idx_idx`, `letterTrace_vec_vec`: two equal neighbours;
* `letterTrace_rotate`: the last letter may be put first;
* `letterTrace_add`: the trace is linear in each vector.

Any complex scalar products of finitely many vectors are those of vectors with complex coordinates,
in a space of any large dimension. There the rules are known. Both sides are polynomials in the
dimension and the scalar products, so the rules hold in general (`transfer`).
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

universe u

variable {V : Type u} {R S : Type*} [CommRing R] [CommRing S]

/-! ### From integer dimensions to every ring -/

/-- The vectors that occur in a word. -/
def vecs (l : List (Letter V)) : List V := l.filterMap fun | .vec v => some v | .idx _ => none

theorem mem_vecs {v : V} {l : List (Letter V)} : v ∈ vecs l ↔ .vec v ∈ l := by
  rw [vecs, List.mem_filterMap]
  constructor
  · rintro ⟨z, hz, h⟩
    rcases z with w | q
    · rwa [← Option.some.inj h]
    · cases h
  · exact fun h => ⟨_, h, rfl⟩

/-- The map `f` is applied to the vectors. -/
def Letter.on {W : Type*} (f : V → W) : Letter V → Letter W
  | .vec v => .vec (f v)
  | .idx q => .idx q

theorem on_put {W : Type*} (f : V → W) (q : ℕ) (z : Letter V) (l : List (Letter V)) :
    (l.map (Letter.put q z)).map (Letter.on f) =
      (l.map (Letter.on f)).map (Letter.put q (z.on f)) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rcases x with x | t
  · rfl
  · simp only [Function.comp_apply, Letter.put, Letter.on]
    split_ifs <;> rfl

theorem count_on {W : Type*} (f : V → W) (q : ℕ) (l : List (Letter V)) :
    count q (l.map (Letter.on f)) = count q l := by
  induction l with
  | nil => rfl
  | cons z l ih => rcases z with v | r <;> simp [Letter.on, ih]

theorem Paired.on {W : Type*} (f : V → W) {l : List (Letter V)} (h : Paired l) :
    Paired (l.map (Letter.on f)) := fun q => by rw [count_on]; exact h q

theorem mem_joined {v : V} {a z : Letter V} {m : List (Letter V)} (h : .vec v ∈ joined a z m) :
    .vec v ∈ a :: z :: m := by
  rcases a with u | q <;> rcases z with w | r <;>
    simp only [joined, List.mem_map] at h
  · simp [h]
  all_goals
    obtain ⟨x, hx, h⟩ := h
    rcases x with x | t
    · simp only [Letter.put, Letter.vec.injEq] at h
      simp [← h, hx]
    · simp only [Letter.put] at h
      split_ifs at h
      all_goals simp_all

theorem mem_put {v : V} {q : ℕ} {z : Letter V} {l : List (Letter V)}
    (h : .vec v ∈ l.map (Letter.put q z)) : .vec v ∈ l ∨ z = .vec v := by
  obtain ⟨x, hx, h⟩ := List.mem_map.1 h
  rcases x with x | t
  · exact .inl (h ▸ hx)
  · simp only [Letter.put] at h
    split_ifs at h
    exact .inr h

/-- An index that does not occur. -/
theorem exists_unused (l : List (Letter V)) : ∃ q, count q l = 0 := by
  suffices h : ∃ N, ∀ q, N ≤ q → count q l = 0 from h.imp fun N hN => hN N le_rfl
  induction l with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons z l ih =>
    obtain ⟨N, hN⟩ := ih
    rcases z with v | r
    · exact ⟨N, fun q hq => by rw [count_vec, hN q hq]⟩
    · exact ⟨max N (r + 1), fun q hq => by
        rw [count_idx, hN q (by omega), ite_eq_right (by omega)]⟩

/-- The trace depends only on the scalar products of the vectors that occur. -/
theorem letterTrace_on {W : Type*} (d : R) {B : V → V → R} {B' : W → W → R} (f : V → W)
    (l : List (Letter V)) (h : ∀ v w, .vec v ∈ l → .vec w ∈ l → B v w = B' (f v) (f w)) :
    letterTrace d B l = letterTrace d B' (l.map (Letter.on f)) := by
  induction l using word_induction with
  | h0 => rw [List.map_nil, letterTrace_nil, letterTrace_nil]
  | h a l ih =>
    rw [List.map_cons, letterTrace_cons, letterTrace_cons, con_map]
    refine congrArg _ (con_congr fun z m hm => ?_)
    have hs (v : V) (hv : .vec v ∈ a :: z :: m) : .vec v ∈ a :: l := (hm.cons a).subset hv
    rw [ih _ (by rw [length_joined]; exact length_lt_of_perm hm) fun v w hv hw =>
      h v w (hs v (mem_joined hv)) (hs w (mem_joined hw))]
    rcases a with v | q <;> rcases z with w | r
    · rw [show pairing d B (.vec v) (.vec w) = B v w from rfl,
        h v w (hs v (by simp)) (hs w (by simp))]; rfl
    all_goals simp only [joined, Letter.on, on_put, pairing]

/-- The scalar product of coordinates. -/
def dot {ι : Type*} [Fintype ι] (x y : ι → R) : R := ∑ i, x i * y i

theorem frame_dot (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Frame (Fintype.card ι : R) (dot (ι := ι)) fun i => Pi.single i 1 where
  symm v w := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  res v w := by simp [dot, Pi.single_apply]
  dim := by simp [dot, Pi.single_apply]

/-- Vectors with given complex scalar products, in a space of any large dimension. -/
theorem exists_coordinates [DecidableEq V] (s : Finset V) {B : V → V → ℂ}
    (hB : ∀ v w, B v w = B w v) (n : ℕ) : ∃ x : V → (s ⊕ s) ⊕ Fin n → ℂ,
      ∀ v ∈ s, ∀ w ∈ s, B v w = dot (x v) (x w) := by
  refine ⟨fun v => Sum.elim (Sum.elim (fun u => (if v = u then 1 / 2 else 0) + B v u / 2)
    fun u => Complex.I * ((if v = u then 1 / 2 else 0) - B v u / 2)) 0, fun v hv w hw => ?_⟩
  have h (v w : V) (hv : v ∈ s) : ∑ u : s, (if v = u then (1 / 2 : ℂ) else 0) * B w u =
      1 / 2 * B w v := by
    rw [Finset.sum_eq_single ⟨v, hv⟩ (fun u _ hu => ?_) (by simp)]
    · simp
    · rw [ite_eq_right fun e => hu (Subtype.ext e.symm), zero_mul]
  simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  have e : ∀ u : s, ((if v = u then (1 / 2 : ℂ) else 0) + B v u / 2) *
      ((if w = u then 1 / 2 else 0) + B w u / 2) +
      Complex.I * ((if v = u then 1 / 2 else 0) - B v u / 2) *
        (Complex.I * ((if w = u then 1 / 2 else 0) - B w u / 2)) =
      (if v = u then (1 / 2 : ℂ) else 0) * B w u + (if w = u then (1 / 2 : ℂ) else 0) * B v u :=
    fun u => by
      linear_combination ((if v = u then (1 / 2 : ℂ) else 0) - B v u / 2) *
        ((if w = u then 1 / 2 else 0) - B w u / 2) * Complex.I_sq
  rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_add_distrib, h v w hv, h w v hw, hB w v]
  ring

/-- Polynomials in the dimension and the scalar products. -/
abbrev Univ (V : Type*) := Polynomial (MvPolynomial (Sym2 V) ℤ)

/-- The scalar products as variables. -/
noncomputable def univB (v w : V) : Univ V := Polynomial.C (MvPolynomial.X s(v, w))

theorem univB_comm (v w : V) : univB v w = univB w v := by rw [univB, Sym2.eq_swap, univB]

/-- The value at a dimension and at scalar products. -/
noncomputable def evU (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v) : Univ V →+* R :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (Int.castRingHom R) (Sym2.lift ⟨B, hB⟩)) d

theorem evU_X (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v) :
    evU d hB Polynomial.X = d := by simp [evU]

theorem evU_univB (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v) (v w : V) :
    evU d hB (univB v w) = B v w := by simp [evU, univB]

theorem evU_trace (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v) (l : List (Letter V)) :
    evU d hB (letterTrace Polynomial.X univB l) = letterTrace d B l := by
  simp only [map_letterTrace, evU_X, evU_univB]

/-- A polynomial vanishes if it does for complex scalar products and all large dimensions. -/
theorem univ_eq_zero {p : Univ V} (N : ℕ) (h : ∀ (B : V → V → ℂ) (hB : ∀ v w, B v w = B w v)
    (n : ℕ), evU ((N + n : ℕ) : ℂ) hB p = 0) : p = 0 := by
  ext1 k
  refine MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
  rw [Polynomial.coeff_zero, map_zero]
  refine MvPolynomial.funext fun g => ?_
  have hg (v w : V) : g s(v, w) = g s(w, v) := by rw [Sym2.eq_swap]
  have e : Sym2.lift ⟨fun v w => g s(v, w), hg⟩ = g := by
    funext s; induction s with | _ v w => rfl
  have h0 : p.map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) g) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective
      (f := fun n : ℕ => ((N + n : ℕ) : ℂ)) fun a b hab => by
        have := Nat.cast_injective (R := ℂ) hab; omega).mono ?_)
    rintro _ ⟨n, rfl⟩
    have := h _ hg n
    rw [evU, e] at this
    rwa [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_map]
  have h1 := congrArg (Polynomial.coeff · k) h0
  simpa [MvPolynomial.eval_map] using h1

/-- **Transfer.** A relation between traces with vectors in the list `s` holds in every ring if it
holds in spaces of complex coordinates. -/
theorem transfer (s : List V) {p : Univ V} (h : ∀ (ι : Type u) [Fintype ι] [DecidableEq ι]
    (x : V → ι → ℂ) (B : V → V → ℂ) (hB : ∀ v w, B v w = B w v),
    (∀ v w, v ∈ s → w ∈ s → B v w = dot (x v) (x w)) → evU (Fintype.card ι : ℂ) hB p = 0)
    (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v) : evU d hB p = 0 := by
  classical
  have h0 : p = 0 := by
    refine univ_eq_zero (Fintype.card (s.toFinset ⊕ s.toFinset)) fun B hB n => ?_
    obtain ⟨x, hx⟩ := exists_coordinates s.toFinset hB n
    have h1 := h _ (fun v i => x v ((Equiv.refl _).sumCongr Equiv.ulift i)) B hB fun v w hv hw => ?_
    · simpa using h1
    · rw [hx v (by simpa using hv) w (by simpa using hw)]
      exact ((Equiv.sumCongr (Equiv.refl _) (Equiv.ulift.{u})).sum_comp fun i => x v i * x w i).symm
  rw [h0, map_zero]

/-- The trace in coordinates. -/
theorem trace_model {s : List V} {ι : Type*} [Fintype ι] {x : V → ι → ℂ} {B : V → V → ℂ}
    (h : ∀ v w, v ∈ s → w ∈ s → B v w = dot (x v) (x w)) (d : ℂ) (l : List (Letter V))
    (hl : ∀ v, .vec v ∈ l → v ∈ s) :
    letterTrace d B l = letterTrace d dot (l.map (Letter.on x)) :=
  letterTrace_on d x l fun v w hv hw => h v w (hl v hv) (hl w hw)

/-! ### The rules -/

section Rules

variable (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v) (a c : List (Letter V))

include hB

/-- **Two neighbouring vectors are exchanged.** -/
theorem letterTrace_swap (v w : V) (h : Paired (a ++ c)) :
    letterTrace d B (a ++ .vec v :: .vec w :: c) + letterTrace d B (a ++ .vec w :: .vec v :: c) =
      -2 * B v w * letterTrace d B (a ++ c) := by
  have key := transfer (vecs (a ++ .vec v :: .vec w :: c))
    (p := letterTrace Polynomial.X univB (a ++ .vec v :: .vec w :: c) +
      letterTrace Polynomial.X univB (a ++ .vec w :: .vec v :: c) -
        -2 * univB v w * letterTrace Polynomial.X univB (a ++ c)) (fun ι _ _ x B hB hx => ?_) d hB
  · simp only [map_sub, map_add, map_mul, map_neg, map_ofNat, evU_trace, evU_univB] at key
    exact sub_eq_zero.1 key
  · have h1 := (frame_dot (R := ℂ) ι).swap (x v) (x w) _ _
      (by rw [← List.map_append]; exact h.on x)
    simp only [map_sub, map_add, map_mul, map_neg, map_ofNat, evU_trace, evU_univB]
    rw [trace_model hx _ _ fun u hu => mem_vecs.2 (by simpa using hu),
      trace_model hx _ _ fun u hu => mem_vecs.2 (by simp at hu ⊢; tauto),
      trace_model hx _ _ fun u hu => mem_vecs.2 (by simp at hu ⊢; tauto),
      hx v w (mem_vecs.2 (by simp)) (mem_vecs.2 (by simp))]
    simp only [List.map_append, List.map_cons, Letter.on] at h1 ⊢
    rw [h1, sub_self]

/-- **A vector and an index are exchanged.** -/
theorem letterTrace_swap_idx (v : V) (q : ℕ) (h : Paired (.idx q :: (a ++ c))) :
    letterTrace d B (a ++ .vec v :: .idx q :: c) + letterTrace d B (a ++ .idx q :: .vec v :: c) =
      -2 * letterTrace d B ((a ++ c).map (Letter.put q (.vec v))) := by
  have key := transfer (vecs (a ++ .vec v :: .idx q :: c))
    (p := letterTrace Polynomial.X univB (a ++ .vec v :: .idx q :: c) +
      letterTrace Polynomial.X univB (a ++ .idx q :: .vec v :: c) -
        -2 * letterTrace Polynomial.X univB ((a ++ c).map (Letter.put q (.vec v))))
    (fun ι _ _ x B hB hx => ?_) d hB
  · simp only [map_sub, map_add, map_mul, map_neg, map_ofNat, evU_trace] at key
    exact sub_eq_zero.1 key
  · have h1 := (frame_dot (R := ℂ) ι).swap_idx (x v) q _ _
      (by rw [← List.map_append]; exact h.on x)
    simp only [map_sub, map_add, map_mul, map_neg, map_ofNat, evU_trace]
    rw [trace_model hx _ _ fun u hu => mem_vecs.2 (by simpa using hu),
      trace_model hx _ _ fun u hu => mem_vecs.2 (by simp at hu ⊢; tauto),
      trace_model hx _ _ fun u hu => mem_vecs.2 (by have := mem_put hu; simp at this ⊢; tauto),
      on_put]
    simp only [List.map_append, List.map_cons, Letter.on] at h1 ⊢
    rw [h1, sub_self]

/-- **Two different indices are exchanged.** -/
theorem letterTrace_swap_idx_idx {q r : ℕ} (hqr : q ≠ r)
    (h : Paired (.idx q :: .idx r :: (a ++ c))) :
    letterTrace d B (a ++ .idx q :: .idx r :: c) + letterTrace d B (a ++ .idx r :: .idx q :: c) =
      -2 * letterTrace d B ((a ++ c).map (Letter.put q (.idx r))) := by
  have key := transfer (vecs (a ++ c))
    (p := letterTrace Polynomial.X univB (a ++ .idx q :: .idx r :: c) +
      letterTrace Polynomial.X univB (a ++ .idx r :: .idx q :: c) -
        -2 * letterTrace Polynomial.X univB ((a ++ c).map (Letter.put q (.idx r))))
    (fun ι _ _ x B hB hx => ?_) d hB
  · simp only [map_sub, map_add, map_mul, map_neg, map_ofNat, evU_trace] at key
    exact sub_eq_zero.1 key
  · have h1 := (frame_dot (R := ℂ) ι).swap_idx_idx hqr _ _
      (by rw [← List.map_append]; exact h.on x)
    simp only [map_sub, map_add, map_mul, map_neg, map_ofNat, evU_trace]
    rw [trace_model hx _ _ fun u hu => mem_vecs.2 (by simpa using hu),
      trace_model hx _ _ fun u hu => mem_vecs.2 (by simpa using hu),
      trace_model hx _ _ fun u hu => mem_vecs.2 (by have := mem_put hu; simp at this ⊢; tauto),
      on_put]
    simp only [List.map_append, List.map_cons, Letter.on] at h1 ⊢
    rw [h1, sub_self]

/-- **Two neighbours with the same index** give the dimension. -/
theorem letterTrace_idx_idx (q : ℕ) (h : Paired (a ++ c)) (hq : count q (a ++ c) = 0) :
    letterTrace d B (a ++ .idx q :: .idx q :: c) = -d * letterTrace d B (a ++ c) := by
  have key := transfer (vecs (a ++ c))
    (p := letterTrace Polynomial.X univB (a ++ .idx q :: .idx q :: c) -
      -Polynomial.X * letterTrace Polynomial.X univB (a ++ c)) (fun ι _ _ x B hB hx => ?_) d hB
  · simp only [map_sub, map_mul, map_neg, evU_trace, evU_X] at key
    exact sub_eq_zero.1 key
  · have h1 := (frame_dot (R := ℂ) ι).idx_idx (isUnit_iff_ne_zero.2 two_ne_zero) q _ _
      (by rw [← List.map_append]; exact h.on x) (by rw [← List.map_append, count_on, hq])
    simp only [map_sub, map_mul, map_neg, evU_trace, evU_X]
    rw [trace_model hx _ _ fun u hu => mem_vecs.2 (by simpa using hu),
      trace_model hx _ _ fun u hu => mem_vecs.2 hu]
    simp only [List.map_append, List.map_cons, Letter.on] at h1 ⊢
    rw [h1, sub_self]

/-- **Two neighbours with the same vector** give its square. -/
theorem letterTrace_vec_vec (v : V) (h : Paired (a ++ c)) :
    letterTrace d B (a ++ .vec v :: .vec v :: c) = -B v v * letterTrace d B (a ++ c) := by
  have key := transfer (vecs (a ++ .vec v :: c))
    (p := letterTrace Polynomial.X univB (a ++ .vec v :: .vec v :: c) -
      -univB v v * letterTrace Polynomial.X univB (a ++ c)) (fun ι _ _ x B hB _ => ?_) d hB
  · simp only [map_sub, map_mul, map_neg, evU_trace, evU_univB] at key
    exact sub_eq_zero.1 key
  · have h1 := letterTrace_swap (Fintype.card ι : ℂ) hB a c v v h
    simp only [map_sub, map_mul, map_neg, evU_trace, evU_univB]
    linear_combination h1 / 2

/-- **The trace is cyclic.** -/
theorem letterTrace_rotate (z : Letter V) {l : List (Letter V)} (h : Paired (z :: l)) :
    letterTrace d B (l ++ [z]) = letterTrace d B (z :: l) := by
  have key := transfer (vecs (z :: l)) (p := letterTrace Polynomial.X univB (l ++ [z]) -
    letterTrace Polynomial.X univB (z :: l)) (fun ι _ _ x B hB hx => ?_) d hB
  · simp only [map_sub, evU_trace] at key
    exact sub_eq_zero.1 key
  · have h1 := (frame_dot (R := ℂ) ι).rotate (z.on x) (h.on x)
    simp only [map_sub, evU_trace]
    rw [trace_model hx _ _ fun u hu => mem_vecs.2 (by simp at hu ⊢; tauto),
      trace_model hx _ _ fun u hu => mem_vecs.2 hu]
    simp only [List.map_append, List.map_cons, List.map_nil] at h1 ⊢
    rw [h1, sub_self]

/-- **The trace is linear in each vector.** -/
theorem letterTrace_add {v v₁ v₂ : V} {x y : R} (h : ∀ w, B v w = x * B v₁ w + y * B v₂ w)
    (hp : Paired (a ++ c)) : letterTrace d B (a ++ .vec v :: c) =
      x * letterTrace d B (a ++ .vec v₁ :: c) + y * letterTrace d B (a ++ .vec v₂ :: c) := by
  obtain ⟨q, hq⟩ := exists_unused (a ++ c)
  have hq' : count q a = 0 ∧ count q c = 0 := by rw [count_append] at hq; omega
  have h1 := letterTrace_put_sum (Finset.univ : Finset (Fin 2)) d hB (v := v) (x := ![x, y])
    (e := ![v₁, v₂]) (fun w => by simp [h w]) (a ++ .idx q :: c) q fun r => ?_
  · simpa [Letter.put, put_eq_self hq'.1, put_eq_self hq'.2] using h1
  · have h2 := hp r
    simp only [count_idx, count_append] at h2 hq ⊢
    by_cases e : q = r
    · subst e; simp [hq'.1, hq'.2]
    · simpa [e] using h2

end Rules

end QED.DimReg.FormalTrace

end
