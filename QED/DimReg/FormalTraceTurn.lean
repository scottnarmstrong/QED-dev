/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceDiv
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The rotation of all vectors of a trace

The vectors are integer combinations of generators with symmetric scalar products `g`. A trace does
not change if all its vectors are rotated in the plane of the generator `p` and an open direction.
If the open direction is contracted with the letter in front of the word, this is an identity
between the sums over the vectors of the word:

`∑ v, ((p · v) tr (γ, v ↦ γ) - tr (v, v ↦ p)) = (d - 1) tr (p, …)`.

* `gramB`: the scalar products of combinations of generators;
* `deriv_wordTrace`: the derivative of a trace of a word with propagators;
* `turn_of_deriv`: the identity in a ring with the derivations `k b ↦ k a` for all generators, from
  the divergence of the trace with an open index;
* `wordTrace_turn`: **the identity in every ring**, from the ring of polynomials.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] {d M : R} {q : ℕ}

/-- The scalar product of combinations of generators. -/
def gramB (g : ι → ι → R) (v w : ι → ℤ) : R := ∑ a, ∑ b, (v a : R) * (w b : R) * g a b

/-- The scalar product of a generator with a combination. -/
def gramG (g : ι → ι → R) (a : ι) (w : ι → ℤ) : R := ∑ b, (w b : R) * g a b

/-- A generator as a combination. -/
def gen (a : ι) : ι → ℤ := Pi.single a 1

omit [Fintype ι] in
theorem gen_apply (a b : ι) : ((gen b a : ℤ) : R) = if a = b then 1 else 0 := by
  rw [gen, Pi.single_apply]; split_ifs <;> simp

omit [DecidableEq ι] in
theorem gramB_comm {g : ι → ι → R} (hg : ∀ a b, g a b = g b a) (v w : ι → ℤ) :
    gramB g v w = gramB g w v := by
  rw [gramB, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hg]; ring

omit [DecidableEq ι] in
theorem gramB_eq (g : ι → ι → R) (v w : ι → ℤ) :
    gramB g v w = ∑ a, (v a : R) * gramG g a w := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [gramG, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _

theorem gramG_gen (g : ι → ι → R) (a b : ι) : gramG g a (gen b) = g a b := by
  simp [gramG, gen_apply]

theorem gramB_gen (g : ι → ι → R) (a : ι) (w : ι → ℤ) : gramB g (gen a) w = gramG g a w := by
  simp [gramB_eq, gen_apply]

/-! ### Words -/

section Words

variable {V : Type*} {B : V → V → R}

/-- A letter in the place of the index in front of a word. -/
theorem ev_put (y : Letter V) {s : List (Factor V)} (hs : countF q s = 0) :
    ev (fun l => letterTrace d B (l.map (Letter.put q y))) M (.site (.idx q) :: s) =
      wordTrace d B M (.site y :: s) := by
  rw [wordTrace_eq_ev, ev_site, ev_site]
  refine ev_congr fun l hl => ?_
  rw [List.map_cons, put_eq_self (by rw [hl, hs])]
  simp [Letter.put]

/-- **The derivative of a trace** of a word with propagators in the direction of `e`. -/
theorem deriv_wordTrace {k : Type*} [CommRing k] [Algebra k R] (hB : ∀ v w, B v w = B w v)
    (D : Derivation k R R) {c : V → R} {e : V} (hd : D d = 0) (hM : D M = 0)
    (hD : ∀ v w, D (B v w) = c v * B e w + c w * B e v) {s : List (Factor V)} (hs : PairedF s) :
    D (wordTrace d B M s) = slots c (.vec e) (wordTrace d B M) s := by
  have h4 : slots c (.vec e) (wordTrace d B M) s = ev (rep c (.vec e) (letterTrace d B)) M s :=
    (ev_rep _ _ _).symm
  rw [h4]
  refine (map_ev_add D.toLinearMap.toAddMonoidHom (fun t => ?_) _ s).trans
    (ev_congr fun l hl => deriv_letterTrace hB D hd hD l fun q => by rw [hl]; exact hs q)
  change D (M * t) = M * D t
  rw [Derivation.leibniz, hM, smul_zero, add_zero, smul_eq_mul]

/-- The sum over the vectors commutes with homomorphisms. -/
theorem map_slots {S : Type*} [CommRing S] (f : R →+* S) (c : V → R) (z : Letter V)
    (K : List (Factor V) → R) (s : List (Factor V)) :
    f (slots c z K s) = slots (fun v => f (c v)) z (fun n => f (K n)) s := by
  induction s generalizing K with
  | nil => simp [slots]
  | cons y s ih =>
    rcases y with (v | r) | v <;> simp [slots, coe, ih]

theorem slots_mul (c : V → R) (z : Letter V) (r : R) (K : List (Factor V) → R)
    (s : List (Factor V)) : slots (fun v => r * c v) z K s = r * slots c z K s := by
  induction s generalizing K with
  | nil => simp [slots]
  | cons y s ih =>
    rcases y with (v | n) | v <;> simp only [slots, coe, ih] <;> ring

end Words

/-! ### The identity with derivations -/

/-- The derivations `k b ↦ k a` in the direction of a generator. -/
structure Moves (k : Type*) [CommRing k] [Algebra k R] (g : ι → ι → R) (d M : R) (p : ι)
    (D : ι → ι → Derivation k R R) : Prop where
  symm : ∀ a b, g a b = g b a
  gram : ∀ b a c e, D b a (g c e) = (if c = b then g a e else 0) + if e = b then g c a else 0
  dim : ∀ b a, D b a d = 0
  mass : ∀ b a, D b a M = 0
  turn : ∀ a x, ∑ b, g p b * D b a x = ∑ b, g a b * D b p x

variable {g : ι → ι → R} {p : ι}

theorem deriv_gramB {k : Type*} [CommRing k] [Algebra k R] (D : Derivation k R R) (a b : ι)
    (hg : ∀ a b, g a b = g b a)
    (hD : ∀ c e, D (g c e) = (if c = b then g a e else 0) + if e = b then g c a else 0)
    (v w : ι → ℤ) : D (gramB g v w) = (v b : R) * gramG g a w + (w b : R) * gramG g a v := by
  have h (c e : ι) : D ((v c : R) * (w e : R) * g c e) =
      (if c = b then (v c : R) * ((w e : R) * g a e) else 0) +
        if e = b then (w e : R) * ((v c : R) * g a c) else 0 := by
    rw [← Int.cast_mul, Derivation.leibniz, Derivation.map_intCast, smul_zero, add_zero,
      smul_eq_mul, hD, hg c a, Int.cast_mul]
    split_ifs <;> ring
  simp only [gramB, map_sum, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  congr 1
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [gramG, Finset.mul_sum]
  · rw [gramG, Finset.mul_sum]

/-- The identity in a ring with the derivations of all generators. -/
theorem turn_of_deriv {k : Type*} [CommRing k] [Algebra k R] {D : ι → ι → Derivation k R R}
    (h : Moves k g d M p D) {s : List (Factor (ι → ℤ))}
    (hp : PairedF (.site (.idx q) :: .site (.idx q) :: s)) :
    ∑ b, g p b * slots (fun v => (v b : R)) (.idx q)
        (fun n => wordTrace d (gramB g) M (.site (.idx q) :: n)) s =
      ∑ b, slots (fun v => (v b : R)) (.vec (gen p))
        (fun n => wordTrace d (gramB g) M (.site (.vec (gen b)) :: n)) s +
      (d - 1) * wordTrace d (gramB g) M (.site (.vec (gen p)) :: s) := by
  have hB := gramB_comm h.symm
  have hs : countF q s = 0 := by
    have := hp q
    simp only [countF_idx, ite_true] at this
    omega
  have hs2 : PairedF s := fun r => by
    have := hp r
    simp only [countF_idx] at this
    split_ifs at this with e
    · subst e; exact .inl hs
    · simpa using this
  set K := wordTrace d (gramB g) M with hK
  let C (a : ι) : R := (openT d M (gramB g) (fun v a => v a) q (.site (.idx q) :: s)).snd a
  have h1 (b : ι) : ∑ a, D b a (C a) + d * C b =
      slots (fun v => (v b : R)) (.idx q) (fun n => K (.site (.idx q) :: n)) s := by
    have := div_wordTrace (D := D b) (j := b) hB (β := gramG g) (gramB_eq g) (h.dim b)
      (h.mass b) (fun a => deriv_gramB (D b a) a b h.symm (h.gram b a)) hp
    rw [slots, coe, zero_mul, zero_add] at this
    exact this
  have h2 (v : ι → ℤ) : ∑ a, gramG g a v * C a = K (.site (.vec v) :: s) :=
    (contract_wordTrace hB (β := gramG g) (gramB_eq g) v hp).trans (ev_put _ hs)
  have h3 (b : ι) : D b p (K (.site (.vec (gen b)) :: s)) = K (.site (.vec (gen p)) :: s) +
      slots (fun v => (v b : R)) (.vec (gen p)) (fun n => K (.site (.vec (gen b)) :: n)) s := by
    rw [hK, deriv_wordTrace (c := fun v => (v b : R)) (e := gen p) hB (D b p) (h.dim b p)
      (h.mass b p) (fun v w => by
        rw [deriv_gramB (D b p) p b h.symm (h.gram b p), gramB_gen, gramB_gen])
      (fun r => by rw [countF_vec]; exact hs2 r), slots, coe, gen_apply, ite_eq_left rfl, one_mul]
  clear_value C K
  have h4 (b : ι) : ∑ a, g a b * C a = K (.site (.vec (gen b)) :: s) := by
    rw [← h2]
    exact Finset.sum_congr rfl fun a _ => by rw [gramG_gen]
  have h5 : ∑ b, ∑ a, g p b * D b a (C a) = ∑ b, ∑ a, g a b * D b p (C a) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ => h.turn a (C a), Finset.sum_comm]
  have h6 (b : ι) : ∑ a, g a b * D b p (C a) = K (.site (.vec (gen p)) :: s) +
      slots (fun v => (v b : R)) (.vec (gen p)) (fun n => K (.site (.vec (gen b)) :: n)) s -
        g p b * C b - K (.site (.vec (gen p)) :: s) := by
    rw [← h3, ← h4 b, map_sum, ← h4 p]
    have h7 (a : ι) : D b p (g a b * C a) = g a b * D b p (C a) +
        (if a = b then g p b * C a else 0) + g a p * C a := by
      rw [Derivation.leibniz, h.gram, ite_eq_left rfl, smul_eq_mul, smul_eq_mul]
      split_ifs <;> ring
    simp only [h7, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have h8 : ∑ b, g p b * C b = K (.site (.vec (gen p)) :: s) := by
    rw [← h4]
    exact Finset.sum_congr rfl fun b _ => by rw [h.symm]
  simp only [← h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h5]
  simp only [h6, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h9 : ∑ b, g p b * (d * C b) = d * K (.site (.vec (gen p)) :: s) := by
    rw [← h8, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h9, h8]
  ring

/-! ### The ring of polynomials -/

/-- The polynomials in the scalar products, the dimension and the mass. -/
abbrev GramP (ι : Type*) : Type _ := MvPolynomial (Sym2 ι ⊕ Bool) ℤ

/-- The scalar products as variables. -/
noncomputable def varG (a b : ι) : GramP ι := MvPolynomial.X (.inl s(a, b))

omit [Fintype ι] [DecidableEq ι] in
theorem varG_comm (a b : ι) : varG a b = varG b a := by rw [varG, varG, Sym2.eq_swap]

/-- The derivation `k b ↦ k a` of the polynomials. -/
noncomputable def moveP (b a : ι) : Derivation ℤ (GramP ι) (GramP ι) :=
  MvPolynomial.mkDerivation ℤ (Sum.elim (Sym2.lift ⟨fun c e =>
    (if c = b then varG a e else 0) + if e = b then varG c a else 0, fun c e => by
      beta_reduce
      rw [add_comm, varG_comm c a, varG_comm a e]⟩) fun _ => 0)

theorem moves_poly (p : ι) : Moves ℤ (varG (ι := ι)) (MvPolynomial.X (.inr true))
    (MvPolynomial.X (.inr false)) p moveP where
  symm := varG_comm
  gram b a c e := by
    rw [varG, moveP, MvPolynomial.mkDerivation_X]
    rfl
  dim b a := by rw [moveP, MvPolynomial.mkDerivation_X]; rfl
  mass b a := by rw [moveP, MvPolynomial.mkDerivation_X]; rfl
  turn a x := by
    have h : ∑ b, varG p b • moveP b a = ∑ b, varG a b • moveP b p := by
      refine MvPolynomial.derivation_ext fun i => ?_
      rw [sum_deriv, sum_deriv]
      rcases i with s | t
      · induction s with
        | _ c e =>
          have h1 (a b : ι) : moveP b a (MvPolynomial.X (.inl s(c, e))) =
              (if c = b then varG a e else 0) + if e = b then varG c a else 0 := by
            rw [moveP, MvPolynomial.mkDerivation_X]
            rfl
          simp only [h1, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
          rw [varG_comm c a, varG_comm c p]
          ring
      · have h1 (a b : ι) : moveP b a (MvPolynomial.X (.inr t)) = 0 := by
          rw [moveP, MvPolynomial.mkDerivation_X]
          rfl
        simp only [h1, mul_zero]
    have h2 := congrArg (fun D => D x) h
    simp only [sum_deriv] at h2
    exact h2

/-- **The rotation of all vectors of a trace** in the plane of the generator `p` and of the open
index, for any symmetric scalar products of the generators. -/
theorem wordTrace_turn (hg : ∀ a b, g a b = g b a) (d M : R) (p : ι)
    {s : List (Factor (ι → ℤ))} (hp : PairedF (.site (.idx q) :: .site (.idx q) :: s)) :
    ∑ b, g p b * slots (fun v => (v b : R)) (.idx q)
        (fun n => wordTrace d (gramB g) M (.site (.idx q) :: n)) s =
      ∑ b, slots (fun v => (v b : R)) (.vec (gen p))
        (fun n => wordTrace d (gramB g) M (.site (.vec (gen b)) :: n)) s +
      (d - 1) * wordTrace d (gramB g) M (.site (.vec (gen p)) :: s) := by
  let φ : GramP ι →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim (Sym2.lift ⟨g, hg⟩) fun t => if t then d else M)
  have h1 (a b : ι) : φ (varG a b) = g a b := by simp [φ, varG]
  have h2 : φ (MvPolynomial.X (.inr true)) = d := by simp [φ]
  have h3 : φ (MvPolynomial.X (.inr false)) = M := by simp [φ]
  have h4 (v w : ι → ℤ) : φ (gramB varG v w) = gramB g v w := by
    simp only [gramB, map_sum, map_mul, map_intCast, h1]
  have h := congrArg φ (turn_of_deriv (moves_poly p) hp)
  simp only [map_add, map_sum, map_mul, map_sub, map_one, map_slots, map_wordTrace, map_intCast,
    h1, h2, h3, h4] at h
  exact h

end QED.DimReg.FormalTrace

end
