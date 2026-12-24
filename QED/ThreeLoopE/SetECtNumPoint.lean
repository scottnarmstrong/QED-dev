/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckSound
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Positivity

/-!
# The point check for polynomials of degree five

The words of the counterterm traces with one insertion and a transfer derivative contain ten
slashes, so that the a priori degree of their trace in the denominators is `5`, although the
trace has smaller degree. `ctCheckT` is `Check.checkT` with a point at which the monomials of
degree at most `5` are separated, and with the corresponding degree bound.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetETrace.Check

open MvPolynomial QED.Algebra.IBPCert.Sector

/-- The exponents of the evaluation point: the sums of at most five of them are distinct. -/
def ctPtExps : List Nat := [7, 135, 5000, 30, 31, 274, 880, 30000, 180000]

/-- The evaluation point. -/
def ctPt5 : List Int := ctPtExps.map fun a => Int.ofNat (Nat.pow 2 (Nat.mul ptBits a))

/-- The comparison of a trace with the claimed polynomial `Q`, for a formal degree at most `5`. -/
noncomputable def ctCheckT (K : Kin) (t : Trie) (Q : List (List Nat × Int)) : Bool :=
  t.closed &&
  izero (Int.sub (K.trace intOps ctPt5 t) (polV intOps ctPt5 Q)) &&
  Nat.blt (Nat.add (K.trace absOps (constPt 1) t) (polV absOps (constPt 1) Q))
    (Nat.pow 2 ptBits) &&
  Nat.blt (Nat.add (K.trace absOps (constPt wt) t) (polV absOps (constPt wt) Q)) (Nat.pow wt 6)

/-- The exponent of the variable `i` at the evaluation point. -/
def ctExpo (i : ℕ) : ℕ := getDA 0 ctPtExps i

/-- Evaluate a number before it is passed on. -/
def ctNatStrict (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) n

theorem ctNatStrict_eq (n : ℕ) (f : ℕ → Bool) : ctNatStrict n f = f n := by
  cases n <;> rfl

/-- The entries of the list are distinct, and are not bits of the number `m`. -/
def ctFresh : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, m => ctNatStrict a fun a => Nat.beq (Nat.mod (Nat.shiftRight m a) 2) 0 &&
      ctNatStrict (Nat.lor m (Nat.shiftLeft 1 a)) (ctFresh l)

theorem ctFresh_sound : ∀ (l : List ℕ) (m : ℕ), ctFresh l m = true →
    l.Nodup ∧ ∀ a ∈ l, m.testBit a = false
  | [], _, _ => by simp
  | a :: l, m, h => by
    simp only [ctFresh, ctNatStrict_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h1 : m >>> a % 2 = 0 := Nat.eq_of_beq_eq_true h1
    obtain ⟨h3, h4⟩ := ctFresh_sound l _ h2
    have h5 : ∀ b ∈ l, (m ||| 1 <<< a).testBit b = false := h4
    have h6 : m.testBit a = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h1]; rfl
    refine ⟨List.nodup_cons.2 ⟨fun ha => ?_, h3⟩, fun b hb => ?_⟩
    · have := h5 a ha
      simp [Nat.testBit_or, Nat.testBit_shiftLeft] at this
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact h6
      · have := h5 b hb
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

theorem ctExpo_nodup : ((monos 9 0 5).map fun l => (l.map ctExpo).sum).Nodup :=
  (ctFresh_sound _ 0 (by decide +kernel)).1

theorem ctWeight_inj {m m' : Fin 9 →₀ ℕ} (hm : m.degree ≤ 5) (hm' : m'.degree ≤ 5)
    (h : ∑ i : Fin 9, ctExpo i * m i = ∑ i : Fin 9, ctExpo i * m' i) : m = m' := by
  let f : (Fin 9 →₀ ℕ) → List ℕ := fun m =>
    ((Finsupp.toMultiset m).map Fin.val).sort (· ≤ ·)
  have hcoe : ∀ m, (f m : Multiset ℕ) = (Finsupp.toMultiset m).map Fin.val := fun m =>
    Multiset.sort_eq _ _
  have hmem : ∀ m : Fin 9 →₀ ℕ, m.degree ≤ 5 → f m ∈ monos 9 0 5 := by
    intro m hm
    refine mem_monos 9 0 5 _ ?_ (Multiset.pairwise_sort _ _) ?_
    · rw [Multiset.length_sort, Multiset.card_map, Finsupp.card_toMultiset]
      exact hm
    · intro a ha
      rw [Multiset.mem_sort, Multiset.mem_map] at ha
      obtain ⟨i, _, rfl⟩ := ha
      exact ⟨Nat.zero_le _, by have := i.isLt; omega⟩
  have hsum : ∀ m : Fin 9 →₀ ℕ, ((f m).map ctExpo).sum = ∑ i : Fin 9, ctExpo i * m i := by
    intro m
    rw [← Multiset.sum_coe, ← Multiset.map_coe, hcoe, Multiset.map_map,
      Finset.sum_multiset_map_count]
    simp only [Finsupp.count_toMultiset, Function.comp_apply, smul_eq_mul]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans
      (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    rw [Finsupp.toFinset_toMultiset, Finsupp.notMem_support_iff] at hi
    rw [hi, zero_mul]
  have h1 : f m = f m' := List.inj_on_of_nodup_map ctExpo_nodup (hmem m hm) (hmem m' hm')
    (by simpa only [hsum] using h)
  have h2 : (Finsupp.toMultiset m).map Fin.val = (Finsupp.toMultiset m').map Fin.val := by
    rw [← hcoe, ← hcoe, h1]
  have h3 := Multiset.map_injective Fin.val_injective h2
  ext i
  rw [← Finsupp.count_toMultiset m, h3, Finsupp.count_toMultiset]

/-- **One evaluation suffices.** -/
theorem ctEq_zero_of_eval {p : Pol} {b w : ℕ} (hw : 1 < w) (h1 : nrm 1 p < 2 ^ b)
    (h2 : nrm w p < w ^ 6) (h0 : eval (fun i : Fin 9 => ((2 : ℤ) ^ b) ^ ctExpo i) p = 0) :
    p = 0 := by
  have hdeg : ∀ m ∈ p.support, m.degree ≤ 5 := by
    intro m hm
    have h3 : (p.coeff m).natAbs * w ^ m.degree ≤ nrm w p :=
      Finset.single_le_sum (f := fun m => (p.coeff m).natAbs * w ^ m.degree)
        (fun _ _ => Nat.zero_le _) hm
    have h4 : 1 ≤ (p.coeff m).natAbs := Int.natAbs_pos.2 (mem_support_iff.1 hm)
    have h5 : w ^ m.degree < w ^ 6 :=
      lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ h4).trans h3) h2
    have := (Nat.pow_lt_pow_iff_right hw).1 h5
    omega
  rw [eval_eq'] at h0
  have h3 := digits_eq_zero ((2 : ℤ) ^ b) (by positivity)
    (fun m : Fin 9 →₀ ℕ => ∑ i : Fin 9, ctExpo i * m i) (fun m => p.coeff m) _ p.support rfl
    (fun m hm m' hm' h => ctWeight_inj (hdeg m hm) (hdeg m' hm') h) ?_ ?_
  · ext m
    by_cases hm : m ∈ p.support
    · simpa using h3 m hm
    · simpa using notMem_support_iff.1 hm
  · have h4 : ((nrm 1 p : ℕ) : ℤ) < 2 ^ b := by exact_mod_cast h1
    simpa [nrm] using h4
  · rw [← h0]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    simp only [pow_mul]

theorem ctPt5_eq : ctPt5 = list9 fun i : Fin 9 => ((2 : ℤ) ^ ptBits) ^ ctExpo i := by
  have h : ∀ a, Int.ofNat (Nat.pow 2 (Nat.mul ptBits a)) = ((2 : ℤ) ^ ptBits) ^ a := by
    intro a
    rw [← pow_mul]
    exact Int.natCast_pow 2 (ptBits * a)
  have h' : ctPt5 = ctPtExps.map fun a => ((2 : ℤ) ^ ptBits) ^ a :=
    List.map_congr_left fun a _ => h a
  rw [h']
  rfl

/-- **Soundness of the comparison.** -/
theorem ctCheckT_sound (K : Kin) (t : Trie) (Q : List (List ℕ × ℤ)) (h : ctCheckT K t Q = true) :
    t.closed = true ∧ ∀ {A : Type} [CommRing A] (D : Fin 9 → A),
      K.trace (ringOps A) (list9 D) t = polV (ringOps A) (list9 D) Q := by
  simp only [ctCheckT, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, h0⟩, h1⟩, h2⟩ := h
  refine ⟨hc, fun {A} _ D => ?_⟩
  let XP : Fin 9 → Pol := MvPolynomial.X
  let p : Pol := K.trace (ringOps Pol) (list9 XP) t - polV (ringOps Pol) (list9 XP) Q
  have hom : ∀ {B : Type} [CommRing B] (φ : Pol →+* B), φ p =
      K.trace (ringOps B) (list9 fun i => φ (XP i)) t -
        polV (ringOps B) (list9 fun i => φ (XP i)) Q := by
    intro B _ φ
    have hX := list9_rel (R := fun a b => φ a = b) (X := XP) fun i => rfl
    rw [map_sub, Kin.trace_rel (hom_rel φ) K hX t, polV_rel (hom_rel φ) hX Q]
  have hn : ∀ w, nrm w p ≤ K.trace absOps (constPt w) t + polV absOps (constPt w) Q := by
    intro w
    have hX : List.Forall₂ (fun (p : Pol) n => nrm w p ≤ n) (list9 XP) (constPt w) :=
      list9_rel (X' := fun _ => w) fun i => nrm_X w i
    have := Kin.trace_rel (nrm_rel w) K hX t
    have := polV_rel (nrm_rel w) hX Q
    change nrm w (_ - _) ≤ _
    rw [sub_eq_add_neg]
    refine (nrm_add _ _ _).trans ?_
    rw [nrm_neg]
    omega
  have hp : p = 0 := by
    refine ctEq_zero_of_eval (b := ptBits) (w := wt) (by decide) ?_ ?_ ?_
    · exact lt_of_le_of_lt (hn 1) (blt_iff.1 h1)
    · exact lt_of_le_of_lt (hn wt) (blt_iff.1 h2)
    · have h3 := eq_zero_of_izero h0
      rw [intOps_eq, ctPt5_eq] at h3
      refine (hom (MvPolynomial.eval fun i : Fin 9 => ((2 : ℤ) ^ ptBits) ^ ctExpo i)).trans ?_
      simp only [XP, MvPolynomial.eval_X]
      exact h3
  have h4 := hom (MvPolynomial.eval₂Hom (Int.castRingHom A) D)
  rw [hp, map_zero] at h4
  simpa [XP] using (sub_eq_zero.1 h4.symm)

end QED.ThreeLoopE.SetETrace.Check

end
