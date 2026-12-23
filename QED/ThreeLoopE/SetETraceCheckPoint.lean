/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckDefs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial identities from one evaluation

An integer polynomial in nine variables of degree at most `4` whose coefficients have sum of
absolute values less than `B` vanishes if it vanishes at the point `(B ^ a₀, …, B ^ a₈)`, where the
sums of at most four of the `aᵢ` are distinct (`eq_zero_of_eval`). The degree and the coefficients
are bounded by the norms `nrm w p = Σ |cₘ| w ^ deg m`.
-/

public section

namespace QED.ThreeLoopE.SetETrace.Check

open MvPolynomial

/-- Integer polynomials in the nine denominators. -/
abbrev Pol := MvPolynomial (Fin 9) ℤ

/-- `Σ |cₘ| w ^ deg m`. -/
@[expose] noncomputable def nrm (w : ℕ) (p : Pol) : ℕ :=
  ∑ m ∈ p.support, (p.coeff m).natAbs * w ^ m.degree

theorem nrm_eq_sum (w : ℕ) (p : Pol) (S : Finset (Fin 9 →₀ ℕ)) (h : p.support ⊆ S) :
    nrm w p = ∑ m ∈ S, (p.coeff m).natAbs * w ^ m.degree := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.1 hm]; simp

theorem nrm_add (w : ℕ) (p q : Pol) : nrm w (p + q) ≤ nrm w p + nrm w q := by
  classical
  rw [nrm_eq_sum w (p + q) (p.support ∪ q.support) support_add,
    nrm_eq_sum w p _ Finset.subset_union_left, nrm_eq_sum w q _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (p + q).coeff m = p.coeff m + q.coeff m from rfl, ← add_mul]
  exact Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)

theorem nrm_neg (w : ℕ) (p : Pol) : nrm w (-p) = nrm w p := by
  have h : (-p).support = p.support := by
    ext m; simp [mem_support_iff]
  simp [nrm, h]

theorem nrm_monomial (w : ℕ) (m : Fin 9 →₀ ℕ) (c : ℤ) :
    nrm w (monomial m c) ≤ c.natAbs * w ^ m.degree := by
  classical
  rw [nrm_eq_sum w _ {m} support_monomial_subset]
  simp

theorem nrm_sum {ι : Type*} (w : ℕ) (s : Finset ι) (f : ι → Pol) :
    nrm w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nrm_add _ _ _).trans (Nat.add_le_add_left ih _)

theorem nrm_mul (w : ℕ) (p q : Pol) : nrm w (p * q) ≤ nrm w p * nrm w q := by
  have h : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support,
      monomial (m + n) (p.coeff m * q.coeff n) := by
    conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [h]
  refine (nrm_sum _ _ _).trans ?_
  conv_rhs => rw [nrm, nrm, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun m _ => (nrm_sum _ _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (nrm_monomial _ _ _).trans (le_of_eq ?_)
  rw [Int.natAbs_mul, map_add, pow_add]
  ring

theorem nrm_C (w : ℕ) (c : ℤ) : nrm w (C c) ≤ c.natAbs := by
  simpa using nrm_monomial w 0 c

theorem nrm_X (w : ℕ) (i : Fin 9) : nrm w (X i) ≤ w := by
  change nrm w (monomial (Finsupp.single i 1) 1) ≤ w
  simpa using nrm_monomial w (Finsupp.single i 1) 1

/-- Uniqueness of expansions in base `B` with small digits. -/
theorem digits_eq_zero {ι : Type*} (B : ℤ) (hB : 0 < B) (e : ι → ℕ) (c : ι → ℤ) :
    ∀ (n : ℕ) (S : Finset ι), S.card = n → Set.InjOn e S → ∑ i ∈ S, |c i| < B →
      ∑ i ∈ S, c i * B ^ e i = 0 → ∀ i ∈ S, c i = 0
  | 0, S, hn, _, _, _ => by simp [Finset.card_eq_zero.1 hn]
  | n + 1, S, hn, he, hc, h0 => by
    classical
    obtain ⟨j, hj, hmin⟩ := S.exists_min_image e (Finset.card_pos.1 (by omega))
    have hdvd : B ∣ c j := by
      have h1 : B ^ (e j + 1) ∣ ∑ i ∈ S.erase j, c i * B ^ e i := by
        refine Finset.dvd_sum fun i hi => Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _
        have hi' := Finset.mem_erase.1 hi
        have := hmin i hi'.2
        have : e i ≠ e j := fun h => hi'.1 (he hi'.2 hj h)
        omega
      rw [← Finset.add_sum_erase S _ hj] at h0
      have h2 : B ^ (e j + 1) ∣ c j * B ^ e j := by
        rw [eq_neg_of_add_eq_zero_left h0]
        exact (dvd_neg).2 h1
      rw [pow_succ, mul_comm (c j)] at h2
      exact (mul_dvd_mul_iff_left (pow_pos hB _).ne').1 h2
    have hj0 : c j = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hdvd (lt_of_le_of_lt ?_ hc)
      exact Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) hj
    intro i hi
    rcases eq_or_ne i j with rfl | hij
    · exact hj0
    · refine digits_eq_zero B hB e c n (S.erase j) (by rw [Finset.card_erase_of_mem hj]; omega)
        (he.mono (by simp)) (lt_of_le_of_lt ?_ hc) ?_ i (Finset.mem_erase.2 ⟨hij, hi⟩)
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun i _ _ => abs_nonneg _
      · rw [← Finset.add_sum_erase S _ hj, hj0] at h0
        simpa using h0

/-! ### The exponents separate the monomials -/

theorem monos_succ (n i d : ℕ) : monos (n + 1) i (d + 1) =
    (monos (n + 1) i d).map (i :: ·) ++ monos n (i + 1) (d + 1) := by
  change List.rec (motive := fun _ => List (List ℕ)) (monos n (i + 1) (d + 1))
    (fun m _ r => (i :: m) :: r) (monos (n + 1) i d) = _
  induction monos (n + 1) i d with
  | nil => rfl
  | cons a l ih => simp only [ih]; rfl

theorem mem_monos : ∀ (n i d : ℕ) (l : List ℕ), l.length ≤ d → l.Pairwise (· ≤ ·) →
    (∀ a ∈ l, i ≤ a ∧ a < i + n) → l ∈ monos n i d
  | 0, i, d, l, _, _, h => by
    have : l = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by have := h a ha; omega
    subst this
    exact List.mem_singleton.2 rfl
  | n + 1, i, 0, l, hl, _, _ => by
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact List.mem_singleton.2 rfl
  | n + 1, i, d + 1, l, hl, hs, h => by
    rw [monos_succ, List.mem_append]
    by_cases hc : ∃ t, l = i :: t
    · obtain ⟨t, rfl⟩ := hc
      left
      refine List.mem_map.2 ⟨t, mem_monos (n + 1) i d t (by simpa using hl)
        (List.pairwise_cons.1 hs).2 fun a ha => h a (by simp [ha]), rfl⟩
    · right
      refine mem_monos n (i + 1) (d + 1) l hl hs fun a ha => ?_
      have h1 := h a ha
      refine ⟨?_, by omega⟩
      rcases l with _ | ⟨b, t⟩
      · simp at ha
      · have hb := h b (by simp)
        have hbi : b ≠ i := fun e => hc ⟨t, by rw [e]⟩
        rcases List.mem_cons.1 ha with rfl | ha
        · omega
        · have := (List.pairwise_cons.1 hs).1 a ha
          omega

/-- The exponent of the variable `i` at the evaluation point. -/
@[expose] def expo (i : ℕ) : ℕ := getDA 0 ptExps i

theorem expo_nodup : ((monos 9 0 4).map fun l => (l.map expo).sum).Nodup := by decide +kernel

theorem weight_inj {m m' : Fin 9 →₀ ℕ} (hm : m.degree ≤ 4) (hm' : m'.degree ≤ 4)
    (h : ∑ i : Fin 9, expo i * m i = ∑ i : Fin 9, expo i * m' i) : m = m' := by
  let f : (Fin 9 →₀ ℕ) → List ℕ := fun m =>
    ((Finsupp.toMultiset m).map Fin.val).sort (· ≤ ·)
  have hcoe : ∀ m, (f m : Multiset ℕ) = (Finsupp.toMultiset m).map Fin.val := fun m =>
    Multiset.sort_eq _ _
  have hmem : ∀ m : Fin 9 →₀ ℕ, m.degree ≤ 4 → f m ∈ monos 9 0 4 := by
    intro m hm
    refine mem_monos 9 0 4 _ ?_ (Multiset.pairwise_sort _ _) ?_
    · rw [Multiset.length_sort, Multiset.card_map, Finsupp.card_toMultiset]
      exact hm
    · intro a ha
      rw [Multiset.mem_sort, Multiset.mem_map] at ha
      obtain ⟨i, _, rfl⟩ := ha
      exact ⟨Nat.zero_le _, by have := i.isLt; omega⟩
  have hsum : ∀ m : Fin 9 →₀ ℕ, ((f m).map expo).sum = ∑ i : Fin 9, expo i * m i := by
    intro m
    rw [← Multiset.sum_coe, ← Multiset.map_coe, hcoe, Multiset.map_map,
      Finset.sum_multiset_map_count]
    simp only [Finsupp.count_toMultiset, Function.comp_apply, smul_eq_mul]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans
      (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    rw [Finsupp.toFinset_toMultiset, Finsupp.notMem_support_iff] at hi
    rw [hi, zero_mul]
  have h1 : f m = f m' := List.inj_on_of_nodup_map expo_nodup (hmem m hm) (hmem m' hm')
    (by simpa only [hsum] using h)
  have h2 : (Finsupp.toMultiset m).map Fin.val = (Finsupp.toMultiset m').map Fin.val := by
    rw [← hcoe, ← hcoe, h1]
  have h3 := Multiset.map_injective Fin.val_injective h2
  ext i
  rw [← Finsupp.count_toMultiset m, h3, Finsupp.count_toMultiset]

/-- **One evaluation suffices.** -/
theorem eq_zero_of_eval {p : Pol} {b w : ℕ} (hw : 1 < w) (h1 : nrm 1 p < 2 ^ b)
    (h2 : nrm w p < w ^ 5) (h0 : eval (fun i : Fin 9 => ((2 : ℤ) ^ b) ^ expo i) p = 0) : p = 0 := by
  have hdeg : ∀ m ∈ p.support, m.degree ≤ 4 := by
    intro m hm
    have h3 : (p.coeff m).natAbs * w ^ m.degree ≤ nrm w p :=
      Finset.single_le_sum (f := fun m => (p.coeff m).natAbs * w ^ m.degree)
        (fun _ _ => Nat.zero_le _) hm
    have h4 : 1 ≤ (p.coeff m).natAbs := Int.natAbs_pos.2 (mem_support_iff.1 hm)
    have h5 : w ^ m.degree < w ^ 5 :=
      lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ h4).trans h3) h2
    have := (Nat.pow_lt_pow_iff_right hw).1 h5
    omega
  rw [eval_eq'] at h0
  have h3 := digits_eq_zero ((2 : ℤ) ^ b) (by positivity)
    (fun m : Fin 9 →₀ ℕ => ∑ i : Fin 9, expo i * m i) (fun m => p.coeff m) _ p.support rfl
    (fun m hm m' hm' h => weight_inj (hdeg m hm) (hdeg m' hm') h) ?_ ?_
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

end QED.ThreeLoopE.SetETrace.Check
