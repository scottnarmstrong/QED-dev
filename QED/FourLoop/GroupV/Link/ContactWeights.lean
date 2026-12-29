/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import QED.FourLoop.GroupV.Link.ContactSum

/-!
# The sum over all counterterms on the lines and vertices of a word
-/

@[expose] public section

open QED.OrderNine (Ct Fields)

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The counterterm sequence has no constant coefficient. -/
private theorem ct_zero (f : Fields → ℕ → ℝ) : countertermCoeff f 0 = 0 := by
  simp [countertermCoeff]

/-- The mass insertion also has no constant coefficient. -/
private theorem U_zero (D : Ct) : insertionSeries D 0 = 0 := by
  simp [insertionSeries, ct_zero]

/-- The geometric series for the reciprocal uses the negated counterterms. -/
private theorem unit_sub_K (D : Ct) : unitCoefficients - kineticSeries D =
    -countertermCoeff D.d₂ := by
  funext n
  simp [kineticSeries, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]

/-- Convolution in degree zero. -/
theorem conv_zero (a b : Coefficients) : convolution a b 0 = a 0 * b 0 := by
  simp [convolution]

/-- Convolution in degree one. -/
private theorem conv_one (a b : Coefficients) : convolution a b 1 = a 0 * b 1 + a 1 * b 0 := by
  simp [convolution, Finset.sum_range_succ]

/-- Convolution in degree two. -/
private theorem conv_two (a b : Coefficients) :
    convolution a b 2 = a 0 * b 2 + a 1 * b 1 + a 2 * b 0 := by
  simp [convolution, Finset.sum_range_succ]

/-- Convolution in degree three. -/
private theorem conv_three (a b : Coefficients) :
    convolution a b 3 = a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 := by
  simp [convolution, Finset.sum_range_succ]

/-- The four coefficients of the reciprocal series that can occur on a line. -/
private theorem recip_K_coeffs (D : Ct) :
    reciprocal (kineticSeries D) 0 = 1 ∧
    reciprocal (kineticSeries D) 1 = -countertermCoeff D.d₂ 1 ∧
    reciprocal (kineticSeries D) 2 = (countertermCoeff D.d₂ 1) ^ 2 - countertermCoeff D.d₂ 2 ∧
    reciprocal (kineticSeries D) 3 = -(countertermCoeff D.d₂ 1) ^ 3 +
        2 * countertermCoeff D.d₂ 1 * countertermCoeff D.d₂ 2 - countertermCoeff D.d₂ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [reciprocal, unit_sub_K] <;>
    simp [Finset.sum_range_succ, convolutionPower, conv_zero, conv_one, conv_two, conv_three,
      ct_zero, unitCoefficients] <;> ring

/-- Each contact can contribute at most one power of the mass insertion. -/
private theorem lineCoeff_eq_zero_of_length_lt (D : Ct) (L : List ℕ)
    {k : ℕ} (hk : L.length < k) : insertionCoeff D L k = 0 := by
  induction L generalizing k with
  | nil =>
    rw [insertionCoeff, unitCoefficients, ite_eq_right (show k ≠ 0 from Nat.ne_of_gt hk)]
  | cons r L ih =>
    have hk₀ : k ≠ 0 := by omega
    have hk₁ : L.length < k := by simpa using Nat.lt_of_succ_lt hk
    have hk₂ : L.length < k - 1 := by
      simp only [List.length_cons] at hk
      omega
    simp [insertionCoeff, hk₀, ih hk₁, ih hk₂]

/-- A power of a sequence with zero constant coefficient vanishes below its exponent. -/
private theorem power_eq_zero_of_lt {a : Coefficients} (ha : a 0 = 0)
    {k d : ℕ} (hd : d < k) : convolutionPower a k d = 0 := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    rw [convolutionPower, convolution]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h : i = 0
    · simp [h, ha]
    · have hdiff : d - i < k := by
        have := Finset.mem_range.mp hi
        omega
      simp [ih hdiff]

/-- Both expressions for a line vanish if there are more mass insertions than orders. -/
private theorem gap_eq_of_lt (D : Ct) (d k : ℕ) (h : d < k) :
    (((lineContacts.filter fun L => L.sum == d).map fun L => insertionCoeff D L k).sum) =
      convolution (reciprocal (kineticSeries D)) (convolutionPower (massSeries D) k) d := by
  have hH : massSeries D 0 = 0 := by simp [massSeries, conv_zero, U_zero]
  have hleft : (((lineContacts.filter fun L => L.sum == d).map fun L =>
      insertionCoeff D L k).sum) = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hp, hs⟩ := List.mem_filter.mp hL
    apply lineCoeff_eq_zero_of_length_lt
    calc
      L.length ≤ L.sum := pieces_length_le_sum hp
      _ = d := beq_iff_eq.mp hs
      _ < k := h
  rw [hleft, eq_comm, convolution]
  apply Finset.sum_eq_zero
  intro i _
  rw [power_eq_zero_of_lt hH (show d - i < k by omega), mul_zero]

/-- All lists of counterterms of order `d` on one line together give the coefficient of `H ^ k /
K`. -/
theorem sum_insertionCoeff : SumInsertionCoeff := by
  intro D d k hd
  by_cases hk : k ≤ d
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := recip_K_coeffs D
    interval_cases d <;> interval_cases k <;>
      norm_num [lineContacts, insertionCoeff, massSeries, convolutionPower, conv_zero, conv_one,
          conv_two,
        conv_three, unitCoefficients, U_zero, h₀, h₁, h₂, h₃] <;> ring
  · exact gap_eq_of_lt D d k (by omega)

/-- A nested list sum can be taken before concatenating the terms. -/
private theorem sum_flatMap {α : Type*} (xs : List α) (f : α → List ℂ) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def]

/-- The list of grades enumerates the same terms as a finset range. -/
private theorem sum_list_range (n : ℕ) (f : Coefficients) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [Finset.sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]

/-- Filtering a list in a sum is equivalent to making the other terms zero. -/
private theorem sum_filter_eq_sum_ite {α : Type*} (xs : List α) (p : α → Bool)
    (f : α → ℂ) :
    ((xs.filter p).map f).sum = (xs.map fun x => if p x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hp : p x <;> simp [hp, ih]

/-- The sum over the lists of contacts, ordered by their total order, is a convolution. -/
private theorem sum_contacts_by_grade (xs : List (List ℕ)) (f : List ℕ → ℂ)
    (g : Coefficients) (d : ℕ) :
    (xs.map fun L => if L.sum ≤ d then f L * g (d - L.sum) else 0).sum =
      convolution (fun j => ((xs.filter fun L => L.sum == j).map f).sum) g d := by
  induction xs with
  | nil => simp [convolution]
  | cons L xs ih =>
    simp only [convolution, List.map_cons, List.sum_cons, ih, sum_filter_eq_sum_ite,
      beq_iff_eq, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff]

/-- The sum over the counterterms of a vertex and its line, first over the order at the vertex and
then over that on the line. -/
private theorem sum_tiles_by_grade (d : ℕ) (V : Coefficients) (f : List ℕ → ℂ) (g : Coefficients) :
    ((siteContactsUpTo d).map fun t => V t.1 * f t.2 * g (d - (t.1 + t.2.sum))).sum =
      convolution V (convolution (fun j => ((lineContacts.filter fun L => L.sum == j).map f).sum)
          g) d := by
  rw [convolution]
  simp only [siteContactsUpTo, List.filter_flatMap, List.filter_map, List.map_flatMap,
    sum_flatMap, List.map_map, sum_list_range]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : v ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hv)
  rw [sum_filter_eq_sum_ite, ← sum_contacts_by_grade, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro L _
  by_cases hL : L.sum ≤ d - v
  · have htotal : v + L.sum ≤ d := by omega
    simp [hL, htotal, ← Nat.sub_sub, mul_assoc]
  · have htotal : ¬ v + L.sum ≤ d := by omega
    simp [hL, htotal]

/-- The weight of one line for a fixed number of mass insertions, as a function of the order of the
contacts. -/
private def gapCoeff (D : Ct) (k : ℕ) : Coefficients := fun d =>
  ((lineContacts.filter fun L => L.sum == d).map fun L => insertionCoeff D L k).sum

/-- Summed decomposition weights with the number of sites as a parameter. -/
private def totalWeight (D : Ct) {m : ℕ} (a : Fin m → Fin 5) : Coefficients := fun d =>
  ((contactsOfOrder m d).map fun r =>
    ∏ i : Fin m, vertexSeries D (contactsAt r i).1 * insertionCoeff D (contactsAt r i).2 (a
        i).val).sum

/-- The first vertex and its line give one factor of the product. -/
private theorem prod_siteWeight_cons (D : Ct) {m : ℕ} (a : Fin (m + 1) → Fin 5)
    (t : SiteContacts) (r : Contacts) :
    (∏ i : Fin (m + 1), vertexSeries D (contactsAt (t :: r) i).1 *
      insertionCoeff D (contactsAt (t :: r) i).2 (a i).val) =
      (vertexSeries D t.1 * insertionCoeff D t.2 (a 0).val) *
        ∏ i : Fin m, vertexSeries D (contactsAt r i).1 * insertionCoeff D (contactsAt r i).2 (a
            i.succ).val := by
  rw [Fin.prod_univ_succ]
  rfl

/-- For a single vertex the whole order is at the vertex. -/
private theorem totalWeight_one (D : Ct) (a : Fin 1 → Fin 5) (ha : a 0 = 0) :
    totalWeight D a = vertexSeries D := by
  funext d
  simp [totalWeight, contactsOfOrder, contactsAt, ha, insertionCoeff, unitCoefficients]

/-- The first vertex and its line convolve with the rest. -/
private theorem totalWeight_succ (D : Ct) (n : ℕ) (a : Fin (n + 2) → Fin 5) (d : ℕ) :
    totalWeight D a d =
      convolution (vertexSeries D) (convolution (gapCoeff D (a 0).val) (totalWeight D fun i => a
          i.succ)) d := by
  rw [totalWeight, contactsOfOrder]
  simp only [List.map_flatMap, sum_flatMap, List.map_map, Function.comp_def,
    prod_siteWeight_cons, List.sum_map_mul_left]
  exact sum_tiles_by_grade d (vertexSeries D) (fun L => insertionCoeff D L (a 0).val)
    (totalWeight D fun i => a i.succ)

/-- Convolution up to a given grade uses only the inputs through that grade. -/
private theorem conv_equalTo {d : ℕ} {a a' b b' : Coefficients}
    (ha : AgreeUpTo d a a') (hb : AgreeUpTo d b b') :
    AgreeUpTo d (convolution a b) (convolution a' b') := by
  intro j hj
  simp only [convolution]
  apply Finset.sum_congr rfl
  intro i hi
  have hij := Finset.mem_range.mp hi
  rw [ha i (by omega), hb (j - i) (by omega)]

/-- A sequence is determined by the coefficients of its formal power series. -/
private theorem series_injective : Function.Injective (PowerSeries.mk (R := ℂ)) := by
  intro a b h
  funext j
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff j) h

/-- The unit sequence corresponds to the constant series one. -/
private theorem series_unit : PowerSeries.mk unitCoefficients = 1 := by
  apply PowerSeries.ext
  intro j
  simp [unitCoefficients]

/-- Convolution is formal power series multiplication. -/
private theorem series_conv (a b : Coefficients) :
    PowerSeries.mk (convolution a b) = PowerSeries.mk a * PowerSeries.mk b := by
  apply PowerSeries.ext
  intro j
  simp only [PowerSeries.coeff_mk, convolution, PowerSeries.coeff_mul]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => a i * b k) j).symm

/-- Convolution powers are powers of the corresponding series. -/
private theorem series_power (a : Coefficients) (k : ℕ) :
    PowerSeries.mk (convolutionPower a k) = PowerSeries.mk a ^ k := by
  induction k with
  | zero => simp [convolutionPower, series_unit]
  | succ k ih => simp [convolutionPower, series_conv, ih, pow_succ']

/-- Without lines and mass insertions the weight is the series of the vertex. -/
private theorem slotWeight_zero (D : Ct) : chainWeight D 0 0 = vertexSeries D := by
  apply series_injective
  simp [chainWeight, series_conv, series_power]

/-- A further vertex and line add one factor of the line and its power of the mass. -/
private theorem slotWeight_succ (D : Ct) (n k j : ℕ) :
    convolution (vertexSeries D) (convolution (convolution (reciprocal (kineticSeries D))
        (convolutionPower (massSeries D) k)) (chainWeight D n j)) =
      chainWeight D (n + 1) (k + j) := by
  apply series_injective
  simp only [chainWeight, series_conv, series_power, pow_succ, pow_add]
  ac_rfl

/-- Through order three the sum over the counterterms is the product of the series, by induction
over the lines. -/
private theorem totalWeight_eq_slotWeight (h : SumInsertionCoeff) (D : Ct) (n : ℕ)
    (a : Fin (n + 1) → Fin 5) (ha : a (Fin.last n) = 0) :
    AgreeUpTo 3 (totalWeight D a) (chainWeight D n (∑ i, (a i).val)) := by
  induction n with
  | zero =>
    have ha₀ : a 0 = 0 := by simpa using ha
    rw [totalWeight_one D a ha₀, Fin.sum_univ_one, ha₀, Fin.val_zero, slotWeight_zero]
    exact fun _ _ => rfl
  | succ n ih =>
    intro d hd
    rw [totalWeight_succ, Fin.sum_univ_succ, ← slotWeight_succ]
    exact conv_equalTo (fun _ _ => rfl)
      (conv_equalTo (fun j hj => h D j (a 0).val hj)
        (ih (fun i => a i.succ) (by simpa only [Fin.succ_last] using ha))) d hd

/-- An irreducible word has at least one vertex. -/
private theorem pts_pos_of_fits {q : Projection} {u : PlacedWord} (hu : PlacedWord.IsFor u q) :
    0 < u.sites.length := by
  obtain ⟨i, hi⟩ := hu.1.1
  have hw : 0 < u.w.length :=
    List.length_pos_of_mem (List.mem_toFinset.mp (show i ∈ u.w.toFinset from hi))
  unfold PlacedWord.sites markedWord
  split
  · simpa only [List.length_map] using hw
  · simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega

/-- All counterterms of order `d` on a word together give `chainWeight`; from the statements it
depends on. -/
theorem sum_insertionWeight_of : SumInsertionCoeff → SumInsertionWeight := by
  classical
  intro h D q u hu d hd a ha
  have horder : 0 < u.photonCount := Finset.card_pos.mpr hu.1.1
  have hd' : d ≤ 3 := by omega
  have hm := pts_pos_of_fits hu
  have hlast := (Finset.mem_filter.mp ha).2.1.1
  clear ha
  change Fin u.sites.length → Fin 5 at a
  change (∀ i : Fin u.sites.length, i.val + 1 = u.sites.length → a i = 0) at hlast
  change totalWeight D a d = chainWeight D (u.sites.length - 1) (∑ i, (a i).val) d
  generalize u.sites.length = m at a hlast hm ⊢
  cases m with
  | zero => omega
  | succ n => exact totalWeight_eq_slotWeight h D n a (hlast (Fin.last n) rfl) d hd'

end

end QED.FourLoop.GroupV.Link
