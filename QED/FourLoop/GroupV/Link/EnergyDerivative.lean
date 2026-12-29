/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.MetricSlope
public import QED.FourLoop.GroupV.Link.Bounds
public import QED.FourLoop.GroupV.Link.ProperTimes

/-!
# The derivative of the self-energy integrand in the energy
-/

@[expose] public section

open QED QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace
open QED.ThreeLoopE.SetETrace QED.FourLoop.SetThree
open QED.FourLoop.Rows (propU)
open QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open Function

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The electron propagator with the sign of a line of the word. -/
private def signedGap (q : Reference.ComplexMomentum) : SeSpinMatrix := (-seCtProp 0 q 0).fst

/-- The rest vector scaled by an energy changes only the temporal component. -/
private theorem smul_rest (t : ℂ) :
    t • sdUnitRestMomentum = Pi.single (0 : Fin 4) t := by
  ext i
  fin_cases i <;> simp [sdUnitRestMomentum]

/-- Translate the unit-mass propagator derivative to a line through an arbitrary momentum. -/
private theorem propU_energy_deriv (q : Reference.ComplexMomentum) (hq : dotV q q + 1 ≠ 0) (i j :
    Fin 4) :
    HasDerivAt (fun t : ℝ => propU (q + Pi.single 0 (t : ℂ)) i j)
      ((propU q * gamma 0 * propU q) i j) 0 := by
  let κ := q - sdUnitRestMomentum
  have hκ : sdUnitRestMomentum + κ = q := by dsimp [κ]; abel
  have hs (t : ℝ) : shellU (-1) (t + 1) + κ = q + Pi.single 0 (t : ℂ) := by
    simp only [shellU, Complex.ofReal_neg, Complex.ofReal_one, div_neg, div_one, neg_neg,
      Complex.ofReal_add, add_smul, one_smul, smul_rest]
    rw [← smul_rest, show κ = q - sdUnitRestMomentum from rfl]
    abel
  have h := (slope_propU (m := -1) (κ := κ) (by norm_num) (by rwa [hκ])).2 i j
  have hm : -(↑(-1 : ℝ) : ℂ)⁻¹ = 1 := by norm_num
  rw [hκ, hm, one_smul] at h
  have h' := h.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).add_const 1) (by norm_num)
  simpa only [Function.comp_def, hs, one_smul, id_eq] using! h'

private theorem signedGap_eq (q : Reference.ComplexMomentum) : signedGap q = -propU q := rfl

/-- The derivative of the negative propagator has two signed propagators. -/
private theorem signedGap_energy_deriv (q : Reference.ComplexMomentum) (hq : dotV q q +
    1 ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun t : ℝ => signedGap (q + Pi.single 0 (t : ℂ)) i j)
      ((-(signedGap q * gamma 0 * signedGap q)) i j) 0 := by
  simp only [signedGap_eq, neg_mul, mul_neg, neg_neg, Matrix.neg_apply]
  exact (propU_energy_deriv q hq i j).neg

/-- The derivative of the propagator in the energy is the propagator with an external vertex at
zero momentum. -/
theorem hasDerivAt_line : HasDerivAtLine := by
  intro q hq
  let y (t : ℝ) := signedGap (q + Pi.single 0 (t : ℂ))
  have h₀ : y 0 = signedGap q := by
    dsimp only [y]
    rw [Complex.ofReal_zero, Pi.single_zero, add_zero]
  have h (i j : Fin 4) :
      HasDerivAt (fun t => y t i j) ((-(y 0 * gamma 0 * y 0)) i j) 0 := by
    rw [h₀]
    exact signedGap_energy_deriv q hq i j
  exact h

/-- The product with the first factor on the right. -/
private def orderedProduct {M : Type*} [Monoid M] {n : ℕ} (F : Fin n → M) : M :=
  (List.ofFn F).reverse.prod

/-- The first factor in the tuple is rightmost in the product. -/
private theorem orderedProduct_succ {M : Type*} [Monoid M] {n : ℕ} (F : Fin (n+1) → M) :
    orderedProduct F = orderedProduct (Fin.tail F) * F 0 := by
  simp only [orderedProduct, List.ofFn_succ (f := F), List.reverse_cons, List.prod_append,
    List.prod_singleton]
  rfl

/-- A change in one factor enters linearly in the ordered product. -/
private theorem orderedProduct_update {M : Type*} [Monoid M] {n : ℕ}
    (F : Fin n → M) (d : Fin n) (B : M) :
    orderedProduct (update F d B) =
      ((List.ofFn F).drop (d.val+1)).reverse.prod * B * ((List.ofFn F).take d).reverse.prod := by
  have he : List.ofFn (update F d B) = (List.ofFn F).set d B := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_set]
    by_cases h : i = d.val
    · subst i
      simp
    · have hne : (⟨i, by simpa using h₁⟩ : Fin n) ≠ d :=
        fun h' => h (congrArg Fin.val h')
      simp [Ne.symm h, Function.update_of_ne hne]
  rw [orderedProduct, he, List.set_eq_take_append_cons_drop,
    ite_eq_left (show d.val < (List.ofFn F).length by simp)]
  simp [List.reverse_append, List.reverse_cons, List.prod_append, mul_assoc]

/-- Reversing a product exchanges multiplication with its opposite. -/
private theorem unop_prod_map_op {M : Type*} [Monoid M] (l : List M) :
    MulOpposite.unop (l.map MulOpposite.op).prod = l.reverse.prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.reverse_cons, List.prod_append, ih]

/-- The last partial product includes all factors. -/
private theorem partialProd_last_eq {M : Type*} [Monoid M] {n : ℕ} (F : Fin n → M) :
    Fin.partialProd F (Fin.last n) = (List.ofFn F).prod := by
  unfold Fin.partialProd
  rw [List.take_of_length_le (by simp)]

/-- Multiplying two adjacent factors first preserves the reversed product. -/
private theorem orderedProduct_contract {M : Type*} [Monoid M] {n : ℕ}
    (d : Fin n) (F : Fin (n+1) → M) :
    orderedProduct (d.castSucc.contractNth (fun A B => B * A) F) = orderedProduct F := by
  have hd : d.castSucc.succ < Fin.last (n+1) := by
    change d.val + 1 < n + 1
    exact Nat.succ_lt_succ d.isLt
  have h := congrFun
    (Fin.partialProd_contractNth (G := Mᵐᵒᵖ) (MulOpposite.op ∘ F) d.castSucc) (Fin.last n)
  have hd' : (d.castSucc).succ ≠ Fin.last (n+1) := ne_of_lt hd
  rw [Function.comp_apply, Fin.succAbove_ne_last_last hd',
    partialProd_last_eq, partialProd_last_eq] at h
  have hf : Fin.contractNth d.castSucc (· * ·) (MulOpposite.op ∘ F) =
      MulOpposite.op ∘ d.castSucc.contractNth (fun A B => B * A) F := by
    exact (Fin.comp_contractNth _ _ (fun _ _ => rfl) _ _).symm
  rw [hf] at h
  simpa only [orderedProduct, ← List.map_ofFn, unop_prod_map_op] using
    congrArg MulOpposite.unop h

/-- Contraction deletes the later factor and replaces the preceding one by the pair. -/
private theorem contractNth_eq_update {M : Type*} {n : ℕ} (d : Fin n)
    (op : M → M → M) (F : Fin (n+1) → M) :
    d.castSucc.contractNth op F =
      update (d.succ.removeNth F) d (op (F d.castSucc) (F d.succ)) := by
  funext i
  rcases lt_trichotomy i d with h | rfl | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h, Function.update_of_ne (ne_of_lt h),
      Fin.removeNth, Fin.succAbove_succ_of_le _ _ h.le]
  · rw [Function.update_self]
    exact Fin.contractNth_apply_of_eq i.castSucc op F i rfl
  · have hi : d.succ ≤ i.castSucc := Nat.succ_le_of_lt h
    rw [Fin.contractNth_apply_of_gt _ _ _ _ h, Function.update_of_ne (ne_of_gt h),
      Fin.removeNth, Fin.succAbove_of_le_castSucc _ _ hi]

/-- The product rule changes one slot at a time. -/
private theorem orderedProduct_slope {n : ℕ} {z : ℝ}
    (F : ℝ → Fin n → SeSpinMatrix) (D : Fin n → SeSpinMatrix)
    (h : ∀ i, Slope z (fun t => F t i) (F z i) (D i)) :
    Slope z (fun t => orderedProduct (F t)) (orderedProduct (F z))
      (∑ d : Fin n, orderedProduct (update (F z) d (D d))) := by
  induction n with
  | zero =>
    simpa [orderedProduct] using Slope.const z (1 : SeSpinMatrix)
  | succ n ih =>
    have ht := ih (fun t => Fin.tail (F t)) (Fin.tail D) (fun i => h i.succ)
    have hs := ht.mul (h 0)
    have hu (d : Fin n) : update (F z) d.succ (D d.succ) 0 = F z 0 :=
      Function.update_of_ne (Fin.succ_ne_zero d).symm ..
    simp only [orderedProduct_succ, Fin.sum_univ_succ, Fin.tail_update_zero,
      Function.update_self, Fin.tail_update_succ, hu, ← Finset.sum_mul]
    simpa only [add_comm, Fin.tail] using! hs

/-- A line with `a` mass insertions, cut by an external vertex after `k` of them. -/
private def gapInsertion (Y : SeSpinMatrix) (a k : ℕ) : SeSpinMatrix :=
  Y ^ (a-k+1) * gamma 0 * Y ^ (k+1)

/-- Differentiating a gap power chooses the number of extra powers before the probe. -/
private theorem gapPower_slope {z : ℝ} {Y : ℝ → SeSpinMatrix}
    (h : Slope z Y (Y z) (-(Y z * gamma 0 * Y z))) (a : ℕ) :
    Slope z (fun t => Y t ^ (a+1)) (Y z ^ (a+1))
      (-(∑ k ∈ Finset.range (a+1), gapInsertion (Y z) a k)) := by
  induction a with
  | zero => simpa [gapInsertion] using h
  | succ a ih =>
    have hs := h.mul ih
    simp only [pow_succ' _ (a+1)]
    refine hs.1 |> fun hv => ⟨hv, ?_⟩
    have he : (∑ k ∈ Finset.range (a + 1), gapInsertion (Y z) (a+1) k) =
        Y z * ∑ k ∈ Finset.range (a + 1), gapInsertion (Y z) a k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hk₁ : a + 1 - k + 1 = (a - k + 1) + 1 := by omega
      simp [gapInsertion, hk₁, pow_succ' _ (a-k+1), mul_assoc]
    rw [Finset.sum_range_succ _ (a+1), he]
    simp only [gapInsertion, Nat.sub_self, zero_add, pow_one, pow_succ' _ (a+1),
      neg_add_rev, neg_mul, mul_neg, mul_assoc] at hs ⊢
    exact hs.2

/-- The ways to put `j` mass insertions on `n - 1` lines. -/
private def totalPowers (n j : ℕ) : Finset (Fin n → Fin 5) :=
  Finset.univ.filter fun a =>
    (∀ i, i.val + 1 = n → a i = 0) ∧ ∑ i, (a i).val = j

private theorem mem_totalPowers {n j : ℕ} {a : Fin n → Fin 5} :
    a ∈ totalPowers n j ↔
      (∀ i, i.val + 1 = n → a i = 0) ∧ ∑ i, (a i).val = j := by
  simp [totalPowers]

/-- The number of mass insertions before the vertex `p`. -/
private def powerBefore {n : ℕ} (p : ℕ) (a : Fin n → Fin 5) : ℕ :=
  ∑ i, if i.val < p then (a i).val else 0

/-- The number of mass insertions after the vertex `p`. -/
private def powerAfter {n : ℕ} (p : ℕ) (a : Fin n → Fin 5) : ℕ :=
  ∑ i, if p ≤ i.val then (a i).val else 0

/-- The two parts at the cut account for every power. -/
private theorem powerBefore_add_after {n : ℕ} (p : ℕ) (a : Fin n → Fin 5) :
    powerBefore p a + powerAfter p a = ∑ i, (a i).val := by
  unfold powerBefore powerAfter
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases h : i.val < p <;> simp [h]

/-- Group the total powers by how many occur before the probe. -/
private theorem sum_indices_split {A : Type*} [AddCommMonoid A]
    (v : List (Option Photon)) (p j : ℕ) (F : (Fin v.length → Fin 5) → A) :
    (∑ k ∈ Finset.range (j+1), ∑ a ∈ Reference.massOrders v p k (j-k), F a) =
      ∑ a ∈ totalPowers v.length j, F a := by
  have hm : ∀ a ∈ totalPowers v.length j, powerBefore p a ∈ Finset.range (j+1) := by
    intro a ha
    have h := powerBefore_add_after p a
    rw [(mem_totalPowers.mp ha).2] at h
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hm F]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  have hk' := Finset.mem_range.mp hk
  have ha := powerBefore_add_after p a
  simp only [Reference.massOrders, Finset.mem_filter, Finset.mem_univ, true_and, mem_totalPowers]
  change (_ ∧ powerBefore p a = k ∧ powerAfter p a = j-k) ↔
    (_ ∧ (∑ i, (a i).val) = j) ∧ powerBefore p a = k
  constructor
  · rintro ⟨hl, hb, hr⟩
    rw [hb, hr] at ha
    exact ⟨⟨hl, by omega⟩, hb⟩
  · rintro ⟨⟨hl, ht⟩, hb⟩
    rw [hb, ht] at ha
    exact ⟨hl, hb, by omega⟩

/-- With the cut after the last site the entire jet lies on the incoming side. -/
private theorem indices_self (v : List (Option Photon)) (j : ℕ) :
    Reference.massOrders v v.length j 0 = totalPowers v.length j := by
  ext a
  simp [Reference.massOrders, totalPowers, Nat.not_le_of_gt]

/-- A length equality transports the power tuples by casting their indices. -/
private theorem sum_totalPowers_cast {A : Type*} [AddCommMonoid A]
    {m n : ℕ} (h : m = n) (j : ℕ) (F : (Fin m → Fin 5) → A) :
    (∑ a ∈ totalPowers m j, F a) =
      ∑ a ∈ totalPowers n j, F (a ∘ Fin.cast h) := by
  subst n
  rfl

/-- The mass insertions after the line `d` is cut. -/
private def splitPower {n : ℕ} (d : Fin n) (a : Fin n → Fin 5) (k : ℕ) :
    Fin (n+1) → Fin 5 :=
  d.succ.insertNth (Fin.ofNat 5 ((a d).val-k)) (update a d (Fin.ofNat 5 k))

/-- The mass insertions after two lines are joined. -/
private def mergePower {n : ℕ} (d : Fin n) (b : Fin (n+1) → Fin 5) :
    Fin n → Fin 5 :=
  update (d.succ.removeNth b) d (Fin.ofNat 5 ((b d.castSucc).val + (b d.succ).val))

private theorem splitPower_left {n : ℕ} (d : Fin n) (a : Fin n → Fin 5) (k : ℕ) :
    splitPower d a k d.castSucc = Fin.ofNat 5 k := by
  calc
    _ = splitPower d a k (d.succ.succAbove d) := by rw [Fin.succAbove_succ_self]
    _ = _ := by simp only [splitPower, Fin.insertNth_apply_succAbove, Function.update_self]

/-- Insertion before the end shifts the last index by one. -/
private theorem split_last_iff {n : ℕ} (d i : Fin n) (hd : d.val+1 < n) :
    (d.succ.succAbove i).val+1 = n+1 ↔ i.val+1 = n := by
  by_cases h : i ≤ d
  · rw [Fin.succAbove_succ_of_le _ _ h]
    have hi : i.val ≤ d.val := h
    simp only [Fin.val_castSucc]
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (by exact Nat.succ_le_of_lt (lt_of_not_ge h))]
    simp

/-- Updating one exponent replaces its contribution to the total. -/
private theorem sum_power_update {n : ℕ} (a : Fin n → Fin 5) (d : Fin n) (v : Fin 5) :
    (∑ i, (update a d v i).val) + (a d).val = (∑ i, (a i).val) + v.val := by
  classical
  have h := Finset.sum_update_of_mem (Finset.mem_univ d) (fun i => (a i).val) v.val
  have hw : (fun i => (update a d v i).val) = update (fun i => (a i).val) d v.val := by
    funext i
    by_cases hi : i = d <;> simp [hi]
  rw [hw, h, Finset.sdiff_singleton_eq_erase, ← Finset.sum_erase_add _ _ (Finset.mem_univ d)]
  ac_rfl

/-- Splitting the chosen power preserves the total and the condition on the last site. -/
private theorem splitPower_mem_iff {n j : ℕ} (d : Fin n) (hd : d.val+1 < n)
    (a : Fin n → Fin 5) (k : ℕ) (hk : k ≤ (a d).val) :
    splitPower d a k ∈ totalPowers (n+1) j ↔ a ∈ totalPowers n j := by
  have ht : k < 5 := hk.trans_lt (a d).isLt
  have hs : (a d).val - k < 5 := (Nat.sub_le _ _).trans_lt (a d).isLt
  have he : (∑ i, (splitPower d a k i).val) = ∑ i, (a i).val := by
    rw [Fin.sum_univ_succAbove _ d.succ]
    simp only [splitPower, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      Fin.val_ofNat, Nat.mod_eq_of_lt hs]
    have h := sum_power_update a d (Fin.ofNat 5 k)
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ht] at h
    omega
  simp only [mem_totalPowers, he, and_congr_left_iff]
  intro _
  rw [Fin.forall_iff_succAbove d.succ]
  simp only [Fin.val_succ, show ¬d.val+1+1 = n+1 by omega, false_implies, true_and,
    split_last_iff d _ hd, splitPower, Fin.insertNth_apply_succAbove]
  have hup (i : Fin n) (hi : i.val+1 = n) : update a d (Fin.ofNat 5 k) i = a i := by
    exact update_of_ne (fun heq => by subst i; omega) ..
  exact ⟨fun h i hi => (hup i hi).symm.trans (h i hi), fun h i hi => (hup i hi).trans (h i hi)⟩

/-- Merging a split restores the original tuple. -/
private theorem merge_splitPower {n : ℕ} (d : Fin n) (a : Fin n → Fin 5) (k : ℕ)
    (hk : k ≤ (a d).val) : mergePower d (splitPower d a k) = a := by
  have hl : k < 5 := hk.trans_lt (a d).isLt
  have hr : (a d).val-k < 5 := (Nat.sub_le _ _).trans_lt (a d).isLt
  funext i
  by_cases h : i = d
  · subst i
    have hv : k + ((a d).val - k) = (a d).val := by omega
    apply Fin.ext
    rw [mergePower, Function.update_self, splitPower_left]
    simp only [Fin.val_ofNat, splitPower, Fin.insertNth_apply_same, Nat.mod_eq_of_lt hl,
      Nat.mod_eq_of_lt hr, hv,
      Nat.mod_eq_of_lt (a d).isLt]
  · simp only [mergePower, Function.update_of_ne h, splitPower, Fin.removeNth_insertNth]

/-- A merged tuple can be split at the original number of powers on the left. -/
private theorem split_mergePower {n j : ℕ} (d : Fin n) (b : Fin (n+1) → Fin 5)
    (hb : b ∈ totalPowers (n+1) j) (hj : j < 5) :
    (b d.castSucc).val ≤ (mergePower d b d).val ∧
      splitPower d (mergePower d b) (b d.castSucc).val = b := by
  have hsum := (mem_totalPowers.mp hb).2
  rw [Fin.sum_univ_succAbove _ d.succ] at hsum
  have hle : (b d.castSucc).val ≤ ∑ i : Fin n, (b (d.succ.succAbove i)).val := by
    simpa using Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin n))) (f := fun i => (b (d.succ.succAbove i)).val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
  have ht : (b d.castSucc).val + (b d.succ).val < 5 := by omega
  have hv : (mergePower d b d).val = (b d.castSucc).val + (b d.succ).val := by
    simp [mergePower, Nat.mod_eq_of_lt ht]
  refine ⟨by omega, ?_⟩
  rw [splitPower, Fin.insertNth_eq_iff]
  constructor
  · apply Fin.ext
    simp [hv]
  · funext i
    by_cases h : i = d
    · subst i
      simp only [Function.update_self, Fin.ofNat_val_eq_self, Fin.removeNth,
        Fin.succAbove_succ_self]
    · simp only [mergePower, Function.update_of_ne h]

/-- A probe and the two adjacent powers are indexed by a gap and a split of its power. -/
private theorem sum_splitPower {A : Type*} [AddCommMonoid A] {n j : ℕ}
    (d : Fin n) (hd : d.val+1 < n) (hj : j < 5) (F : (Fin (n+1) → Fin 5) → A) :
    (∑ a ∈ totalPowers n j, ∑ k ∈ Finset.range ((a d).val+1), F (splitPower d a k)) =
      ∑ b ∈ totalPowers (n+1) j, F b := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => splitPower d x.1 x.2)
    (fun b => ⟨mergePower d b, (b d.castSucc).val⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨ha, hk⟩ := Finset.mem_sigma.mp hx
    exact (splitPower_mem_iff d hd x.1 x.2 (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).2 ha
  · intro b hb
    obtain ⟨hk, he⟩ := split_mergePower d b hb hj
    refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩
    exact (splitPower_mem_iff d hd _ _ hk).1 (he.symm ▸ hb)
  · intro x hx
    obtain ⟨a, k⟩ := x
    obtain ⟨_, hk⟩ := Finset.mem_sigma.mp hx
    have hk' : k ≤ (a d).val := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hlt : k < 5 := hk'.trans_lt (a d).isLt
    apply Sigma.ext (merge_splitPower d a k hk')
    apply heq_of_eq
    change (splitPower d a k d.castSucc).val = k
    simp only [splitPower_left, Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
  · exact fun b hb => (split_mergePower d b hb hj).2

/-- A self-energy word. -/
private abbrev selfKey (w : List Photon) : PlacedWord := ⟨w, none⟩

/-- A word with the external vertex at the position `p`. -/
private abbrev probeKey (w : List Photon) (p : ℕ) : PlacedWord := ⟨w, some p⟩

private theorem self_length (w : List Photon) : (selfKey w).sites.length = w.length := by
  simp [PlacedWord.sites, markedWord]

private theorem self_fits {T : Finset Photon} {w : List Photon} (hw : IsIrreducibleWord T w) :
    (selfKey w).IsFor .self := by
  cases hw.2.1
  exact ⟨hw, trivial, rfl⟩

/-- A valid marked site is inserted into the list of photon sites. -/
private theorem insertIdx_eq_take_cons {A : Type*} (l : List A) (p : ℕ) (x : A)
    (hp : p ≤ l.length) : l.insertIdx p x = l.take p ++ x :: l.drop p := by
  induction l generalizing p with
  | nil =>
    have h : p = 0 := by simpa using hp
    subst p
    rfl
  | cons a l ih =>
    cases p with
    | zero => rfl
    | succ p => simp [ih p (by simpa using hp)]

/-- For a valid cut the probe adds one site to the list. -/
private theorem mark_insert (w : List Photon) (p : ℕ) (hp : p ≤ w.length) :
    (probeKey w p).sites = (selfKey w).sites.insertIdx p none := by
  change (w.take p).map some ++ [none] ++ (w.drop p).map some = (w.map some).insertIdx p none
  rw [insertIdx_eq_take_cons _ _ _ (by simpa using hp), List.map_take, List.map_drop,
    List.append_assoc]
  rfl

private theorem probe_length (w : List Photon) (p : ℕ) (hp : p ≤ w.length) :
    (probeKey w p).sites.length = w.length + 1 := by
  rw [mark_insert w p hp, List.length_insertIdx_of_le_length (by rwa [self_length]), self_length]

/-- Inserting a different letter only shifts the counting prefix. -/
private theorem count_take_insertIdx {A : Type*} [BEq A] [LawfulBEq A]
    (l : List A) (p m : ℕ) {x a : A} (hne : x ≠ a) (hp : p ≤ l.length) :
    ((l.insertIdx p x).take m).count a = (l.take (if m ≤ p then m else m-1)).count a := by
  by_cases h : m ≤ p
  · rw [ite_eq_left h, List.take_insertIdx_eq_take_of_le _ _ _ _ h]
  · rw [ite_eq_right h, insertIdx_eq_take_cons _ _ _ hp, List.take_append,
      List.length_take_of_le hp,
      List.take_of_length_le
          (by simpa [List.length_take_of_le hp] using Nat.le_of_lt (lt_of_not_ge h))]
    have hm : m - p = (m - 1 - p) + 1 := by omega
    rw [hm, List.take_succ_cons, List.count_append, List.count_cons_of_ne hne, ← List.count_append,
      ← List.take_add, show p+(m-1-p) = m-1 by omega]

/-- The propagator of the line `i` at the energy `z`. -/
private def gapAt (u : PlacedWord) (b : ℝ) (y : Reference.PhotonMomenta u.w) (i : ℕ) (z : ℝ) :
    SeSpinMatrix :=
  signedGap (lineMomentum u z (shiftedMomenta u.w b y) i)

/-- The matrix of the vertex `i`. -/
private def vertexAt (u : PlacedWord) (r : ↥u.w.toFinset → Fin 4) (i : ℕ) : SeSpinMatrix :=
  gamma (match (u.sites[i]?).join with
    | none => 0
    | some l => if h : l ∈ u.w.toFinset then r ⟨l,h⟩ else 0)

/-- The factor of the vertex `i` and of the line after it. -/
private def lineFactor (u : PlacedWord) (b : ℝ) (y : Reference.PhotonMomenta u.w) {n : ℕ}
    (a : Fin n → Fin 5) (r : ↥u.w.toFinset → Fin 4) (z : ℝ) (i : Fin n) : SeSpinMatrix :=
  if i.val+1 = n then vertexAt u r i
  else gapAt u b y i z ^ ((a i).val+1) * vertexAt u r i

/-- The value component forgets the dual transfer and leaves a matrix word. -/
private theorem fst_matrix_word (u : PlacedWord) (b z : ℝ) (y : Reference.PhotonMomenta u.w) (a :
    u.Insertions) :
    (lineMatrix u z (shiftedMomenta u.w b y) 1 (bareLine u a) 0 0).fst =
      ∑ r : ↥u.photons → Fin 4, (∏ l, sdTraceMetricSign (r l)) •
        orderedProduct (lineFactor u b y a r z) := by
  simp only [lineMatrix, Pi.one_apply, one_smul, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_smul,
    TrivSqZeroExt.fst_list_prod, List.map_reverse, List.map_ofFn, orderedProduct]
  refine Finset.sum_congr rfl fun r _ =>
    congrArg (fun A : SeSpinMatrix => (∏ l, sdTraceMetricSign (r l)) • A) ?_
  refine congrArg (fun l : List SeSpinMatrix => l.reverse.prod) (congrArg List.ofFn ?_)
  funext i
  simp only [Function.comp_apply, lineFactor, vertexAt, List.getElem?_eq_getElem i.isLt,
    Option.join_some]
  split_ifs with h
  · rfl
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_inl,
      bareLine, dite_eq_left i.isLt]
    rfl

/-- The trace of a self-energy with `1 + γ⁰`, over four. -/
private def restTrace_aux : SeSpinMatrix →ₗ[ℂ] ℂ where
  toFun A := (sdRestSpinSum * A).trace / 4
  map_add' A B := by simp [mul_add, Matrix.trace_add, add_div]
  map_smul' c A := by simp [Matrix.trace_smul, mul_div_assoc]

/-- The photon factors and the trace, as a linear function of the electron line. -/
private def readWord (P : Params) (w : List Photon) (y : Reference.PhotonMomenta w)
    (r : ↥w.toFinset → Fin 4) : SeSpinMatrix →ₗ[ℂ] ℂ :=
  (regulatedPhotons P (selfKey w) y * ∏ l, sdTraceMetricSign (r l)) • restTrace_aux

/-- The two temporal tests use the same linear map on each contracted word. -/
private theorem integrand_word (P : Params) (q : Projection) (hq : q ≠ .pauli) (u : PlacedWord)
    {n : ℕ} (hn : u.sites.length = n) (a : Fin n → Fin 5) (z : ℝ) (y :
        Reference.PhotonMomenta u.w) :
    bareIntegrand P q z u (a ∘ Fin.cast hn) y =
      ∑ r : ↥u.photons → Fin 4, readWord P u.w y r
        (orderedProduct (lineFactor u (contourShift P) y a r z)) := by
  subst n
  change bareIntegrand P q z u a y = _
  simp only [bareIntegrand, spinFactor, projection, ite_eq_right hq, fst_matrix_word]
  change regulatedPhotons P u y * restTrace_aux (∑ r : ↥u.photons → Fin 4,
    (∏ l, sdTraceMetricSign (r l)) • orderedProduct (lineFactor u (contourShift P) y a r z)) = _
  simp only [map_sum, map_smul, Finset.mul_sum, readWord, LinearMap.smul_apply, smul_eq_mul,
    mul_assoc]
  rfl

/-- Projecting a differentiated word commutes with the trace and the constant weights. -/
private theorem readWord_slope (P : Params) (w : List Photon) (y : Reference.PhotonMomenta w)
    (r : ↥w.toFinset → Fin 4) {z : ℝ} {F : ℝ → SeSpinMatrix} {M D : SeSpinMatrix}
    (h : Slope z F M D) :
    HasDerivAt (fun t => readWord P w y r (F t)) (readWord P w y r D) z := by
  exact ((h.trace sdRestSpinSum).div_const 4).const_mul _

/-- The additional site has temporal label zero. -/
private theorem vertexAt_probe (w : List Photon) (p : ℕ) (hp : p ≤ w.length)
    (r : ↥w.toFinset → Fin 4) : vertexAt (probeKey w p) r p = gamma 0 := by
  simp [vertexAt, mark_insert w p hp, List.getElem?_insertIdx_self, self_length, hp]

/-- Unchanged sites keep their photon labels. -/
private theorem vertexAt_old (w : List Photon) (d i : Fin w.length) (r : ↥w.toFinset → Fin 4) :
    vertexAt (probeKey w d.succ.val) r (d.succ.succAbove i) = vertexAt (selfKey w) r i := by
  have hd : d.succ.val ≤ w.length := d.isLt
  unfold vertexAt
  rw [mark_insert w _ hd]
  by_cases hi : i ≤ d
  · rw [Fin.succAbove_succ_of_le _ _ hi, List.getElem?_insertIdx_of_lt
      (by exact Nat.lt_succ_of_le hi)]
    rfl
  · have hi' : d.succ ≤ i.castSucc := Nat.succ_le_of_lt (lt_of_not_ge hi)
    rw [Fin.succAbove_of_le_castSucc _ _ hi', List.getElem?_insertIdx_of_gt
        (by exact Nat.succ_lt_succ (lt_of_not_ge hi))]
    rfl

/-- At an old site the open photon tags are unchanged by marking. -/
private theorem gapAt_old (w : List Photon) (d i : Fin w.length) (b z : ℝ) (y :
    Reference.PhotonMomenta w) :
    gapAt (probeKey w d.succ.val) b y (d.succ.succAbove i) z = gapAt (selfKey w) b y i z := by
  have hd : d.succ.val ≤ w.length := d.isLt
  have hc (l : Photon) :
      (((probeKey w d.succ.val).sites).take ((d.succ.succAbove i).val+1)).count (some l) =
        (((selfKey w).sites).take (i.val+1)).count (some l) := by
    rw [mark_insert w _ hd, count_take_insertIdx _ _ _ (by simp) (by rwa [self_length])]
    by_cases hi : i ≤ d
    · rw [Fin.succAbove_succ_of_le _ _ hi]
      simp only [Fin.val_castSucc, Fin.val_succ, ite_eq_left (Nat.succ_le_succ hi)]
    · have hi' : d.succ ≤ i.castSucc := Nat.succ_le_of_lt (lt_of_not_ge hi)
      rw [Fin.succAbove_of_le_castSucc _ _ hi']
      simp only [Fin.val_succ, ite_eq_right (show ¬i.val+1+1 ≤ d.val+1 by omega),
          Nat.add_sub_cancel]
  unfold gapAt lineMomentum
  simp only [hc]
  rfl

/-- The new probe site has the same momentum as the preceding gap. -/
private theorem gapAt_probe (w : List Photon) (d : Fin w.length) (b z : ℝ) (y :
    Reference.PhotonMomenta w) :
    gapAt (probeKey w d.succ.val) b y d.succ z = gapAt (selfKey w) b y d z := by
  have hc (l : Photon) :
      (((probeKey w d.succ.val).sites).take (d.succ.val+1)).count (some l) =
        (((selfKey w).sites).take (d.val+1)).count (some l) := by
    rw [mark_insert w d.succ.val (show d.succ.val ≤ w.length from Nat.succ_le_of_lt d.isLt),
      count_take_insertIdx _ _ _ (by simp) (by rw [self_length]; exact d.isLt)]
    simp
  unfold gapAt lineMomentum
  simp only [hc]
  rfl

/-- Away from the inserted site the gap factors are the original factors at the new powers. -/
private theorem lineFactor_old (w : List Photon) (d i : Fin w.length) (hd : d.val+1 < w.length)
    (b z : ℝ) (y : Reference.PhotonMomenta w) (r : ↥w.toFinset → Fin 4) (a : Fin (w.length+1) →
        Fin 5) :
    lineFactor (probeKey w d.succ.val) b y a r z (d.succ.succAbove i) =
      lineFactor (selfKey w) b y (d.succ.removeNth a) r z i := by
  simp only [lineFactor, split_last_iff d i hd, vertexAt_old, gapAt_old, Fin.removeNth]

/-- The adjacent marked factors multiply to the differentiated gap with the indicated split. -/
private theorem word_split (w : List Photon) (d : Fin w.length) (hd : d.val+1 < w.length)
    (b z : ℝ) (y : Reference.PhotonMomenta w) (r : ↥w.toFinset → Fin 4) (a : Fin w.length → Fin 5)
    (k : ℕ) (hk : k ≤ (a d).val) :
    orderedProduct (lineFactor (probeKey w d.succ.val) b y (splitPower d a k) r z) =
      orderedProduct (update (lineFactor (selfKey w) b y a r z) d
        (gapInsertion (gapAt (selfKey w) b y d z) (a d).val k * vertexAt (selfKey w) r d)) := by
  rw [← orderedProduct_contract d, contractNth_eq_update]
  apply congrArg orderedProduct
  funext i
  by_cases hi : i = d
  · subst i
    have hf := lineFactor_old w d d hd b z y r (splitPower d a k)
    have hpow : d.succ.removeNth (splitPower d a k) = update a d (Fin.ofNat 5 k) := by
      simp only [splitPower, Fin.removeNth_insertNth]
    rw [Fin.succAbove_succ_self, hpow] at hf
    have hp : lineFactor (probeKey w d.succ.val) b y (splitPower d a k) r z d.succ =
        gapAt (selfKey w) b y d z ^ ((a d).val - k + 1) * gamma 0 := by
      have hlast : d.succ.val+1 ≠ w.length+1 := by
        change d.val+1+1 ≠ w.length+1
        omega
      simp only [lineFactor, ite_eq_right hlast, gapAt_probe,
        vertexAt_probe w d.succ.val (show d.succ.val ≤ w.length from d.isLt), splitPower,
        Fin.insertNth_apply_same, Fin.val_ofNat, Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (a
            d).isLt)]
    simp only [Function.update_self]
    rw [hp, hf]
    simp only [lineFactor, ite_eq_right hd.ne, Function.update_self, Fin.val_ofNat,
      Nat.mod_eq_of_lt (hk.trans_lt (a d).isLt), gapInsertion, mul_assoc]
  · simp only [Function.update_of_ne hi, Fin.removeNth]
    rw [lineFactor_old w d i hd b z y r (splitPower d a k)]
    simp only [splitPower, Fin.removeNth_insertNth, lineFactor, Function.update_of_ne hi]

/-- The lines of a word with `n` vertices. -/
private def gapSites (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun d => d.val+1 < n

/-- An interior gap is indexed by the number of sites preceding its probe. -/
private theorem sum_gapSites {A : Type*} [AddCommMonoid A] (n : ℕ) (F : ℕ → A) :
    (∑ d ∈ gapSites n, F (d.val+1)) = ∑ p ∈ Finset.Ico 1 n, F p := by
  refine Finset.sum_bij (fun d _ => d.val+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    exact Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le _),
      (Finset.mem_filter.mp hd).2⟩
  · intro d _ e _ h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro p hp
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hp
    have he : p-1+1 = p := by omega
    exact ⟨⟨p-1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change p-1+1 < n
      rwa [he]⟩, he⟩

/-- In the self-energy jet every extra power belongs to the same side of the cut. -/
private theorem selfSum_words (P : Params) (w : List Photon) (j : ℕ) (z : ℝ) (y :
    Reference.PhotonMomenta w) :
    selfEnergyIntegrand P w j z y = ∑ r : ↥w.toFinset → Fin 4, readWord P w y r
      (∑ a ∈ totalPowers w.length j,
        orderedProduct (lineFactor (selfKey w) (contourShift P) y a r z)) := by
  change (∑ a ∈ (selfKey w).massOrders j 0, bareIntegrand P .self z (selfKey w) a y) = _
  rw [show (selfKey w).massOrders j 0 = totalPowers (selfKey w).sites.length j from indices_self _
      _,
    sum_totalPowers_cast (self_length w)]
  refine (Finset.sum_congr rfl fun a _ => integrand_word P .self (by decide) (selfKey w)
    (self_length w) a z y).trans ?_
  simp only [map_sum]
  exact Finset.sum_comm

/-- The integrand of the charge at the energy `z`. -/
private def probeSumAt (P : Params) (w : List Photon) (j : ℕ) (z : ℝ) (y :
    Reference.PhotonMomenta w) : ℂ :=
  ∑ p ∈ Finset.Ico 1 w.length, ∑ k ∈ Finset.range (j+1),
    let u := probeKey w p
    ∑ a ∈ u.massOrders k (j-k), bareIntegrand P .charge z u a y

/-- The sum over the two probe jets is the sum over all powers of the marked word. -/
private theorem probeSumAt_words (P : Params) (w : List Photon) (j : ℕ) (z : ℝ) (y :
    Reference.PhotonMomenta w) :
    probeSumAt P w j z y = ∑ r : ↥w.toFinset → Fin 4, readWord P w y r
      (∑ d ∈ gapSites w.length, ∑ a ∈ totalPowers (w.length+1) j,
        orderedProduct (lineFactor (probeKey w (d.val+1)) (contourShift P) y a r z)) := by
  simp only [probeSumAt, map_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (↥w.toFinset → Fin 4)))
    (t := gapSites w.length), sum_gapSites w.length (fun p =>
      ∑ r : ↥w.toFinset → Fin 4, ∑ a ∈ totalPowers (w.length+1) j,
        readWord P w y r (orderedProduct (lineFactor (probeKey w p) (contourShift P) y a r z)))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := (Finset.mem_Ico.mp hp).2.le
  change (∑ k ∈ Finset.range (j+1), ∑ a ∈ Reference.massOrders (probeKey w p).sites p k (j-k),
    bareIntegrand P .charge z (probeKey w p) a y) = _
  rw [sum_indices_split, sum_totalPowers_cast (probe_length w p hp')]
  refine (Finset.sum_congr rfl fun a _ => integrand_word P .charge (by decide) (probeKey w p)
    (probe_length w p hp') a z y).trans ?_
  exact Finset.sum_comm

/-- The derivative of a gap in the energy, at any safe energy: minus the gap, `gamma 0`, the gap. -/
private theorem gapAt_slope (hE : HasDerivAtLine) (u : PlacedWord) (b : ℝ) (y :
    Reference.PhotonMomenta u.w) (i : ℕ) (z : ℝ)
    (hne : dotV (lineMomentum u z (shiftedMomenta u.w b y) i) (lineMomentum u z (shiftedMomenta u.w
        b y) i) + 1 ≠ 0) :
    Slope z (gapAt u b y i) (gapAt u b y i z)
      (-(gapAt u b y i z * gamma 0 * gapAt u b y i z)) := by
  let q := lineMomentum u z (shiftedMomenta u.w b y) i
  let Y (s : ℝ) := signedGap (q + Pi.single 0 (s : ℂ))
  have hY : Y 0 = signedGap q := by simp only [Y, Complex.ofReal_zero, Pi.single_zero, add_zero]
  have he (t : ℝ) : Y (t-z) = gapAt u b y i t := by
    apply congrArg signedGap
    simp only [q, lineMomentum, Complex.ofReal_sub, ← smul_rest, sub_smul]
    abel
  refine ⟨rfl, fun l m => ?_⟩
  have h : HasDerivAt (fun s => Y s l m) ((-(Y 0 * gamma 0 * Y 0)) l m) 0 := hE q hne l m
  rw [hY] at h
  have hd := h.scomp_of_eq z ((hasDerivAt_id z).sub_const z) (by simp)
  simpa only [Function.comp_def, id_eq, he, one_smul] using! hd

/-- The electron line with an external vertex on the line `d`. -/
private def siteInsertion (u : PlacedWord) (b : ℝ) (y : Reference.PhotonMomenta u.w) {n : ℕ}
    (a : Fin n → Fin 5) (r : ↥u.photons → Fin 4) (z : ℝ) (d : Fin n) (k : ℕ) : SeSpinMatrix :=
  gapInsertion (gapAt u b y d z) (a d).val k * vertexAt u r d

/-- In the derivative of one word, each term chooses a gap and a split of its power. -/
private theorem selfWord_slope (hE : HasDerivAtLine) (w : List Photon) (b z : ℝ) (y :
    Reference.PhotonMomenta w)
    (a : Fin w.length → Fin 5) (r : ↥w.toFinset → Fin 4)
    (hne : ∀ d ∈ gapSites w.length,
      let p := lineMomentum (selfKey w) z (shiftedMomenta w b y) d.val
      dotV p p + 1 ≠ 0) :
    let F := fun t => lineFactor (selfKey w) b y a r t
    Slope z (fun t => orderedProduct (F t)) (orderedProduct (F z))
      (-(∑ d ∈ gapSites w.length, ∑ k ∈ Finset.range ((a d).val+1),
        orderedProduct (update (F z) d (siteInsertion (selfKey w) b y a r z d k)))) := by
  let F := fun t => lineFactor (selfKey w) b y a r t
  let X := siteInsertion (selfKey w) b y a r z
  let D (d : Fin w.length) := if d.val+1 < w.length then
    -(∑ k ∈ Finset.range ((a d).val+1), X d k) else 0
  have hF (d : Fin w.length) : Slope z (fun t => F t d) (F z d) (D d) := by
    by_cases hd : d.val+1 < w.length
    · have hg := gapAt_slope hE (selfKey w) b y d z
        (hne d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩))
      have hs := (gapPower_slope hg (a d).val).mul (Slope.const z (vertexAt (selfKey w) r d))
      simpa only [F, D, lineFactor, ite_eq_left hd, ite_eq_right hd.ne, mul_zero, add_zero, neg_mul,
        Finset.sum_mul, X, siteInsertion] using hs
    · have he : d.val+1 = w.length := by
        have := d.isLt
        omega
      simpa only [D, ite_eq_right hd, F, lineFactor, ite_eq_left he] using
        Slope.const z (vertexAt (selfKey w) r d)
  have hsum :
      (∑ d : Fin w.length, orderedProduct (update (F z) d (D d))) =
      -(∑ d ∈ gapSites w.length, ∑ k ∈ Finset.range ((a d).val+1),
        orderedProduct (update (F z) d (X d k))) := by
    simp only [gapSites, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d.val+1 < w.length
    · simp only [D, ite_eq_left hd, orderedProduct_update, mul_neg, neg_mul, Finset.mul_sum,
        Finset.sum_mul]
    · simp only [D, ite_eq_right hd, orderedProduct_update, mul_zero, zero_mul, neg_zero]
  have hs := orderedProduct_slope F D hF
  rw [hsum] at hs
  exact hs

/-- Summing the word derivatives replaces the gap split by the full marked word. -/
private theorem selfWords_slope (hE : HasDerivAtLine) (w : List Photon) (j : ℕ) (hj : j < 5)
    (b z : ℝ) (y : Reference.PhotonMomenta w) (r : ↥w.toFinset → Fin 4)
    (hne : ∀ d ∈ gapSites w.length,
      let p := lineMomentum (selfKey w) z (shiftedMomenta w b y) d.val
      dotV p p + 1 ≠ 0) :
    let F := fun t => ∑ a ∈ totalPowers w.length j,
      orderedProduct (lineFactor (selfKey w) b y a r t)
    Slope z F (F z)
      (-(∑ d ∈ gapSites w.length, ∑ a ∈ totalPowers (w.length+1) j,
        orderedProduct (lineFactor (probeKey w (d.val+1)) b y a r z))) := by
  have h := Slope.sum (totalPowers w.length j) fun a => selfWord_slope hE w b z y a r hne
  simp only [Finset.sum_neg_distrib] at h
  rw [Finset.sum_comm (s := totalPowers w.length j) (t := gapSites w.length)] at h
  refine ⟨h.1, ?_⟩
  have he :
      (∑ d ∈ gapSites w.length, ∑ a ∈ totalPowers w.length j,
        ∑ k ∈ Finset.range ((a d).val+1), orderedProduct
          (update (lineFactor (selfKey w) b y a r z) d (siteInsertion (selfKey w) b y a r z d k))) =
      ∑ d ∈ gapSites w.length, ∑ a ∈ totalPowers (w.length+1) j,
        orderedProduct (lineFactor (probeKey w (d.val+1)) b y a r z) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := (Finset.mem_filter.mp hd).2
    rw [← sum_splitPower d hd' hj]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k hk => ?_
    exact (word_split w d hd' b z y r a k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).symm
  rw [← he]
  exact h.2

/-- The charge-insertion identity holds throughout the real energy window. -/
private theorem selfSum_hasDerivAt (hA : ContourShiftBounds) (hB : HalfShiftLeReDenominator) (hE :
    HasDerivAtLine)
    (P : Params) (hP : Physical P) {T : Finset Photon} {w : List Photon} (hw :
        IsIrreducibleWord T w)
    (j : ℕ) (hj : j < 5) (z : ℝ) (hz : |z-1| < contourShift P / 2) (y : Reference.PhotonMomenta w) :
    HasDerivAt (fun t => selfEnergyIntegrand P w j t y) (-probeSumAt P w j z y) z := by
  obtain ⟨hb, hb', _⟩ := hA P hP
  have hn (d : Fin w.length) (hd : d ∈ gapSites w.length) :
      let p := lineMomentum (selfKey w) z (shiftedMomenta w (contourShift P) y) d.val
      dotV p p + 1 ≠ 0 := by
    dsimp only
    have hpos := hB .self (selfKey w) (self_fits hw) (contourShift P) z hb hb' hz y d
      (by rw [self_length]; exact (Finset.mem_filter.mp hd).2)
    dsimp only at hpos
    intro hzero
    rw [hzero] at hpos
    simp at hpos
    linarith
  simp only [selfSum_words, probeSumAt_words]
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun r _ => ?_
  rw [← map_neg]
  exact readWord_slope P w y r (selfWords_slope hE w j hj (contourShift P) z y r hn)

/-- The derivative of the self-energy integrand in the energy is, up to sign, the integrand of the
charge; from the statements it depends on. -/
theorem hasDerivAt_selfEnergyIntegrand_of : ContourShiftBounds → HalfShiftLeReDenominator →
    HasDerivAtLine → HasDerivAtSelfEnergyIntegrand := by
  intro hA hB hE P hP T w hw j hj y
  have h := selfSum_hasDerivAt hA hB hE P hP hw j (by omega) 1
    (by simp [(hA P hP).1]) y
  exact h

section Decay

open scoped Matrix.Norms.Operator

open MeasureTheory Set

/-- At zero loop momentum the real part of each denominator on the shifted contour is at least
`b / 2`. -/
private theorem contour_offset_lower (hgap : HalfShiftLeReDenominator) {q : Projection} {u :
    PlacedWord} (hu : u.IsFor q)
    {b z : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16) (hz : |z-1| < b/2)
    {i : ℕ} (hi : i+1 < u.sites.length) :
    b/2 ≤ 1 - (z - (opened u (i+1)).card * b)^2 := by
  have hzero := hgap q u hu b z hb hb' hz (0 : Reference.PhotonMomenta u.w) i hi
  dsimp only at hzero
  rw [denominator_real] at hzero
  simpa [openMomentum] using hzero

/-- Each component of the contour momentum grows at most linearly in the open sum. -/
private theorem mom_norm_le (hgap : HalfShiftLeReDenominator) {q : Projection} {u :
    PlacedWord} (hu : u.IsFor q)
    {b z : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16) (hz : |z - 1| < b/2)
    (x : Reference.PhotonMomenta u.w) {i : ℕ} (hi : i+1 < u.sites.length) :
    ‖lineMomentum u z (shiftedMomenta u.w b x) i‖ ≤ 1 + ‖openMomentum u (i+1) x‖ := by
  have hoff := contour_offset_lower hgap hu hb hb' hz hi
  have hreal : |z - (opened u (i+1)).card * b| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    linarith
  let s := openMomentum u (i+1) x
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 + ‖s‖)).mpr ?_
  refine Fin.cases ?_ fun j => ?_
  · rw [mom_zero]
    refine (norm_sub_le _ _).trans ?_
    simp only [Complex.norm_real, norm_mul, Complex.norm_I, one_mul]
    rw [Real.norm_eq_abs]
    exact add_le_add hreal (norm_le_pi_norm s 0)
  · rw [mom_succ, norm_neg, Complex.norm_real]
    exact (norm_le_pi_norm s j.succ).trans (by linarith)

/-- The real gap at zero loop momenta and the squared components give a quadratic bound. -/
private theorem denominator_lower (hgap : HalfShiftLeReDenominator) {q : Projection} {u :
    PlacedWord} (hu : u.IsFor q)
    {b z : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16) (hz : |z - 1| < b/2)
    (x : Reference.PhotonMomenta u.w) {i : ℕ} (hi : i+1 < u.sites.length) :
    let p := lineMomentum u z (shiftedMomenta u.w b x) i
    (b/4) * (1 + ‖openMomentum u (i+1) x‖)^2 ≤ ‖dotV p p + 1‖ := by
  dsimp only
  have hoff := contour_offset_lower hgap hu hb hb' hz hi
  let s := openMomentum u (i+1) x
  have hscalar : (b/2) * ‖s‖^2 ≤ ‖s‖^2 := by
    simpa using mul_le_mul_of_nonneg_right (show b/2 ≤ 1 by linarith) (sq_nonneg ‖s‖)
  calc
    (b/4) * (1 + ‖s‖)^2 ≤ b/2 + ‖s‖^2 := by
      nlinarith only [hscalar, mul_nonneg (by positivity : 0 ≤ b/4) (sq_nonneg (‖s‖ - 1))]
    _ ≤ (dotV (lineMomentum u z (shiftedMomenta u.w b x) i) (lineMomentum u z (shiftedMomenta u.w b
        x) i) + 1).re := by
      rw [denominator_real]
      exact add_le_add hoff (momentum_norm_sq_le s)
    _ ≤ _ := Complex.re_le_norm _

/-- The zero-transfer propagator has inverse-linear decay in the open loop sum. -/
private theorem norm_propagator_le (hgap : HalfShiftLeReDenominator) {q : Projection} {u :
    PlacedWord} (hu : u.IsFor q)
    {b z : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16) (hz : |z - 1| < b/2)
    (x : Reference.PhotonMomenta u.w) {i : ℕ} (hi : i+1 < u.sites.length) :
    let p := lineMomentum u z (shiftedMomenta u.w b x) i
    ‖(dotV p p + 1)⁻¹ • sdUnitNumerator p‖ ≤ (8 * gammaBound / b) / (1 +
        ‖openMomentum u (i+1) x‖) := by
  let p := lineMomentum u z (shiftedMomenta u.w b x) i
  let t := 1 + ‖openMomentum u (i+1) x‖
  have ht : 0 < t := by dsimp [t]; positivity
  have hD := denominator_lower hgap hu hb hb' hz x hi
  have hnum : ‖sdUnitNumerator p‖ ≤ (2 * gammaBound) * t := by
    refine (norm_unitNumerator_le p).trans ?_
    have h := mul_le_mul_of_nonneg_left (mom_norm_le hgap hu hb hb' hz x hi)
      (zero_le_one.trans one_le_gammaBound)
    change gammaBound * ‖p‖ ≤ gammaBound * t at h
    have ht' : 1 ≤ t := le_add_of_nonneg_right (norm_nonneg _)
    calc
      gammaBound * (1 + ‖p‖) ≤ gammaBound * t + gammaBound * t := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left ht' (zero_le_one.trans one_le_gammaBound)) h
      _ = _ := by ring
  change ‖(dotV p p + 1)⁻¹ • sdUnitNumerator p‖ ≤ (8 * gammaBound / b) / t
  rw [norm_smul, norm_inv, ← div_eq_inv_mul]
  calc
    _ ≤ (2 * gammaBound * t) / ((b/4) * t^2) := by
      have hbase : 0 < (b/4) * t^2 := by positivity
      have hden : 0 < ‖dotV p p + 1‖ := hbase.trans_le hD
      exact (div_le_div_of_nonneg_right hnum hden.le).trans
        (div_le_div_of_nonneg_left (by positivity [zero_le_one.trans one_le_gammaBound]) hbase hD)
    _ = _ := by field_simp; ring

/-- A bound of the propagator on the shifted contour. -/
private def propagatorBound (b : ℝ) : ℝ := 1 + 8 * gammaBound / b

private theorem one_le_propagatorBound {b : ℝ} (hb : 0 < b) : 1 ≤ propagatorBound b :=
  le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans one_le_gammaBound)) hb.le)

/-- A positive power retains one inverse-linear factor. -/
private theorem norm_power_decay {K t : ℝ} (hK : 1 ≤ K) (ht : 1 ≤ t)
    {A : SeSpinMatrix} (hA : ‖A‖ ≤ K/t) {e : ℕ} (he : e ≤ 4) :
    ‖A^(e+1)‖ ≤ K^5/t := by
  have hK₀ := zero_le_one.trans hK
  have ht₀ := zero_le_one.trans ht
  have hA' : ‖A‖ ≤ K := hA.trans (div_le_self hK₀ ht)
  calc
    _ ≤ ‖A‖ * ‖A^e‖ := by rw [pow_succ']; exact norm_mul_le _ _
    _ ≤ (K/t) * K^e :=
      mul_le_mul hA ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hA' e))
        (norm_nonneg _) (div_nonneg hK₀ ht₀)
    _ = K^(e+1) / t := by rw [pow_succ']; ring
    _ ≤ K^5/t := div_le_div_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) ht₀

/-- The site norm is bounded by a constant divided by its gap scale. -/
private theorem norm_lineFactor (hgap : HalfShiftLeReDenominator) {q : Projection} {u :
    PlacedWord} (hu : u.IsFor q)
    {b z : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16) (hz : |z-1| < b/2)
    (y : Reference.PhotonMomenta u.w) (a : u.Insertions) (r : ↥u.photons → Fin 4) (i :
        Fin u.sites.length) :
    ‖lineFactor u b y a r z i‖ ≤ propagatorBound b ^ 5 * gammaBound / gapScale u y i := by
  have hK := one_le_propagatorBound hb
  have hΓ : ‖vertexAt u r i‖ ≤ gammaBound := norm_gamma_le _
  by_cases hi : i.val+1 = u.sites.length
  · simp only [lineFactor, gapScale, ite_eq_left hi, div_one]
    exact hΓ.trans (le_mul_of_one_le_left (zero_le_one.trans one_le_gammaBound) (one_le_pow₀ hK))
  · have hi' : i.val+1 < u.sites.length := by
      have := i.isLt
      omega
    let t := 1 + ‖openMomentum u (i.val+1) y‖
    have ht : 1 ≤ t := le_add_of_nonneg_right (norm_nonneg _)
    have hA : ‖gapAt u b y i z‖ ≤ propagatorBound b / t := by
      rw [gapAt, signedGap_eq, norm_neg, propU]
      refine (norm_propagator_le hgap hu hb hb' hz y hi').trans ?_
      exact div_le_div_of_nonneg_right (by dsimp [propagatorBound]; linarith) (zero_le_one.trans ht)
    have hp := norm_power_decay hK ht hA (Nat.le_of_lt_succ (a i).isLt)
    simp only [lineFactor, gapScale, ite_eq_right hi]
    calc
      _ ≤ ‖gapAt u b y i z ^ ((a i).val+1)‖ * ‖vertexAt u r i‖ := norm_mul_le _ _
      _ ≤ (propagatorBound b ^ 5 / t) * gammaBound :=
        mul_le_mul hp hΓ (norm_nonneg _) (div_nonneg (by positivity [zero_le_one.trans hK])
            (zero_le_one.trans ht))
      _ = _ := by dsimp only [t]; ring

/-- The product of gap scales gives inverse-linear decay in the full loop norm. -/
private theorem word_decay (hgap : HalfShiftLeReDenominator) {q : Projection} {u :
    PlacedWord} (hu : u.IsFor q)
    {b z : ℝ} (hb : 0 < b) (hb' : b ≤ 1/16) (hz : |z-1| < b/2)
    (y : Reference.PhotonMomenta u.w) {n : ℕ} (hn : u.sites.length = n) (a : Fin n → Fin 5) (r :
        ↥u.photons → Fin 4) :
    ‖orderedProduct (lineFactor u b y a r z)‖ ≤
      (2 * (propagatorBound b ^ 5 * gammaBound)^n) / momentumSize u.w y := by
  subst n
  let B := propagatorBound b ^ 5 * gammaBound
  let D := ∏ i, gapScale u y i
  let F := lineFactor u b y a r z
  have hD : momentumSize u.w y / 2 ≤ D := by dsimp only [D]; linarith [size_le_gap_prod hu y]
  have hsize : 0 < momentumSize u.w y := by unfold momentumSize; positivity
  have hB : 0 ≤ B := by
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_propagatorBound hb)) _)
      (zero_le_one.trans one_le_gammaBound)
  have hprod : ‖orderedProduct F‖ ≤ ∏ i, ‖F i‖ := by
    simpa only [orderedProduct, List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn,
      Function.comp_apply]
      using List.norm_prod_le (List.ofFn F).reverse
  calc
    _ ≤ ∏ i, ‖F i‖ := hprod
    _ ≤ ∏ i, B / gapScale u y i :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
        norm_lineFactor hgap hu hb hb' hz y a r i
    _ = B ^ u.sites.length / D := by
      simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, D]
    _ ≤ B ^ u.sites.length / (momentumSize u.w y / 2) :=
      div_le_div_of_nonneg_left (pow_nonneg hB _) (by positivity) hD
    _ = _ := by dsimp only [B]; ring

/-- The regulated photon propagators: for each photon the difference for the masses `lam` and `Λ`,
over `π²`. -/
private def photonWeightOfWord (w : List Photon) (y : Reference.PhotonMomenta w) : ℝ := ∏ i, (1 +
    ‖y i‖ ^ 2)⁻¹ ^ 2

/-- The regulated photon factors of a word are bounded by a constant times its photon weight. -/
private theorem photon_decay (P : Params) (hP : Physical P) (w : List Photon) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Reference.PhotonMomenta w,
        ‖regulatedPhotons P (selfKey w) y‖ ≤ C * photonWeightOfWord w y := by
  obtain ⟨C, hC, h⟩ := integral_norm_heatWeight_le P hP (selfKey w)
  refine ⟨C, hC, fun y => ?_⟩
  have he := (integral_regulated_heatWeight P hP (selfKey w) y).2
  rw [← he]
  exact (norm_integral_le_integral_norm _).trans (h y)

/-- Reading a word multiplies its rest trace by the photon weight in norm. -/
private theorem norm_readWord (P : Params) (w : List Photon) (y : Reference.PhotonMomenta w)
    (r : ↥w.toFinset → Fin 4) (A : SeSpinMatrix) :
    ‖readWord P w y r A‖ = ‖regulatedPhotons P (selfKey w) y‖ * ‖restTrace_aux A‖ := by
  have hs (l : ↥w.toFinset) : ‖sdTraceMetricSign (r l)‖ = 1 := by
    unfold sdTraceMetricSign
    split <;> simp
  simp only [readWord, LinearMap.smul_apply, smul_eq_mul, norm_mul, norm_prod, hs,
    Finset.prod_const_one, mul_one]

/-- The marked words in the energy derivative have a common pointwise majorant. -/
private theorem probeSumAt_bound (hA : ContourShiftBounds) (hB : HalfShiftLeReDenominator) (P :
    Params) (hP : Physical P)
    {T : Finset Photon} {w : List Photon} (hw : IsIrreducibleWord T w) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Reference.PhotonMomenta w) z, |z-1| < contourShift P/2 →
      ‖probeSumAt P w j z y‖ ≤ C * majorant w y := by
  obtain ⟨hb, hb', _⟩ := hA P hP
  obtain ⟨Cγ, hCγ, hγ⟩ := photon_decay P hP w
  let L : SeSpinMatrix →L[ℂ] ℂ := restTrace_aux.toContinuousLinearMap
  obtain ⟨Ctr, hCtr, htr⟩ := L.bound
  let Cword := 2 * (propagatorBound (contourShift P) ^ 5 * gammaBound)^(w.length+1)
  let Cterm := Cγ * Ctr * Cword
  let n : ℝ := Fintype.card (↥w.toFinset → Fin 4)
  let g : ℝ := (gapSites w.length).card
  let m : ℝ := (totalPowers (w.length+1) j).card
  have hCword : 0 ≤ Cword := by
    have hK := zero_le_one.trans (one_le_propagatorBound hb)
    have hG := zero_le_one.trans one_le_gammaBound
    dsimp only [Cword]
    positivity
  have hCterm : 0 ≤ Cterm := mul_nonneg (mul_nonneg hCγ.le hCtr.le) hCword
  refine ⟨1 + n * g * m * Cterm, by positivity, ?_⟩
  intro y z hz
  let f (r : ↥w.toFinset → Fin 4) (d : Fin w.length) (a : Fin (w.length+1) → Fin 5) :=
    readWord P w y r (orderedProduct (lineFactor (probeKey w (d.val+1)) (contourShift P) y a r z))
  have hf (r : ↥w.toFinset → Fin 4) (d : Fin w.length) (hd : d ∈ gapSites w.length)
      (a : Fin (w.length+1) → Fin 5) : ‖f r d a‖ ≤ Cterm * majorant w y := by
    have hd' := (Finset.mem_filter.mp hd).2
    have hfit : (probeKey w (d.val+1)).IsFor .charge := by
      refine ⟨?_, ⟨Nat.succ_pos _, hd'⟩, rfl⟩
      change IsIrreducibleWord w.toFinset w
      rwa [hw.2.1]
    let A := orderedProduct (lineFactor (probeKey w (d.val+1)) (contourShift P) y a r z)
    have hA' : ‖A‖ ≤ Cword / momentumSize w y :=
      word_decay hB hfit hb hb' hz y (probe_length w (d.val+1) hd'.le) a r
    have hnonneg : 0 ≤ photonWeightOfWord w y := by unfold photonWeightOfWord; positivity
    change ‖readWord P w y r A‖ ≤ _
    rw [norm_readWord]
    calc
      _ ≤ (Cγ * photonWeightOfWord w y) * (Ctr * (Cword / momentumSize w y)) :=
        mul_le_mul (hγ y) ((htr A).trans (mul_le_mul_of_nonneg_left hA' hCtr.le))
          (norm_nonneg _) (mul_nonneg hCγ.le hnonneg)
      _ = _ := by simp only [Cterm, majorant, photonWeightOfWord, div_eq_mul_inv]; ring
  have hmajor : 0 ≤ majorant w y := by
    unfold majorant momentumSize
    positivity
  simp only [probeSumAt_words, map_sum]
  change ‖∑ r, ∑ d ∈ gapSites w.length, ∑ a ∈ totalPowers (w.length+1) j, f r d a‖ ≤ _
  calc
    _ ≤ ∑ r, ∑ d ∈ gapSites w.length, ∑ a ∈ totalPowers (w.length+1) j, ‖f r d a‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      exact norm_sum_le _ _
    _ ≤ ∑ _r : ↥w.toFinset → Fin 4, ∑ _d ∈ gapSites w.length,
        ∑ _a ∈ totalPowers (w.length+1) j, Cterm * majorant w y :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun d hd =>
        Finset.sum_le_sum fun a _ => hf r d hd a
    _ = (n * g * m * Cterm) * majorant w y := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, n, g, m]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hmajor

/-- The difference quotients of the self-energy integrand have an integrable bound; from the
statements it depends on. -/
theorem norm_selfEnergyIntegrand_sub_le_of : ContourShiftBounds → HalfShiftLeReDenominator →
    HasDerivAtLine → NormSelfEnergyIntegrandSubLe := by
  intro hA hB hE P hP T w hw j hj
  obtain ⟨C, hC, hbound⟩ := probeSumAt_bound hA hB P hP hw j
  refine ⟨C, hC, fun y z hz => ?_⟩
  let s := Ioo (1 - contourShift P/2) (1 + contourShift P/2)
  have hs (t : ℝ) : t ∈ s ↔ |t-1| < contourShift P/2 := by
    rw [abs_lt]
    change (1 - contourShift P/2 < t ∧ t < 1 + contourShift P/2) ↔ (- (contourShift P/2) < t-1 ∧
        t-1 < contourShift P/2)
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hD (t : ℝ) (ht : t ∈ s) :
      HasDerivWithinAt (fun x => selfEnergyIntegrand P w j x y) (-probeSumAt P w j t y) s t :=
    (selfSum_hasDerivAt hA hB hE P hP hw j (by omega) t ((hs t).mp ht) y).hasDerivWithinAt
  have hderiv (t : ℝ) (ht : t ∈ s) : ‖-probeSumAt P w j t y‖ ≤ C * majorant w y := by
    rw [norm_neg]
    exact hbound y t ((hs t).mp ht)
  have h₁ : (1 : ℝ) ∈ s := (hs 1).mpr (by simp [(hA P hP).1])
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hD hderiv h₁ ((hs z).mpr hz.1)

end Decay

end

end QED.FourLoop.GroupV.Link
