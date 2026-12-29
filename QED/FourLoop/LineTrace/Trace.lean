/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Map
public import QED.FourLoop.SetFour.TraceDirections

/-!
# A program computes formal traces

If a program ends with closed words, then the coefficient of the unit matrix in its last state is
one quarter of the sum of the formal traces of these words. The proof uses matrices for every even
number of directions; the result is an identity of polynomials in the dimension, the scalar
products and the inverse lines. So it holds in every commutative ring.

* `Item.factor`, `Data.pair`: the words and the scalar products of `QED.DimReg.FormalTrace`;
* `closed`: each index of a word occurs twice and is summed;
* `trace_closed`: the trace of a closed word;
* `Term.trace`: the coefficient times the formal trace;
* `trace_run`: **the result of a program is the sum of the traces of its words**.
-/

@[expose] public section

open Finset QED.DimReg.FormalTrace QED.FourLoop.TraceBlade QED.FourLoop.TraceBlade.Code
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace

/-! ### Closed words -/

/-- A letter as a factor of a formal trace. The numerator of a line `1 + v` is `1 - (-v)`. -/
def Item.factor : Item → Factor (List (ℕ × ℤ))
  | .line v => .prop v
  | .idx q => .site (.idx q)

/-- The indices in `Q` are the indices of the word, and each of them occurs twice. -/
def closed (Q : List ℕ) (w : List Item) : Bool :=
  decide (Q.Nodup ∧ (∀ q ∈ Q, (indices w).count q = 2) ∧ ∀ q ∈ indices w, q ∈ Q)

/-- The scalar products of two lines, with the minus sign of the metric. -/
def Data.pair {C : Type*} [CommRing C] (Δ : Data C) (v w : List (ℕ × ℤ)) : C :=
  -(w.map fun e => (e.2 : C) * Δ.dots v e.1).sum

/-- The number of occurrences of an index in the factors of a word is its number of occurrences in
the indices of the word. -/
theorem countF_factor (q : ℕ) (w : List Item) :
    countF q (w.map Item.factor) = (indices w).count q := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [countF] at ih ⊢
    cases z with
    | line v => simpa [Item.factor, indices, List.countP_cons] using ih
    | idx r => simpa [Item.factor, indices, List.countP_cons, List.count_cons] using ih

section Even

variable {A : Type*} [Ring A] [Algebra ℂ A] {D : ℕ} {G : Gammas ℂ A D} {ι : ℂ}
  {P : ℕ → Fin D → ℂ} {τ : A →ₗ[ℂ] ℂ} {Δ : Data ℂ}

/-- The sum over a list of indices is the sum over the functions on the set of the indices. -/
theorem sumOver_eq {M : Type*} [AddCommMonoid M] {Q : List ℕ} (hQ : Q.Nodup)
    (f : (ℕ → Fin D) → M) (β : ℕ → Fin D) : sumOver Q f β =
      ∑ i : Q.toFinset → Fin D, f fun q => if h : q ∈ Q.toFinset then i ⟨q, h⟩ else β q := by
  induction Q generalizing β with
  | nil =>
    have : IsEmpty ([] : List ℕ).toFinset :=
      ⟨fun x => List.not_mem_nil (List.mem_toFinset.mp x.2)⟩
    rw [sumOver, Fintype.sum_unique]
    congr 1
  | cons q Q ih =>
    obtain ⟨hq, hQ⟩ := List.nodup_cons.mp hQ
    have hq' : q ∉ Q.toFinset := fun h => hq (List.mem_toFinset.mp h)
    have hm {r : ℕ} (h : r ∈ Q.toFinset) : r ∈ (q :: Q).toFinset := by
      rw [List.toFinset_cons]
      exact mem_insert_of_mem h
    have h0 : q ∈ (q :: Q).toFinset := by
      rw [List.toFinset_cons]
      exact mem_insert_self _ _
    rw [sumOver]
    simp only [ih hQ]
    rw [← Fintype.sum_prod_type']
    refine (Finset.sum_bij' (fun i _ => (i ⟨q, h0⟩, fun r => i ⟨r, hm r.2⟩))
      (fun j _ r => if h : r.1 ∈ Q.toFinset then j.2 ⟨r, h⟩ else j.1)
      (by simp) (by simp) ?_ ?_ ?_).symm
    · intro i _
      funext r
      by_cases h : r.1 ∈ Q.toFinset
      · simp only [h, dite_true]
      · have h3 : r.1 = q := (List.mem_cons.mp (List.mem_toFinset.mp r.2)).resolve_right
          fun e => h (List.mem_toFinset.mpr e)
        obtain rfl : r = ⟨q, h0⟩ := Subtype.ext h3
        simp only [hq', dite_false]
    · intro j _
      refine Prod.ext ?_ (funext fun r => ?_)
      · simp only [hq', dite_false]
      · have := r.2
        simp only [this, dite_true]
    · intro i _
      congr 1
      funext r
      by_cases h : r ∈ Q.toFinset
      · simp only [h, hm h, dite_true]
      · by_cases h3 : r = q
        · subst h3
          simp only [h, h0, dite_true, dite_false, Function.update_self]
        · have h4 : r ∉ (q :: Q).toFinset := by
            rw [List.toFinset_cons, mem_insert]
            exact fun e => e.elim h3 h
          simp only [h, h4, dite_false, Function.update_of_ne h3]

/-- A closed word with the summed indices `Q` contains twice as many indices as `Q`. -/
theorem length_indices {Q : List ℕ} {w : List Item} (h : closed Q w = true) :
    (indices w).length = 2 * Q.length := by
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
  have h4 : (indices w).toFinset = Q.toFinset := by
    ext q
    simp only [List.mem_toFinset]
    exact ⟨h3 q, fun hq => List.count_pos_iff.mp (by rw [h2 q hq]; exact two_pos)⟩
  rw [← List.sum_toFinset_count_eq_length, h4,
    sum_congr rfl fun q hq => h2 q (List.mem_toFinset.mp hq), sum_const,
    List.toFinset_card_of_nodup h1, smul_eq_mul, mul_comm]

/-- The product of the matrices of a word, and the matrices of a formal trace. -/
theorem wordVal_eq (w : List Item) (β : ℕ → Fin D) : wordVal G ι P w β = ι ^ (indices w).length •
    ((w.map Item.factor).map (factorEnd G 1 (fun v => -vector P v) β)).prod := by
  induction w with
  | nil => simp [wordVal, indices]
  | cons z w ih =>
    rw [wordVal, List.map_cons, List.prod_cons, ← wordVal, ih, List.map_cons, List.map_cons,
      List.prod_cons]
    cases z with
    | line v =>
      have h : indices (.line v :: w) = indices w := rfl
      rw [h, itemVal, Item.factor, factorEnd, one_smul, map_neg, sub_neg_eq_add, mul_smul_comm]
    | idx q =>
      have h : indices (.idx q :: w) = q :: indices w := rfl
      rw [h, itemVal, Item.factor, factorEnd, letterEnd, unitV, map_smul, G.slash_single,
        List.length_cons, pow_succ, mul_smul_comm, smul_mul_assoc, smul_smul]

variable [Invertible (2 : ℂ)]

omit [Invertible (2 : ℂ)] in
/-- **The trace of a closed word.** -/
theorem trace_closed (h : Geometry G ι P τ Δ) (h1 : τ 1 = 4) {Q : List ℕ} {w : List Item}
    (hw : closed Q w = true) (β : ℕ → Fin D) (i₀ : Fin D) (hβ : β = fun _ => i₀) :
    τ (sumOver Q (wordVal G ι P w) β) =
      (-1) ^ Q.length * wordTrace Δ.dim Δ.pair 1 (w.map Item.factor) := by
  have hc := of_decide_eq_true hw
  have h2 := wordTrace_eq_trace G h.even h.cyc h1 1 (fun v => -vector P v)
    (l := w.map Item.factor) (Q := Q.toFinset) i₀ fun q => by
      rw [countF_factor]
      split_ifs with hq
      · exact hc.2.1 q (List.mem_toFinset.mp hq)
      · exact List.count_eq_zero_of_not_mem fun e => hq (List.mem_toFinset.mpr (hc.2.2 q e))
  have h3 : (fun a b => ∑ μ, (-vector P a) μ * (-vector P b) μ) = Δ.pair := by
    funext a b
    have h4 : ∑ μ, (-vector P a) μ * (-vector P b) μ = -form ℂ D (vector P a) (vector P b) := by
      rw [form_apply, neg_neg]
      exact sum_congr rfl fun μ _ => by rw [Pi.neg_apply, Pi.neg_apply, neg_mul_neg]
    rw [h4, Data.pair]
    congr 1
    induction b with
    | nil => rw [vector_nil, map_zero, List.map_nil, List.sum_nil]
    | cons e b ih =>
      have h5 : ∑ μ, (-vector P a) μ * (-vector P b) μ =
          -form ℂ D (vector P a) (vector P b) := by
        rw [form_apply, neg_neg]
        exact sum_congr rfl fun μ _ => by rw [Pi.neg_apply, Pi.neg_apply, neg_mul_neg]
      rw [vector_cons, map_add, map_smul, smul_eq_mul, ih h5, List.map_cons, List.sum_cons,
        h.dots]
  rw [h3, ← h.dim] at h2
  rw [← h2, sumOver_eq hc.1, hβ, map_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [wordVal_eq, map_smul, length_indices hw, pow_mul, pow_two, h.unit, smul_eq_mul]

/-- Without open indices only the unit matrix has a trace. -/
theorem trace_state (h : Geometry G ι P τ Δ) (h1 : τ 1 = 4) {S : State ℂ} (hS : S ∈ Open ℂ ∅)
    (β : ℕ → Fin D) : τ (stateVal G ι P β S) = 4 * S 0 := by
  refine eq_of_codes (f := τ ∘ₗ stateVal G ι P β)
    (g := (4 : ℂ) • Finsupp.lapply (R := ℂ) 0) hS ?_
  rintro _ ⟨b, t, hf, rfl⟩
  have ht : ∀ q < 6, t q = 0 := fun q hq => (hf.of_notMem hq (notMem_empty q)).2
  have he : enc b t = b := by
    rw [enc_eq, ht 0 (by norm_num), ht 1 (by norm_num), ht 2 (by norm_num), ht 3 (by norm_num),
      ht 4 (by norm_num), ht 5 (by norm_num)]
    ring
  have h3 : tags ι P β t = 1 := prod_eq_one fun q hq => by rw [ht q (mem_range.mp hq), tagv_zero]
  rw [LinearMap.comp_apply, stateVal_single, one_smul, hf.val, fitVal, h3, one_smul, he,
    LinearMap.smul_apply, Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs with hb
  · subst hb
    have h4 : bits 0 = [] := by decide
    rw [blade, h4, List.map_nil, show wedge ([] : List (Fin D → ℂ)) = 1 from rfl, G.blade_one, h1,
      mul_one]
  · have h5 : bits b ≠ [] := fun e => hb (Nat.eq_of_testBit_eq fun j => by
      rw [Nat.zero_testBit]
      by_cases hj : j < 11
      · by_contra hc
        have := mem_bits.mpr ⟨hj, Bool.eq_true_of_not_eq_false hc⟩
        rw [e] at this
        exact List.not_mem_nil this
      · exact Nat.testBit_lt_two_pow (hf.lt.trans_le
          (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hj) : 2 ^ 11 ≤ 2 ^ j)))
    rw [mul_zero]
    refine trace_null (null_wedge (g := 0) h.even h.cyc ?_)
    rw [List.length_map]
    exact List.length_pos_iff.mpr h5

end Even

/-! ### The result of a program -/

/-- The coefficient of a term times the formal trace of its word. -/
def Term.trace {C : Type*} [CommRing C] (Δ : Data C) (t : Term) : C :=
  t.coeff Δ * ((-1) ^ t.q.length * wordTrace Δ.dim Δ.pair 1 (t.w.map Item.factor))

/-- The register at the start: the unit matrix, after which many vectors may follow. -/
def Reg.start : Reg := ⟨[], 64, [⟨[], [], [], []⟩]⟩

/-- **The words of a program**: the program runs on words, and all words are closed at the end. -/
def words (l : List Ins) : Option (List Term) :=
  match wrun l [.start] with
  | some (a :: _) => if a.o = [] ∧ ∀ t ∈ a.ws, closed t.q t.w = true then some a.ws else none
  | _ => none

/-- The coefficient of the unit matrix in the last state. -/
noncomputable def result {C : Type*} [CommRing C] (Δ : Data C) (l : List Ins) : C :=
  (run Δ l [.single 0 1]).getD 0 0 0

/-- The scalar products of five generators. -/
structure Data.Symm {C : Type*} [CommRing C] (Δ : Data C) : Prop where
  comm : ∀ i j, Δ.gram i j = Δ.gram j i
  zero : ∀ i j, 5 ≤ i → Δ.gram i j = 0

/-- The result for an even number of directions. -/
theorem result_even {Δ : Data ℂ} (hs : Δ.Symm) {n : ℕ} (hn : 5 ≤ n) (hd : Δ.dim = (2 * n : ℕ))
    {l : List Ins} {ws : List Term} (hw : words l = some ws) :
    4 * result Δ l = (ws.map (Term.trace Δ)).sum := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  obtain ⟨A, _, _, G, τ, hτ, h1⟩ := exists_gammas (2 * n)
  obtain ⟨V, hV⟩ := exists_vectors (G := fun i j : Fin 5 => -Δ.gram i j)
    (fun i j => by rw [hs.comm]) (show 10 ≤ 2 * n by omega)
  let P (i : ℕ) : Fin (2 * n) → ℂ := if h : i < 5 then V ⟨i, h⟩ else 0
  have hg : Geometry G Complex.I P τ Δ := by
    refine ⟨even_two_mul n, hτ, Complex.I_mul_I, hd, ?_⟩
    funext i j
    rw [form_apply]
    by_cases hi : i < 5
    · by_cases hj : j < 5
      · simp only [P, hi, hj, dite_true, hV, neg_neg]
      · simp only [P, hj, dite_false, Pi.zero_apply, mul_zero, sum_const_zero, neg_zero]
        rw [hs.comm, hs.zero j i (Nat.le_of_not_lt hj)]
    · simp only [P, hi, dite_false, Pi.zero_apply, zero_mul, sum_const_zero, neg_zero]
      exact hs.zero i j (Nat.le_of_not_lt hi)
  have h0 : Holds G Complex.I P τ Δ .start (.single 0 1) := by
    refine ⟨single_mem ⟨0, fun _ => 0, ⟨by norm_num, fun q _ => .inl ⟨by simp [Reg.start],
      Nat.zero_testBit _, rfl⟩⟩, by simp [enc]⟩ _, fun β => ?_⟩
    have h2 : codeVal G Complex.I P β 0 = 1 := by
      have h3 : bits 0 = [] := by decide
      have h4 (q : ℕ) : dig q 0 = 0 := by simp [dig]
      rw [codeVal, fitVal, tags, blade, h3]
      simp only [h4, tagv_zero, prod_const_one, one_smul]
      exact G.blade_one
    rw [stateVal_single, h2, one_smul]
    simp [Reg.start, Term.val, Term.coeff, sumOver, wordVal]
  rw [words] at hw
  split at hw
  case h_2 => exact absurd hw (by simp)
  case h_1 a r hr =>
    split_ifs at hw with hc
    obtain rfl := Option.some.inj hw
    have h2 := (holds_run hg l (.cons h0 .nil) hr).getD 0
    obtain ⟨h3, h4⟩ := h2
    rw [List.getD_cons_zero] at h3 h4
    rw [hc.1] at h3
    let i₀ : Fin (2 * n) := ⟨0, by omega⟩
    have h5 := trace_null (h4 fun _ => i₀)
    rw [map_sub, sub_eq_zero, trace_state hg h1 h3, map_list_sum, List.map_map] at h5
    rw [result, h5]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    rw [Function.comp_apply, Term.val, map_smul, smul_eq_mul,
      trace_closed hg h1 (hc.2 t ht) _ i₀ rfl, Term.trace]

/-! ### Every commutative ring -/

/-- The image of the scalar product of two lines is their scalar product for the image of the
data. -/
theorem map_pair {C C' : Type*} [CommRing C] [CommRing C'] (φ : C →+* C') (Δ : Data C)
    (v w : List (ℕ × ℤ)) : φ (Δ.pair v w) = (Δ.map φ).pair v w := by
  simp only [Data.pair, map_neg, map_list_sum, List.map_map, Function.comp_def, map_mul,
    map_intCast, map_dots]

/-- The image of the formal trace of a term is its formal trace for the image of the data. -/
theorem map_trace {C C' : Type*} [CommRing C] [CommRing C'] (φ : C →+* C') (Δ : Data C)
    (t : Term) : φ (t.trace Δ) = t.trace (Δ.map φ) := by
  rw [Term.trace, Term.trace, map_mul, map_mul, map_pow, map_neg, map_one, map_wordTrace,
    map_coeff, map_one]
  congr 3
  funext v w
  exact map_pair φ Δ v w

/-- The image of the result of a program is the result for the image of the data. -/
theorem map_result {C C' : Type*} [CommRing C] [CommRing C'] (φ : C →+* C') (Δ : Data C)
    (l : List Ins) : φ (result Δ l) = result (Δ.map φ) l := by
  rw [result, result, ← mapS_apply, ← getD_map, map_run, List.map_cons, List.map_nil, mapS_single,
    map_one]

/-- The variables of the general data: the scalar products and the inverse lines. The dimension is
the variable `none`. -/
abbrev Var := (ℕ × ℕ) ⊕ ℕ

/-- The general data. -/
noncomputable def general : Data (MvPolynomial (Option Var) ℤ) where
  dim := .X none
  gram i j := if i < 5 ∧ j < 5 then .X (some (.inl (min i j, max i j))) else 0
  inv j := .X (some (.inr j))

/-- All data are images of the general data. -/
theorem map_general {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) :
    general.map (MvPolynomial.aeval (R := ℤ) fun x : Option Var => x.elim Δ.dim fun y =>
      Sum.elim (fun e => Δ.gram e.1 e.2) Δ.inv y).toRingHom = Δ := by
  obtain ⟨d, g, v⟩ := Δ
  rw [Data.map, general]
  congr 1
  · simp
  · funext i j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    split_ifs with h
    · rw [MvPolynomial.aeval_X]
      rcases le_total i j with e | e
      · simp [min_eq_left e, max_eq_right e]
      · simpa [min_eq_right e, max_eq_left e] using hs.comm j i
    · rw [map_zero]
      by_cases hi : 5 ≤ i
      · exact (hs.zero i j hi).symm
      · exact ((hs.comm i j).trans (hs.zero j i (by omega))).symm
  · funext j
    simp

/-- **The result of a program is the sum of the traces of its words**, in every commutative ring,
for every value of the dimension, of the scalar products of the generators and of the inverse
lines. The order of the program does not matter. -/
theorem trace_run {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) {l : List Ins}
    {ws : List Term} (hw : words l = some ws) :
    4 * result Δ l = (ws.map (Term.trace Δ)).sum := by
  have key : 4 * result general l - (ws.map (Term.trace general)).sum = 0 := by
    refine eq_zero_of_even _ fun n y hn => ?_
    let φ : MvPolynomial (Option Var) ℤ →+* ℂ :=
      (MvPolynomial.aeval fun i : Option Var => i.elim ((2 * n : ℕ) : ℂ) y).toRingHom
    change φ (_ - _) = 0
    have h1 : (general.map φ).Symm := by
      constructor
      · intro i j
        simp only [Data.map, general, min_comm i j, max_comm i j, and_comm]
      · intro i j hi
        simp only [Data.map, general]
        rw [ite_eq_right (by omega), map_zero]
    have h2 : (general.map φ).dim = (2 * n : ℕ) := by
      simp [Data.map, general, φ]
    rw [map_sub, map_mul, map_result, map_ofNat, result_even h1 hn h2 hw, map_list_sum,
      List.map_map, sub_eq_zero]
    exact congrArg _ (List.map_congr_left fun t _ => (map_trace φ _ t).symm)
  have h := congrArg (MvPolynomial.aeval (R := ℤ) fun x : Option Var => x.elim Δ.dim fun y =>
      Sum.elim (fun e => Δ.gram e.1 e.2) Δ.inv y).toRingHom (sub_eq_zero.mp key)
  rw [map_mul, map_result, map_general hs, map_ofNat, map_list_sum, List.map_map] at h
  rw [h]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  rw [Function.comp_apply, map_trace, map_general hs]

end QED.FourLoop.LineTrace

end
