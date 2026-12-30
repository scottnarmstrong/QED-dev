/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Trace
public import QED.FourLoop.LineTrace.Transfer

/-! # The trace of a register with one open index

A register with one open index `a` is a vector: its trace has the components of a combination of the
five generators. The coefficients are the numbers of the state at the five tags of `a`. Contracted
with a vector `x` they give the traces of the words with `x` in the place of the index
(`trace_open`). -/

@[expose] public section

open Finset QED.FourLoop.TraceBlade QED.FourLoop.TraceBlade.Code QED.DimReg.FormalTrace
open QED.FourLoop.TraceModel (State)
namespace QED.FourLoop.LineTrace

/-- The indices in `Q` occur twice in the word, the index `a` once, and no other index occurs. -/
def openAt (a : ℕ) (Q : List ℕ) (w : List Item) : Bool :=
  decide (Q.Nodup ∧ a ∉ Q ∧ (indices w).count a = 1 ∧ (∀ q ∈ Q, (indices w).count q = 2) ∧
      ∀ q ∈ indices w, q = a ∨ q ∈ Q)

section Even
variable {A : Type*} [Ring A] [Algebra ℂ A] {D : ℕ} {G : Gammas ℂ A D} {ι : ℂ}
  {P : ℕ → Fin D → ℂ} {τ : A →ₗ[ℂ] ℂ} {Δ : Data ℂ}

/-- The number of indices of a word with one open index. -/
theorem length_indices_open {a : ℕ} {Q : List ℕ} {w : List Item} (h : openAt a Q w = true) :
    (indices w).length = 2 * Q.length + 1 := by
  obtain ⟨h1, h0, h2, h3, h4⟩ := of_decide_eq_true h
  have h5 : (indices w).toFinset = insert a Q.toFinset := by
    ext q
    simp only [List.mem_toFinset, mem_insert]
    refine ⟨h4 q, fun hq => List.count_pos_iff.mp ?_⟩
    rcases hq with rfl | hq
    · rw [h2]; exact one_pos
    · rw [h3 q hq]; exact two_pos
  rw [← List.sum_toFinset_count_eq_length, h5, sum_insert (fun e => h0 (List.mem_toFinset.mp e)),
      h2,
    sum_congr rfl fun q hq => h3 q (List.mem_toFinset.mp hq), sum_const, List.toFinset_card_of_nodup
        h1, smul_eq_mul]
  ring

/-- An index that does not occur can be replaced. -/
theorem map_atIdx {a : ℕ} {z : Letter (List (ℕ × ℤ))} {w : List Item} (h : a ∉ indices w) :
    (w.map Item.factor).map (Factor.sub (atIdx a z)) = w.map Item.factor := by
  rw [List.map_map]
  refine List.map_congr_left fun y hy => ?_
  cases y with
  | line v => rfl
  | idx q =>
    have hq : q ≠ a := fun e => h (e ▸ List.mem_filterMap.mpr ⟨_, hy, rfl⟩)
    simp only [Function.comp_apply, Item.factor, Factor.sub, Letter.sub, atIdx, ite_eq_right hq]

/-- The number of the indices after a vector has the place of `a`. -/
theorem countF_atIdx (a : ℕ) (x : List (ℕ × ℤ)) (q : ℕ) (w : List Item) :
    countF q ((w.map Item.factor).map (Factor.sub (atIdx a (.vec x)))) = if q =
        a then 0 else (indices w).count q := by
  induction w with
  | nil => simp [indices]
  | cons z w ih =>
    cases z with
    | line v => simpa [Item.factor, Factor.sub, indices] using ih
    | idx r =>
      have h : indices (.idx r :: w) = r :: indices w := rfl
      rw [h, List.map_cons, List.map_cons, Item.factor, Factor.sub, Letter.sub, atIdx,
          List.count_cons]
      by_cases hr : r = a
      · rw [ite_eq_left hr, countF_vec, ih]
        split_ifs with h1 h2
        · rfl
        · exact absurd (hr ▸ (beq_iff_eq.mp h2).symm) h1
        · rfl
      · rw [ite_eq_right hr, countF_idx, ih]
        by_cases h1 : q = a
        · have : r ≠ q := fun e => hr (e.trans h1)
          simp [h1, hr]
        · simp [h1]

/-- The word with the unit vectors in the place of the index `a`, contracted with a vector. -/
theorem wordVal_vec (hι : ι * ι = -1) {a : ℕ} (x : List (ℕ × ℤ)) (w : List Item)
    (hw : (indices w).count a = 1)
    {n : ℕ} (hn : (indices w).length = n + 1) (β : ℕ → Fin D) :
    ∑ μ, form ℂ D (vector P x) (unitV ι μ) • wordVal G ι P w (Function.update β a μ) =
      -(ι ^ n • (((w.map Item.factor).map (Factor.sub (atIdx a (.vec x)))).map
        (factorEnd G 1 (fun v => -vector P v) β)).prod) := by
  induction w generalizing n with
  | nil => simp [indices] at hw
  | cons z w ih =>
    cases z with
    | line v =>
      have h (β : ℕ → Fin D) : wordVal G ι P (.line v :: w) β = (1 + G.slash (vector P v)) *
          wordVal G ι P w β := by
        rw [wordVal, List.map_cons, List.prod_cons]; rfl
      simp only [h, ← mul_smul_comm, ← mul_sum]
      rw [ih hw hn]
      simp only [List.map_cons, List.prod_cons, Item.factor, Factor.sub, factorEnd, one_smul,
          map_neg, sub_neg_eq_add, mul_neg,
        mul_smul_comm]
    | idx q =>
      have hi : indices (.idx q :: w) = q :: indices w := rfl
      have h (β : ℕ → Fin D) : wordVal G ι P (.idx q :: w) β = G.slash (unitV ι (β q)) *
          wordVal G ι P w β := by
        rw [wordVal, List.map_cons, List.prod_cons]; rfl
      rw [hi, List.count_cons] at hw
      rw [hi, List.length_cons, Nat.add_right_cancel_iff] at hn
      by_cases hq : q = a
      · subst hq
        have h0 : q ∉ indices w := by
          rw [beq_self_eq_true, ite_eq_left rfl] at hw
          exact List.count_eq_zero.mp (by omega)
        have h2 (μ : Fin D) : wordVal G ι P w (Function.update β q μ) = wordVal G ι P w β :=
          sumOver_indep (Q := []) h0 β μ
        simp only [h, Function.update_self, h2, ← smul_mul_assoc, ← map_smul, ← sum_mul, ← map_sum]
        rw [sum_unitV hι, wordVal_eq, hn, List.map_cons, List.map_cons, map_atIdx h0]
        simp only [List.map_cons, List.prod_cons, Item.factor, Factor.sub, Letter.sub, atIdx,
            ite_true, factorEnd, letterEnd,
          map_neg, neg_mul, smul_neg, neg_neg, mul_smul_comm]
      · have hb : (q == a) = false := by simpa using hq
        rw [hb, ite_eq_right Bool.false_ne_true, add_zero] at hw
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
          have := List.count_le_length (a := a) (l := indices w); omega⟩
        simp only [h, Function.update_of_ne hq, ← mul_smul_comm, ← mul_sum]
        rw [ih hw hn]
        simp only [List.map_cons, List.prod_cons, Item.factor, Factor.sub, Letter.sub, atIdx,
            ite_eq_right hq, factorEnd,
          letterEnd, unitV, map_smul, G.slash_single, mul_neg, mul_smul_comm, smul_mul_assoc,
              smul_smul, pow_succ]

/-- The scalar products of the vectors of a formal trace. -/
theorem pair_eq (h : Geometry G ι P τ Δ) : (fun a b => ∑ μ, (-vector P a) μ * (-vector P b) μ) =
    Δ.pair := by
  funext a b
  have h4 (b : List (ℕ × ℤ)) : ∑ μ, (-vector P a) μ * (-vector P b) μ = -form ℂ D (vector P a)
      (vector P b) := by
    rw [form_apply, neg_neg]
    exact sum_congr rfl fun μ _ => by rw [Pi.neg_apply, Pi.neg_apply, neg_mul_neg]
  rw [h4, Data.pair]
  congr 1
  induction b with
  | nil => rw [vector_nil, map_zero, List.map_nil, List.sum_nil]
  | cons e b ih => rw [vector_cons, map_add, map_smul, smul_eq_mul, ih, List.map_cons,
        List.sum_cons, h.dots]

/-- **The trace of a word with one open index**, contracted with a vector. -/
theorem trace_openAt (h : Geometry G ι P τ Δ) (h1 : τ 1 = 4) {a : ℕ} {Q : List ℕ} {w : List Item}
    (hw : openAt a Q w = true)
    (x : List (ℕ × ℤ)) (i₀ : Fin D) :
    ∑ μ, form ℂ D (vector P x) (unitV ι μ) *
        τ (sumOver Q (wordVal G ι P w) (Function.update (fun _ => i₀) a μ)) =
      -((-1) ^ Q.length * wordTrace Δ.dim Δ.pair 1
          ((w.map Item.factor).map (Factor.sub (atIdx a (.vec x))))) := by
  have hc := of_decide_eq_true hw
  have h2 := wordTrace_eq_trace G h.even h.cyc h1 1 (fun v => -vector P v)
    (l := (w.map Item.factor).map (Factor.sub (atIdx a (.vec x)))) (Q := Q.toFinset) i₀ fun q => by
      rw [countF_atIdx]
      by_cases ha : q = a
      · rw [ite_eq_left ha, ite_eq_right fun e => hc.2.1 (ha ▸ List.mem_toFinset.mp e)]
      · rw [ite_eq_right ha]
        split_ifs with hq
        · exact hc.2.2.2.1 q (List.mem_toFinset.mp hq)
        · exact List.count_eq_zero_of_not_mem fun e =>
            hq (List.mem_toFinset.mpr ((hc.2.2.2.2 q e).resolve_left ha))
  rw [pair_eq h, ← h.dim] at h2
  have h3 (μ : Fin D) (i : Q.toFinset → Fin D) :
      (fun q => if h : q ∈ Q.toFinset then i ⟨q, h⟩ else Function.update (fun _ => i₀) a μ q) =
        Function.update (fun q => if h : q ∈ Q.toFinset then i ⟨q, h⟩ else i₀) a μ := by
    funext q
    by_cases ha : q = a
    · subst ha
      have : q ∉ Q.toFinset := fun e => hc.2.1 (List.mem_toFinset.mp e)
      simp only [this, dite_false, Function.update_self]
    · simp only [Function.update_of_ne ha]
  rw [← h2, mul_sum, ← sum_neg_distrib]
  simp only [sumOver_eq hc.1, h3, map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h4 := congrArg τ (wordVal_vec (G := G) (P := P) h.unit x w hc.2.2.1 (length_indices_open hw)
    fun q => if h : q ∈ Q.toFinset then i ⟨q, h⟩ else i₀)
  rw [map_sum, map_neg, map_smul, pow_mul, pow_two, h.unit] at h4
  simpa only [map_smul, smul_eq_mul] using h4

variable [Invertible (2 : ℂ)]

/-- The trace of a blade. -/
theorem trace_code (h : Geometry G ι P τ Δ) (h1 : τ 1 = 4) (u : ℕ → Fin D → ℂ) {b : ℕ}
    (hb : b < 2048) :
    τ (G.blade (blade u b)) = if b = 0 then 4 else 0 := by
  split_ifs with h0
  · subst h0
    have h4 : bits 0 = [] := by decide
    rw [blade, h4, List.map_nil, show wedge ([] : List (Fin D → ℂ)) = 1 from rfl, G.blade_one, h1]
  · have h5 : bits b ≠ [] := fun e => h0 (Nat.eq_of_testBit_eq fun j => by
      rw [Nat.zero_testBit]
      by_cases hj : j < 11
      · by_contra hc
        have := mem_bits.mpr ⟨hj, Bool.eq_true_of_not_eq_false hc⟩
        rw [e] at this
        exact List.not_mem_nil this
      · exact Nat.testBit_lt_two_pow (hb.trans_le
          (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hj) : 2 ^ 11 ≤ 2 ^ j)))
    refine trace_null (null_wedge (g := 0) h.even h.cyc ?_)
    rw [List.length_map]
    exact List.length_pos_iff.mpr h5

/-- **The trace of a state with one open index**: only the five tags of the index have a trace. -/
theorem trace_state_open (h : Geometry G ι P τ Δ) (h1 : τ 1 = 4) {a : ℕ} (ha : a < 6) {S : State ℂ}
    (hS : S ∈ Open ℂ {a}) (β : ℕ → Fin D) : τ (stateVal G ι P β S) =
      4 * ∑ j ∈ range 5, S ((j + 1) * 2 ^ (11 + 4 * a)) * form ℂ D (P j) (unitV ι (β a)) := by
  have key := eq_of_codes (f := τ ∘ₗ stateVal G ι P β)
    (g := (4 : ℂ) • ∑ j ∈ range 5, form ℂ D (P j) (unitV ι (β a)) • Finsupp.lapply (R := ℂ)
        ((j + 1) * 2 ^ (11 + 4 * a)))
    hS ?_
  · rw [LinearMap.comp_apply] at key
    rw [key, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    congr 1
    exact sum_congr rfl fun j _ => by
      rw [LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul, mul_comm]
  rintro _ ⟨b, t, hf, rfl⟩
  have ht : ∀ q < 6, q ≠ a → t q = 0 := fun q hq e => (hf.of_notMem hq (by simpa using e)).2
  have he : enc b t = b + t a * 2 ^ (11 + 4 * a) := by
    rw [enc, sum_eq_single a (fun q hq e => by rw [ht q (mem_range.mp hq) e, zero_mul])
      fun e => absurd (mem_range.mpr ha) e]
  have h3 : tags ι P β t = tagv ι P β a (t a) := by
    rw [tags, prod_eq_single a (fun q hq e => by rw [ht q (mem_range.mp hq) e, tagv_zero])
      fun e => absurd (mem_range.mpr ha) e]
  rw [LinearMap.comp_apply, stateVal_single, one_smul, hf.val, fitVal, h3, map_smul,
      trace_code h h1 _ hf.lt,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, smul_eq_mul, he]
  simp only [LinearMap.smul_apply, Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul]
  have hN : 2048 ≤ 2 ^ (11 + 4 * a) :=
      (Nat.pow_le_pow_right two_pos (Nat.le_add_right 11 _) : 2 ^ 11 ≤ _)
  by_cases hb : b = 0
  · subst hb
    obtain ⟨i, hi, hta⟩ : ∃ i < 5, t a = i + 1 := by
      rcases hf.slot a ha with ⟨h5, _⟩ | ⟨_, h5, _⟩ | ⟨_, _, h5, h6⟩ | ⟨_, _, _, _, h5, h6, _⟩
      · simp at h5
      · simp at h5
      · exact ⟨t a - 1, by omega, by omega⟩
      · exact absurd (mem_singleton.mp h6) h5
    rw [hta, tagv_gen _ hi, zero_add, sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hj
      rw [ite_eq_right fun e => hj ?_, mul_zero]
      have := Nat.eq_of_mul_eq_mul_right (by positivity) e
      omega
    · exact fun e => absurd (mem_range.mpr hi) e
  · rw [ite_eq_right hb, mul_zero, sum_eq_zero, mul_zero]
    intro j _
    rw [ite_eq_right fun e => hb ?_, mul_zero]
    have := congrArg (· % 2 ^ (11 + 4 * a)) e
    simp only [Nat.add_mul_mod_self_right, Nat.mul_mod_left] at this
    rwa [Nat.mod_eq_of_lt (hf.lt.trans_le hN)] at this

end Even

/-! ### The result of a program with an open index -/

/-- The number of the state `S` at the open index `a`, contracted with the vector `x`. -/
def atVec {C : Type*} [CommRing C] (Δ : Data C) (a : ℕ) (x : List (ℕ × ℤ)) (S : State C) : C :=
  ∑ j ∈ range 5, S ((j + 1) * 2 ^ (11 + 4 * a)) * Δ.dots x j

/-- For every even dimension and all scalar products there are matrices and vectors. -/
theorem exists_geometry {Δ : Data ℂ} (hs : Δ.Symm) {n : ℕ} (hn : 5 ≤ n) (hd : Δ.dim = (2 * n : ℕ)) :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (G : Gammas ℂ A (2 * n)) (P : ℕ → Fin (2 * n) → ℂ)
        (τ : A →ₗ[ℂ] ℂ),
      Geometry G Complex.I P τ Δ ∧ τ 1 = 4 := by
  obtain ⟨A, _, _, G, τ, hτ, h1⟩ := exists_gammas (2 * n)
  obtain ⟨V, hV⟩ := exists_vectors (G := fun i j : Fin 5 => -Δ.gram i j)
    (fun i j => by rw [hs.comm]) (show 10 ≤ 2 * n by omega)
  let P (i : ℕ) : Fin (2 * n) → ℂ := if h : i < 5 then V ⟨i, h⟩ else 0
  refine ⟨A, _, _, G, P, τ, ⟨even_two_mul n, hτ, Complex.I_mul_I, hd, ?_⟩, h1⟩
  funext i j
  rw [form_apply]
  by_cases hi : i < 5
  · by_cases hj : j < 5
    · simp only [P, hi, hj, dite_true, hV, neg_neg]
    · simp only [P, hj, dite_false, Pi.zero_apply, mul_zero, sum_const_zero, neg_zero]
      rw [hs.comm, hs.zero j i (Nat.le_of_not_lt hj)]
  · simp only [P, hi, dite_false, Pi.zero_apply, zero_mul, sum_const_zero, neg_zero]
    exact hs.zero i j (Nat.le_of_not_lt hi)

section Registers
variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {G : Gammas ℂ A (2 * n)} {P : ℕ → Fin (2 * n) →
    ℂ} {τ : A →ₗ[ℂ] ℂ}
  {Δ : Data ℂ} [Invertible (2 : ℂ)]

/-- The start of a program: the unit matrix. -/
theorem holds_start {D : ℕ} {G : Gammas ℂ A D} {P : ℕ → Fin D → ℂ} : Holds G Complex.I P τ Δ .start
    (.single 0 1) := by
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

/-- The traces of a register with one open index, for an even number of directions. -/
theorem open_holds (hn : 5 ≤ n) (hg : Geometry G Complex.I P τ Δ) (h1 : τ 1 = 4) {r : Reg}
    {S : State ℂ}
    (hh : Holds G Complex.I P τ Δ r S) {a : ℕ} (ha : a < 6) (ho : r.o = [a])
    (hc : ∀ t ∈ r.ws, openAt a t.q t.w = true) (x : List (ℕ × ℤ)) :
    4 * atVec Δ a x S = -(r.ws.map (Term.traceAt Δ a x)).sum := by
  obtain ⟨h3, h4⟩ := hh
  rw [ho, List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at h3
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  have h5 (μ : Fin (2 * n)) := trace_null (h4 (Function.update (fun _ => i₀) a μ))
  simp only [map_sub, sub_eq_zero, trace_state_open hg h1 ha h3, map_list_sum, List.map_map,
      Function.update_self] at h5
  have h6 : 4 * atVec Δ a x S = ∑ μ, form ℂ (2 * n) (vector P x) (unitV Complex.I μ) *
      (4 * ∑ j ∈ range 5, S ((j + 1) * 2 ^ (11 + 4 * a)) *
        form ℂ (2 * n) (P j) (unitV Complex.I μ)) := by
    simp only [atVec, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have h7 := congrArg (form ℂ (2 * n) (P j)) (sum_unitV hg.unit (vector P x))
    rw [map_sum] at h7
    rw [hg.dots, form_comm, ← h7, mul_sum, mul_sum]
    exact sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; ring
  rw [h6]
  simp only [h5]
  generalize r.ws = ws at hc
  clear h4 h5 h6
  induction ws with
  | nil => simp
  | cons t ws ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, neg_add]
    rw [ih fun t h => hc t (List.mem_cons_of_mem _ h)]
    congr 1
    have h8 := trace_openAt hg h1 (hc t List.mem_cons_self) x i₀
    simp only [Function.comp_apply, Term.val, map_smul, smul_eq_mul, Term.traceAt]
    rw [← mul_neg, ← h8, mul_sum]
    exact sum_congr rfl fun μ _ => by ring

/-- The traces of a register without open indices, for an even number of directions. -/
theorem closed_holds (hn : 5 ≤ n) (hg : Geometry G Complex.I P τ Δ) (h1 : τ 1 = 4) {r : Reg}
    {S : State ℂ}
    (hh : Holds G Complex.I P τ Δ r S) (ho : r.o = []) (hc : ∀ t ∈ r.ws, closed t.q t.w = true) :
    4 * S 0 = (r.ws.map (Term.trace Δ)).sum := by
  obtain ⟨h3, h4⟩ := hh
  rw [ho] at h3
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  have h5 := trace_null (h4 fun _ => i₀)
  rw [map_sub, sub_eq_zero, trace_state hg h1 h3, map_list_sum, List.map_map] at h5
  rw [h5]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  rw [Function.comp_apply, Term.val, map_smul, smul_eq_mul, trace_closed hg h1 (hc t ht) _ i₀ rfl,
      Term.trace]

end Registers

/-- The states of a program, in matrices. -/
theorem exists_holds {Δ : Data ℂ} (hs : Δ.Symm) {n : ℕ} (hn : 5 ≤ n) (hd : Δ.dim = (2 * n : ℕ))
    {l : List Ins} {r : List Reg}
    (hr : wrun l [.start] = some r) :
    let _ : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (G : Gammas ℂ A (2 * n)) (P : ℕ → Fin (2 * n) → ℂ)
        (τ : A →ₗ[ℂ] ℂ),
      Geometry G Complex.I P τ Δ ∧ τ 1 = 4 ∧ ∀ i, Holds G Complex.I P τ Δ (r.getD i .zero)
          ((run Δ l [.single 0 1]).getD i 0) := by
  intro _
  obtain ⟨A, _, _, G, P, τ, hg, h1⟩ := exists_geometry hs hn hd
  exact ⟨A, _, _, G, P, τ, hg, h1, fun i => (holds_run hg l (.cons holds_start .nil) hr).getD i⟩

/-- The result for an even number of directions. -/
theorem open_even {Δ : Data ℂ} (hs : Δ.Symm) {n : ℕ} (hn : 5 ≤ n) (hd : Δ.dim = (2 * n : ℕ))
    {l : List Ins} {r : List Reg}
    (hr : wrun l [.start] = some r) {i a : ℕ} (ha : a < 6) (ho : (r.getD i .zero).o = [a])
    (hc : ∀ t ∈ (r.getD i .zero).ws, openAt a t.q t.w = true) (x : List (ℕ × ℤ)) :
    4 * atVec Δ a x ((run Δ l [.single 0 1]).getD i 0) =
        -((r.getD i .zero).ws.map (Term.traceAt Δ a x)).sum := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  obtain ⟨A, _, _, G, P, τ, hg, h1, hh⟩ := exists_holds hs hn hd hr
  exact open_holds hn hg h1 (hh i) ha ho hc x

/-- The result at any place, for an even number of directions. -/
theorem result_at_even {Δ : Data ℂ} (hs : Δ.Symm) {n : ℕ} (hn : 5 ≤ n) (hd : Δ.dim = (2 * n : ℕ))
    {l : List Ins} {r : List Reg}
    (hr : wrun l [.start] = some r) {i : ℕ} (ho : (r.getD i .zero).o = [])
    (hc : ∀ t ∈ (r.getD i .zero).ws, closed t.q t.w = true) :
    4 * (run Δ l [.single 0 1]).getD i 0 0 = ((r.getD i .zero).ws.map (Term.trace Δ)).sum := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  obtain ⟨A, _, _, G, P, τ, hg, h1, hh⟩ := exists_holds hs hn hd hr
  exact closed_holds hn hg h1 (hh i) ho hc

/-! ### Every commutative ring -/

/-- The image of the contracted number. -/
theorem map_atVec {C C' : Type*} [CommRing C] [CommRing C'] (φ : C →+* C') (Δ : Data C) (a : ℕ)
    (x : List (ℕ × ℤ))
    (S : State C) : φ (atVec Δ a x S) = atVec (Δ.map φ) a x (mapS φ S) := by
  simp only [atVec, map_sum, map_mul, map_dots, mapS_apply]

/-- The image of the trace of a word with an open index. -/
theorem map_traceAt {C C' : Type*} [CommRing C] [CommRing C'] (φ : C →+* C') (Δ : Data C) (a : ℕ)
    (x : List (ℕ × ℤ))
    (t : Term) : φ (t.traceAt Δ a x) = t.traceAt (Δ.map φ) a x := by
  rw [Term.traceAt, Term.traceAt, map_mul, map_mul, map_pow, map_neg, map_one, map_wordTrace,
      map_coeff, map_one]
  congr 3
  funext v w
  exact map_pair φ Δ v w

/-- The image of a state of a program. -/
theorem map_run_at {C C' : Type*} [CommRing C] [CommRing C'] (φ : C →+* C') (Δ : Data C)
    (l : List Ins) (i : ℕ) :
    mapS φ ((run Δ l [.single 0 1]).getD i 0) = (run (Δ.map φ) l [.single 0 1]).getD i 0 := by
  rw [← getD_map, map_run, List.map_cons, List.map_nil, mapS_single, map_one]

/-- Two numbers of the general data are equal if they are equal for all complex data with an even
number of directions. -/
theorem general_eq {f g : MvPolynomial (Option Var) ℤ} (h : ∀ (φ : MvPolynomial (Option Var) ℤ →+*
    ℂ) (n : ℕ), 5 ≤ n →
    (general.map φ).Symm → (general.map φ).dim = (2 * n : ℕ) → φ f = φ g) : f = g := by
  refine sub_eq_zero.mp (eq_zero_of_even _ fun n y hn => ?_)
  let φ : MvPolynomial (Option Var) ℤ →+* ℂ :=
    (MvPolynomial.aeval fun i : Option Var => i.elim ((2 * n : ℕ) : ℂ) y).toRingHom
  change φ (_ - _) = 0
  rw [map_sub, sub_eq_zero]
  refine h φ n hn ⟨fun i j => ?_, fun i j hi => ?_⟩ (by simp [Data.map, general, φ])
  · simp only [Data.map, general, min_comm i j, max_comm i j, and_comm]
  · simp only [Data.map, general]
    rw [ite_eq_right (by omega), map_zero]

/-- The same for data in which the generator `0` has the square `1`, and for the values of the
numbers in any ring. -/
theorem general_one {f g : MvPolynomial (Option Var) ℤ} (h : ∀ (φ : MvPolynomial (Option Var) ℤ →+*
    ℂ) (n : ℕ), 5 ≤ n →
    (general.map φ).Symm → (general.map φ).gram 0 0 = 1 → (general.map φ).dim = (2 * n : ℕ) → φ f =
        φ g)
    {C : Type*} [CommRing C] (ψ : MvPolynomial (Option Var) ℤ →+* C)
        (h1 : (general.map ψ).gram 0 0 = 1) : ψ f = ψ g := by
  let e (x : Option Var) : MvPolynomial (Option Var) ℤ := if x = some (.inl (0, 0)) then 1 else .X x
  let χ : MvPolynomial (Option Var) ℤ →+* MvPolynomial (Option Var) ℤ :=
      (MvPolynomial.aeval e).toRingHom
  have hχ (x : Option Var) : χ (.X x) = e x := MvPolynomial.aeval_X e x
  have h2 : χ f = χ g := general_eq fun φ n hn h3 h4 => by
    refine h (φ.comp χ) n hn ⟨fun i j => ?_, fun i j hi => ?_⟩ ?_ ?_
    · simp only [Data.map, general, min_comm i j, max_comm i j, and_comm]
    · simp only [Data.map, general]
      rw [ite_eq_right (by omega), map_zero]
    · change φ (χ (.X (some (.inl (0, 0))))) = 1
      rw [hχ, show e (some (.inl (0, 0))) = 1 from ite_eq_left rfl, map_one]
    · change φ (χ (.X none)) = _
      rw [hχ, show e none = .X none from ite_eq_right (by simp)]
      exact h4
  have h3 : ψ.comp χ = ψ := by
    refine MvPolynomial.ringHom_ext (fun a => by simp) fun x => ?_
    rw [RingHom.comp_apply, hχ]
    by_cases hx : x = some (.inl (0, 0))
    · rw [show e x = 1 from ite_eq_left hx, map_one, hx]
      exact h1.symm
    · rw [show e x = .X x from ite_eq_right hx]
  rw [← h3]
  exact congrArg ψ h2

section Ring
variable {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) {l : List Ins} {r : List Reg}
    (hr : wrun l [.start] = some r)
  {i : ℕ}
include hs hr

/-- **The unit matrix in a register without open indices**, for every place. -/
theorem trace_at (ho : (r.getD i .zero).o = []) (hc : ∀ t ∈ (r.getD i .zero).ws, closed t.q t.w =
    true) :
    4 * (run Δ l [.single 0 1]).getD i 0 0 = ((r.getD i .zero).ws.map (Term.trace Δ)).sum := by
  have key : 4 * (run general l [.single 0 1]).getD i 0 0 =
      ((r.getD i .zero).ws.map (Term.trace general)).sum :=
    general_eq fun φ n hn h1 h2 => by
      rw [map_mul, map_ofNat, ← mapS_apply, map_run_at, result_at_even h1 hn h2 hr ho hc,
          map_list_sum, List.map_map]
      exact congrArg _ (List.map_congr_left fun t _ => (map_trace φ _ t).symm)
  have h := congrArg (MvPolynomial.aeval (R := ℤ) fun x : Option Var => x.elim Δ.dim fun y =>
      Sum.elim (fun e => Δ.gram e.1 e.2) Δ.inv y).toRingHom key
  rw [map_mul, map_ofNat, ← mapS_apply, map_run_at, map_general hs, map_list_sum, List.map_map] at h
  rw [h]
  exact congrArg _ (List.map_congr_left fun t _ => by rw [Function.comp_apply, map_trace,
      map_general hs])

/-- **A register with one open index**: the numbers of the state at the five tags of the index,
contracted with a vector, are the traces of the words with the vector in the place of the index. -/
theorem trace_open {a : ℕ} (ha : a < 6) (ho : (r.getD i .zero).o = [a])
    (hc : ∀ t ∈ (r.getD i .zero).ws, openAt a t.q t.w = true) (x : List (ℕ × ℤ)) :
    4 * atVec Δ a x ((run Δ l [.single 0 1]).getD i 0) =
        -((r.getD i .zero).ws.map (Term.traceAt Δ a x)).sum := by
  have key : 4 * atVec general a x ((run general l [.single 0 1]).getD i 0) =
      -((r.getD i .zero).ws.map (Term.traceAt general a x)).sum :=
    general_eq fun φ n hn h1 h2 => by
      rw [map_mul, map_ofNat, map_atVec, map_run_at, open_even h1 hn h2 hr ha ho hc, map_neg,
          map_list_sum, List.map_map]
      exact congrArg _ (congrArg _ (List.map_congr_left fun t _ => (map_traceAt φ _ a x t).symm))
  have h := congrArg (MvPolynomial.aeval (R := ℤ) fun x : Option Var => x.elim Δ.dim fun y =>
      Sum.elim (fun e => Δ.gram e.1 e.2) Δ.inv y).toRingHom key
  rw [map_mul, map_ofNat, map_atVec, map_run_at, map_general hs, map_neg, map_list_sum,
      List.map_map] at h
  rw [h]
  exact congrArg _ (congrArg _ (List.map_congr_left fun t _ =>
      by rw [Function.comp_apply, map_traceAt, map_general hs]))

end Ring

end QED.FourLoop.LineTrace
