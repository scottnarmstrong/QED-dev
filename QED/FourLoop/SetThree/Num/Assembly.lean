/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutRow
public import QED.FourLoop.SetThree.Num.Labelled
public import QED.FourLoop.SetThree.Num.Mirror.Relations

/-!
# The certificates of group III put together

`certificates` proves the proposition `Certificates` for a reduction `Q` from the parts of the
proof, in the form in which these are proved:

* the bare densities of the 19 pairs of a family and a massive photon as combinations of labels, up
  to a remainder that tends to zero (`small_bare` gives this form from the theorems
  `tendsto_bare_of_ne`); the other 11 of the 30 pairs are equal to one of these (`pairs`);
* the counterterms as a combination of labels, exactly;
* a list of rows (`Row`): combinations of labels that are of a given order in `d - 4`. A certificate
  for one label, a relation between two labels, and a master that is no single label are rows;
* the derivatives of the masters as combinations of labels, exactly;
* the orders of the poles of labels.

What remains are identities between rational functions of `d` and `T`, one for each label
(`Reduces`): after multiples of the rows are subtracted, the coefficient of each label vanishes at
`d = 4` to a higher order than the pole of the label. No matrix has to be inverted for this: the
masters are written in terms of the labels in the certificates, not the other way around.

`certificates_of_order` is the same theorem with the conclusions of these checks as hypotheses: the
orders in `d - 4` of the two differences of values.
-/

@[expose] public section

open Filter Topology Asymptotics
open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

/-! ### Orders -/

section Orders

variable {S : Finset ℝ} {f g : ℝ → ℝ → ℝ} {k l : ℤ}

theorem BigO.congr (hf : BigO S k f) (h : Near S fun d T => f d T = g d T) : BigO S k g :=
  fun T₀ h0 h1 => by
    obtain ⟨K, hK⟩ := hf T₀ h0 h1
    exact ⟨K, by filter_upwards [hK, h T₀ h0 h1] with p e1 e2; rwa [← e2]⟩

theorem Small.congr (hf : Small S f) (h : Near S fun d T => f d T = g d T) : Small S g :=
  fun T₀ h0 h1 => (hf T₀ h0 h1).congr' (h T₀ h0 h1)

/-- The order in `d - 4` outside a larger set of exceptional points. -/
theorem BigO.superset {S' : Finset ℝ} (hf : BigO S k f) (h : S ⊆ S') : BigO S' k f :=
  fun T₀ h0 h1 => hf T₀ h0 fun h2 => h1 (h h2)

theorem BigO.zero : BigO S k fun _ _ => 0 :=
  fun T₀ _ _ => ⟨0, Eventually.of_forall fun p => by simp⟩

theorem BigO.add (hf : BigO S k f) (hg : BigO S k g) : BigO S k fun d T => f d T + g d T :=
  fun T₀ h0 h1 => by
    obtain ⟨K, hK⟩ := hf T₀ h0 h1
    obtain ⟨L, hL⟩ := hg T₀ h0 h1
    refine ⟨K + L, ?_⟩
    filter_upwards [hK, hL] with p e1 e2
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add e1 e2)

theorem BigO.list_sum {ι : Type*} : ∀ {l : List ι} {f : ι → ℝ → ℝ → ℝ},
    (∀ i ∈ l, BigO S k (f i)) → BigO S k fun d T => (l.map fun i => f i d T).sum
  | [], _, _ => BigO.zero
  | i :: l, f, h => by
    simpa only [List.map_cons, List.sum_cons] using
      (h i List.mem_cons_self).add (BigO.list_sum fun j hj => h j (List.mem_cons_of_mem i hj))

theorem Small.list_sum {ι : Type*} : ∀ {l : List ι} {f : ι → ℝ → ℝ → ℝ},
    (∀ i ∈ l, Small S (f i)) → Small S fun d T => (l.map fun i => f i d T).sum
  | [], _, _ => fun _ _ _ => by simp
  | i :: l, f, h => by
    simpa only [List.map_cons, List.sum_cons] using
      (h i List.mem_cons_self).add (Small.list_sum fun j hj => h j (List.mem_cons_of_mem i hj))

end Orders

theorem list_sum_sub {ι : Type*} (l : List ι) (f g : ι → ℝ) :
    (l.map fun i => f i - g i).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_ite {ι : Type*} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l)
    (x : ℝ) : (l.map fun j => if j = i then x else 0).sum = x := by
  rw [← List.sum_toFinset _ hl, Finset.sum_ite_eq' l.toFinset i,
    ite_eq_left (List.mem_toFinset.2 hi)]

/-! ### Combinations of labels -/

/-- A combination multiplied with a function. -/
def Comb.scale (c : ℝ → ℝ → ℝ) (E : Comb) : Comb := E.map fun t => (fun d T => c d T * t.1 d T, t.2)

/-- **The coefficient of the label `κ`**, the sum over all terms with this label. -/
def Comb.coef (E : Comb) (κ : ℕ) (d T : ℝ) : ℝ :=
  (E.map fun t => if t.2 = κ then t.1 d T else 0).sum

variable {P : Prob}

@[simp] theorem Comb.val_nil (d T : ℝ) : Comb.val [] P d T = 0 := rfl

theorem Comb.val_cons (t : (ℝ → ℝ → ℝ) × ℕ) (E : Comb) (d T : ℝ) :
    Comb.val (t :: E) P d T = t.1 d T * labelVal P d T t.2 + E.val P d T := by simp [Comb.val]

theorem Comb.val_scale (c : ℝ → ℝ → ℝ) (E : Comb) (d T : ℝ) :
    (E.scale c).val P d T = c d T * E.val P d T := by
  simp only [Comb.val, Comb.scale, List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun t _ => by
    simp only [Function.comp_apply]; ring)

/-- The value from the coefficients of the labels, for a list `K` with all labels. -/
theorem Comb.val_eq_coef {K : List ℕ} (hK : K.Nodup) (d T : ℝ) : ∀ {E : Comb},
    (∀ t ∈ E, t.2 ∈ K) → E.val P d T = (K.map fun κ => E.coef κ d T * labelVal P d T κ).sum
  | [], _ => by simp [Comb.coef]
  | t :: E, h => by
    have h1 : (K.map fun κ => (if t.2 = κ then t.1 d T else 0) * labelVal P d T κ).sum =
        t.1 d T * labelVal P d T t.2 := by
      have h2 (κ : ℕ) : (if t.2 = κ then t.1 d T else 0) * labelVal P d T κ =
          if κ = t.2 then t.1 d T * labelVal P d T t.2 else 0 := by
        by_cases e : κ = t.2
        · simp [e]
        · simp [e, Ne.symm e]
      simp only [h2]
      exact list_sum_ite hK (h t List.mem_cons_self) _
    rw [Comb.val_cons, Comb.val_eq_coef hK d T fun u hu => h u (List.mem_cons_of_mem t hu), ← h1,
      ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun κ _ => ?_)
    simp only [Comb.coef, List.map_cons, List.sum_cons]
    ring

/-! ### Rows -/

/-- **A row**: a combination of labels and its order in `d - 4`. -/
structure Row where
  /-- The combination. -/
  Z : Comb
  /-- The order. -/
  w : ℤ

/-- The combination has the order `w`. -/
def Row.Holds (P : Prob) (S : Finset ℝ) (r : Row) : Prop := BigO S r.w fun d T => r.Z.val P d T

/-- The row of a certificate for the label `κ`: the label minus a combination. -/
def Row.ofLabel (κ : ℕ) (E : Comb) (w : ℤ) : Row :=
  ⟨(fun _ _ => 1, κ) :: E.scale fun _ _ => -1, w⟩

/-- **A theorem of the form of `bigO_row` is a row.** -/
theorem Row.holds_ofLabel {S : Finset ℝ} {κ : ℕ} {E : Comb} {w : ℤ}
    (h : BigO S w fun d T => labelVal P d T κ - E.val P d T) : (ofLabel κ E w).Holds P S := by
  simpa [Holds, ofLabel, Comb.val_cons, Comb.val_scale, sub_eq_add_neg] using h

/-- Two labels with the same value give a row of each order. -/
theorem Row.holds_of_eq {S : Finset ℝ} {κ κ' : ℕ}
    (h : Near S fun d T => labelVal P d T κ = labelVal P d T κ') (w : ℤ) :
    (ofLabel κ [(fun _ _ => 1, κ')] w).Holds P S :=
  holds_ofLabel (BigO.zero.congr (h.mono fun d T e => by simp [Comb.val, e]))

/-- `E` minus multiples of rows. -/
def reduce (E : Comb) (L : List ((ℝ → ℝ → ℝ) × Row)) : Comb :=
  E ++ L.flatMap fun u => u.2.Z.scale fun d T => -u.1 d T

theorem val_reduce (E : Comb) (L : List ((ℝ → ℝ → ℝ) × Row)) (d T : ℝ) :
    E.val P d T = (reduce E L).val P d T + (L.map fun u => u.1 d T * u.2.Z.val P d T).sum := by
  have h : (L.map fun u => (u.2.Z.scale fun d T => -u.1 d T).val P d T).sum =
      -(L.map fun u => u.1 d T * u.2.Z.val P d T).sum := by
    rw [← zero_sub, ← List.sum_map_zero (l := L), ← list_sum_sub]
    exact congrArg List.sum (List.map_congr_left fun u _ => by rw [Comb.val_scale]; ring)
  rw [reduce, Comb.val_append, Comb.val_flatMap, h]
  ring

/-- **The finite check.** After the multiples `L` of rows are subtracted from `E`, the coefficient
of a label of the list `O` with a pole of order `p` has the order `k + p` in `d - 4`, and the total
coefficient of every other label is zero near `d = 4`. The multiples have the order that the rows
need. This is a statement about rational functions only. -/
structure Reduces (S : Finset ℝ) (O : List (ℕ × ℕ)) (k : ℤ) (E : Comb)
    (L : List ((ℝ → ℝ → ℝ) × Row)) : Prop where
  mult : ∀ u ∈ L, BigO S (k - u.2.w) u.1
  mem : ∀ t ∈ reduce E L, t.2 ∈ O.map Prod.fst ∨
    Near S fun d T => (reduce E L).coef t.2 d T = 0
  coef : ∀ u ∈ O, BigO S (k + u.2) ((reduce E L).coef u.1)

/-- **A combination that passes the check has the order `k`.** -/
theorem Reduces.bigO {S : Finset ℝ} {O : List (ℕ × ℕ)} {k : ℤ} {E : Comb}
    {L : List ((ℝ → ℝ → ℝ) × Row)} (h : Reduces S O k E L) (hL : ∀ u ∈ L, u.2.Holds P S)
    (hO : Poles P O) (hn : (O.map Prod.fst).Nodup) : BigO S k fun d T => E.val P d T := by
  have h1 : BigO S k fun d T => (O.map fun u =>
      (reduce E L).coef u.1 d T * labelVal P d T u.1).sum :=
    BigO.list_sum fun u hu => by
      have := (h.coef u hu).mul ((hO u hu).superset (Finset.empty_subset S))
      rwa [add_neg_cancel_right] at this
  have h2 : BigO S k fun d T => (L.map fun u => u.1 d T * u.2.Z.val P d T).sum :=
    BigO.list_sum fun u hu => by
      have := (h.mult u hu).mul (hL u hu)
      rwa [sub_add_cancel] at this
  -- The labels outside `O`.
  let K := ((reduce E L).map Prod.snd).dedup.filter fun κ => κ ∉ O.map Prod.fst
  have hK : ∀ κ ∈ K, κ ∈ (reduce E L).map Prod.snd ∧ κ ∉ O.map Prod.fst := fun κ hκ => by
    have := List.mem_filter.1 hκ
    exact ⟨List.mem_dedup.1 this.1, by simpa using this.2⟩
  have h3 : BigO S k fun d T => (K.map fun κ =>
      (reduce E L).coef κ d T * labelVal P d T κ).sum :=
    BigO.list_sum fun κ hκ => by
      obtain ⟨h4, h5⟩ := hK κ hκ
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h4
      exact BigO.zero.congr (((h.mem t ht).resolve_left h5).mono fun d T e => by rw [e, zero_mul])
  have hn' : (O.map Prod.fst ++ K).Nodup := List.nodup_append.2
    ⟨hn, (List.nodup_dedup _).filter _, fun a ha b hb e => (hK b hb).2 (e ▸ ha)⟩
  have hm : ∀ t ∈ reduce E L, t.2 ∈ O.map Prod.fst ++ K := fun t ht => by
    by_cases h4 : t.2 ∈ O.map Prod.fst
    · exact List.mem_append_left _ h4
    · exact List.mem_append_right _ (List.mem_filter.2
        ⟨List.mem_dedup.2 (List.mem_map_of_mem ht), by simpa using h4⟩)
  refine ((h1.add h3).add h2).congr (Near.of_forall fun d _ T _ => ?_)
  rw [val_reduce E L, Comb.val_eq_coef hn' d T hm, List.map_append, List.sum_append, List.map_map]
  rfl

/-! ### The bare densities -/

/-- **The 19 pairs** of a family and a massive photon with a certificate, and how often the value
occurs among the 30 pairs. The families 4 and 5 are the families 1 and 3, and five pairs are mirror
images. -/
def pairs : List (Fin 10 × Fin 3 × ℕ) :=
  [(0, 0, 2), (0, 1, 1), (1, 0, 2), (1, 1, 2), (1, 2, 2), (2, 0, 2), (2, 1, 1), (3, 0, 2),
    (3, 1, 2), (3, 2, 2), (6, 0, 2), (6, 2, 1), (7, 0, 1), (7, 1, 2), (8, 0, 1), (8, 1, 2),
    (9, 0, 1), (9, 1, 1), (9, 2, 1)]

/-- **The sum of the bare densities** over the 19 pairs. -/
theorem sum_bareVal {d T : ℝ} (hd : d ∈ Dims) (hT : 0 < T) :
    ∑ f, ∑ p, bareVal d T f p = (pairs.map fun u => (u.2.2 : ℂ) * bareVal d T u.1 u.2.1).sum := by
  have h := bareVal_mirrors hd hT
  simp only [mirrors, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h6 (p : Fin 3) : bareVal d T 4 p = bareVal d T 1 p := rfl
  have h7 (p : Fin 3) : bareVal d T 5 p = bareVal d T 3 p := rfl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, pairs, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc] at *
  rw [h1, h2, h3, h4, h5]
  simp only [h6, h7]
  push_cast
  ring

/-- **The form of a pair** from the theorems `tendsto_bare_of_ne` of the pairs. -/
theorem small_bare {S : Finset ℝ} {f : Fin 10} {p : Fin 3} {k : ℕ} {B : Box} {q : Poly3}
    {ms : List (List ℤ × ℕ)} (h9 : (prob.sec k).N + (prob.sec k).M = 9)
    (ho : rowRange (prob.sec k).N (ms.map (·.1)) = true)
    (h : ∀ T₀, 0 < T₀ → T₀ ∉ S → Tendsto (fun x : ℝ × ℝ => bareVal x.1 x.2 f p -
      (ms.map fun u => B.val u.2 (x.2 : ℂ) (x.1 - 4) 1 * secVal prob x.1 x.2 k (vec 9 u.1)).sum /
        q.eval (x.2 : ℂ) (x.1 - 4) 1) (toFour ×ˢ 𝓝 T₀) (𝓝 0)) :
    Small S fun d T => (bareVal d T f p).re - (rightComb B q 1 k ms).val prob d T := by
  intro T₀ h0 h1
  have h2 := (Complex.continuous_re.tendsto 0).comp (h T₀ h0 h1)
  refine h2.congr fun x => ?_
  have e : q.eval (x.2 : ℂ) (x.1 - 4) 1 = ((q.eval x.2 (x.1 - 4) 1 : ℝ) : ℂ) := by
    have := eval_ofReal q x.2 (x.1 - 4) 1
    push_cast at this ⊢
    exact this
  simp only [Function.comp_apply, Complex.sub_re]
  congr 1
  rw [e, Complex.div_ofReal_re, re_sum, Comb.val, rightComb, List.map_map, div_eq_mul_inv,
    ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  have e' : B.val u.2 (x.2 : ℂ) (x.1 - 4) 1 = ((B.val u.2 x.2 (x.1 - 4) 1 : ℝ) : ℂ) := by
    have := boxVal_ofReal B u.2 x.2 (x.1 - 4) 1
    push_cast at this ⊢
    exact this
  rw [secVal_packLab h9 ho (List.mem_map_of_mem hu), e', ← mul_assoc, ← Complex.ofReal_intCast,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  simp only [Function.comp_apply, labelVal, Int.cast_one, one_mul]
  ring

/-! ### The derivatives of the masters -/

/-- The derivative of a label as a statement about its real part. -/
theorem hasDerivAt_labelVal {κ κ' : ℕ} {n : ℤ} {d T : ℝ}
    (h : HasDerivAt (fun t => P.value d t κ) (-(n * P.value d T κ')) T) :
    HasDerivAt (fun t => labelVal P d t κ) (-n * labelVal P d T κ') T := by
  have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt T h
  refine h1.congr_deriv ?_
  rw [Complex.reCLM_apply, Complex.neg_re, ← Complex.ofReal_intCast, Complex.re_ofReal_mul,
    labelVal, neg_mul]

/-- The derivative of a combination: `u.1` is a term of the combination, `u.2.1` the derivative of
its coefficient, and `u.2.2` is the derivative of its label, a number and the label with the
raised power. -/
def slopeComb (E : List (((ℝ → ℝ → ℝ) × ℕ) × (ℝ → ℝ → ℝ) × ℤ × ℕ)) : Comb :=
  E.flatMap fun u => [(u.2.1, u.1.2), (fun d T => -(u.2.2.1 : ℝ) * u.1.1 d T, u.2.2.2)]

theorem hasDerivAt_comb {d T : ℝ} :
    ∀ {E : List (((ℝ → ℝ → ℝ) × ℕ) × (ℝ → ℝ → ℝ) × ℤ × ℕ)},
    (∀ u ∈ E, HasDerivAt (u.1.1 d) (u.2.1 d T) T ∧ HasDerivAt (fun t => labelVal P d t u.1.2)
      (-(u.2.2.1 : ℝ) * labelVal P d T u.2.2.2) T) →
    HasDerivAt (fun t => Comb.val (E.map Prod.fst) P d t) ((slopeComb E).val P d T) T
  | [], _ => by simpa [Comb.val, slopeComb] using hasDerivAt_const T (0 : ℝ)
  | u :: E, h => by
    obtain ⟨h1, h2⟩ := h u List.mem_cons_self
    have h3 := (h1.mul h2).add (hasDerivAt_comb fun v hv => h v (List.mem_cons_of_mem u hv))
    simp only [List.map_cons, Comb.val_cons]
    refine h3.congr_deriv ?_
    simp only [slopeComb, List.flatMap_cons, Comb.val_append, Comb.val_cons, Comb.val_nil]
    ring

/-! ### The theorem -/

/-- The masters with their coefficients in the vertex. -/
def Reduction.rowComb (Q : Reduction) : Comb :=
  (List.finRange Q.m).flatMap fun a => (Q.key a).scale fun d T => Q.row d T a

/-- The masters with their coefficients in the derivative of the master `a`. -/
def Reduction.derivComb (Q : Reduction) (a : Fin Q.m) : Comb :=
  (List.finRange Q.m).flatMap fun b => (Q.key b).scale fun d T => Q.D d T a b

theorem Reduction.val_rowComb (Q : Reduction) (d T : ℝ) :
    Q.rowComb.val P d T = ∑ a, Q.row d T a * Q.mast P d T a := by
  simp only [rowComb, Comb.val_flatMap, Comb.val_scale, Fin.sum_univ_def, mast]

theorem Reduction.val_derivComb (Q : Reduction) (a : Fin Q.m) (d T : ℝ) :
    (Q.derivComb a).val P d T = ∑ b, Q.D d T a b * Q.mast P d T b := by
  simp only [derivComb, Comb.val_flatMap, Comb.val_scale, Fin.sum_univ_def, mast]

/-- The vertex by the reductions `Y` of the 19 pairs and `X` of the counterterms. -/
def vertexRed (Y : Fin 10 → Fin 3 → Comb) (X : Comb) : Comb :=
  (pairs.flatMap fun u => (Y u.1 u.2.1).scale fun _ _ => u.2.2) ++ X

theorem small_vertex {S : Finset ℝ} {Y : Fin 10 → Fin 3 → Comb} {X : Comb}
    (hY : ∀ u ∈ pairs, Small S fun d T =>
      (bareVal d T u.1 u.2.1).re - (Y u.1 u.2.1).val prob d T)
    (hX : Near S fun d T => (ctVal d T).re = X.val prob d T) :
    Small S fun d T => vertexComb.val prob d T - (vertexRed Y X).val prob d T := by
  have h1 : Small S fun d T => (pairs.map fun u => (u.2.2 : ℝ) *
      ((bareVal d T u.1 u.2.1).re - (Y u.1 u.2.1).val prob d T)).sum :=
    Small.list_sum fun u hu T₀ h0 h1 => by
      simpa using (hY u hu T₀ h0 h1).const_mul (u.2.2 : ℝ)
  refine h1.congr ((hX.and (Near.of_forall (R := fun d T => d ∈ Dims ∧ 0 < T)
    fun d hd T hT => ⟨hd, hT⟩)).mono fun d T ⟨e1, hd, hT⟩ => ?_)
  rw [vertexComb, vertexRed, Comb.val_append, Comb.val_append, val_bareComb, val_ctComb, e1,
    sum_bareVal hd hT, re_sum, Comb.val_flatMap, add_sub_add_right_eq_sub, ← list_sum_sub]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [Comb.val_scale, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  ring

/-- The orders of the poles of the masters, from those of labels and of combinations. -/
theorem masterPoles_of {Q : Reduction} {P : Prob} {O : List (ℕ × ℕ)} {M : List (Comb × ℕ)}
    (hm : ∀ a, (Q.key a, Q.order a) ∈ M ∨
      ∃ c κ, Q.key a = [(fun _ _ => c, κ)] ∧ (κ, Q.order a) ∈ O)
    (hO : Poles P O) (hM : MixedPoles P M) : Q.MasterPoles P := fun a => by
  rcases hm a with h | ⟨c, κ, h1, h2⟩
  · exact (hM _ h).superset (Finset.empty_subset _)
  · have h3 : BigO Q.bad 0 fun _ _ => c := fun T₀ _ _ =>
      ⟨|c|, Eventually.of_forall fun p => by simp⟩
    have h4 := h3.mul ((hO _ h2).superset (Finset.empty_subset Q.bad))
    rw [zero_add] at h4
    refine h4.congr (Near.of_forall fun d _ T _ => ?_)
    simp [Reduction.mast, h1, Comb.val]

/-- **The certificates put together, from two estimates.** The hypotheses are the parts in the form
in which they are proved, and the orders in `d - 4` of two differences of values: `hV` for the
vertex and `hD` for the derivatives of the masters. It does not matter how they are proved;
`certificates` obtains them from finite checks. -/
theorem certificates_of_order {Q : Reduction} {O : List (ℕ × ℕ)} {M : List (Comb × ℕ)}
    -- the bare densities of the 19 pairs and the counterterms
    {Y : Fin 10 → Fin 3 → Comb} {X : Comb}
    (hY : ∀ u ∈ pairs, Small Q.bad fun d T =>
      (bareVal d T u.1 u.2.1).re - (Y u.1 u.2.1).val prob d T)
    (hX : Near Q.bad fun d T => (ctVal d T).re = X.val prob d T)
    -- the derivatives of the masters
    {slope : Fin Q.m → Comb} (hs : Near Q.bad fun d T => ∀ a,
      HasDerivAt (fun t => Q.mast prob d t a) ((slope a).val prob d T) T)
    -- the poles of the masters
    (hm : ∀ a, (Q.key a, Q.order a) ∈ M ∨
      ∃ c κ, Q.key a = [(fun _ _ => c, κ)] ∧ (κ, Q.order a) ∈ O)
    -- the two estimates
    (hV : BigO Q.bad 1 fun d T => (vertexRed Y X).val prob d T - Q.rowComb.val prob d T)
    (hD : ∀ a, BigO Q.bad (Q.depth a + 1) fun d T =>
      (slope a).val prob d T - (Q.derivComb a).val prob d T) :
    Certificates Q prob vertexComb [] [] O M := by
  intro hL _ _ _ hO hM
  refine ⟨?_, ⟨hs.mono fun d T h a => (h a).differentiableAt, fun a => ?_⟩,
    masterPoles_of hm hO hM⟩
  · -- the vertex
    have h2 := ((small_vertex hY hX).add (hV.small one_pos)).norm_mul
    refine h2.congr ?_
    intro T₀ h0 _
    filter_upwards [tendsto_fst.eventually hL, tendsto_snd.eventually (lt_mem_nhds h0)]
      with p e1 e2
    rw [e1 p.2 e2, Q.val_rowComb]
    ring
  · -- the derivatives
    refine (hD a).congr (hs.mono fun d T h => ?_)
    rw [Reduction.slopeRest, (h a).deriv, Q.val_derivComb]

/-- A finite check for the difference of two combinations gives the order of the difference of
their values. -/
theorem Reduces.bigO_sub {S : Finset ℝ} {O : List (ℕ × ℕ)} {k : ℤ} {E F : Comb}
    {L : List ((ℝ → ℝ → ℝ) × Row)} (h : Reduces S O k (E ++ F.scale fun _ _ => -1) L)
    (hL : ∀ u ∈ L, u.2.Holds P S) (hO : Poles P O) (hn : (O.map Prod.fst).Nodup) :
    BigO S k fun d T => E.val P d T - F.val P d T :=
  (h.bigO hL hO hn).congr (Near.of_forall fun d _ T _ => by
    rw [Comb.val_append, Comb.val_scale]; ring)

/-- **The certificates put together.** The hypotheses are the parts in the form in which they are
proved, and the finite checks `hV` for the vertex and `hD` for the derivatives of the masters. -/
theorem certificates {Q : Reduction} {O : List (ℕ × ℕ)} {M : List (Comb × ℕ)}
    -- the bare densities of the 19 pairs and the counterterms
    {Y : Fin 10 → Fin 3 → Comb} {X : Comb}
    (hY : ∀ u ∈ pairs, Small Q.bad fun d T =>
      (bareVal d T u.1 u.2.1).re - (Y u.1 u.2.1).val prob d T)
    (hX : Near Q.bad fun d T => (ctVal d T).re = X.val prob d T)
    -- the rows: certificates for single labels, relations between labels
    {R : List Row} (hR : ∀ r ∈ R, r.Holds prob Q.bad)
    -- the derivatives of the masters
    {slope : Fin Q.m → Comb} (hs : Near Q.bad fun d T => ∀ a,
      HasDerivAt (fun t => Q.mast prob d t a) ((slope a).val prob d T) T)
    -- the poles of the masters, and the list of the labels
    (hm : ∀ a, (Q.key a, Q.order a) ∈ M ∨
      ∃ c κ, Q.key a = [(fun _ _ => c, κ)] ∧ (κ, Q.order a) ∈ O)
    (hn : (O.map Prod.fst).Nodup)
    -- the finite checks; the masters themselves may be used as rows
    {V : List ((ℝ → ℝ → ℝ) × Row)} {D : Fin Q.m → List ((ℝ → ℝ → ℝ) × Row)}
    (hVR : ∀ u ∈ V, u.2 ∈ R ∨ ∃ a, u.2 = ⟨Q.key a, -Q.order a⟩)
    (hDR : ∀ a, ∀ u ∈ D a, u.2 ∈ R ∨ ∃ a, u.2 = ⟨Q.key a, -Q.order a⟩)
    (hV : Reduces Q.bad O 1 (vertexRed Y X ++ Q.rowComb.scale fun _ _ => -1) V)
    (hD : ∀ a, Reduces Q.bad O (Q.depth a + 1)
      (slope a ++ (Q.derivComb a).scale fun _ _ => -1) (D a)) :
    Certificates Q prob vertexComb [] [] O M := by
  intro hL h1 h2 h3 hO hM
  have row (u : Row) (h : u ∈ R ∨ ∃ a, u = ⟨Q.key a, -Q.order a⟩) : u.Holds prob Q.bad := by
    rcases h with h | ⟨a, rfl⟩
    · exact hR u h
    · exact masterPoles_of hm hO hM a
  exact certificates_of_order hY hX hs hm
    (hV.bigO_sub (fun u hu => row u.2 (hVR u hu)) hO hn)
    (fun a => (hD a).bigO_sub (fun u hu => row u.2 (hDR a u hu)) hO hn) hL h1 h2 h3 hO hM

end QED.FourLoop.SetThree.Num

end
