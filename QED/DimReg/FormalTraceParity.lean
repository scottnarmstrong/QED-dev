/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceTwoBound
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic

/-!
# Signs and derivatives of traces of words

* `letterTrace_scale`, `twoTrace_scale`: if the scalar products get a factor for each vector, the
  trace gets the product of the factors of its vectors;
* `twoTrace_odd`: the product of two traces is zero if the first word has an odd length;
* `twoWord_odd`: **the product of two traces is odd**, if the scalar products get a sign for each
  propagator of the first word, and that word has an odd number of indices;
* `differentiableAt_twoWord`: the product of two traces is differentiable in the scalar products.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

variable {V : Type*} {B B' : V → V → ℂ} {ε : V → ℝ}

theorem weight_vec (r : V → ℝ) (v : V) (l : List (Letter V)) :
    weight r (.vec v :: l) = r v * weight r l := by simp [weight]

theorem weight_idx (r : V → ℝ) (q : ℕ) (l : List (Letter V)) :
    weight r (.idx q :: l) = weight r l := by simp [weight]

theorem weight_perm (r : V → ℝ) {l m : List (Letter V)} (h : l.Perm m) : weight r l = weight r m :=
  (h.map _).prod_eq

/-! ### Factors of the vectors -/

/-- **A factor for each vector** in the scalar products. -/
theorem letterTrace_scale (hB : ∀ v w, B' v w = ε v * ε w * B v w) (d : ℂ) (l : List (Letter V))
    (hp : Paired l) : letterTrace d B' l = weight ε l * letterTrace d B l := by
  induction l using word_induction with
  | h0 => simp [letterTrace_nil, weight]
  | h a l ih =>
    rw [letterTrace_cons, letterTrace_cons, mul_neg, ← con_mul]
    refine congrArg _ (con_congr fun z m hm => ?_)
    have hq : Paired (a :: z :: m) := hp.perm (hm.symm.cons a)
    rw [ih _ (by rw [length_joined]; exact length_lt_of_perm hm) hq.joined,
      weight_perm ε (hm.symm.cons a)]
    rcases a with v | q <;> rcases z with w | s
    · simp only [pairing, joined, weight_vec, hB]
      push_cast
      ring
    · have c : count s m = 1 := (paired_vec.1 hq).count_one
      simp only [pairing, joined, weight_vec, weight_idx, weight_put, c, pow_one]
      push_cast
      ring
    · have c : count q m = 1 := (paired_vec.1 (hq.perm (List.Perm.swap _ _ _))).count_one
      simp only [pairing, joined, weight_vec, weight_idx, weight_put, c, pow_one]
      push_cast
      ring
    · simp only [pairing, joined, weight_idx, weight_put_idx]
      ring

/-- **A factor for each vector** in the scalar products, for a product of two traces. -/
theorem twoTrace_scale (hB : ∀ v w, B' v w = ε v * ε w * B v w) (d : ℂ) (l : List (Letter V)) :
    ∀ w, Matched l w → twoTrace d B' l w = weight ε l * weight ε w * twoTrace d B l w := by
  induction l using word_induction with
  | h0 =>
    intro w hm
    rw [twoTrace_nil, twoTrace_nil, letterTrace_scale hB d w fun q => by simpa using (hm q).2]
    simp only [weight, List.map_nil, List.prod_nil, Complex.ofReal_one]
    ring
  | h a l ih =>
    intro w hm
    rw [twoTrace_cons, twoTrace_cons, mul_neg, ← con_mul]
    refine congrArg _ (con_congr fun z m hk => ?_)
    have hmat (q : ℕ) : count q (a :: z :: m) ≤ 1 ∧ (count q (a :: z :: m) + count q w = 0 ∨
        count q (a :: z :: m) + count q w = 2) := by rw [count_perm (hk.cons a)]; exact hm q
    have ih' := ih m (length_lt_of_perm hk)
    rw [weight_perm ε (hk.symm.cons a)]
    clear hk hm ih
    rcases a with v | q <;> rcases z with u | s
    · rw [pairTwo, pairTwo, ih' w fun q => by simpa using hmat q, hB, weight_vec, weight_vec]
      push_cast
      ring
    · have c : count s w = 1 := by
        have := hmat s
        simp only [count_vec, count_idx, ite_true] at this
        omega
      rw [pairTwo, pairTwo, ih' _ fun t => by
        have := hmat t
        rw [count_put_vec]
        simp only [count_vec, count_idx] at this
        split_ifs at this ⊢ <;> omega, weight_put, c, pow_one, weight_vec, weight_idx]
      push_cast
      ring
    · have c : count q w = 1 := by
        have := hmat q
        simp only [count_vec, count_idx, ite_true] at this
        omega
      rw [pairTwo, pairTwo, ih' _ fun t => by
        have := hmat t
        rw [count_put_vec]
        simp only [count_vec, count_idx] at this
        split_ifs at this ⊢ <;> omega, weight_put, c, pow_one, weight_idx, weight_vec]
      push_cast
      ring
    · rw [pairTwo, pairTwo, ih' _ fun t => by
        have h4 := hmat t
        have h5 := hmat q
        clear hmat ih'
        rw [count_put_idx]
        simp only [count_idx, ite_true] at h4 h5
        by_cases h6 : q = t
        · subst h6
          split_ifs at h4 h5 ⊢ <;> simp_all
        · split_ifs at h4 h5 ⊢ <;> omega, weight_put_idx, weight_idx, weight_idx]

/-- A first word of odd length has the value zero. -/
theorem twoTrace_odd (d : ℂ) (B : V → V → ℂ) (l : List (Letter V)) :
    ∀ w, Odd l.length → twoTrace d B l w = 0 := by
  induction l using word_induction with
  | h0 => intro w h; simp at h
  | h a l ih =>
    intro w h
    have h0 : con (pairTwo d B w a) l = con (fun _ _ => (0 : ℂ)) l := by
      refine con_congr fun z m hk => ?_
      have hl := hk.length_eq
      have h1 : Odd m.length := by
        rw [List.length_cons] at hl h
        rw [Nat.odd_iff] at h ⊢
        omega
      have h2 := ih m (length_lt_of_perm hk)
      rcases a with v | q <;> rcases z with u | s <;> simp [pairTwo, h2 _ h1]
    have h3 : con (fun _ _ => (0 : ℂ)) l = 0 := by
      have := con_mul (0 : ℂ) (fun _ _ => (0 : ℂ)) l
      simpa using this
    rw [twoTrace_cons, h0, h3, neg_zero]

/-! ### Words with propagators -/

/-- All vectors of a word have the factor `c`. -/
def Signed (ε : V → ℝ) (c : ℝ) (w : List (Factor V)) : Prop :=
  (∀ v, .site (.vec v) ∈ w → ε v = c) ∧ ∀ v, .prop v ∈ w → ε v = c

/-- The number of indices of a word. -/
def sites (w : List (Factor V)) : ℕ := w.countP fun | .site (.idx _) => true | _ => false

/-- Words that are multiplied out: what is known of the letters. -/
theorem ev_congr_signed {f g : List (Letter V) → ℂ} {M : ℂ} {c : ℝ} :
    ∀ {w : List (Factor V)}, Signed ε c w →
      (∀ l, (∀ q, count q l = countF q w) → (∃ n, l.length = sites w + n ∧ weight ε l = c ^ n) →
        f l = g l) → ev f M w = ev g M w
  | [], _, h => by rw [ev_nil, ev_nil, h [] (fun _ => rfl) ⟨0, by simp [sites, weight]⟩]
  | .site (.vec v) :: w, hw, h => by
    rw [ev_site, ev_site]
    refine ev_congr_signed (w := w) ⟨fun u hu => hw.1 u (List.mem_cons_of_mem _ hu),
      fun u hu => hw.2 u (List.mem_cons_of_mem _ hu)⟩ fun l hl ⟨n, h1, h2⟩ =>
        h _ (fun q => by simpa [countF] using hl q) ⟨n + 1, ?_, ?_⟩
    · simp only [sites, List.countP_cons] at h1 ⊢
      simp only [List.length_cons, h1]
      simp [add_assoc]
    · rw [weight_vec, h2, hw.1 v (by simp), pow_succ']
  | .site (.idx r) :: w, hw, h => by
    rw [ev_site, ev_site]
    refine ev_congr_signed (w := w) ⟨fun u hu => hw.1 u (List.mem_cons_of_mem _ hu),
      fun u hu => hw.2 u (List.mem_cons_of_mem _ hu)⟩ fun l hl ⟨n, h1, h2⟩ =>
        h _ (fun q => ?_) ⟨n, ?_, ?_⟩
    · rw [count_idx, hl q]
      simp [countF, List.countP_cons]
    · simp only [sites, List.countP_cons] at h1 ⊢
      simp only [List.length_cons, h1, ite_true]
      omega
    · rw [weight_idx, h2]
  | .prop v :: w, hw, h => by
    rw [ev_prop, ev_prop]
    refine ev_congr_signed (w := w) ⟨fun u hu => hw.1 u (List.mem_cons_of_mem _ hu),
      fun u hu => hw.2 u (List.mem_cons_of_mem _ hu)⟩ fun l hl ⟨n, h1, h2⟩ => ?_
    have hs : sites (.prop v :: w) = sites w := by simp [sites]
    rw [h l (fun q => by simpa [countF] using hl q) ⟨n, by rw [hs]; exact h1, h2⟩,
      h (.vec v :: l) (fun q => by simpa [countF] using hl q) ⟨n + 1, by
        rw [hs, List.length_cons, h1, add_assoc], by
        rw [weight_vec, h2, hw.2 v (by simp), pow_succ']⟩]

/-- **The product of two traces is odd**, if each propagator of the first word changes its sign,
the vectors of the second word do not, and the first word has an odd number of indices. -/
theorem twoWord_odd (hB : ∀ v w, B' v w = ε v * ε w * B v w) (d M m : ℂ) {l w : List (Factor V)}
    (hl : Signed ε (-1) l) (hw : Signed ε 1 w) (ho : Odd (sites l))
    (hq : ∀ q, countF q l ≤ 1 ∧ (countF q l + countF q w = 0 ∨ countF q l + countF q w = 2)) :
    twoWord d B' M m l w = -twoWord d B M m l w := by
  rw [twoWord, twoWord, ← neg_one_mul, ← ev_mul]
  refine ev_congr_signed hl fun a ha ⟨n, h1, h2⟩ => ?_
  rw [← ev_mul]
  refine ev_congr_signed hw fun b hb ⟨k, _, h4⟩ => ?_
  rw [twoTrace_scale hB d a b fun q => by rw [ha, hb]; exact hq q, h2, h4, one_pow]
  rcases Nat.even_or_odd n with hn | hn
  · rw [twoTrace_odd d B a b (by rw [h1]; exact ho.add_even hn)]
    simp
  · rw [hn.neg_one_pow]
    simp

/-! ### Derivatives -/

section Deriv

variable {B : ℂ → V → V → ℂ} {s : ℂ}

theorem differentiableAt_con {α : Type*} {F : ℂ → α → List α → ℂ} :
    ∀ {l : List α}, (∀ z m, (z :: m).Perm l → DifferentiableAt ℂ (fun s => F s z m) s) →
      DifferentiableAt ℂ (fun s => con (F s) l) s
  | [], _ => by simp only [con]; exact differentiableAt_const _
  | z :: l, h => by
    simp only [con]
    exact (h z l (.refl _)).sub (differentiableAt_con (F := fun s y m => F s y (z :: m))
      fun y m hm => h y (z :: m) ((List.Perm.swap z y m).trans (hm.cons z)))

theorem differentiableAt_letterTrace (hB : ∀ v w, DifferentiableAt ℂ (fun s => B s v w) s) (d : ℂ)
    (l : List (Letter V)) : DifferentiableAt ℂ (fun s => letterTrace d (B s) l) s := by
  induction l using word_induction with
  | h0 => simp only [letterTrace_nil]; exact differentiableAt_const _
  | h a l ih =>
    simp only [letterTrace_cons]
    refine (differentiableAt_con fun z m hm => ?_).neg
    refine DifferentiableAt.mul ?_ (ih _ (by rw [length_joined]; exact length_lt_of_perm hm))
    rcases a with v | q <;> rcases z with w | r <;> simp only [pairing]
    · exact hB v w
    all_goals exact differentiableAt_const _

theorem differentiableAt_twoTrace (hB : ∀ v w, DifferentiableAt ℂ (fun s => B s v w) s) (d : ℂ)
    (l : List (Letter V)) : ∀ w, DifferentiableAt ℂ (fun s => twoTrace d (B s) l w) s := by
  induction l using word_induction with
  | h0 =>
    intro w
    simp only [twoTrace_nil]
    exact (differentiableAt_letterTrace hB d w).const_mul _
  | h a l ih =>
    intro w
    simp only [twoTrace_cons]
    refine (differentiableAt_con fun z m hm => ?_).neg
    have h1 := ih m (length_lt_of_perm hm)
    rcases a with v | q <;> rcases z with u | r <;> simp only [pairTwo]
    · exact (hB v u).mul (h1 _)
    all_goals exact h1 _

theorem differentiableAt_ev {M : ℂ} : ∀ {w : List (Factor V)}
    {f : ℂ → List (Letter V) → ℂ}, (∀ l, DifferentiableAt ℂ (fun s => f s l) s) →
      DifferentiableAt ℂ (fun s => ev (f s) M w) s
  | [], _, h => by simpa only [ev_nil] using h []
  | .site z :: w, f, h => by
    simp only [ev_site]
    exact differentiableAt_ev (w := w) (f := fun s l => f s (z :: l)) fun l => h _
  | .prop v :: w, f, h => by
    simp only [ev_prop]
    exact differentiableAt_ev (w := w) (f := fun s l => M * f s l - f s (.vec v :: l)) fun l =>
      ((h l).const_mul _).sub (h _)

/-- **The product of two traces is differentiable** if the scalar products are. -/
theorem differentiableAt_twoWord (hB : ∀ v w, DifferentiableAt ℂ (fun s => B s v w) s)
    (d M m : ℂ) (l w : List (Factor V)) :
    DifferentiableAt ℂ (fun s => twoWord d (B s) M m l w) s := by
  unfold twoWord
  exact differentiableAt_ev (f := fun s a => ev (fun b => twoTrace d (B s) a b) m w) fun a =>
    differentiableAt_ev (f := fun s b => twoTrace d (B s) a b) fun b =>
      differentiableAt_twoTrace hB d a b

end Deriv

end QED.DimReg.FormalTrace

end
