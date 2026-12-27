/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceTwoBound
public import QED.DimReg.PathShift
public import QED.FourLoop.LoopC.PathModel
public import QED.FourLoop.LoopC.PathPos

/-!
# Group IV(c): the numerators on the path

* `Dom S f g`: on the set `S` the functions are not negative and `f` is at most a constant times
  `g`;
* `Good`: the points at which no momentum of a line vanishes; `mom i x`: the length of the momentum
  `i`; `big i x`: its length plus `1`, and plus `t` for the closed loop;
* `Cls`: the classes of the factors of a word; `Fits`: a factor belongs to a class;
* `dom_numer`: **the numerator is at most a constant times a product of powers** of `mom` and `big`,
  with the numbers of factors of each class as powers.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC.Path

open QED.FourLoop.LoopB
open QED.FourLoop.LoopB.Link (lenAt lenAt_nonneg lenAt_neg len len_nonneg norm_dotOf_le
  sq_norm_le_sum)

/-! ### Bounds up to a constant -/

/-- On `S` the functions are not negative and `f` is at most a constant times `g`. -/
def Dom {α : Type*} (S : Set α) (f g : α → ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ x ∈ S, 0 ≤ f x ∧ 0 ≤ g x ∧ f x ≤ C * g x

namespace Dom

variable {α : Type*} {S : Set α} {f g f' g' h : α → ℝ}

theorem of_le (h0 : ∀ x ∈ S, 0 ≤ f x) (h : ∀ x ∈ S, f x ≤ g x) : Dom S f g :=
  ⟨1, zero_le_one, fun x hx => ⟨h0 x hx, (h0 x hx).trans (h x hx), by linarith [h x hx]⟩⟩

theorem refl (h0 : ∀ x ∈ S, 0 ≤ f x) : Dom S f f := of_le h0 fun _ _ => le_rfl

theorem trans (h1 : Dom S f g) (h2 : Dom S g h) : Dom S f h := by
  obtain ⟨C, hC, h1⟩ := h1
  obtain ⟨D, hD, h2⟩ := h2
  refine ⟨C * D, mul_nonneg hC hD, fun x hx => ⟨(h1 x hx).1, (h2 x hx).2.1, ?_⟩⟩
  calc f x ≤ C * g x := (h1 x hx).2.2
    _ ≤ C * (D * h x) := mul_le_mul_of_nonneg_left (h2 x hx).2.2 hC
    _ = _ := by ring

theorem mul (h1 : Dom S f g) (h2 : Dom S f' g') :
    Dom S (fun x => f x * f' x) fun x => g x * g' x := by
  obtain ⟨C, hC, h1⟩ := h1
  obtain ⟨D, hD, h2⟩ := h2
  refine ⟨C * D, mul_nonneg hC hD, fun x hx => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h1 x hx
  obtain ⟨b1, b2, b3⟩ := h2 x hx
  refine ⟨mul_nonneg a1 b1, mul_nonneg a2 b2, ?_⟩
  calc f x * f' x ≤ C * g x * (D * g' x) := mul_le_mul a3 b3 b1 (mul_nonneg hC a2)
    _ = _ := by ring

theorem pow (h1 : Dom S f g) (n : ℕ) : Dom S (fun x => f x ^ n) fun x => g x ^ n := by
  obtain ⟨C, hC, h1⟩ := h1
  refine ⟨C ^ n, pow_nonneg hC n, fun x hx => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h1 x hx
  exact ⟨pow_nonneg a1 n, pow_nonneg a2 n, by rw [← mul_pow]; exact pow_le_pow_left₀ a1 a3 n⟩

theorem rpow (h1 : Dom S f g) {r : ℝ} (hr : 0 ≤ r) :
    Dom S (fun x => f x ^ r) fun x => g x ^ r := by
  obtain ⟨C, hC, h1⟩ := h1
  refine ⟨C ^ r, Real.rpow_nonneg hC r, fun x hx => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h1 x hx
  exact ⟨Real.rpow_nonneg a1 r, Real.rpow_nonneg a2 r, by
    rw [← Real.mul_rpow hC a2]
    exact Real.rpow_le_rpow a1 a3 hr⟩

theorem prod {ι : Type*} (s : Finset ι) {f g : ι → α → ℝ} (h : ∀ i ∈ s, Dom S (f i) (g i)) :
    Dom S (fun x => ∏ i ∈ s, f i x) fun x => ∏ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_le_one, fun x _ => by simp⟩
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem congr (h1 : Dom S f g) (hf : ∀ x ∈ S, f' x = f x) (hg : ∀ x ∈ S, g' x = g x) :
    Dom S f' g' := by
  obtain ⟨C, hC, h1⟩ := h1
  exact ⟨C, hC, fun x hx => by rw [hf x hx, hg x hx]; exact h1 x hx⟩

theorem mono {T : Set α} (h1 : Dom S f g) (hT : T ⊆ S) : Dom T f g := by
  obtain ⟨C, hC, h1⟩ := h1
  exact ⟨C, hC, fun x hx => h1 x (hT hx)⟩

theorem of_bound {C : ℝ} (hC : 0 ≤ C) (h0 : ∀ x ∈ S, 0 ≤ f x) (h1 : ∀ x ∈ S, 0 ≤ g x)
    (h : ∀ x ∈ S, f x ≤ C * g x) : Dom S f g := ⟨C, hC, fun x hx => ⟨h0 x hx, h1 x hx, h x hx⟩⟩

end Dom

/-! ### The momenta -/

theorem formMom_eq (i : Fin 9) (k : Fin 4 → Fin 4 → ℝ) : formMom i k =
    (![k 0, k 1 - k 0, k 1, k 3, k 0 + k 3, k 1 + k 3, k 2, k 0 + k 2, k 1 + k 2] :
      Fin 9 → Fin 4 → ℝ) i := by
  fin_cases i <;> funext μ <;> simp [formMom, formVec, Fin.sum_univ_four]
  ring

/-- The points with `t > 0` at which no momentum and no spatial part vanishes. -/
structure Good (x : Point) : Prop where
  /-- The additional component. -/
  t : 0 < x.2
  /-- The momenta. -/
  ne : ∀ i, formMom i x.1 ≠ 0
  /-- The spatial parts. -/
  len : ∀ i, 0 < len fun b => formMom i x.1 b.succ

/-- The length of a momentum. -/
noncomputable def mom (i : Fin 9) (x : Point) : ℝ := ‖formMom i x.1‖

/-- The length of a momentum plus `1`, and plus `t` for the closed loop. -/
noncomputable def big (i : Fin 9) (x : Point) : ℝ := 1 + mom i x + if 6 ≤ i.val then x.2 else 0

theorem mom_nonneg (i : Fin 9) (x : Point) : 0 ≤ mom i x := norm_nonneg _

theorem Good.mom_pos {x : Point} (h : Good x) (i : Fin 9) : 0 < mom i x := norm_pos_iff.2 (h.ne i)

theorem Good.one_le_big {x : Point} (h : Good x) (i : Fin 9) : 1 ≤ big i x := by
  have h1 := mom_nonneg i x
  have h2 := h.t
  unfold big
  split_ifs <;> linarith

theorem sum_sq_le (v : Fin 4 → ℝ) : ∑ μ, v μ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
  have h (μ : Fin 4) : v μ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v μ) 2
  rw [Fin.sum_univ_four]
  linarith [h 0, h 1, h 2, h 3]

/-- The coefficients of the loop momenta are those of a momentum of the list, up to the sign. -/
def Along (v : Mom) (i : Fin 9) : Prop :=
  (∀ j : Fin 4, v j.castSucc = formVec i j) ∨ ∀ j : Fin 4, v j.castSucc = -formVec i j

instance (v : Mom) (i : Fin 9) : Decidable (Along v i) := by unfold Along; infer_instance

theorem Along.norm_eq {v : Mom} {i : Fin 9} (h : Along v i) (x : Point) :
    ‖momOf v x.1‖ = mom i x := by
  rcases h with h | h
  · simp only [mom, momOf, formMom, h]
  · simp only [mom, momOf, formMom, h, Int.cast_neg, neg_smul, Finset.sum_neg_distrib, norm_neg]

theorem Along.two {v : Mom} {i : Fin 9} (h : Along v i) :
    |(v 2 : ℝ)| = if 6 ≤ i.val then 1 else 0 := by
  have h1 : ∀ i : Fin 9, formVec i 2 = if 6 ≤ i.val then 1 else 0 := by decide
  rcases h with h | h <;> have h2 := h 2 <;> rw [h1] at h2 <;>
    rw [show v 2 = v (2 : Fin 4).castSucc from rfl, h2] <;> split_ifs <;> simp

/-- The length of a combination on the path. -/
theorem lenAt_le (v : Mom) {x : Point} (hx : 0 ≤ x.2) : lenAt pathC x v ≤
    2 * ‖momOf v x.1‖ + |(v 2 : ℝ)| * x.2 + ∑ a, |(v a : ℝ)| := by
  have hs : |shiftOf v (pathC (spatial x.1))| ≤ ∑ a, |(v a : ℝ)| := by
    rw [shiftOf, Fin.sum_univ_castSucc (n := 4)]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) le_rfl)
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ?_)
    have := pathShiftOn_mem {0, 1, 3} (spatial x.1) i
    constructor <;> linarith
  have h0 : 0 ≤ |(v 2 : ℝ)| * x.2 := by positivity
  have h1 : 0 ≤ ∑ a, |(v a : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  have h2 := sum_sq_le (momOf v x.1)
  have h3 : (v 2 * x.2) ^ 2 = (|(v 2 : ℝ)| * x.2) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  have h4 := sq_le_sq' (by linarith [neg_abs_le (shiftOf v (pathC (spatial x.1)))])
    ((le_abs_self _).trans hs)
  have h5 := norm_nonneg (momOf v x.1)
  rw [lenAt_sq_eq, h3]
  nlinarith [mul_nonneg h5 h0, mul_nonneg h5 h1, mul_nonneg h0 h1]

/-! ### The classes of the factors -/

/-- The classes of the factors of a word: bounded; at most the length of one of the first four
momenta; at most the length plus `1`. -/
inductive Cls where
  /-- A bounded factor. -/
  | unit
  /-- The length of a momentum. -/
  | hom (i : Fin 4)
  /-- The length of a momentum plus `1`. -/
  | inh (i : Fin 9)
  deriving DecidableEq

/-- The size of a class. -/
noncomputable def Cls.size : Cls → Point → ℝ
  | .unit, _ => 1
  | .hom i, x => mom (i.castLE (by norm_num)) x
  | .inh i, x => big i x

/-- The first of the nine momenta with these coefficients. -/
def find (v : Mom) : Option (Fin 9) := (List.finRange 9).find? fun i => Along v i

/-- The class of a factor. -/
def cls : Factor Mom → Cls
  | .site (.idx _) => .unit
  | .site (.vec v) => match find v with
    | none => .unit
    | some i => if h : i.val < 4 ∧ v 4 = 0 then .hom ⟨i, h.1⟩ else .inh i
  | .prop v => match find v with
    | none => .unit
    | some i => .inh i

/-- The loop momenta of the factor are zero or one of the nine momenta. -/
def Fits : Factor Mom → Prop
  | .site (.idx _) => True
  | .site (.vec v) => find v = none → ∀ j : Fin 4, v j.castSucc = 0
  | .prop v => find v = none → ∀ j : Fin 4, v j.castSucc = 0

instance (f : Factor Mom) : Decidable (Fits f) := by
  rcases f with (v | q) | v <;> unfold Fits <;> infer_instance

theorem find_some {v : Mom} {i : Fin 9} (h : find v = some i) : Along v i := by
  simpa using List.find?_some h

theorem dom_unit {v : Mom} (h : ∀ j : Fin 4, v j.castSucc = 0) :
    Dom {x | Good x} (fun x => lenAt pathC x v) fun _ => 1 := by
  refine .of_bound (C := ∑ a, |(v a : ℝ)|) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun x _ => lenAt_nonneg _ _ _) (fun _ _ => zero_le_one) fun x hx => ?_
  have h1 := lenAt_le v (x := x) (le_of_lt hx.t)
  have h2 : momOf v x.1 = 0 := by simp [momOf, h]
  have h3 : v 2 = 0 := h 2
  simpa [h2, h3] using h1

theorem dom_big {v : Mom} {i : Fin 9} (h : Along v i) :
    Dom {x | Good x} (fun x => lenAt pathC x v) (big i) := by
  have h0 : 0 ≤ ∑ a, |(v a : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine .of_bound (C := 2 + ∑ a, |(v a : ℝ)|) (by positivity)
    (fun x _ => lenAt_nonneg _ _ _) (fun x hx => zero_le_one.trans (hx.one_le_big i))
    fun x hx => ?_
  refine (lenAt_le v (le_of_lt hx.t)).trans ?_
  have h1 := mom_nonneg i x
  have h2 : 0 ≤ if 6 ≤ i.val then x.2 else 0 := by
    split_ifs
    · exact le_of_lt hx.t
    · exact le_rfl
  have h3 : |(v 2 : ℝ)| * x.2 = if 6 ≤ i.val then x.2 else 0 := by
    rw [h.two]
    split_ifs <;> simp
  rw [h.norm_eq, h3, big]
  nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2]

/-- The lines of the first four momenta. -/
theorem coefC_photon : ∀ i : Fin 4, ∀ j : Fin 4,
    coefC (i.castLE (by norm_num)) j.castSucc = formVec (i.castLE (by norm_num)) j ∧
      coefC (i.castLE (by norm_num)) 4 = 0 := by decide

theorem dom_mom {v : Mom} {i : Fin 4} (h : Along v (i.castLE (by norm_num))) (h4 : v 4 = 0) :
    Dom {x | Good x} (fun x => lenAt pathC x v) (mom (i.castLE (by norm_num))) := by
  refine .of_bound (C := 3) (by norm_num) (fun x _ => lenAt_nonneg _ _ _)
    (fun x _ => mom_nonneg _ x) fun x _ => ?_
  have key : lenAt pathC x v = lenAt pathC x (coefC (i.castLE (by norm_num))) := by
    rcases h with h | h
    · refine congrArg _ (funext fun a => Fin.lastCases ?_ (fun j => ?_) a)
      · exact h4.trans (coefC_photon i 0).2.symm
      · exact (h j).trans (coefC_photon i j).1.symm
    · rw [← lenAt_neg]
      refine congrArg _ (funext fun a => Fin.lastCases ?_ (fun j => ?_) a)
      · exact (neg_eq_zero.2 h4).trans (coefC_photon i 0).2.symm
      · exact (neg_eq_iff_eq_neg.2 (h j)).trans (coefC_photon i j).1.symm
  have hh : (i.castLE (by norm_num) : Fin 13).val < 4 := i.2
  have h1 := shift_photon_le _ hh x.1
  have h3 : (coefC (i.castLE (by norm_num)) 2 : ℝ) = 0 := by
    have : ∀ i : Fin 4, coefC (i.castLE (by norm_num)) 2 = 0 := by decide
    rw [this i, Int.cast_zero]
  have h5 : Along (coefC (i.castLE (by norm_num))) (i.castLE (by norm_num)) :=
    .inl fun j => (coefC_photon i j).1
  have h6 := sum_sq_le (momOf (coefC (i.castLE (by norm_num))) x.1)
  rw [h5.norm_eq] at h6
  have h7 := mom_nonneg (i.castLE (by norm_num)) x
  rw [key]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [lenAt_sq_eq, h3]
  nlinarith

/-- The size of a factor is at most a constant times that of its class. -/
theorem dom_factor {m : ℝ} (hm : 0 ≤ m) {f : Factor Mom} (hf : Fits f) :
    Dom {x | Good x} (fun x => sizeF m (lenAt pathC x) f) (cls f).size := by
  rcases f with (v | q) | v
  · change Dom _ (fun x => lenAt pathC x v) _
    rcases hv : find v with _ | i
    · have e : cls (.site (.vec v)) = .unit := by simp [cls, hv]
      rw [e]
      exact dom_unit (hf hv)
    · by_cases h : i.val < 4 ∧ v 4 = 0
      · have e : cls (.site (.vec v)) = .hom ⟨i, h.1⟩ := by simp [cls, hv, h]
        rw [e]
        exact dom_mom (i := ⟨i, h.1⟩) (find_some hv) h.2
      · have e : cls (.site (.vec v)) = .inh i := by simp only [cls, hv, h, dite_false]
        rw [e]
        exact dom_big (find_some hv)
  · exact .refl fun _ _ => zero_le_one
  · change Dom _ (fun x => m + lenAt pathC x v) _
    have key (g : Point → ℝ) (hg : ∀ x, Good x → 1 ≤ g x)
        (h : Dom {x | Good x} (fun x => lenAt pathC x v) g) :
        Dom {x | Good x} (fun x => m + lenAt pathC x v) g := by
      obtain ⟨C, hC, h⟩ := h
      refine .of_bound (C := m + C) (by positivity) (fun x _ => add_nonneg hm (lenAt_nonneg _ _ _))
        (fun x hx => zero_le_one.trans (hg x hx)) fun x hx => ?_
      have h1 := (h x hx).2.2
      have h2 := hg x hx
      nlinarith
    rcases hv : find v with _ | i
    · have e : cls (.prop v) = .unit := by simp [cls, hv]
      rw [e]
      exact key _ (fun _ _ => le_rfl) (dom_unit (hf hv))
    · have e : cls (.prop v) = .inh i := by simp [cls, hv]
      rw [e]
      exact key _ (fun x hx => hx.one_le_big i) (dom_big (find_some hv))

/-- The product of the sizes of the factors of a word. -/
theorem dom_weightF {m : ℝ} (hm : 0 ≤ m) : ∀ w : List (Factor Mom), (∀ f ∈ w, Fits f) →
    Dom {x | Good x} (fun x => weightF m (lenAt pathC x) w)
      fun x => ((w.map cls).map fun c => c.size x).prod
  | [], _ => ⟨1, zero_le_one, fun x _ => by simp [weightF]⟩
  | f :: w, h => ((dom_factor hm (h f (by simp))).mul
      (dom_weightF hm w fun g hg => h g (by simp [hg]))).congr
        (fun x _ => by simp [weightF]) fun x _ => by simp

/-- A product over a list of classes as a product of powers. -/
theorem prod_size (l : List Cls) (x : Point) : (l.map fun c => c.size x).prod =
    (∏ i : Fin 4, mom (i.castLE (by norm_num)) x ^ l.count (.hom i)) *
      ∏ i : Fin 9, big i x ^ l.count (.inh i) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rcases c with _ | j | j
    · simp [Cls.size]
    · have h (i : Fin 4) : (Cls.hom j :: l).count (.hom i) =
          l.count (.hom i) + if j = i then 1 else 0 := by
        rw [List.count_cons]
        by_cases e : j = i
        · subst e
          simp
        · simp [e]
      have h' (i : Fin 9) : (Cls.hom j :: l).count (.inh i) = l.count (.inh i) := by simp
      simp only [h, h', pow_add, Finset.prod_mul_distrib, Finset.prod_pow_boole]
      simp only [Finset.mem_univ, ite_true, Cls.size]
      ring
    · have h (i : Fin 9) : (Cls.inh j :: l).count (.inh i) =
          l.count (.inh i) + if j = i then 1 else 0 := by
        rw [List.count_cons]
        by_cases e : j = i
        · subst e
          simp
        · simp [e]
      have h' (i : Fin 4) : (Cls.inh j :: l).count (.hom i) = l.count (.hom i) := by simp
      simp only [h, h', pow_add, Finset.prod_mul_distrib, Finset.prod_pow_boole]
      simp only [Finset.mem_univ, ite_true, Cls.size]
      ring

/-- The conditions on the words of a product. -/
def Fine (τ : List (Factor Mom) × Term) : Prop :=
  (∀ f ∈ τ.1 ++ τ.2.word, Fits f) ∧ ∀ q, countF q τ.1 ≤ 1 ∧
    (countF q τ.1 + countF q τ.2.word = 0 ∨ countF q τ.1 + countF q τ.2.word = 2)

/-- **The numerator on the path** is at most a constant times a product of powers. -/
theorem dom_numer (d M : ℝ) {τ : List (Factor Mom) × Term} (h : Fine τ) :
    Dom {x | Good x} (fun x => ‖numer (d : ℂ) (M : ℂ) (gramAt pathC 2 x) τ‖) fun x =>
      (∏ i : Fin 4, mom (i.castLE (by norm_num)) x ^
        ((τ.1 ++ τ.2.word).map cls).count (.hom i)) *
          ∏ i : Fin 9, big i x ^ ((τ.1 ++ τ.2.word).map cls).count (.inh i) := by
  obtain ⟨C, hC, hb⟩ := norm_twoWord_le (V := Mom) τ.1.length τ.2.word.length ‖(d : ℂ)‖
  have h1 := dom_weightF (norm_nonneg (M : ℂ)) τ.1 fun f hf => h.1 f (List.mem_append_left _ hf)
  have h2 := dom_weightF (norm_nonneg (1 : ℂ)) τ.2.word fun f hf =>
    h.1 f (List.mem_append_right _ hf)
  refine Dom.trans ?_ ((h1.mul h2).congr (fun _ _ => rfl) fun x _ => ?_)
  · refine .of_bound (C := ‖(τ.2.coef : ℂ)‖ * C) (by positivity) (fun _ _ => norm_nonneg _)
      (fun x _ => mul_nonneg (weightF_nonneg (norm_nonneg _) (lenAt_nonneg _ _) _)
        (weightF_nonneg (norm_nonneg _) (lenAt_nonneg _ _) _)) fun x _ => ?_
    have h3 := hb d M 1 (dotOf (gramAt pathC 2 x)) (lenAt pathC x) le_rfl
      (norm_dotOf_le pathC x) (lenAt_nonneg _ _) τ.1 τ.2.word le_rfl le_rfl h.2
    rw [numer, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  · rw [← prod_size, List.map_append, List.map_append, List.prod_append]

end QED.FourLoop.LoopC.Path

end
