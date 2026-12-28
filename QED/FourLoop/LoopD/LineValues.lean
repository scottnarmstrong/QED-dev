/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LinePairs
public import QED.FourLoop.LoopD.Values
public import QED.FourLoop.LoopC.TraceSymm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(d): the expansion of the open line in values

* `valL`: the value of the photons, the closed loop and a list of open lines;
* `valL_eq`: the closed loop is a sum over letters in the place of the four indices, so that
  identities for the open line hold in values;
* `value_odd`: the odd products have the value zero, by the change `p ↦ -p`;
* `subAt_eq_line`: **the convergent products have the values of the open line with one and with two
  insertions**, for the closed loop with two factors of photon momenta.
-/

@[expose] public section

open Matrix Set QED.DimReg QED.DimReg.FormalTrace QED.DimReg.Frac
open QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopC (Mom Term numer dotOf map_numer ix sl el one countF_site one_idx one_vec)

namespace QED.FourLoop.LoopD

variable {F : Fin 3} {d : ℝ}

/-- The dimension in the field of rational functions. -/
noncomputable abbrev dimF (d : ℝ) : Fld 4 := algebraMap ℝ (Fld 4) d

/-- The value of the photons, the closed loop and a list of open lines. -/
noncomputable def valL (F : Fin 3) (d : ℝ) (L : List Term) : ℂ :=
  ((full F L).map (valueU F d)).sum

/-- The lines of the list are lines of the union. -/
def Low (L : List Term) : Prop := ∀ b ∈ L, ∀ i ∈ b.den, i < 14

instance (L : List Term) : Decidable (Low L) :=
  inferInstanceAs (Decidable (∀ b ∈ L, ∀ i ∈ b.den, i < 14))

/-! ### Letters of a word -/

theorem count_site (q : ℕ) (z : Letter Mom) (w : List (Letter Mom)) :
    count q (z :: w) = one q z + count q w := count_append q [z] w

/-- The letters of a word without its propagators. -/
def letters : List (Factor Mom) → List (Letter Mom)
  | [] => []
  | .site z :: w => z :: letters w
  | .prop _ :: w => letters w

theorem count_letters (q : ℕ) : ∀ w : List (Factor Mom), count q (letters w) = countF q w
  | [] => rfl
  | .site z :: w => by rw [letters, count_site, countF_site, count_letters q w]
  | .prop v :: w => by rw [letters, countF_prop, count_letters q w]

theorem letters_sub (σ : ℕ → Letter Mom) : ∀ w : List (Factor Mom),
    letters (w.map (Factor.sub σ)) = (letters w).map (Letter.sub σ)
  | [] => rfl
  | .site z :: w => congrArg (List.cons (Letter.sub σ z)) (letters_sub σ w)
  | .prop _ :: w => letters_sub σ w

/-- The numbers of the indices of a word. -/
def indices : List (Factor Mom) → List ℕ
  | [] => []
  | .site (.idx n) :: w => n :: indices w
  | _ :: w => indices w

theorem count_indices (q : ℕ) : ∀ w : List (Factor Mom), (indices w).count q = countF q w
  | [] => rfl
  | .site (.idx n) :: w => by
    rw [indices, countF_site, one_idx, ← count_indices q w, List.count_cons, add_comm]
    simp
  | .site (.vec v) :: w => by simp [indices, countF_site, count_indices q w]
  | .prop v :: w => by simp [indices, count_indices q w]

theorem countF_four {w : List (Factor Mom)} (h : (indices w).Perm [0, 1, 2, 3]) (q : ℕ) :
    countF q w = if q < 4 then 1 else 0 := by
  rw [← count_indices, h.count_eq]
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

/-! ### The closed loop -/

/-- A closed loop with four indices. -/
structure Loop (a : Term) : Prop where
  four : ∀ q, countF q a.word = if q < 4 then 1 else 0
  den : ∀ i ∈ a.den, i < 14

theorem loop_boxes (F : Fin 3) : ∀ a ∈ boxes F, Loop a := by
  have h : ∀ F : Fin 3, ∀ a ∈ boxes F, (indices a.word).Perm [0, 1, 2, 3] ∧
    ∀ i ∈ a.den, i < 14 := by decide
  exact fun a ha => ⟨countF_four (h F a ha).1, (h F a ha).2⟩

/-- A sum over the open lines, for one choice of letters. -/
noncomputable def lineSum (F : Fin 3) (d : ℝ) (σ : ℕ → Letter Mom) (L : List Term) : Fld 4 :=
  (L.map (termVal (dimF d) dotV (ell F) σ)).sum

theorem numer_dot (d : ℝ) (τ : List (Factor Mom) × Term) : numer (dimF d) 1 Frac.dot τ =
    τ.2.coef * twoWord (dimF d) dotV 1 1 τ.1 τ.2.word := rfl

/-- The letters in the place of the indices of the photons. -/
theorem outer_of {σ : ℕ → Letter Mom} {N : ℕ → ℕ} (hN : ∀ q, N q = if q < 4 then 1 else 0)
    (h1 : ∀ q, N q = 0 → σ q = .idx q)
    (h3 : ∀ w : List (Letter Mom), (∀ q, N q + count q w = 0 ∨ N q + count q w = 2) →
      Paired (w.map (Letter.sub σ))) : Outer σ := by
  have h4 : σ 4 = .idx 4 := h1 4 (by rw [hN]; rfl)
  have h5 : σ 5 = .idx 5 := h1 5 (by rw [hN]; rfl)
  have a (n : ℕ) (hn : 4 ≤ n) := h3 [.idx n, .idx n, .idx 0, .idx 1, .idx 2, .idx 3] fun q => by
    simp only [count_site, one_idx, count_nil, hN]
    split_ifs <;> omega
  have a0 := h3 [.idx 0, .idx 1, .idx 2, .idx 3] fun q => by
    simp only [count_site, one_idx, count_nil, hN]
    split_ifs <;> omega
  refine ⟨h4, h5, fun q hq => ?_, fun q => ?_⟩
  · have := a q (by omega) q
    have hs : σ q = .idx q := by rcases hq with rfl | rfl <;> assumption
    simp only [List.map_cons, List.map_nil, Letter.sub, count_site, count_nil, hs, one_idx,
      ite_true] at this
    omega
  · have := a0 q
    simp only [List.map_cons, List.map_nil, Letter.sub, count_site, count_nil] at this
    omega

/-- **The value for one closed loop** as a sum over letters. -/
theorem valL_one (hd : Irr d) (hd0 : 0 < d) {a : Term} (ha : ∀ i ∈ a.den, i < 14)
    {K : List (Fld 4 × (ℕ → Letter Mom))} (hK : ∀ w, twoWord (dimF d) dotV 1 1 a.word w =
      (K.map fun t => t.1 * wordTrace (dimF d) dotV 1 (w.map (Factor.sub t.2))).sum) :
    ∀ L : List Term, Low L → ((L.map fun b => (a.word, (⟨a.coef * b.coef, b.word,
      [0, 1, 2, 3] ++ a.den ++ b.den⟩ : Term))).map (valueU F d)).sum =
        val F d ((K.map fun t => a.coef * (([0, 1, 2, 3] ++ a.den).map fun i => (ell F i)⁻¹).prod *
          t.1 * lineSum F d t.2 L).sum)
  | [], _ => by simp [lineSum]
  | b :: L, h => by
    have ih := valL_one hd hd0 ha hK L fun s hs => h s (List.mem_cons_of_mem _ hs)
    have hb : ∀ i ∈ [0, 1, 2, 3] ++ a.den ++ b.den, i < 14 := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · rcases List.mem_append.1 hi with hi | hi
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
        · exact ha i hi
      · exact h b List.mem_cons_self i hi
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, valueU_eq F hd hd0 hb, ← map_add]
    refine congrArg _ ?_
    rw [ratio, numer_dot, hK, ← List.sum_map_mul_left, ← List.sum_map_mul_right,
      ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [lineSum, lineSum, List.map_cons, List.sum_cons, termVal, List.map_append, List.prod_append]
    push_cast
    ring

theorem closed_all (d : ℝ) (S : Set (Fin 14)) : Closed (reg (lineU F) massU S).toSubring (dimF d)
    dotV fun _ : Mom => True :=
  ⟨(reg (lineU F) massU S).algebraMap_mem d, fun v w _ _ => dotV_reg S v w⟩

/-- **The closed loop is a sum over letters** in the place of its indices. -/
theorem valL_eq (F : Fin 3) (hd : Irr d) (hd0 : 0 < d) : ∃ J : List (Fld 4 × (ℕ → Letter Mom)),
    (∀ t ∈ J, Outer t.2) ∧ ∀ L, Low L →
      valL F d L = val F d ((J.map fun t => t.1 * lineSum F d t.2 L).sum) := by
  suffices h : ∀ A : List Term, (∀ a ∈ A, Loop a) → ∃ J : List (Fld 4 × (ℕ → Letter Mom)),
      (∀ t ∈ J, Outer t.2) ∧ ∀ L, Low L → ((A.flatMap fun a => L.map fun b =>
        (a.word, (⟨a.coef * b.coef, b.word, [0, 1, 2, 3] ++ a.den ++ b.den⟩ : Term))).map
          (valueU F d)).sum = val F d ((J.map fun t => t.1 * lineSum F d t.2 L).sum) from
    h _ (loop_boxes F)
  intro A
  induction A with
  | nil => exact fun _ => ⟨[], by simp, fun L _ => by simp⟩
  | cons a A ih =>
    intro h
    obtain ⟨J, hJ, hv⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    have ha := h a List.mem_cons_self
    obtain ⟨K, hK, hs⟩ := twoWord_eq_sum (closed_all (F := F) d univ) (Subring.one_mem _) 1
      a.word ⟨fun _ _ => trivial, fun _ _ => trivial⟩ fun q => by rw [ha.four]; split_ifs <;> omega
    let c : Fld 4 := a.coef * (([0, 1, 2, 3] ++ a.den).map fun i => (ell F i)⁻¹).prod
    refine ⟨K.map (fun t => (c * t.1, t.2)) ++ J, fun t ht => ?_, fun L hL => ?_⟩
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨s, h1, rfl⟩ := List.mem_map.1 ht
        obtain ⟨-, h2, -, h3⟩ := hK s h1
        exact outer_of ha.four h2 h3
      · exact hJ t ht
    · rw [List.flatMap_cons, List.map_append, List.sum_append, hv L hL,
        valL_one hd hd0 ha.den hs L hL, ← map_add]
      refine congrArg _ ?_
      rw [List.map_append (l₁ := K.map _), List.sum_append, List.map_map]
      rfl

/-! ### The change of the external momentum -/

/-- The sign of a component under `p ↦ -p`. -/
def sgn (a : Fin 5) : ℤ := if a = 4 then -1 else 1

/-- The change `p ↦ -p`. -/
def flipM : Matrix (Fin 5) (Fin 5) ℝ := diagonal fun a => (sgn a : ℝ)

/-- A momentum after the change. -/
def flipV (v : Mom) : Mom := fun a => sgn a * v a

theorem fix_flip : FixExt (L := 4) flipM where
  last j := diagonal_apply_ne _ (Fin.castSucc_lt_last j).ne'
  ext := by rw [flipM, diagonal_apply_eq]; norm_num [sgn, Fin.last, Fin.ext_iff]

theorem flip_mul : flipM * flipM = 1 := by
  rw [flipM, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  exact_mod_cast (by decide : ∀ a, sgn a * sgn a = 1) a

theorem flip_det : |(loopBlock (L := 4) flipM).det| = 1 := by
  have h : loopBlock (L := 4) flipM = 1 := by
    ext a b
    have h1 : ∀ a : Fin 4, sgn a.castSucc = 1 := by decide
    simp [loopBlock, flipM, diagonal_apply, one_apply, h1]
  rw [h, det_one, abs_one]

theorem flip_inj : Function.Injective (substP flipM) := substP_injective fix_flip fix_flip flip_mul

theorem subst_flip (v w : Mom) :
    subst flipM flip_inj (dotV v w) = dotV (flipV v) (flipV w) := by
  simp only [dotV, map_sum, map_mul, map_intCast, subst_dot fix_flip]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [flipM, Ne.symm hc]) (by simp),
    Finset.sum_eq_single b (fun c _ hc => by simp [flipM, Ne.symm hc]) (by simp)]
  simp only [flipM, diagonal_apply_eq, flipV]
  push_cast
  simp only [map_intCast]
  ring

/-- The lines without the external momentum. -/
def linesP : Fin 11 ↪ Fin 14 := ⟨![0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13], by decide⟩

theorem line_flip (F : Fin 3) (i : Fin 11) : lineU F (linesP i) ᵥ* flipM = lineU F (linesP i) := by
  have h : ∀ (F : Fin 3) (i : Fin 11) (a : Fin 5), rowU F (linesP i) a * sgn a =
    rowU F (linesP i) a := by decide
  funext a
  rw [flipM, vecMul_diagonal, lineU]
  exact_mod_cast h F i a

theorem base_flip (F : Fin 3) : ∃ b, IsBase (loopPart (L := 4) (lineU F ∘ linesP)) b := by
  refine ⟨![0, 1, 3, 4], ?_⟩
  have h : ∀ (F : Fin 3) (a b : Fin 4), rowU F (linesP (![0, 1, 3, 4] a)) b.castSucc =
      (![![1, 0, 0, 0], ![-1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] : Fin 4 → Fin 4 → ℤ)
        a b := by decide
  have h2 : (of fun k => loopPart (L := 4) (lineU F ∘ linesP) (![0, 1, 3, 4] k)) =
      !![1, 0, 0, 0; -1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    ext a b
    change ((rowU F (linesP (![0, 1, 3, 4] a)) b.castSucc : ℤ) : ℝ) = _
    rw [h]
    fin_cases a <;> fin_cases b <;> simp
  rw [IsBase, h2]
  simp [det_succ_row_zero, Fin.sum_univ_succ]

/-- **An odd function** of the external momentum without the lines `4, 5, 6` has the value zero. -/
theorem val_odd (hd : Irr d) (hd0 : 0 < d) {x : Fld 4}
    (hx : x ∈ reg (lineU F) massU (range linesP)) (ho : subst flipM flip_inj x = -x) :
    val F d x = 0 := by
  have h := value_subst (hi := flip_inj) (shell_union F) hd hd0 fix_flip fix_flip flip_mul flip_det
    (f := linesP) (f' := linesP) (fun i => by rw [line_flip]) (fun _ => rfl) (base_flip F)
    (base_flip F) hx
  rw [ho, map_neg] at h
  rw [val]
  linear_combination (-1 / 2 : ℂ) * h

theorem dotV_neg (v w : Mom) : dotV (-v) w = (-1 : Fld 4) * dotV v w + 0 * dotV v w := by
  simp only [dotV, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-- The product of two traces, with one vector of the second word reversed. -/
theorem two_neg (l a c : List (Factor Mom)) (v : Mom) (hl : ∀ q, countF q l ≤ 1)
    (hw : ∀ q, countF q l + countF q (a ++ c) = 0 ∨ countF q l + countF q (a ++ c) = 2) :
    twoWord (dimF d) dotV 1 1 l (a ++ .site (.vec (-v)) :: c) =
      -twoWord (dimF d) dotV 1 1 l (a ++ .site (.vec v) :: c) := by
  obtain ⟨K, hK, hs⟩ := twoWord_eq_sum (closed_all (F := 0) d univ) (Subring.one_mem _) 1
    l ⟨fun _ _ => trivial, fun _ _ => trivial⟩ hl
  rw [hs, hs, ← sum_minus]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have hp : PairedF (a.map (Factor.sub t.2) ++ c.map (Factor.sub t.2)) := by
    have h := (hK t ht).2.2.2 (letters (a ++ c)) fun q => by rw [count_letters]; exact hw q
    rw [← letters_sub, List.map_append] at h
    exact fun q => by rw [← count_letters]; exact h q
  have h := LoopC.trace_site LoopC.isForm (dimF d) (v := -v) (v₁ := v) (v₂ := v)
    (x := (-1 : Fld 4)) (y := 0) (dotV_neg v) _ _ hp
  simp only [List.map_append, List.map_cons]
  change t.1 * wordTrace _ _ 1 (_ ++ .site (.vec (-v)) :: _) =
    -(t.1 * wordTrace _ _ 1 (_ ++ .site (.vec v) :: _))
  rw [h]
  ring

/-- The product of two traces after the change `p ↦ -p`. -/
theorem subst_two (l w : List (Factor Mom)) :
    subst flipM flip_inj (twoWord (dimF d) dotV 1 1 l w) = twoWord (dimF d) dotV 1 1
      (l.map (Factor.on flipV)) (w.map (Factor.on flipV)) := by
  have h := map_twoWord (subst flipM flip_inj).toRingHom (dimF d) 1 1 dotV l w
  rw [twoWord_on (dimF d) flipV (fun v w => subst_flip v w)]
  refine h.trans ?_
  change twoWord (subst flipM flip_inj (dimF d)) (fun v w => subst flipM flip_inj (dotV v w))
    (subst flipM flip_inj 1) (subst flipM flip_inj 1) l w = _
  rw [map_one, dimF, AlgHom.commutes]

/-- The product of two traces lies in the ring of the lines. -/
theorem two_mem (F : Fin 3) (S : Set (Fin 14)) (l w : List (Factor Mom))
    (hl : ∀ q, countF q l ≤ 1) : twoWord (dimF d) dotV 1 1 l w ∈ reg (lineU F) massU S := by
  have hc := closed_all (F := F) d S
  obtain ⟨K, hK, hs⟩ := twoWord_eq_sum hc (Subring.one_mem _) 1
    l ⟨fun _ _ => trivial, fun _ _ => trivial⟩ hl
  rw [hs]
  refine Subalgebra.list_sum_mem _ fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  exact Subalgebra.mul_mem _ (hK t ht).1 (wordTrace_mem hc (Subring.one_mem _)
    ⟨fun _ _ => trivial, fun _ _ => trivial⟩)

/-- A factor without the external momentum. -/
def off : Factor Mom → Bool
  | .site (.vec v) => v 4 = 0
  | .site (.idx _) => true
  | .prop v => v 4 = 0

theorem flipV_eq {v : Mom} (h : v 4 = 0) : flipV v = v := by
  funext a
  rw [flipV, sgn]
  split_ifs with e
  · rw [e, h, mul_zero]
  · exact one_mul _

theorem map_off {w : List (Factor Mom)} (h : ∀ z ∈ w, off z = true) :
    w.map (Factor.on flipV) = w := by
  refine (List.map_congr_left fun z hz => ?_).trans (List.map_id w)
  have := h z hz
  rcases z with (v | n) | v
  · exact congrArg (fun v => Factor.site (.vec v)) (flipV_eq (of_decide_eq_true this))
  · rfl
  · exact congrArg Factor.prop (flipV_eq (of_decide_eq_true this))

/-- The test for the slashed external momentum. -/
def isExt : Factor Mom → Bool
  | .site (.vec v) => ∀ a, v a = LoopC.ext a
  | _ => false

theorem eq_ext {z : Factor Mom} (h : isExt z = true) : z = pp := by
  rcases z with (v | n) | v
  · exact congrArg (fun v => Factor.site (.vec v)) (funext (of_decide_eq_true h))
  · exact absurd h (by simp [isExt])
  · exact absurd h (by simp [isExt])

/-- The test for a word with the external momentum only at the place `n`. -/
def onlyAt (w : List (Factor Mom)) (n : ℕ) : Bool :=
  match w.drop n with
  | [] => false
  | z :: c => isExt z && (decide (∀ z ∈ w.take n ++ c, off z = true) &&
      decide ((indices (w.take n ++ c)).Perm [0, 1, 2, 3]))

theorem split_word {w : List (Factor Mom)} {n : ℕ} (h : onlyAt w n = true) :
    ∃ a c, w = a ++ pp :: c ∧ (∀ z ∈ a ++ c, off z = true) ∧
      (indices (a ++ c)).Perm [0, 1, 2, 3] := by
  have hw := List.take_append_drop n w
  rw [onlyAt] at h
  split at h
  · exact absurd h (by simp)
  · next z c hc =>
    simp only [Bool.and_eq_true] at h
    exact ⟨w.take n, c, by rw [← eq_ext h.1, ← hc, hw], of_decide_eq_true h.2.1,
      of_decide_eq_true h.2.2⟩

/-- The words of the closed loop do not contain the external momentum. -/
theorem loop_flip : ∀ F : Fin 3, ∀ a ∈ boxes F, (∀ z ∈ a.word, off z = true) ∧
    ∀ i ∈ a.den, ∃ j, (linesP j : ℕ) = i := by
  decide +kernel

/-- The odd products contain the external momentum once. -/
theorem odd_flip : ∀ b ∈ oddTerms, (∃ n < 12, onlyAt b.word n = true) ∧
    ∀ i ∈ b.den, ∃ j, (linesP j : ℕ) = i := by
  decide +kernel

/-- The lines without the external momentum. -/
theorem prod_flip (F : Fin 3) : ∀ l : List ℕ, (∀ i ∈ l, ∃ j, linesP j = i) →
    subst flipM flip_inj (l.map fun i => (ell F i)⁻¹).prod = (l.map fun i => (ell F i)⁻¹).prod ∧
      (l.map fun i => (ell F i)⁻¹).prod ∈ reg (lineU F) massU (range linesP)
  | [], _ => ⟨by simp, by simp⟩
  | i :: l, h => by
    obtain ⟨h1, h2⟩ := prod_flip F l fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨j, rfl⟩ := h i List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, map_mul, h1, map_inv₀, ell_eq]
    exact ⟨by rw [subst_line fix_flip (by rw [line_flip]) rfl], Subalgebra.mul_mem _
      (line_inv_mem (shell_union F).on ⟨j, rfl⟩) h2⟩

/-- **The odd products have the value zero.** -/
theorem value_odd (hd : Irr d) (hd0 : 0 < d) : valL F d oddTerms = 0 := by
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hy
  obtain ⟨a, ha, hτ⟩ := List.mem_flatMap.1 hτ
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hτ
  obtain ⟨hw, hdb⟩ := odd_flip b hb
  obtain ⟨n, -, hn⟩ := hw
  obtain ⟨w, c, h1, h2, h4⟩ := split_word hn
  obtain ⟨h5, hda⟩ := loop_flip F a ha
  have h6 := (loop_boxes F a ha).four
  have h7 (q : ℕ) : countF q a.word ≤ 1 := by rw [h6]; split_ifs <;> omega
  have hden : ∀ i ∈ [0, 1, 2, 3] ++ a.den ++ b.den, ∃ j, (linesP j : ℕ) = i := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · rcases List.mem_append.1 hi with hi | hi
      · exact (by decide : ∀ i ∈ [0, 1, 2, 3], ∃ j, (linesP j : ℕ) = i) i hi
      · exact hda i hi
    · exact hdb i hi
  obtain ⟨h8, h9⟩ := prod_flip F _ hden
  rw [valueU_eq F hd hd0 fun i hi => by obtain ⟨j, rfl⟩ := hden i hi; exact (linesP j).2]
  refine val_odd hd hd0 ?_ ?_
  · rw [ratio, numer_dot]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
      (two_mem F _ _ _ h7)) h9
  · have e : flipV LoopC.ext = -LoopC.ext := by decide
    have h10 : b.word.map (Factor.on flipV) = w ++ .site (.vec (-LoopC.ext)) :: c := by
      rw [h1, List.map_append, List.map_cons,
        map_off fun z hz => h2 z (List.mem_append_left _ hz),
        map_off fun z hz => h2 z (List.mem_append_right _ hz), ← e]
      rfl
    have h11 := two_neg (d := d) a.word w c LoopC.ext h7 fun q => by
      rw [h6, countF_four h4]; split_ifs <;> omega
    have h12 : twoWord (dimF d) dotV 1 1 a.word (w ++ .site (.vec LoopC.ext) :: c) =
        twoWord (dimF d) dotV 1 1 a.word b.word := congrArg _ h1.symm
    rw [ratio, numer_dot, map_mul, map_mul, map_intCast, subst_two, map_off h5, h10, h11, h12, h8]
    ring

/-! ### The convergent products -/

/-- The massive lines as functions of their momenta. -/
theorem ell_dot (F : Fin 3) (i : Fin 14) (h : ¬i < 4) :
    ell F i = LoopC.lineD dotV (rowU F i) := by
  rw [ell_eq, line_eq, LoopC.lineD, dotV, massU, ite_eq_right h, map_one]
  simp only [lineU, map_mul, map_intCast]

theorem rowU_low : ∀ (F j : Fin 3) (a : Fin 5), rowU F (4 + j.val) a = (LoopC.ext + k j) a ∧
    rowU F (11 + j.val) a = k j a := by decide

/-- The lines of the union have the form that the expansion needs. -/
theorem isLines (F : Fin 3) : IsLines dotV (ell F) where
  electron j := by
    have h := ell_dot F ⟨4 + j, by omega⟩ (by simp [Fin.lt_def])
    exact h.trans (congrArg (LoopC.lineD dotV) (funext fun a => (rowU_low F j a).1))
  low j := by
    have h := ell_dot F ⟨11 + j, by omega⟩ (by simp [Fin.lt_def]; omega)
    exact h.trans (congrArg (LoopC.lineD dotV) (funext fun a => (rowU_low F j a).2))
  ne := ell_ne F

/-- **One insertion**: the convergent products have the value of the open line with one insertion
along the external momentum, without its charge part. -/
theorem value_one (hd : Irr d) (hd0 : 0 < d) :
    valL F d oneTerms = valL F d lineP - valL F d [lineS] := by
  obtain ⟨J, hJ, hv⟩ := valL_eq F hd hd0
  have h0 := value_odd (F := F) hd hd0
  rw [hv _ (by decide +kernel)] at h0
  rw [hv _ (by decide +kernel), hv _ (by decide +kernel), hv _ (by decide +kernel), ← map_sub,
    ← sum_diff, ← add_zero (val F d _), ← h0, ← map_add, ← List.sum_map_add]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun t ht => ?_))
  have h := split_one (d := dimF d) LoopC.isForm (isLines F) (hJ t ht)
  simp only [lineSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linear_combination -t.1 * h

/-- **Two insertions**: the convergent products have the value of the open line with two spatial
insertions. -/
theorem value_two (hd : Irr d) (hd0 : 0 < d) : valL F d twoTerms = valL F d lineM := by
  obtain ⟨J, hJ, hv⟩ := valL_eq F hd hd0
  rw [hv _ (by decide +kernel), hv _ (by decide +kernel)]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun t ht => ?_))
  rw [lineSum, lineSum, split_two LoopC.isForm LoopC.dotV_ext (hJ t ht)]

/-- **The combination of the convergent products** in terms of the open line. -/
theorem subAt_eq_line (hd : Irr d) (hd0 : 0 < d) : subAt d = -(1 / 256) * ∑ F : Fin 3,
    2 * ((1 / 4) * (valL F d lineP - valL F d [lineS]) + pairWeight d * valL F d lineM) := by
  rw [subAt, combine]
  refine congrArg _ (Finset.sum_congr rfl fun F _ => ?_)
  rw [← value_one hd hd0, ← value_two hd hd0]
  rfl

end QED.FourLoop.LoopD

end
