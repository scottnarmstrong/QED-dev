/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordChain
public import QED.Polylog.PVGlueMatch
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Fibration of a word across a root of a kernel

`MwordCross.fib_eq`: the expansion of `mwordInf (w.map (c · y))` holds, with the same formal sum,
behind a simple root `b` of a difference of two positive letters, if the words `G w` in the current
variable are continued with the same regularized value on both sides of `b`. The logarithm
`log |y - b|` is real on both sides: no `π ^ 2` term appears.
`mwordCross_glue`: the words `mwordGlue b mword` satisfy the hypotheses.
-/

@[expose] public section

open Set Filter Real QED.ThreeLoopE QED.Polylog.HPL
open scoped Topology

namespace QED.Polylog

open MwordTable MwordSum MwordFamily

section Match

variable {b B : ℝ} {f g d : ℝ → ℝ}

theorem MwordMatch.add (hf : MwordMatch b f) (hg : MwordMatch b g) :
    MwordMatch b fun y => f y + g y := by
  obtain ⟨_, h1, h2⟩ := hf
  obtain ⟨_, h3, h4⟩ := hg
  exact ⟨_, h1.add h3, h2.add h4⟩

theorem MwordMatch.mul (hf : MwordMatch b f) (hg : MwordMatch b g) :
    MwordMatch b fun y => f y * g y := by
  obtain ⟨_, h1, h2⟩ := hf
  obtain ⟨_, h3, h4⟩ := hg
  exact ⟨_, h1.mul h3, h2.mul h4⟩

theorem mwordMatch_const (b a : ℝ) : MwordMatch b fun _ => a :=
  ⟨a, mwordReg_const _ a, mwordReg_const _ a⟩

theorem mwordMatch_sum {β : Type*} (L : List β) {F : β → ℝ → ℝ}
    (h : ∀ q ∈ L, MwordMatch b (F q)) : MwordMatch b fun y => (L.map fun q => F q y).sum := by
  induction L with
  | nil => simpa using mwordMatch_const b 0
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h q List.mem_cons_self).add (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem mword_tendsto_left (b : ℝ) : Tendsto (fun ε => b - ε) (𝓝[>] 0) (𝓝[<] b) :=
  ((continuous_const.sub continuous_id).tendsto' 0 b (sub_zero b)).inf
    (tendsto_principal_principal.2 fun ε h => by simpa using h)

/-- **Continuation of an identity across `b`.** -/
theorem MwordMatch.eq_right (hf : MwordMatch b f) (hg : MwordMatch b g)
    (hf' : ∀ y ∈ Ioo b B, HasDerivAt f (d y) y) (hg' : ∀ y ∈ Ioo b B, HasDerivAt g (d y) y)
    (hl : ∀ᶠ y in 𝓝[<] b, f y = g y) {y : ℝ} (hy : y ∈ Ioo b B) : f y = g y := by
  obtain ⟨A, h1, h2⟩ := hf
  obtain ⟨A', h3, h4⟩ := hg
  have hA : A' = A := h4.unique_zero (h2.congr ((mword_tendsto_left b).eventually hl))
  have hm {t : ℝ} (ht : t ∈ Ioo 0 (B - b)) : b + t ∈ Ioo b B :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h5 := mword_eq_of_deriv (B := B - b) (d := fun t => d (b + t))
    (fun t ht => (hf' _ (hm ht)).comp_const_add b t)
    (fun t ht => (hg' _ (hm ht)).comp_const_add b t) h1 (hA ▸ h3)
    (show y - b ∈ Ioo 0 (B - b) from ⟨sub_pos.2 hy.1, by linarith [hy.2]⟩)
  simpa using h5

/-- Words in positive letters depend continuously on the letters, with a power rate. -/
theorem mwordInf_reg {e : ℕ → ℝ → ℝ} {k : ℕ → ℝ} {w : List ℕ} (h0 : ∀ y, e 0 y = 0)
    (hk0 : k 0 = 0) (hk : ∀ i ∈ w, i ≠ 0 → 0 < k i)
    (h : ∀ i ∈ w, i ≠ 0 → ∃ C, ∀ᶠ y in 𝓝[>] 0, |e i y - k i| ≤ C * y) :
    MwordReg (𝓝[>] 0) (fun y => mwordInf (w.map (e · y))) (mwordInf (w.map k)) := by
  let b : ℕ → Bool := fun i => decide (i ≠ 0)
  have hs : ∃ m M N, MwordSplit e k b m M N w := by
    refine MwordSplit.of_forall fun i hi => ?_
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨1, 1, 1, by norm_num, le_rfl, le_rfl, le_rfl, by simp [b], by simp [hk0],
        by simp [hk0], ?_⟩
      filter_upwards [mword_eventually_unit] with y hy
      simp [h0, hk0, hy.1.le]
    · obtain ⟨C, hC⟩ := h i hi hi0
      exact MwordSplit.of_lead (n := 0) (C := C) (hk i hi hi0) (by simpa using hC)
        (by simp [b, hi0]) (by simp)
  obtain ⟨m, M, N, hs⟩ := hs
  have hz {v : List ℕ} (hv : ∀ i ∈ v, b i = false) (y : ℝ) :
      mwordInf (v.map (e · y)) = if v = [] then 1 else 0 := by
    split_ifs with hn
    · simp [hn]
    · refine mwordInf_zeros (fun r hr => ?_) (by simpa using hn)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      have : i = 0 := by simpa [b] using hv i hi
      rw [this, h0]
  have ht (y : ℝ) (v : List ℕ) : MwordSplit.tail e b y v = if v = [] then 1 else 0 := by
    rw [MwordSplit.tail]
    split_ifs with h1 h2 h2
    · rw [hz h1, ite_eq_left h2]
    · rw [hz h1, ite_eq_right h2]
    · simp [h2] at h1
    · rfl
  have hc (F : List ℕ → ℝ) (v : List ℕ) :
      mwordConv F (fun v => if v = [] then 1 else 0) v = F v := by
    induction v generalizing F with
    | nil => simp [mwordConv]
    | cons a v ih => simp [mwordConv, ih]
  have h1 := hs.inf_small (w := w) (fun v _ hb => by simpa only [hz hb] using mwordSlow_const _)
    fun i hi => hi
  simp only [funext (ht _), hc] at h1
  exact (mwordReg_const _ _).of_small h1

end Match

/-- Words `G` in the current variable behind a root `b` of a kernel, for the table `T`. -/
structure MwordCross (T : MwordTable) (b B : ℝ) (c c' K : ℕ → ℝ → ℝ) (G : List ℕ → ℝ → ℝ) :
    Prop where
  /-- Letter `0` is the zero letter. -/
  zero : ∀ y, c 0 y = 0
  /-- Its derivative is `0`. -/
  zero' : ∀ y, c' 0 y = 0
  /-- The other letters are positive, also at `b`. -/
  pos : ∀ i, 0 < i → i < T.lead.length → ∀ y ∈ Ico b B, 0 < c i y
  /-- Derivatives of the letters, also at `b`. -/
  deriv : ∀ i, 0 < i → i < T.lead.length → ∀ y ∈ Ico b B, HasDerivAt (c i) (c' i y) y
  /-- The derivatives are continuous. -/
  cont : ∀ i, 0 < i → i < T.lead.length → ContinuousOn (c' i) (Ioo b B)
  /-- The kernels are continuous behind the root. -/
  ker : ∀ k, ContinuousOn (K k) (Ioo b B)
  /-- Logarithmic derivatives of differences. -/
  gap : ∀ p ∈ T.gaps, ∀ y ∈ Ioo b B,
    (p.2.2.map fun k => (k.2 : ℝ) * K k.1 y).sum * (c p.1 y - c p.2.1 y) =
      c' p.1 y - c' p.2.1 y
  /-- The empty word. -/
  nil : ∀ y, G [] y = 1
  /-- Derivative rule. -/
  word : ∀ k w, ∀ y ∈ Ioo b B, HasDerivAt (G (k :: w)) (K k y * G w y) y
  /-- The words match at `b`. -/
  glue : ∀ w, MwordMatch b (G w)

namespace MwordCross

variable {T : MwordTable} {b B B₀ s : ℝ} {c c' K K₀ : ℕ → ℝ → ℝ} {G : List ℕ → ℝ → ℝ} {Λ : ℕ → ℝ}
  {y : ℝ}

theorem sum_hasDerivAt (h : MwordCross T b B c c' K G) (hy : y ∈ Ioo b B) (a : ℕ)
    (L : List (List ℕ)) : HasDerivAt (fun t => (L.map fun w => G (a :: w) t).sum)
      (K a y * (L.map fun w => G w y).sum) y := by
  induction L with
  | nil => simpa using hasDerivAt_const y (0 : ℝ)
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((h.word a w y hy).add ih).congr_deriv (by ring)

/-- Shuffle products behind the root. -/
theorem mul_eq (h : MwordCross T b B c c' K G) (hl : ∀ᶠ y in 𝓝[<] b, Mult (G · y)) :
    ∀ u v, ∀ y ∈ Ioo b B, G u y * G v y = ((shuffle u v).map (G · y)).sum
  | [], v, y, _ => by simp [h.nil]
  | a :: u, [], y, _ => by simp [h.nil]
  | a :: u, k :: v, y, hy => by
    refine MwordMatch.eq_right (b := b) (B := B) (f := fun y => G (a :: u) y * G (k :: v) y)
      (g := fun y => ((shuffle (a :: u) (k :: v)).map (G · y)).sum)
      (d := fun y => K a y * G u y * G (k :: v) y + G (a :: u) y * (K k y * G v y))
      ((h.glue _).mul (h.glue _)) (mwordMatch_sum _ fun w _ => h.glue w)
      (fun y hy => (h.word a u y hy).mul (h.word k v y hy)) (fun y hy => ?_)
      (hl.mono fun y hy => hy.mul _ _) hy
    have h1 := h.sum_hasDerivAt hy a (shuffle u (k :: v))
    have h2 := h.sum_hasDerivAt hy k (shuffle (a :: u) v)
    rw [← mul_eq h hl u (k :: v) y hy] at h1
    rw [← mul_eq h hl (a :: u) v y hy] at h2
    refine ((h1.add h2).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp only [shuffle_cons_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, Pi.add_apply]
termination_by u v => u.length + v.length

theorem value_match (h : MwordCross T b B c c' K G) (S : MwordSum) :
    MwordMatch b fun y => S.value s Λ (G · y) :=
  mwordMatch_sum S (F := fun p y => poly s p.2 * keyValue Λ (G · y) p.1) fun _ _ =>
    (mwordMatch_const _ _).mul ((h.glue _).mul (mwordMatch_const _ _))

theorem value_hasDerivAt (h : MwordCross T b B c c' K G) (hy : y ∈ Ioo b B) (S : MwordSum) :
    HasDerivAt (fun y => S.value s Λ (G · y))
      (S.value s Λ fun | [] => 0 | k :: w => K k y * G w y) y := by
  induction S with
  | nil => simpa using hasDerivAt_const y (0 : ℝ)
  | cons p S ih =>
    simp only [value_cons, keyValue]
    refine HasDerivAt.add (((?_ : HasDerivAt _ _ y).mul_const _).const_mul _) ih
    cases p.1.headD [] with
    | nil => exact (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq (.of_forall h.nil)
    | cons k w => exact h.word k w y hy

/-- Derivative of the deletions. -/
theorem deletions_value (Y : List ℕ → ℝ) (F : List ℕ → MwordSum) (w : List ℕ) :
    (deletions T F none [] w).value s Λ (fun | [] => 0 | k :: w => K k y * Y w) =
      mwordVar (fun i j => gapValue T K i j y) 0 (fun u => (F u).value s Λ Y) w := by
  set D : List ℕ → ℝ := fun | [] => 0 | k :: w => K k y * Y w with hD
  have push (k : ℕ) (m : ℤ) (S : MwordSum) :
      (S.push k m).value s Λ D = m * K k y * S.value s Λ Y := by
    induction S with
    | nil => simp [MwordSum.push]
    | cons p S ih =>
      simp only [MwordSum.push, List.map_cons, value_cons, poly_map_mul, keyValue,
        List.headD_cons, List.tail_cons] at ih ⊢
      rw [ih, hD]; ring
  have gap (m : ℤ) (S : MwordSum) (L : List (ℕ × ℤ)) : (gapTerms m S L).value s Λ D =
      m * (L.map fun k => (k.2 : ℝ) * K k.1 y).sum * S.value s Λ Y := by
    induction L with
    | nil => simp [gapTerms]
    | cons k L ih =>
      rw [gapTerms, value_append, ih, push, List.map_cons, List.sum_cons]; push_cast; ring
  have some (p : ℕ) (u w : List ℕ) : (deletions T F (some p) u w).value s Λ D =
      mwordGapSum (fun i j => gapValue T K i j y) 0 p
        (fun v => (F (u.reverse ++ v)).value s Λ Y) w := by
    induction w generalizing p u with
    | nil => simp [deletions, mwordGapSum]
    | cons a w ih =>
      simp only [deletions, forceSum_eq, value_append, gap, ih, mwordGapSum, gapValue,
        List.reverse_cons, List.append_assoc, List.singleton_append]
      push_cast; ring
  cases w with
  | nil => simp [deletions, mwordVar]
  | cons a w =>
    simp only [deletions, forceSum_eq, value_append, gap, some, mwordVar, gapValue,
      List.reverse_singleton, List.singleton_append, List.nil_append, List.reverse_nil]
    push_cast; ring

theorem gapValue_mul (h : MwordCross T b B c c' K G) (hy : y ∈ Ioo b B) {i j : ℕ}
    (hij : i = j ∨ (findGap i j T.gaps).isSome = true) :
    gapValue T K i j y * (c i y - c j y) = c' i y - c' j y := by
  by_cases e : i = j
  · subst e; simp
  have hs := hij.resolve_left e
  rw [gapValue, MwordTable.gap, Bool.eq_false_iff.2 (mt Nat.eq_of_beq_eq_true e), Bool.cond_false]
  have hg := h.gap
  generalize T.gaps = L at hs hg
  induction L with
  | nil => simp [findGap] at hs
  | cons p L ih =>
    rw [findGap] at hs ⊢
    cases hp : (Nat.beq p.1 i && Nat.beq p.2.1 j) || (Nat.beq p.1 j && Nat.beq p.2.1 i) with
    | false =>
      rw [hp] at hs
      exact ih hs fun q hq => hg q (List.mem_cons_of_mem _ hq)
    | true =>
      have h1 := hg p List.mem_cons_self y hy
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hp
      rw [Bool.cond_true, Option.getD_some]
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

theorem gapValue_continuousOn (h : MwordCross T b B c c' K G) (i j : ℕ) :
    ContinuousOn (gapValue T K i j) (Ioo b B) :=
  continuousOn_list_sum _ fun k _ => continuousOn_const.mul (h.ker k.1)

theorem mwordInf_match (h : MwordCross T b B c c' K G) (hb : b < B) {w : List ℕ}
    (hw : ∀ i ∈ w, i < T.lead.length) : MwordMatch b fun y => mwordInf (w.map (c · y)) := by
  have key (σ : ℝ) (hσ : |σ| = 1) :
      MwordReg (𝓝[>] 0) (fun ε => mwordInf (w.map (c · (b + σ * ε)))) (mwordInf (w.map (c · b))) := by
    have hb' : b ∈ Ico b B := ⟨le_rfl, hb⟩
    refine mwordInf_reg (e := fun i ε => c i (b + σ * ε)) (fun _ => h.zero _) (h.zero b)
      (fun i hi h0 => h.pos i (Nat.pos_of_ne_zero h0) (hw i hi) b hb') fun i hi h0 => ?_
    obtain ⟨C, hC⟩ := (h.deriv i (Nat.pos_of_ne_zero h0) (hw i hi) b hb').isBigO_sub.bound
    have ht : Tendsto (fun ε => b + σ * ε) (𝓝[>] 0) (𝓝 b) :=
      (Continuous.tendsto' (by fun_prop) 0 b (by simp)).mono_left nhdsWithin_le_nhds
    refine ⟨C, ?_⟩
    filter_upwards [ht.eventually hC, self_mem_nhdsWithin] with ε h1 (h2 : 0 < ε)
    simpa [abs_mul, hσ, abs_of_pos h2] using h1
  exact ⟨_, by simpa using key 1 (by simp), by simpa [← sub_eq_add_neg] using key (-1) (by simp)⟩

/-- **Fibration of one word across the root `b`**, for any weight and any position of the root.
The words `G` may already be continued through roots on the left of `b`. -/
theorem fib_eq (h : MwordCross T b B c c' K G) (h₀ : MwordFamily T B₀ s c c' K₀ Λ) (hB₀ : 0 < B₀)
    (hT : T.ok = true) (hG : ∀ᶠ y in 𝓝[<] b, Mult (G · y)) (n : ℕ)
    (hl : ∀ m ≤ n, ∀ w : List ℕ, w.length ≤ m → (∀ i ∈ w, i < T.lead.length) →
      okWord T (w ++ [0]) = true → ∀ᶠ y in 𝓝[<] b,
        mwordInf (w.map (c · y)) = (fib T m w).value s Λ (G · y)) :
    ∀ w : List ℕ, w.length ≤ n → (∀ i ∈ w, i < T.lead.length) → okWord T (w ++ [0]) = true →
      ∀ y ∈ Ioo b B, mwordInf (w.map (c · y)) = (fib T n w).value s Λ (G · y) := by
  have nil (y : ℝ) (hy : y ∈ Ioo b B) :
      mwordInf (([] : List ℕ).map (c · y)) = one.value s Λ (G · y) := by
    rw [one_value s Λ ⟨h.nil y, (h.mul_eq hG · · y hy)⟩]; simp
  induction n with
  | zero =>
    intro w hw _ _ y hy
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]
    exact nil y hy
  | succ n ih =>
    intro w hw hi hok y hy
    cases w with
    | nil => exact nil y hy
    | cons a w =>
      set v := a :: w with hv
      have hpair := okWord_iff.1 hok
      have hT' := hT
      simp only [ok, Bool.and_eq_true] at hT'
      have hscale (i : ℕ) (hiv : i ∈ v) :
          i = 0 ∨ (0 < i ∧ i < T.lead.length) ∧ (T.leadOf i).1 ∈ T.scales := by
        rcases i with - | i
        · exact Or.inl rfl
        · have h2 := hi _ hiv
          refine Or.inr ⟨⟨i.succ_pos, h2⟩, ?_⟩
          have h3 : T.leadOf (i + 1) = T.lead.tail[i]'(by simp; omega) := by
            simp [leadOf, List.getElem?_eq_getElem h2]
          simpa using List.all_eq_true.1 hT'.1.1.2 _ (h3 ▸ List.getElem_mem _)
      have hlim {Y : List ℕ → ℝ} (hY : Mult Y) :=
        h₀.limit_reg hB₀ hT hY (of_decide_eq_true hT'.1.2) hscale
      set A := (limit T T.scales v).value s Λ fun w => if w = [] then 1 else 0
      have hd (i : ℕ) (hiv : i ∈ 0 :: v) (y : ℝ) (hy : y ∈ Ioo b B) :
          HasDerivAt (c i) (c' i y) y := by
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [h.zero', show c 0 = fun _ => 0 from funext h.zero]
          exact hasDerivAt_const y 0
        · exact h.deriv i h0 (hi i ((List.mem_cons.1 hiv).resolve_left h0.ne')) y ⟨hy.1.le, hy.2⟩
      refine MwordMatch.eq_right (B := B) (h.mwordInf_match (hy.1.trans hy.2) hi)
        (h.value_match _) (d := fun y => mwordVar (fun i j => gapValue T K i j y) 0
          (fun u => mwordInf (u.map (c · y))) v) (fun y hy => ?_) (fun y hy => ?_)
        (hl _ le_rfl v hw hi hok) hy
      · refine mwordInf_hasDerivAt (g := gapValue T K) isOpen_Ioo (fun y _ => h.zero y)
          (fun i hiv h0 y hy => h.pos i (Nat.pos_of_ne_zero h0) (hi i hiv) y ⟨hy.1.le, hy.2⟩)
          hd (fun i hiv => ?_) (fun i _ j _ => h.gapValue_continuousOn i j) gapValue_symm
          (gapValue_self 0) (fun y hy => (hpair.imp fun hij => h.gapValue_mul hy hij).isChain) hy
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [show c' 0 = fun _ => 0 from funext h.zero']
          exact continuousOn_const
        · exact h.cont i h0 (hi i ((List.mem_cons.1 hiv).resolve_left h0.ne'))
      · have h1 := ((h.value_hasDerivAt (s := s) (Λ := Λ) hy (deletions T (fib T n) none [] v)).const_add A)
        rw [deletions_value] at h1
        refine (h1.congr_deriv (mwordVar_congr _ 0 fun u hu hlen => (ih
          (fun m hm => hl m (hm.trans n.le_succ)) u (by omega) (fun i hiu => hi i (hu.subset hiu))
          (okWord_iff.2 (hpair.sublist (hu.append_right [0]))) y hy).symm)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
        rw [fib, collect_value, value_append]
        exact congrArg (· + _) ((hlim ⟨h.nil t, (h.mul_eq hG · · t ht)⟩).unique_zero (hlim mword_mult_zero))

end MwordCross

/-- **The words `mwordGlue b mword` satisfy the hypotheses.** On the left is the known expansion. -/
theorem mwordCross_glue {T : MwordTable} {b B s : ℝ} {c c' : ℕ → ℝ → ℝ} {R Λ : ℕ → ℝ} (hb : 0 < b)
    (hR0 : R 0 = 0) (hR : ∀ k, 0 < k → 0 < R k ∨ R k = -b) (hT : T.ok = true)
    (h₀ : MwordFamily T b s c c' (fun k y => (y + R k)⁻¹) Λ)
    (hpos : ∀ i, 0 < i → i < T.lead.length → ∀ y ∈ Ico b B, 0 < c i y)
    (hd : ∀ i, 0 < i → i < T.lead.length → ∀ y ∈ Ico b B, HasDerivAt (c i) (c' i y) y)
    (hc : ∀ i, 0 < i → i < T.lead.length → ContinuousOn (c' i) (Ioo b B))
    (hg : ∀ p ∈ T.gaps, ∀ y ∈ Ioo b B, (p.2.2.map fun k => (k.2 : ℝ) * (y + R k.1)⁻¹).sum *
      (c p.1 y - c p.2.1 y) = c' p.1 y - c' p.2.1 y) :
    let G : List ℕ → ℝ → ℝ := fun w => mwordGlue b mword (w.map R)
    ∀ y ∈ Ioo b B, Mult (G · y) ∧ ∀ w : List ℕ, (∀ i ∈ w, i < T.lead.length) →
      okWord T (w ++ [0]) = true →
        mwordInf (w.map (c · y)) = (fib T w.length w).value s Λ (G · y) := by
  intro G y hy
  have hP (w : List ℕ) : ∀ r ∈ w.map R, (0 ≤ r ∨ r ≤ -b) ∧ 0 ≤ r + b := fun r hr => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
    rcases k.eq_zero_or_pos with rfl | h
    · simp [hR0, hb.le]
    · rcases hR k h with h | h
      · exact ⟨Or.inl h.le, by linarith⟩
      · simp [h]
  have hK (w : List ℕ) (y : ℝ) : mwordK (fun k y => (y + R k)⁻¹) 0 w y = mword (w.map R) y := by
    refine mwordK_eq_mword (fun k _ => ⟨fun h => h ▸ hR0, fun h => ?_⟩) (fun _ _ _ => rfl) y
    by_contra h0
    rcases hR k (Nat.pos_of_ne_zero h0) with h1 | h1 <;> linarith
  have h : MwordCross T b B c c' (fun k y => (y + R k)⁻¹) G :=
    { zero := h₀.zero, zero' := h₀.zero', pos := hpos, deriv := hd, cont := hc, gap := hg
      nil := (mwordCont_mword.glue hb).nil
      ker := fun k => ContinuousOn.inv₀ (by fun_prop) fun y hy => by
        have := (hP [k] (R k) (by simp)).2
        linarith [hy.1]
      word := fun k w y hy => (mwordCont_mword.glue hb).deriv _ _ (hP (k :: w)) y
        (hb.trans hy.1) (by simpa using hy.1.ne')
      glue := fun w => mwordCont_mword.glue_match hb (hP w) }
  have hl : ∀ᶠ y in 𝓝[<] b, y ∈ Ioo 0 b := Ioo_mem_nhdsLT hb
  have hG {y : ℝ} (hy : y ∈ Ioo 0 b) : (G · y) = fun w => mwordK (fun k y => (y + R k)⁻¹) 0 w y :=
    funext fun w => by rw [hK]; exact ite_eq_left hy.2
  have hm : ∀ᶠ y in 𝓝[<] b, Mult (G · y) :=
    hl.mono fun y hy => by rw [hG hy]; exact mwordK_mult h₀.good hy
  exact ⟨⟨h.nil y, (h.mul_eq hm · · y hy)⟩, fun w hw hok => h.fib_eq h₀ hb hT hm _ (fun m _ w h1 h2 h3 =>
    hl.mono fun y hy => by rw [hG hy]; exact h₀.fib_eq hb hT m w h1 h2 h3 y hy) w le_rfl hw hok y hy⟩

end QED.Polylog
