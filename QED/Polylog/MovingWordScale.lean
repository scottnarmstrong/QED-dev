/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordLimit
public import QED.Polylog.MovingWordValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Regularized limits over several scales

Multiplying all letters by a power of the parameter changes the value at infinity by powers of
the logarithm only, so it does not change the regularized limit. Together with one step of scale
splitting this gives the limit of a word by induction over the scales. The result is the sum
computed by `MwordTable.limit`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Polynomial
open QED.Polylog.HPL QED.ThreeLoopE

namespace QED.Polylog

section Scale

variable {ι : Type*} [DecidableEq ι]

/-- The derivative of a word when all letters are scaled. -/
noncomputable def mwordScaleVar (o : ι) (F : List ι → ℝ) : List ι → ℝ :=
  mwordVar (fun i j => if i = o ∧ j = o then 0 else 1) o F

/-- Scaling all letters. -/
theorem mwordInf_exp {o : ι} {r : ι → ℝ} (h0 : r o = 0) (n : ℕ) : ∀ w : List ι, w.length < n →
    (∀ i ∈ w, i ≠ o → 0 < r i) → ∀ t, mwordInf (w.map fun i => exp t * r i) =
      ∑ j ∈ Finset.range n, t ^ j / (j.factorial : ℝ) *
        ((mwordScaleVar o)^[j] fun u => mwordInf (u.map r)) w := by
  induction n with
  | zero => intro w hw; omega
  | succ n ih =>
    intro w hw hr t
    set V := mwordScaleVar o
    set F : List ι → ℝ := fun u => mwordInf (u.map r) with hF
    have h1 (t : ℝ) : HasDerivAt (fun t => mwordInf (w.map fun i => exp t * r i))
        (V (fun u => mwordInf (u.map fun i => exp t * r i)) w) t := by
      refine mwordInf_hasDerivAt (o := o) (U := univ) (c := fun i t => exp t * r i)
        (c' := fun i t => exp t * r i)
        (g := fun i j _ => if i = o ∧ j = o then 0 else 1) isOpen_univ
        (fun y _ => by simp [h0]) (fun i hi hio y _ => mul_pos (exp_pos y) (hr i hi hio))
        (fun i _ y _ => (hasDerivAt_exp y).mul_const _)
        (fun i _ => (continuous_exp.mul continuous_const).continuousOn)
        (fun i _ j _ => continuousOn_const) (fun i j _ => by simp only [and_comm])
        (fun _ => by simp) (fun y _ => ?_) (mem_univ t)
      refine (List.pairwise_of_forall fun i j => ?_).isChain
      by_cases h : i = o ∧ j = o
      · simp [h.1, h.2]
      · simp [h]
    have h2 (t : ℝ) : HasDerivAt (fun t => ∑ j ∈ Finset.range (n + 1),
        t ^ j / (j.factorial : ℝ) * (V^[j] F) w)
        (V (fun u => mwordInf (u.map fun i => exp t * r i)) w) t := by
      have e : V (fun u => mwordInf (u.map fun i => exp t * r i)) w =
          ∑ j ∈ Finset.range n, t ^ j / (j.factorial : ℝ) * (V^[j + 1] F) w := by
        simp only [Function.iterate_succ', Function.comp, V, mwordScaleVar, ← mwordVar_mul,
          ← mwordVar_sum]
        exact mwordVar_congr _ o fun u hu hl =>
          ih u (by omega) (fun i hi => hr i (hu.subset hi)) t
      rw [e]
      simp only [Finset.sum_range_succ', pow_zero]
      refine (HasDerivAt.fun_sum fun j _ => ?_).add_const _
      refine (((hasDerivAt_pow (j + 1) t).div_const _).mul_const _).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have h3 := is_const_of_deriv_eq_zero (fun t => ((h1 t).sub (h2 t)).differentiableAt)
      (fun t => ((h1 t).sub (h2 t)).deriv.trans (sub_self _)) t 0
    simp only [Pi.sub_apply, exp_zero, one_mul, Finset.sum_range_succ', pow_zero] at h3
    rw [Finset.sum_eq_zero (s := Finset.range n) (f := fun j => (0 : ℝ) ^ (j + 1) / _ * _)
      (fun j _ => by simp)] at h3
    simp only [hF, Function.iterate_zero, id, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      zero_add, sub_self] at h3
    rw [Finset.sum_range_succ']
    simp only [hF, Function.iterate_zero, id, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      pow_zero]
    linarith

omit [DecidableEq ι] in
theorem mwordVar_reg {l : Filter ℝ} (g : ι → ι → ℝ) (o : ι) {F : ℝ → List ι → ℝ} {w : List ι}
    (h : ∀ u, u.Sublist w → ∃ a, MwordReg l (fun y => F y u) a) :
    ∃ a, MwordReg l (fun y => mwordVar g o (F y) w) a := by
  have gap (p : ι) (F : ℝ → List ι → ℝ) (w : List ι)
      (h : ∀ u, u.Sublist w → ∃ a, MwordReg l (fun y => F y u) a) :
      ∃ a, MwordReg l (fun y => mwordGapSum g o p (F y) w) a := by
    induction w generalizing p F with
    | nil => exact ⟨0, mwordReg_const l 0⟩
    | cons a w ih =>
      obtain ⟨x, hx⟩ := h w (List.sublist_cons_self a w)
      obtain ⟨z, hz⟩ := ih a (fun y u => F y (a :: u)) fun u hu => h _ (hu.cons_cons a)
      exact ⟨_, (hx.const_mul _).add hz⟩
  cases w with
  | nil => exact ⟨0, mwordReg_const l 0⟩
  | cons a w =>
    obtain ⟨x, hx⟩ := h w (List.sublist_cons_self a w)
    obtain ⟨z, hz⟩ := gap a (fun y u => F y (a :: u)) w fun u hu => h _ (hu.cons_cons a)
    exact ⟨_, (hx.const_mul _).add hz⟩

/-- A power of the parameter as a common factor of the letters does not change the limit. -/
theorem mwordReg_scale {o : ι} {r : ι → ℝ → ℝ} {w : List ι} {A : List ι → ℝ}
    (h0 : ∀ y, r o y = 0) (hr : ∀ᶠ y in 𝓝[>] 0, ∀ i ∈ w, i ≠ o → 0 < r i y)
    (h : ∀ u, u.Sublist w → MwordReg (𝓝[>] 0) (fun y => mwordInf (u.map (r · y))) (A u))
    (p : ℤ) : MwordReg (𝓝[>] 0) (fun y => mwordInf (w.map fun i => y ^ p * r i y)) (A w) := by
  have hV (j : ℕ) (u : List ι) (hu : u.Sublist w) : ∃ a, MwordReg (𝓝[>] 0)
      (fun y => ((mwordScaleVar o)^[j] fun u => mwordInf (u.map (r · y))) u) a := by
    induction j generalizing u with
    | zero => exact ⟨_, h u hu⟩
    | succ j ih =>
      simp only [Function.iterate_succ', Function.comp]
      exact mwordVar_reg _ o fun v hv => ih v (hv.trans hu)
  choose a ha using fun j => hV j w (List.Sublist.refl w)
  have h1 := mwordReg_sum (l := 𝓝[>] (0 : ℝ)) (List.range w.length)
    (F := fun j y => ((j + 1).factorial : ℝ)⁻¹ * (p : ℝ) ^ (j + 1) * (log y ^ (j + 1) *
      ((mwordScaleVar o)^[j + 1] fun u => mwordInf (u.map (r · y))) w))
    (A := fun _ => 0) fun j _ => by
      simpa using (((mwordReg_log (𝓝[>] (0 : ℝ))).pow (j + 1)).mul (ha (j + 1))).const_mul
        (((j + 1).factorial : ℝ)⁻¹ * (p : ℝ) ^ (j + 1))
  have h2 := h1.add (h w (List.Sublist.refl w))
  simp only [List.map_const', List.sum_replicate, smul_zero, zero_add] at h2
  refine h2.congr ?_
  filter_upwards [hr, self_mem_nhdsWithin] with y hy (hy0 : 0 < y)
  have e : y ^ p = exp (log y * p) := by rw [← rpow_def_of_pos hy0, rpow_intCast]
  rw [e, mwordInf_exp (r := fun i => r i y) (h0 y) (w.length + 1) w (by omega) hy,
    Finset.sum_range_succ',
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  · simp

end Scale

namespace MwordSplit

variable {ι : Type*} {d : ι → ℝ → ℝ} {k : ι → ℝ} {b : ι → Bool} {S : List ι}

theorem mono {m M m' M' : ℝ} {N N' : ℕ} (h : MwordSplit d k b m M N S) (h0 : 0 < m')
    (hm : m' ≤ m) (hM : M ≤ M') (hN : N ≤ N') : MwordSplit d k b m' M' N' S where
  m_pos := h0
  m_le := hm.trans h.m_le
  M_le := h.M_le.trans hM
  N_pos := h.N_pos.trans hN
  big i hi hb := hm.trans (h.big i hi hb)
  small := h.small
  k_le i hi := (h.k_le i hi).trans hM
  ev := by
    filter_upwards [h.ev, mword_eventually_unit] with y h1 hy i hi
    obtain ⟨h2, h3, h4⟩ := h1 i hi
    refine ⟨h2.imp_right fun h5 => le_trans ?_ h5, h3.trans hM,
      h4.trans (mul_le_mul_of_nonneg_right hM hy.1.le)⟩
    exact mul_le_mul hm (pow_le_pow_of_le_one hy.1.le hy.2.le hN) (pow_pos hy.1 _).le h.m_pos.le

/-- A finite family splits if each letter does. -/
theorem of_forall (h : ∀ i ∈ S, ∃ m M N, MwordSplit d k b m M N [i]) :
    ∃ m M N, MwordSplit d k b m M N S := by
  induction S with
  | nil => exact ⟨1, 1, 1, by constructor <;> simp⟩
  | cons i S ih =>
    obtain ⟨m, M, N, h1⟩ := h i List.mem_cons_self
    obtain ⟨m', M', N', h2⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have h0 := lt_min h1.m_pos h2.m_pos
    have h1 := h1.mono h0 (min_le_left _ _) (le_max_left M M') (le_max_left N N')
    have h2 := h2.mono h0 (min_le_right _ _) (le_max_right M M') (le_max_right N N')
    refine ⟨_, _, _, h1.m_pos, h1.m_le, h1.M_le, h1.N_pos, ?_, ?_, ?_, ?_⟩
    · exact List.forall_mem_cons.2 ⟨h1.big i List.mem_cons_self, h2.big⟩
    · exact List.forall_mem_cons.2 ⟨h1.small i List.mem_cons_self, h2.small⟩
    · exact List.forall_mem_cons.2 ⟨h1.k_le i List.mem_cons_self, h2.k_le⟩
    · filter_upwards [h1.ev, h2.ev] with y h3 h4
      exact List.forall_mem_cons.2 ⟨h3 i List.mem_cons_self, h4⟩

/-- A letter `y ^ n * (ℓ + O(y))` splits. -/
theorem of_lead {i : ι} {n : ℕ} {ℓ C : ℝ} (hℓ : 0 < ℓ)
    (h : ∀ᶠ y in 𝓝[>] 0, |d i y - y ^ n * ℓ| ≤ C * y ^ (n + 1))
    (hb : b i = decide (n = 0)) (hk : k i = if n = 0 then ℓ else 0) :
    ∃ m M N, MwordSplit d k b m M N [i] := by
  refine ⟨min 1 (ℓ / 2), ℓ + |C| + 1, n + 1, lt_min one_pos (half_pos hℓ), min_le_left _ _,
    by linarith [abs_nonneg C], by omega, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton, forall_eq, hb, hk, decide_eq_true_eq]
    intro hn
    rw [ite_eq_left hn]
    exact (min_le_right _ _).trans (half_le_self hℓ.le)
  · simp only [List.mem_singleton, forall_eq, hb, hk, decide_eq_false_iff_not]
    exact fun hn => ite_eq_right hn
  · simp only [List.mem_singleton, forall_eq, hk]
    split_ifs <;> linarith [abs_nonneg C]
  · filter_upwards [h, mword_eventually_unit,
      Ioo_mem_nhdsGT (show 0 < ℓ / 2 / (|C| + 1) by positivity)] with y h1 hy hy'
    simp only [List.mem_singleton, forall_eq]
    have hC := abs_nonneg C
    have h2 : y * (|C| + 1) < ℓ / 2 := (lt_div_iff₀ (by positivity)).1 hy'.2
    have hp := pow_pos hy.1 n
    have hp1 : y ^ n ≤ 1 := pow_le_one₀ hy.1.le hy.2.le
    have h3 : |d i y - y ^ n * ℓ| ≤ |C| * y * y ^ n := h1.trans (by
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (mul_pos hp hy.1).le])
    have h4 := abs_le.1 h3
    have h5 : |C| * y * y ^ n ≤ |C| * y := 
      mul_le_of_le_one_right (mul_nonneg hC hy.1.le) hp1
    have h6 : |C| * y ≤ |C| := mul_le_of_le_one_right hC hy.2.le
    have h7 : y ^ n * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ.le hp1
    have h8 : y ^ n * (ℓ / 2) ≤ d i y := by
      nlinarith [mul_le_mul_of_nonneg_right h2.le hp.le, mul_pos hy.1 hp]
    refine ⟨Or.inr (le_trans ?_ h8), by linarith, ?_⟩
    · rw [pow_succ, mul_comm (y ^ n) (ℓ / 2)]
      exact mul_le_mul (min_le_right _ _) (mul_le_of_le_one_right hp.le hy.2.le)
        (mul_pos hp hy.1).le (half_pos hℓ).le
    · by_cases hn : n = 0
      · subst hn
        simp only [hk, ite_eq_left, pow_zero, one_mul, mul_one] at h3 ⊢
        exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) hy.1.le)
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have h9 : y ^ n.succ ≤ y := by
          simpa using pow_le_pow_of_le_one hy.1.le hy.2.le (show 1 ≤ n + 1 by omega)
        rw [hk, ite_eq_right hn, sub_zero, abs_of_nonneg (le_trans (by positivity) h8)]
        linarith [mul_le_mul_of_nonneg_right h9 hℓ.le, hy.1, h4.2]

end MwordSplit

namespace MwordFamily

variable {T : MwordTable} {B s : ℝ} {c c' K : ℕ → ℝ → ℝ} {Λ : ℕ → ℝ} {Y : List ℕ → ℝ}

open MwordTable MwordSum

theorem atom_value (h : MwordFamily T B s c c' K Λ) (hT : T.ok = true) (hY : Mult Y)
    (w : List ℕ) : (T.atom w).value s Λ Y = mwordInf (w.map Λ) := by
  cases w with
  | nil => rw [MwordTable.atom, one_value s Λ hY]; simp
  | cons a w =>
    rw [MwordTable.atom]
    cases hz : (a :: w).all (Nat.beq 0) with
    | true =>
      rw [Bool.cond_true, value_nil, mwordInf_zeros _ (by simp)]
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      rw [← Nat.eq_of_beq_eq_true (List.all_eq_true.1 hz i hi), h.lim_zero]
    | false =>
      rw [Bool.cond_false]
      have hA := h.atom
      simp only [ok, Bool.and_eq_true] at hT
      have hT := List.all_eq_true.1 hT.2
      generalize T.atoms = L at hA hT
      induction L with
      | nil => simp [findAtom, keyValue, hY.one, poly]
      | cons p L ih =>
        rw [findAtom]
        cases hp : Nat.beq (cmpWord p.1 (a :: w)) 0 with
        | false =>
          exact ih (fun q hq => hA q (List.mem_cons_of_mem _ hq))
            (fun q hq => hT q (List.mem_cons_of_mem _ hq))
        | true =>
          rw [Bool.cond_true, ← cmpWord_eq (Nat.eq_of_beq_eq_true hp), hA p List.mem_cons_self]
          refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
          have := List.all_eq_true.1 (hT p List.mem_cons_self) q hq
          obtain ⟨_ | ⟨_ | ⟨_, _⟩, _⟩, _⟩ := q <;> simp_all [keyValue, hY.one]

/-- Limit letter of a letter in the segment of scale `p`. -/
noncomputable def scaleLetter (T : MwordTable) (Λ : ℕ → ℝ) (p : ℤ) (i : ℕ) : ℝ :=
  if i ≠ 0 ∧ (T.leadOf i).1 = p then Λ (T.leadOf i).2 else 0

theorem go_value (h : MwordFamily T B s c c' K Λ) (hT : T.ok = true) (hY : Mult Y) {p : ℤ}
    (next : List ℕ → MwordSum) (u : List ℕ) {w : List ℕ}
    (hw : ∀ i ∈ w, i = 0 ∨ p ≤ (T.leadOf i).1) : (limit.go T p next u w).value s Λ Y =
      mwordConv (fun x => mwordInf (u.reverse.map Λ ++ x.map (scaleLetter T Λ p)))
        (fun v => (next v).value s Λ Y) w := by
  induction w generalizing u with
  | nil => simp [limit.go, mwordConv, mul_value s Λ hY, h.atom_value hT hY]
  | cons i w ih =>
    have hw' := fun j hj => hw j (List.mem_cons_of_mem i hj)
    rw [limit.go, value_append, mul_value s Λ hY, h.atom_value hT hY, mwordConv, List.map_nil,
      List.append_nil]
    congr 1
    have key (j : ℕ) (hj : Λ j = scaleLetter T Λ p i) :
        (limit.go T p next (j :: u) w).value s Λ Y = mwordConv
          (fun x => mwordInf (u.reverse.map Λ ++ (i :: x).map (scaleLetter T Λ p)))
          (fun v => (next v).value s Λ Y) w := by
      rw [ih (j :: u) hw']
      simp [hj]
    by_cases hi : i = 0
    · subst hi
      exact key 0 (by simp [scaleLetter, h.lim_zero])
    · have h1 : Nat.beq i 0 = false := by cases i with | zero => exact absurd rfl hi | succ => rfl
      rw [h1, Bool.cond_false]
      by_cases he : (T.leadOf i).1 = p
      · rw [decide_eq_true he, Bool.cond_true]
        exact key _ (by simp [scaleLetter, hi, he])
      · have hp : p < (T.leadOf i).1 :=
          lt_of_le_of_ne ((hw i List.mem_cons_self).resolve_left hi) (Ne.symm he)
        rw [decide_eq_false he, Bool.cond_false, decide_eq_true hp, Bool.cond_true]
        exact key 0 (by simp [scaleLetter, he, h.lim_zero])

/-- A letter larger than all scales gives the value `0`. -/
theorem limit_vanish (hY : Mult Y) (ps : List ℤ) {w : List ℕ}
    (hw : ∃ i ∈ w, i ≠ 0 ∧ ∀ p ∈ ps, (T.leadOf i).1 < p) :
    (limit T ps w).value s Λ Y = 0 := by
  induction ps generalizing w with
  | nil =>
    obtain ⟨i, hi, -⟩ := hw
    cases w with
    | nil => simp at hi
    | cons a w => simp [limit]
  | cons p ps ih =>
    rw [limit]
    generalize ([] : List ℕ) = u
    induction w generalizing u with
    | nil => simp at hw
    | cons j w ihw =>
      have h0 : (limit T ps (j :: w)).value s Λ Y = 0 := ih (by
        obtain ⟨i, hi, h1, h2⟩ := hw
        exact ⟨i, hi, h1, fun q hq => h2 q (List.mem_cons_of_mem _ hq)⟩)
      rw [limit.go, value_append, mul_value s Λ hY, h0, mul_zero, zero_add]
      obtain ⟨i, hi, h1, h2⟩ := hw
      rcases List.mem_cons.1 hi with rfl | hi
      · have h3 := h2 p List.mem_cons_self
        have h4 : Nat.beq i 0 = false := by cases i with | zero => exact absurd rfl h1 | succ => rfl
        simp [h4, h3.ne, h3.not_gt]
      · have hw' : ∃ i ∈ w, i ≠ 0 ∧ ∀ q ∈ p :: ps, (T.leadOf i).1 < q := ⟨i, hi, h1, h2⟩
        cases Nat.beq j 0 with
        | true => exact ihw hw' _
        | false =>
          cases decide ((T.leadOf j).1 = p) with
          | true => exact ihw hw' _
          | false =>
            cases decide (p < (T.leadOf j).1) with
            | true => exact ihw hw' _
            | false => simp

/-- **Regularized limit of a word at the base point**, over all scales. -/
theorem limit_reg (h : MwordFamily T B s c c' K Λ) (hB : 0 < B) (hT : T.ok = true)
    (hY : Mult Y) {ps : List ℤ} (hps : ps.Pairwise (· < ·)) {w : List ℕ}
    (hw : ∀ i ∈ w, i = 0 ∨ (0 < i ∧ i < T.lead.length) ∧ (T.leadOf i).1 ∈ ps) :
    MwordReg (𝓝[>] 0) (fun y => mwordInf (w.map (c · y))) ((limit T ps w).value s Λ Y) := by
  induction ps generalizing w with
  | nil =>
    cases w with
    | nil => simpa [limit, one_value s Λ hY, mwordInf, mwordAsym] using mwordReg_const _ 1
    | cons a w =>
      simp only [limit, value_nil]
      refine (mwordReg_const _ 0).congr (Eventually.of_forall fun y => ?_)
      refine (mwordInf_zeros (fun r hr => ?_) (by simp)).symm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      rcases hw i hi with rfl | h1
      · exact h.zero y
      · simp at h1
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.pairwise_cons.1 hps
    let d : ℕ → ℝ → ℝ := fun i y => y ^ (-p) * c i y
    let b : ℕ → Bool := fun i => decide (i ≠ 0 ∧ (T.leadOf i).1 = p)
    have hd0 (y : ℝ) : d 0 y = 0 := by simp [d, h.zero]
    have hpos (w : List ℕ) (hw : ∀ i ∈ w, i = 0 ∨ (0 < i ∧ i < T.lead.length) ∧
        (T.leadOf i).1 ∈ p :: ps) (f : ℕ → ℝ → ℝ) (hf : ∀ i, ∀ y > 0, 0 < c i y → 0 < f i y) :
        ∀ᶠ y in 𝓝[>] 0, ∀ i ∈ w, i ≠ 0 → 0 < f i y := by
      filter_upwards [Ioo_mem_nhdsGT hB] with y hy i hi h0
      have h1 := ((hw i hi).resolve_left h0).1
      exact hf i y hy.1 (h.pos i h1.1 h1.2 y hy)
    have step (w : List ℕ) (hw : ∀ i ∈ w, i = 0 ∨ (0 < i ∧ i < T.lead.length) ∧
        (T.leadOf i).1 ∈ p :: ps) : MwordReg (𝓝[>] 0) (fun y => mwordInf (w.map (d · y)))
          ((limit T (p :: ps) w).value s Λ Y) := by
      have hsplit : ∃ m M N, MwordSplit d (scaleLetter T Λ p) b m M N w := by
        refine MwordSplit.of_forall fun i hi => ?_
        rcases hw i hi with rfl | ⟨h1, h2⟩
        · refine ⟨1, 1, 1, by norm_num, le_rfl, le_rfl, le_rfl, by simp [b],
            by simp [scaleLetter], by simp [scaleLetter], ?_⟩
          filter_upwards [mword_eventually_unit] with y hy
          simp [hd0, scaleLetter, hy.1.le]
        · have hle : p ≤ (T.leadOf i).1 := (List.mem_cons.1 h2).elim (fun e => e.ge)
            fun h3 => (hp _ h3).le
          obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
          have he : (T.leadOf i).1 = p + n := by omega
          obtain ⟨C, hC⟩ := h.lead i h1.1 h1.2
          refine MwordSplit.of_lead (n := n) (C := C) (h.lim_pos i h1.1 h1.2) ?_ ?_ ?_
          · filter_upwards [hC, self_mem_nhdsWithin] with y hy (hy0 : 0 < y)
            have hyp := zpow_pos hy0 (-p)
            have e1 : y ^ (-p) * y ^ (T.leadOf i).1 = y ^ n := by
              rw [← zpow_add₀ hy0.ne', he, neg_add_cancel_left, zpow_natCast]
            have e2 : y ^ (-p) * y ^ ((T.leadOf i).1 + 1) = y ^ (n + 1) := by
              rw [zpow_add_one₀ hy0.ne', ← mul_assoc, e1, pow_succ]
            calc
              _ = y ^ (-p) * |c i y - y ^ (T.leadOf i).1 * Λ (T.leadOf i).2| := by
                rw [← e1, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hyp]
              _ ≤ y ^ (-p) * (C * y ^ ((T.leadOf i).1 + 1)) := by gcongr
              _ = _ := by rw [mul_left_comm, e2]
          · simp only [b, he, decide_eq_decide]
            omega
          · rw [scaleLetter]
            exact ite_congr (by simp only [he, eq_iff_iff]; omega) (fun _ => rfl) fun _ => rfl
      obtain ⟨m, M, N, hs⟩ := hsplit
      have hV (v : List ℕ) (hv : ∀ i ∈ v, i ∈ w) (hb : ∀ i ∈ v, b i = false) :
          MwordReg (𝓝[>] 0) (fun y => mwordInf (v.map (d · y))) ((limit T ps v).value s Λ Y) := by
        refine mwordReg_scale (A := fun v => (limit T ps v).value s Λ Y) h.zero
          (hpos v (fun i hi => hw i (hv i hi)) c fun _ _ _ h => h)
          (fun u hu => ih hps fun i hi => ?_) (-p)
        refine (hw i (hv i (hu.subset hi))).imp_right fun h1 => ⟨h1.1, ?_⟩
        refine (List.mem_cons.1 h1.2).resolve_left fun h2 => ?_
        have := hb i (hu.subset hi)
        simp only [b, decide_eq_false_iff_not] at this
        exact this ⟨h1.1.1.ne', h2⟩
      have hconv := mwordConv_reg (l := 𝓝[>] (0 : ℝ)) (w := w)
        (F := fun _ u => mwordInf (u.map (scaleLetter T Λ p)))
        (A := fun u => mwordInf (u.map (scaleLetter T Λ p)))
        (G := MwordSplit.tail d b) (B := fun v => (limit T ps v).value s Λ Y) fun u v huv => by
          refine (mwordReg_const _ _).mul ?_
          have hv : ∀ i ∈ v, i ∈ w := fun i hi => huv ▸ List.mem_append_right _ hi
          by_cases hb : ∀ i ∈ v, b i = false
          · simpa only [MwordSplit.tail, ite_eq_left hb] using hV v hv hb
          · simp only [MwordSplit.tail, ite_eq_right hb]
            push Not at hb
            obtain ⟨i, hi, h1⟩ := hb
            simp only [b, ne_eq, decide_eq_false_iff_not, not_not] at h1
            rw [limit_vanish hY ps ⟨i, hi, h1.1, fun q hq => h1.2 ▸ hp q hq⟩]
            exact mwordReg_const _ 0
      have hval : (limit T (p :: ps) w).value s Λ Y =
          mwordConv (fun u => mwordInf (u.map (scaleLetter T Λ p)))
            (fun v => (limit T ps v).value s Λ Y) w := by
        rw [limit, h.go_value hT hY _ _ fun i hi => (hw i hi).imp_right fun h1 =>
          (List.mem_cons.1 h1.2).elim (fun e => e.ge) fun h3 => (hp _ h3).le]
        simp
      rw [hval]
      exact hconv.of_small (hs.inf_small (fun v hv hb => (hV v hv hb).slow) fun i hi => hi)
    refine (mwordReg_scale (A := fun v => (limit T (p :: ps) v).value s Λ Y) hd0
      (hpos w hw d fun i y hy h1 => mul_pos (zpow_pos hy _) h1)
      (fun u hu => step u fun i hi => hw i (hu.subset hi)) p).congr ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [d]
    rw [← mul_assoc, ← zpow_add₀ hy.ne', add_neg_cancel, zpow_zero, one_mul]

end MwordFamily

end QED.Polylog

end
