/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.CompactCut
public import QED.Algebra.CompactCert.Cut
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The remainder of a certificate for the values of a sector

A certificate which is cut modulo `(d - 4) ^ E` leaves the remainder `(d - 4) ^ E * cutRem`. The
remainder contains the values of the labels of the target and of the columns with an entry that
contains `d - 4`. If these values are `O((d - 4) ^ (-p))`, for `d → 4` and locally uniformly in the
squared mass `t`, then so is `cutRem` (`cutRem_isBigO_sector`).

The bound for a label is a hypothesis, `Prob.PoleAt`. It is needed only for the labels which pass
the finite check `poleCols` or `poleTgt`.
-/

@[expose] public section

open Filter Topology Asymptotics QED.Algebra.CompactCert

namespace QED.DimReg.GaussCert

section General

variable {α : Type*} {L : Filter α} {x y z : α → ℂ}

theorem eval_isBigO_one (hx : x =O[L] fun _ => (1 : ℂ)) (hy : y =O[L] fun _ => (1 : ℂ))
    (hz : z =O[L] fun _ => (1 : ℂ)) (p : Poly3) :
    (fun a => p.eval (x a) (y a) (z a)) =O[L] fun _ => (1 : ℂ) := by
  induction p with
  | nil => exact isBigO_zero _ _
  | cons u p ih =>
    have e : (fun a => Poly3.eval (u :: p) (x a) (y a) (z a)) = fun a =>
        (u.2.2.2 : ℂ) * x a ^ u.1 * y a ^ u.2.1 * z a ^ u.2.2.1 +
          Poly3.eval p (x a) (y a) (z a) := by
      funext a; simp [Poly3.eval]
    rw [e]
    refine IsBigO.add ?_ ih
    simpa using (((isBigO_refl (fun _ => (u.2.2.2 : ℂ)) L).trans
      (isBigO_const_const _ one_ne_zero L)).mul (hx.pow u.1)).mul (hy.pow u.2.1) |>.mul
        (hz.pow u.2.2.1)

theorem isBigO_listSum {β : Type*} {g : α → ℂ} (f : β → α → ℂ) :
    ∀ l : List β, (∀ u ∈ l, f u =O[L] g) → (fun a => (l.map fun u => f u a).sum) =O[L] g
  | [], _ => by simpa using isBigO_zero g L
  | u :: l, h => by
    simpa using (h u List.mem_cons_self).add
      (isBigO_listSum f l fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem top_isBigO_one (hx : x =O[L] fun _ => (1 : ℂ)) (B : Box) (g : ℕ) :
    (fun a => B.top g (x a)) =O[L] fun _ => (1 : ℂ) := by
  unfold Box.top
  refine IsBigO.fun_sum fun i _ => IsBigO.const_mul_left ?_ _
  simpa using hx.pow i

/-- At `y = 0` only the terms without `y` remain. -/
theorem eval_zero (p : Poly3) (x : ℂ) :
    p.eval x 0 1 = Poly3.eval (p.filter fun u => u.2.1 = 0) x 0 1 := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    have e (l : Poly3) : Poly3.eval (u :: l) x 0 1 =
        (u.2.2.2 : ℂ) * x ^ u.1 * 0 ^ u.2.1 * 1 ^ u.2.2.1 + Poly3.eval l x 0 1 := by
      simp [Poly3.eval]
    by_cases h : u.2.1 = 0
    · rw [List.filter_cons_of_pos (by simpa using h), e, e, ih]
    · rw [List.filter_cons_of_neg (by simpa using h), e, ih, zero_pow h, mul_zero, zero_mul,
        zero_add]

/-- A polynomial all of whose terms have degree at least `r` in the second variable, divided by its
value: if `y → 0`, `x → x₀` and the part of degree `r` does not vanish at `x₀`, then
`y ^ r = O(q)`. -/
theorem pow_isBigO_eval {q : Poly3} {r : ℕ} {x₀ : ℂ} (hq : q.low r = [])
    (h0 : (q.high r).eval x₀ 0 1 ≠ 0) (hx : Tendsto x L (𝓝 x₀)) (hy : Tendsto y L (𝓝 0)) :
    (fun a => y a ^ r) =O[L] fun a => q.eval (x a) (y a) 1 := by
  have hc : Continuous fun u : ℂ × ℂ => (q.high r).eval u.1 u.2 1 := by
    induction q.high r with
    | nil => exact continuous_const
    | cons u p ih =>
      have e : (fun a : ℂ × ℂ => Poly3.eval (u :: p) a.1 a.2 1) = fun a =>
          (u.2.2.2 : ℂ) * a.1 ^ u.1 * a.2 ^ u.2.1 * 1 ^ u.2.2.1 + Poly3.eval p a.1 a.2 1 := by
        funext a; simp [Poly3.eval]
      rw [e]
      exact (((continuous_const.mul (continuous_fst.pow _)).mul (continuous_snd.pow _)).mul
        continuous_const).add ih
  have ht : Tendsto (fun a => (q.high r).eval (x a) (y a) 1) L (𝓝 ((q.high r).eval x₀ 0 1)) := by
    have h2 : Tendsto (fun a => (x a, y a)) L (𝓝 (x₀, (0 : ℂ))) := hx.prodMk_nhds hy
    have h4 := (hc.tendsto (x₀, (0 : ℂ))).comp h2
    exact h4
  have h3 : 0 < ‖(q.high r).eval x₀ 0 1‖ := norm_pos_iff.2 h0
  have h1 : (fun _ : α => (1 : ℂ)) =O[L] fun a => (q.high r).eval (x a) (y a) 1 :=
    (isBigO_const_left_iff_pos_le_norm one_ne_zero).2
      ⟨_, half_pos h3, ht.norm.eventually_const_le (half_lt_self h3)⟩
  have e : (fun a => q.eval (x a) (y a) 1) = fun a =>
      y a ^ r * (q.high r).eval (x a) (y a) 1 := by
    funext a
    rw [Poly3.eval_split r, hq]
    simp [Poly3.eval]
  rw [e]
  simpa using (isBigO_refl (fun a => y a ^ r) L).mul h1

end General

/-- The value of the label `κ` is `O((d - 4) ^ (-p))` along the filter `L` of pairs `(d, t)`. -/
def Prob.PoleAt (P : Prob) (L : Filter (ℝ × ℝ)) (p κ : ℕ) : Prop :=
  (fun x : ℝ × ℝ => P.value x.1 x.2 κ) =O[L] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p

variable {P : Prob} {k : ℕ} {L : Filter (ℝ × ℝ)} {p : ℕ}

/-- The bound for the value with the sign, for a packed label of the sector. -/
theorem secVal_isBigO (h9 : (P.sec k).N + (P.sec k).M = 9) {κ : ℕ} (hκ : κ / 16 ^ 9 = k)
    (h : P.PoleAt L p κ) :
    (fun x : ℝ × ℝ => secVal P x.1 x.2 k (idx 9 κ)) =O[L] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p := by
  by_cases hj : ∀ j : Fin 9, (P.sec k).N ≤ j → idx 9 κ j ≤ 0
  · have e : (fun x : ℝ × ℝ => secVal P x.1 x.2 k (idx 9 κ)) = fun x =>
        (-1) ^ (∑ j, idx 9 κ j) * P.value x.1 x.2 κ := funext fun x => secVal_idx h9 hκ hj
    rw [e]
    exact IsBigO.const_mul_left h _
  · have e : (fun x : ℝ × ℝ => secVal P x.1 x.2 k (idx 9 κ)) = fun _ => 0 :=
      funext fun x => by rw [secVal, ite_eq_right hj]
    rw [e]
    exact isBigO_zero _ _

/-- The columns with an entry that contains the second variable have a label with the check `ck`. -/
noncomputable def poleCols (codes : Tree) (ck : ℕ → Bool) (k : ℕ) (cols : Tree) : Bool :=
  cols.all fun w => ((cEnts w).all fun u => decide (affC (codes.get (fun a => a) u.1) 32 = 0)) ||
    ck (relab k (cLab w))

/-- The index vector `n` is that of the packed label `κ`. -/
def isLab (n : List ℤ) (κ : ℕ) : Bool :=
  (List.range 9).all fun j => decide (n.getD j 0 = (dgt κ j : ℤ) - 6)

/-- The labels of the target, packed in the list `ks`, pass the check `ck`. -/
def poleTgt (ck : ℕ → Bool) (k : ℕ) : List (List ℤ × Poly3) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | u :: l, κ :: ks => (isLab u.1 κ && (decide (κ / 16 ^ 9 = k) && ck κ)) && poleTgt ck k l ks

theorem poleTgt_sound {ck : ℕ → Bool} : ∀ {l : List (List ℤ × Poly3)} {ks : List ℕ},
    poleTgt ck k l ks = true → ∀ u ∈ l, ∃ κ, vec 9 u.1 = idx 9 κ ∧ κ / 16 ^ 9 = k ∧ ck κ = true
  | [], _, _, _, hu => absurd hu List.not_mem_nil
  | _ :: _, [], h, _, _ => absurd h Bool.false_ne_true
  | v :: l, κ :: ks, h, u, hu => by
    simp only [poleTgt, Bool.and_eq_true, isLab, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨κ, funext fun j => h1 j j.2, h2, h3⟩
    · exact poleTgt_sound h4 u hu

/-- **The remainder has a pole of order at most `p`**, if the labels which pass `ck` have. -/
theorem cutRem_isBigO_sector (h9 : (P.sec k).N + (P.sec k).M = 9) {ck : ℕ → Bool}
    (hck : ∀ κ, ck κ = true → P.PoleAt L p κ) {Bx : Box} {codes cols : Tree} {q : Poly3}
    {tg : List (List ℤ × Poly3)} {ks : List ℕ} (hc : poleCols codes ck k cols = true)
    (ht : poleTgt ck k tg ks = true)
    (hd : (fun x : ℝ × ℝ => (x.1 : ℂ) - 4) =O[L] fun _ => (1 : ℂ))
    (hT : (fun x : ℝ × ℝ => (x.2 : ℂ)) =O[L] fun _ => (1 : ℂ)) (v : ℕ → ℕ) :
    (fun x : ℝ × ℝ => cutRem Bx 9 codes cols.toList q tg v (secVal P x.1 x.2 k) (x.2 : ℂ)
      ((x.1 : ℂ) - 4) 1) =O[L] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p := by
  unfold cutRem
  have h1 : (fun _ : ℝ × ℝ => (1 : ℂ)) =O[L] fun _ => (1 : ℂ) := isBigO_refl _ _
  refine IsBigO.sub (isBigO_listSum _ _ fun u hu => ?_) (isBigO_listSum _ _ fun w hw => ?_)
  · obtain ⟨κ, e, hκ, h⟩ := poleTgt_sound ht u hu
    rw [e]
    simpa using (eval_isBigO_one hT hd h1 ((q.mul u.2).high Bx.E)).mul
      (secVal_isBigO h9 hκ (hck κ h))
  · have h2 := (Tree.all_iff _ _).1 hc w hw
    simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
    rcases h2 with h2 | h2
    · simp only [Box.rem_eq_zero h2, zero_mul]
      exact isBigO_zero _ _
    · have h3 := secVal_isBigO h9 (relab_sec _ _) (hck _ h2)
      rw [idx_relab] at h3
      have h4 : (fun x : ℝ × ℝ => Bx.rem (codes.get fun a => a) v w (x.2 : ℂ)) =O[L]
          fun _ => (1 : ℂ) := by
        unfold Box.rem
        refine isBigO_listSum _ _ fun u _ => ?_
        refine IsBigO.const_mul_left ?_ _
        exact top_isBigO_one hT _ _
      simpa using h4.mul h3

/-- **The remainder divided by `q`.** Let `q w - S = (d - 4) ^ E * ρ`, where `ρ` has a pole of order
at most `p` and `q` has a zero of order exactly `r` at `d = 4`. If `r + p < E`, then `w - S / q`
tends to zero. -/
theorem tendsto_sub_div {q : Poly3} {r E : ℕ} {T₀ : ℝ} (hq : q.low r = [])
    (h0 : (q.high r).eval (T₀ : ℂ) 0 1 ≠ 0) (hE : r + p < E) {l : Filter ℝ} (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, d ≠ 4) {w S ρ : ℝ × ℝ → ℂ}
    (hρ : ρ =O[l ×ˢ 𝓝 T₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p)
    (h : ∀ᶠ x in l ×ˢ 𝓝 T₀, q.eval (x.2 : ℂ) ((x.1 : ℂ) - 4) 1 * w x - S x =
      ((x.1 : ℂ) - 4) ^ E * ρ x) :
    Tendsto (fun x => w x - S x / q.eval (x.2 : ℂ) ((x.1 : ℂ) - 4) 1) (l ×ˢ 𝓝 T₀) (𝓝 0) := by
  have hT : Tendsto (fun x : ℝ × ℝ => (x.2 : ℂ)) (l ×ˢ 𝓝 T₀) (𝓝 (T₀ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto T₀).comp tendsto_snd
  have hd : Tendsto (fun x : ℝ × ℝ => (x.1 : ℂ) - 4) (l ×ˢ 𝓝 T₀) (𝓝 0) := by
    have h1 := ((Complex.continuous_ofReal.tendsto 4).comp
      ((tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 T₀) l).mono_right hl)).sub_const 4
    simpa using h1
  have h4 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 T₀, (x.1 : ℂ) - 4 ≠ 0 := by
    filter_upwards [tendsto_fst.eventually hi] with x hx h5
    exact hx (by exact_mod_cast sub_eq_zero.1 h5)
  have h1 := pow_isBigO_eval hq h0 hT hd
  have h2 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 T₀, q.eval (x.2 : ℂ) ((x.1 : ℂ) - 4) 1 ≠ 0 := by
    filter_upwards [h1.eq_zero_imp, h4] with x h5 h6 h7
    exact pow_ne_zero r h6 (h5 h7)
  have h3 : (fun x => w x - S x / q.eval (x.2 : ℂ) ((x.1 : ℂ) - 4) 1) =O[l ×ˢ 𝓝 T₀]
      fun x : ℝ × ℝ => (x.1 : ℂ) - 4 := by
    have h5 : (fun x : ℝ × ℝ => (q.eval (x.2 : ℂ) ((x.1 : ℂ) - 4) 1)⁻¹) =O[l ×ˢ 𝓝 T₀]
        fun x => (((x.1 : ℂ) - 4) ^ r)⁻¹ :=
      h1.inv_rev (h4.mono fun x h6 h7 => absurd h7 (pow_ne_zero r h6))
    have h6 := (h5.mul ((isBigO_refl (fun x : ℝ × ℝ => ((x.1 : ℂ) - 4) ^ E) _).mul hρ))
    have h7 : (fun x : ℝ × ℝ => (((x.1 : ℂ) - 4) ^ r)⁻¹ * (((x.1 : ℂ) - 4) ^ E *
        (((x.1 : ℂ) - 4)⁻¹) ^ p)) =ᶠ[l ×ˢ 𝓝 T₀] fun x => ((x.1 : ℂ) - 4) ^ (E - r - p - 1) *
          ((x.1 : ℂ) - 4) := by
      filter_upwards [h4] with x h8
      have e : E = E - r - p - 1 + 1 + r + p := by omega
      conv_lhs => rw [e]
      rw [pow_add, pow_add, inv_pow]
      field_simp
      ring
    have h8 : (fun x : ℝ × ℝ => ((x.1 : ℂ) - 4) ^ (E - r - p - 1) * ((x.1 : ℂ) - 4))
        =O[l ×ˢ 𝓝 T₀] fun x => (x.1 : ℂ) - 4 := by
      simpa using ((hd.isBigO_one ℂ).pow (E - r - p - 1)).mul
        (isBigO_refl (fun x : ℝ × ℝ => (x.1 : ℂ) - 4) _)
    refine ((h6.trans h7.isBigO).trans h8).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [h, h2] with x h9 h10
    rw [← h9]
    field_simp
  exact h3.trans_tendsto hd

end QED.DimReg.GaussCert
