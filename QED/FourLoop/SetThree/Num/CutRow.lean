/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.CompactTarget
public import QED.DimReg.GaussCert.CutPole
public import QED.FourLoop.SetThree.Num.SectorSlope

/-!
# Reductions of single labels, with the order of the remainder

A certificate modulo `(d - 4) ^ E` for the sector `k` gives an identity
`q Σ t_l I(l) - Σ N_m I(m) = (d - 4) ^ E * cutRem`. If the labels in the remainder have poles of
order at most `p` at `d = 4`, and `q` has a zero of order `r`, then the left side `Σ t_l I(l)` is
the combination `Σ (N_m / q) I(m)` up to a term of the order `E - r - p` in `d - 4` (`bigO_cut`), in
the sense of `BigO` and for the real values `labelVal` of packed labels. The exceptional points `T`
are the zeros of the lowest coefficient of `q`. In `bigO_row` the left side is one label; there several
certificates share one matrix (`one`).
-/

@[expose] public section

open Filter Topology Asymptotics
open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-! ### The two sides as combinations of labels -/

/-- The sign `(-1) ^ (sum of the powers)`. -/
def powSign (n : List ℤ) : ℤ := if n.sum % 2 = 0 then 1 else -1

/-- The left side of a certificate as a combination of packed labels of the sector `k`. -/
noncomputable def leftComb (k : ℕ) (tg : List (List ℤ × Poly3)) : Comb :=
  tg.map fun u => (fun d T => powSign u.1 * u.2.eval T (d - 4) 1, packLab k u.1)

/-- The right side of a certificate, divided by `q`, as a combination of the packed labels of the
masters in the sector `k`. The sign `s` belongs to the left side. -/
noncomputable def rightComb (B : Box) (q : Poly3) (s : ℤ) (k : ℕ) (ms : List (List ℤ × ℕ)) : Comb :=
  ms.map fun u => (fun d T => s * powSign u.1 * (B.val u.2 T (d - 4) 1 / q.eval T (d - 4) 1),
    packLab k u.1)

/-- The index vectors have nine components in the range of the packing, and those from the number
`N` on are not positive. -/
def rowRange (N : ℕ) (l : List (List ℤ)) : Bool :=
  l.all fun n => decide (n.length = 9) && (List.range 9).all fun j =>
    decide (-6 ≤ n.getD j 0 ∧ n.getD j 0 ≤ 9 ∧ (N ≤ j → n.getD j 0 ≤ 0))

/-- The target of a certificate with the label of number `j` in the list, with the coefficient 1. The
other labels have the coefficient 0. So certificates for several labels can use the same matrix. -/
def one : List (List ℤ) → ℕ → List (List ℤ × Poly3)
  | [], _ => []
  | n :: l, 0 => (n, [(0, 0, 0, 1)]) :: l.map fun u => (u, [])
  | n :: l, j + 1 => (n, []) :: one l j

theorem map_one (ns : List (List ℤ)) (j : ℕ) : (one ns j).map (·.1) = ns := by
  induction ns generalizing j with
  | nil => rfl
  | cons n l ih => cases j <;> simp [one, ih, Function.comp_def]

theorem length_one (ns : List (List ℤ)) (j : ℕ) : (one ns j).length = ns.length := by
  rw [← List.length_map (f := (·.1)), map_one]

variable {P : Prob} {k : ℕ}

/-- The left side of a certificate for one label. -/
theorem leftComb_one {ns : List (List ℤ)} {j : ℕ} {n : List ℤ} (hn : ns[j]? = some n) (d T : ℝ) :
    (leftComb k (one ns j)).val P d T = powSign n * labelVal P d T (packLab k n) := by
  have h0 (l : List (List ℤ)) :
      (leftComb k (l.map fun u => (u, ([] : Poly3)))).val P d T = 0 := by
    simp [leftComb, Comb.val, Poly3.eval, Function.comp_def]
  have hc (u : List ℤ × Poly3) (l : List (List ℤ × Poly3)) : (leftComb k (u :: l)).val P d T =
      powSign u.1 * u.2.eval T (d - 4) 1 * labelVal P d T (packLab k u.1) +
        (leftComb k l).val P d T := by
    simp [leftComb, Comb.val]
  induction ns generalizing j with
  | nil => simp at hn
  | cons a l ih =>
    cases j with
    | zero =>
      obtain rfl : a = n := by simpa using hn
      rw [one, hc, h0]
      simp [Poly3.eval]
    | succ j =>
      rw [one, hc, ih (by simpa using hn)]
      simp [Poly3.eval]

/-- The check of the poles of the labels on the left side does not depend on the coefficients. -/
theorem poleTgt_one (ck : ℕ → Bool) (ns : List (List ℤ)) (j : ℕ) (ks : List ℕ) :
    poleTgt ck k (one ns j) ks = poleTgt ck k (ns.map fun u => (u, [])) ks := by
  induction ns generalizing j ks with
  | nil => rfl
  | cons a l ih => cases ks <;> cases j <;> simp [one, poleTgt, ih]

/-- The conditions on the matrix, for another box and another common denominator. -/
theorem smallCut_box {B B' : Box} {m N : ℕ} {rels : List Term} {codes rows : Tree} {q q' : Poly3}
    {a a' T M R : ℕ} (h : smallCut B m N rels codes rows q a T M R = true)
    (h' : (B'.ok && (q'.degLe a' 255 0 && (Nat.ble 1 B'.E && Nat.beq B'.F 1))) = true) :
    smallCut B' m N rels codes rows q' a' T M R = true := by
  simp only [smallCut, smallOk, Bool.and_eq_true] at h h' ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h'.1, h.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h'.2.1⟩,
    h.1.2⟩, h.2.1, h'.2.2⟩

/-- The value of an index vector with the sign, as the value of the packed label. -/
theorem secVal_packLab (h9 : (P.sec k).N + (P.sec k).M = 9) {l : List (List ℤ)}
    (h : rowRange (P.sec k).N l = true) {n : List ℤ} (hn : n ∈ l) (d T : ℝ) :
    secVal P d T k (vec 9 n) = powSign n * P.value d T (packLab k n) := by
  have h1 := List.all_eq_true.1 h n hn
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
  obtain ⟨hl, hr⟩ := h1
  have hr' : ∀ x ∈ n, -6 ≤ x ∧ x ≤ 9 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h2 := hr i (hi.trans_eq hl)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h2
    exact ⟨h2.1, h2.2.1⟩
  have hlt : shPack n < 16 ^ 9 := (shPack_lt n hr').trans_eq (by rw [hl])
  have hsec : packLab k n / 16 ^ 9 = k := by
    rw [packLab, add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hlt, zero_add]
  have hidx : idx 9 (packLab k n) = vec 9 n := by
    funext j
    have h2 := hr j j.2
    rw [idx, vec, packLab, dgt_add_mul k 9 _ j j.2, dgt_shPack n hr' j (j.2.trans_eq hl.symm)]
    omega
  have hv := secVal_idx (d := d) (t := T) h9 hsec fun j hj => by
    rw [hidx]; exact (hr j j.2).2.2 hj
  rw [hidx, sum_vec hl] at hv
  rw [hv, neg_one_zpow_mod, powSign]
  split_ifs <;> simp

theorem eval_ofReal (p : Poly3) (x y z : ℝ) :
    p.eval (x : ℂ) (y : ℂ) (z : ℂ) = ((p.eval x y z : ℝ) : ℂ) := by
  induction p with
  | nil => simp [Poly3.eval]
  | cons u p ih =>
    have e {K : Type} [CommRing K] (x y z : K) : Poly3.eval (u :: p) x y z =
        (u.2.2.2 : K) * x ^ u.1 * y ^ u.2.1 * z ^ u.2.2.1 + Poly3.eval p x y z := by
      simp [Poly3.eval]
    rw [e, e, ih]
    push_cast
    ring

/-- The value of a polynomial at `y = 0` is that of its terms without `y`. -/
theorem eval_lead {p l : Poly3} (h : (p.filter fun u => u.2.1 = 0) = l) (T : ℝ) :
    p.eval T 0 1 = l.eval T 0 1 := by
  have h1 := eval_zero p (T : ℂ)
  have h2 := eval_ofReal p T 0 1
  have h3 := eval_ofReal l T 0 1
  rw [Complex.ofReal_zero, Complex.ofReal_one] at h2 h3
  rw [h, h2, h3] at h1
  exact_mod_cast h1

theorem boxVal_ofReal (B : Box) (g : ℕ) (x y z : ℝ) :
    B.val g (x : ℂ) (y : ℂ) (z : ℂ) = ((B.val g x y z : ℝ) : ℂ) := by
  simp [Box.val, boxSum]

/-! ### The order of the remainder -/

/-- **The remainder divided by `q`.** Let `q w - S = (d - 4) ^ E * ρ`, where `ρ` has a pole of order
at most `p` and `q` has a zero of order exactly `r` at `d = 4`. Then `w - S / q` has the order
`E - r - p` in `d - 4`. -/
theorem isBigO_sub_div {q : Poly3} {r p m E : ℕ} {T₀ : ℝ} (hq : q.low r = [])
    (h0 : (q.high r).eval (T₀ : ℂ) 0 1 ≠ 0) (hE : r + p + m = E) {l : Filter ℝ} (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, d ≠ 4) {w S ρ : ℝ × ℝ → ℂ}
    (hρ : ρ =O[l ×ˢ 𝓝 T₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p)
    (h : ∀ᶠ x in l ×ˢ 𝓝 T₀, q.eval (x.2 : ℂ) ((x.1 : ℂ) - 4) 1 * w x - S x =
      ((x.1 : ℂ) - 4) ^ E * ρ x) :
    (fun x => w x - S x / q.eval (x.2 : ℂ) ((x.1 : ℂ) - 4) 1) =O[l ×ˢ 𝓝 T₀]
      fun x => ((x.1 : ℂ) - 4) ^ m := by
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
  have h5 : (fun x : ℝ × ℝ => (q.eval (x.2 : ℂ) ((x.1 : ℂ) - 4) 1)⁻¹) =O[l ×ˢ 𝓝 T₀]
      fun x => (((x.1 : ℂ) - 4) ^ r)⁻¹ :=
    h1.inv_rev (h4.mono fun x h6 h7 => absurd h7 (pow_ne_zero r h6))
  refine ((h5.mul ((isBigO_refl (fun x : ℝ × ℝ => ((x.1 : ℂ) - 4) ^ E) _).mul hρ))).congr' ?_ ?_
  · filter_upwards [h, h2] with x h9 h10
    rw [← h9]
    field_simp
  · filter_upwards [h4] with x h8
    rw [← hE, pow_add, pow_add, inv_pow]
    field_simp

/-- **A certificate as a relation between real values, with the order of the remainder.** The
remainder has the order `m = E - r - p` in `d - 4`, locally uniformly for `T > 0` outside `bad`. -/
theorem bigO_cut {E r p m : ℕ} {bad : Finset ℝ} {B : Box} {codes cols : Tree} {q : Poly3}
    {tg : List (List ℤ × Poly3)} {ms : List (List ℤ × ℕ)} {ks : List ℕ} {ck : ℕ → Bool}
    (h9 : (P.sec k).N + (P.sec k).M = 9)
    (hr : ∃ v : ℕ → ℕ, ∀ d t : ℝ, 0 < d → Irr d → 0 < t →
      q.eval (t : ℂ) (d - 4) 1 * (tg.map fun u => u.2.eval (t : ℂ) (d - 4) 1 *
          secVal P d t k (vec 9 u.1)).sum -
        (ms.map fun u => B.val u.2 (t : ℂ) (d - 4) 1 * secVal P d t k (vec 9 u.1)).sum =
        ((d : ℂ) - 4) ^ E * cutRem B 9 codes cols.toList q tg v (secVal P d t k) (t : ℂ) (d - 4) 1)
    (ho : rowRange (P.sec k).N (tg.map (·.1) ++ ms.map (·.1)) = true)
    (hck : ∀ T₀, 0 < T₀ → ∀ κ, ck κ = true → P.PoleAt (toFour ×ˢ 𝓝 T₀) p κ)
    (hc : poleCols codes ck k cols = true) (ht : poleTgt ck k tg ks = true)
    (hq : q.low r = []) (h0 : ∀ T₀ : ℝ, 0 < T₀ → T₀ ∉ bad → (q.high r).eval T₀ 0 1 ≠ 0)
    (hE : r + p + m = E) :
    BigO bad m fun d T => (leftComb k tg).val P d T - (rightComb B q 1 k ms).val P d T := by
  obtain ⟨v, hv⟩ := hr
  intro T₀ hT₀ hb
  have hl : toFour ≤ 𝓝 4 := nhdsWithin_le_nhds
  have h1 : Tendsto (fun x : ℝ × ℝ => (x.1 : ℂ) - 4) (toFour ×ˢ 𝓝 T₀) (𝓝 (4 - 4)) :=
    Tendsto.sub_const (((Complex.continuous_ofReal.tendsto 4).comp
      ((tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (toFour ×ˢ 𝓝 T₀) toFour).mono_right hl)).trans
        (by rw [Complex.ofReal_ofNat])) 4
  have h2 : Tendsto (fun x : ℝ × ℝ => (x.2 : ℂ)) (toFour ×ˢ 𝓝 T₀) (𝓝 (T₀ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto T₀).comp tendsto_snd
  have h4 : ∀ᶠ x : ℝ × ℝ in toFour ×ˢ 𝓝 T₀, 0 < x.2 := tendsto_snd.eventually (lt_mem_nhds hT₀)
  have h5 : ∀ᶠ x : ℝ × ℝ in toFour ×ˢ 𝓝 T₀, x.1 ∈ Dims := tendsto_fst.eventually toFour_dims
  have h0' : (q.high r).eval (T₀ : ℂ) 0 1 ≠ 0 := by
    have := eval_ofReal (q.high r) T₀ 0 1
    rw [Complex.ofReal_zero, Complex.ofReal_one] at this
    rw [this]
    exact_mod_cast h0 T₀ hT₀ hb
  have h6 := isBigO_sub_div (p := p) (m := m) hq h0' hE hl
    (toFour_dims.mono fun d hd => ne_of_gt hd.1)
    (cutRem_isBigO_sector h9 (hck T₀ hT₀) hc ht (h1.isBigO_one ℂ) (h2.isBigO_one ℂ) v)
    (by filter_upwards [h4, h5] with x e1 e2
        exact hv x.1 x.2 (zero_lt_four.trans e2.1) (irr_of_dims e2) e1)
  obtain ⟨K, hK⟩ := h6.bound
  refine ⟨K, ?_⟩
  filter_upwards [hK, h5] with x e1 e2
  have e3 : 0 < x.1 - 4 := sub_pos.2 e2.1
  have mem1 {u} (hu : u ∈ tg) : u.1 ∈ tg.map (·.1) ++ ms.map (·.1) :=
    List.mem_append_left _ (List.mem_map_of_mem hu)
  have mem2 {u} (hu : u ∈ ms) : u.1 ∈ tg.map (·.1) ++ ms.map (·.1) :=
    List.mem_append_right _ (List.mem_map_of_mem hu)
  have hy : (x.1 : ℂ) - 4 = ((x.1 - 4 : ℝ) : ℂ) := by push_cast; rfl
  have sumRe {ι : Type} (l : List ι) (f : ι → ℂ) :
      (l.map f).sum.re = (l.map fun i => (f i).re).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, List.sum_cons, Complex.add_re, ih]
  have e4 : (leftComb k tg).val P x.1 x.2 = (tg.map fun u => u.2.eval (x.2 : ℂ) (x.1 - 4) 1 *
      secVal P x.1 x.2 k (vec 9 u.1)).sum.re := by
    rw [Comb.val, leftComb, List.map_map, sumRe]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    have e := eval_ofReal u.2 x.2 (x.1 - 4) 1
    rw [Complex.ofReal_one] at e
    rw [secVal_packLab h9 ho (mem1 hu), hy, e, ← mul_assoc, ← Complex.ofReal_intCast,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    simp only [Function.comp_apply, labelVal]
    ring
  have e5 : (rightComb B q 1 k ms).val P x.1 x.2 =
      ((ms.map fun u => B.val u.2 (x.2 : ℂ) (x.1 - 4) 1 * secVal P x.1 x.2 k (vec 9 u.1)).sum /
        q.eval (x.2 : ℂ) (x.1 - 4) 1).re := by
    have e := eval_ofReal q x.2 (x.1 - 4) 1
    rw [Complex.ofReal_one] at e
    rw [hy, e, Complex.div_ofReal_re, sumRe, Comb.val, rightComb, List.map_map, div_eq_mul_inv,
      ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    have e' := boxVal_ofReal B u.2 x.2 (x.1 - 4) 1
    rw [Complex.ofReal_one] at e'
    rw [secVal_packLab h9 ho (mem2 hu), e', ← mul_assoc, ← Complex.ofReal_intCast,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    simp only [Function.comp_apply, labelVal, Int.cast_one, one_mul]
    ring
  rw [e4, e5, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (e1.trans_eq ?_)
  rw [norm_pow, hy, Complex.norm_real, Real.norm_of_nonneg e3.le, zpow_natCast]

/-- **One row.** The certificate `h` for the label `n`, the labels `ns` on the left side having the
coefficient 0 otherwise, gives the value of `n` as a combination of the values of the masters, up to
a term of the order `m` in `d - 4`. The checks `hs`, `ho`, `hc`, `ht` are the same for all labels
of the list `ns`. -/
theorem bigO_row {r p m M' N₀ a R c : ℕ} {bad : Finset ℝ} {B : Box} {rels : List Term}
    {zs : List ℕ} {codes rows an rest : Tree} {f : ℕ → ℕ} {ls : Layers} {q : Poly3}
    {ns : List (List ℤ)} {j : ℕ} {n : List ℤ} {ms : List (List ℤ × ℕ)} {ks : List ℕ}
    {ck : ℕ → Bool} (hn : ns[j]? = some n)
    (h : CutChecks B M' 9 rels zs codes rows f an ls rest q a (one ns j) ms.length R c fun v =>
      packOk 9 0 (rows.get fun k => k) v ms (one ns j).length)
    (h9 : (P.sec k).N + (P.sec k).M = 9) (hN : N₀ = ns.length + ms.length)
    (hs : ∀ d t : ℝ, 0 < d → Irr d → 0 < t →
      Solves rels zs rows N₀ R (secVal P d t k) (t : ℂ) ((d : ℂ) - 4) 1)
    (ho : rowRange (P.sec k).N (ns ++ ms.map (·.1)) = true)
    (hck : ∀ T₀, 0 < T₀ → ∀ κ, ck κ = true → P.PoleAt (toFour ×ˢ 𝓝 T₀) p κ)
    (hc : poleCols codes ck k (colsOf ls rest) = true)
    (ht : poleTgt ck k (ns.map fun u => (u, [])) ks = true)
    (hq : q.low r = []) (h0 : ∀ T₀ : ℝ, 0 < T₀ → T₀ ∉ bad → (q.high r).eval T₀ 0 1 ≠ 0)
    (hE : r + p + m = B.E) :
    BigO bad m fun d T =>
      labelVal P d T (packLab k n) - (rightComb B q (powSign n) k ms).val P d T := by
  obtain ⟨v, hv⟩ := h.reduction_packed
  rw [length_one, ← hN] at hv
  have h1 := bigO_cut (P := P) (k := k) (bad := bad) h9
    ⟨v, fun d t hd hd' ht => hv _ _ _ _ (hs d t hd hd' ht)⟩ (by rwa [map_one]) hck hc
    (by rwa [poleTgt_one]) hq h0 hE
  have hs2 : (powSign n : ℝ) * powSign n = 1 := by rw [powSign]; split_ifs <;> norm_num
  have hs1 : |(powSign n : ℝ)| = 1 := by rw [powSign]; split_ifs <;> norm_num
  have e (d T : ℝ) : labelVal P d T (packLab k n) - (rightComb B q (powSign n) k ms).val P d T =
      powSign n * ((leftComb k (one ns j)).val P d T - (rightComb B q 1 k ms).val P d T) := by
    have e1 : (rightComb B q (powSign n) k ms).val P d T =
        powSign n * (rightComb B q 1 k ms).val P d T := by
      simp only [rightComb, Comb.val, List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
      simp only [Function.comp_apply]
      push_cast
      ring
    rw [leftComb_one hn, e1, mul_sub, ← mul_assoc, hs2, one_mul]
  intro T₀ hT hb
  obtain ⟨K, hK⟩ := h1 T₀ hT hb
  refine ⟨K, hK.mono fun x hx => ?_⟩
  beta_reduce at hx ⊢
  rwa [e, abs_mul, hs1, one_mul]

end QED.FourLoop.SetThree.Num
