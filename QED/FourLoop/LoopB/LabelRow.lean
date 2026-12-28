/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.MatrixTest
public import QED.FourLoop.LoopB.Finite
public import QED.FourLoop.Passage.RowStart

/-!
# A combination of labels as a row, for every mass

Strong bounds for a large mass are known for labels, and the functions of the system can be
combinations of labels with weaker bounds. Then the row at infinity is written as a combination of
other labels. A certificate expresses such a label by the functions of the system, for every
`x > 0` outside a finite set, and to the needed order in `d - 4`.

* `LabelRow`, `LabelRow.Passed`: the data and the checks for one label;
* `LabelRow.Passed.eq_row`: the coefficient of the order `n` of the label is a row applied to the
  coefficients of the functions;
* `tendsto_start_of_labels`: the start at infinity, if the row on the last leg is the combination
  of the rows of labels.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Set Matrix
open QED.Algebra.RowCert QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.SetThree.Num (toFour toFour_dims)
open QED.FourLoop.LoopB.Families (OpFree)

variable {N : ℕ}

noncomputable section

/-- The leading coefficient at a real point, in the form of the certificates. -/
theorem lead_ne {P : QED.Algebra.RowCert.Box} {g t : ℕ} {x : ℝ} (h : evp (coefL P g t) x ≠ 0) :
    ((P.pol g).coeff t).eval₂ (Int.castRingHom ℂ) (x : ℂ) ≠ 0 := by
  rw [evp_coefL, coefAt] at h
  have h1 := Polynomial.hom_eval₂ ((P.pol g).coeff t) (Int.castRingHom ℝ) Complex.ofRealHom x
  rw [RingHom.ext_int (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)] at h1
  exact fun h0 => h (Complex.ofReal_eq_zero.1 (h1.trans h0))

/-- **A label as a row.** The combination `b` of labels is divided by `(d - 4) ^ κ`, and its
coefficient of the order `n` in `d - 4` is wanted. The coefficient of the order `l` of the row at
the function `i` is the quotient of the polynomials `a i` with the number `l` and `e i`. The row
is used outside the set `bad`. -/
structure LabelRow (N : ℕ) where
  C : Cert N
  b : Side
  κ : ℕ
  n : ℕ
  e : Fin N → List ℤ
  a : Fin N → List (List ℤ)
  bad : Finset ℝ

/-- The value of the label. -/
def LabelRow.val (R : LabelRow N) (d x : ℝ) : ℝ :=
  (sideVal (lab d x) x ((d : ℂ) - 4) R.b).re / (d - 4) ^ R.κ

/-- The coefficients of the row. -/
def LabelRow.τ (R : LabelRow N) (x : ℝ) (l : ℕ) (i : Fin N) : ℝ :=
  evp ((R.a i).getD l []) x / evp (R.e i) x

/-- The row on the pairs of a function and an order. -/
def LabelRow.row (R : LabelRow N) (o : Fin N → ℕ) (x : ℝ) : Ord o → ℝ := ordRow o (R.τ x) R.n

/-- **The finite checks for one label.** -/
structure LabelRow.Passed (R : LabelRow N) (D : Red N) (o : Fin N → ℕ) (K : ℕ) : Prop where
  ok : R.C.Ok D.S R.b (R.κ + R.n)
  tab : R.C.tab.All (OpFree R.C.P)
  lead : ∀ x : ℝ, 0 < x → x ∉ R.bad → evp (coefL R.C.P R.C.g₀ R.C.ρ) x ≠ 0
  test : ∀ i, R.C.entTest i (D.k i) R.κ R.n (R.e i) (R.a i) = true
  den : ∀ i, ∀ x : ℝ, 0 < x → x ∉ R.bad → evp (R.e i) x ≠ 0
  le : R.n ≤ K
  /-- The orders are closed. -/
  closed : ∀ i, ∀ l ≤ R.n, o i + l < R.n → zeroL ((R.a i).getD l []) = true

/-- **The coefficient of a label is a row applied to the coefficients of the functions.** -/
theorem LabelRow.Passed.eq_row {R : LabelRow N} {D : Red N} {o : Fin N → ℕ} {K : ℕ}
    (h : R.Passed D o K) {g : ℕ → ℝ → Fin N → ℝ} (hg : Expansion (fam D.S D.k) K g) {x : ℝ}
    (hx : 0 < x) (hb : x ∉ R.bad) {u : ℕ → ℝ}
    (hu : ∀ l ≤ R.n, Tendsto (fun d => expRem (d - 4) u (R.val d x) l) toFour (𝓝 (u l))) :
    u R.n = R.row o x ⬝ᵥ coefs o g x := by
  have hh : ∀ᶠ d : ℝ in toFour, d - 4 ≠ 0 := toFour_dims.mono fun d hd => (sub_pos.2 hd.1).ne'
  have hlow := h.ok.low
  have hs (i : Fin N) (l : ℕ) (hl : l ≤ R.n) : Tendsto (fun d => expRem (d - 4)
      (fun l => R.τ x l i) (R.C.coeff D.k R.κ d x i) l) toFour (𝓝 (R.τ x l i)) :=
    (Cert.tendsto_of_test (h.test i) hlow (h.lead x hx hb) (h.den i x hx hb) hl).comp
      tendsto_single
  let v : ℕ → ℝ := fun l => ∑ i, QED.FourLoop.Passage.conv (fun a => R.τ x a i) (fun b => g b x i) l
  have hv (l : ℕ) (hl : l ≤ R.n) := hg.tendsto_row (P := R.n) h.le hx
    (s := fun d => R.C.coeff D.k R.κ d x) (τ := R.τ x) hs hl
  -- the difference is small to the order `n`
  have h1 := h.ok.tendsto_at h.tab hx (lead_ne (h.lead x hx hb)) D.k
  have key (l : ℕ) (hl : l ≤ R.n) (ih : ∀ m < l, u m = v m) : u l = v l := by
    have h2 : Tendsto (fun d => expRem (d - 4) u (R.val d x) l -
        expRem (d - 4) v (R.C.coeff D.k R.κ d x ⬝ᵥ fam D.S D.k d x) l) toFour (𝓝 0) := by
      have h3 : Tendsto (fun d : ℝ => (d - 4) ^ (R.n - l)) toFour (𝓝 (0 ^ (R.n - l))) :=
        (((continuous_id.sub continuous_const).pow (R.n - l)).tendsto' (4 : ℝ) _
          (by simp)).mono_left nhdsWithin_le_nhds
      have h4 := h3.mul h1
      rw [mul_zero] at h4
      refine h4.congr' ?_
      filter_upwards [hh] with d hd
      have h5 (w : ℝ) : expRem (d - 4) u w l = expRem (d - 4) v w l := expRem_congr _ ih
      have h6 (a b : ℝ) : ∀ m, expRem (d - 4) v a m - expRem (d - 4) v b m =
          (a - b) / (d - 4) ^ m := by
        intro m
        induction m with
        | zero => simp [expRem]
        | succ m ihm =>
          rw [expRem, expRem, ← sub_div, sub_sub_sub_cancel_right, ihm, div_div, pow_succ]
      rw [h5, h6, LabelRow.val]
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hl
      have h7 : R.n - l = r := by omega
      have h8 : R.C.coeff D.k (R.κ + R.n) d x ⬝ᵥ fam D.S D.k d x =
          (R.C.coeff D.k R.κ d x ⬝ᵥ fam D.S D.k d x) / (d - 4) ^ R.n := by
        simp only [dotProduct, Finset.sum_div, Cert.coeff, pow_add]
        exact Finset.sum_congr rfl fun i _ => by field_simp
      rw [h8, h7, pow_add, ← div_div, ← sub_div, hr, pow_add]
      field_simp
    have h3 := tendsto_nhds_unique h2 ((hu l hl).sub (hv l hl))
    linarith
  have h2 : ∀ l ≤ R.n, u l = v l := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih => exact fun hl => key l hl fun m hm => ih m hm (by omega)
  rw [LabelRow.row, ordRow_dot (P := R.n) (fun i a ha h3 => ?_) rfl, h2 _ le_rfl]
  rw [LabelRow.τ, evp_of_zeroL (h.closed i a ha h3), zero_div]

/-- **The start at infinity in labels.** The row on the last leg is the combination with the
weights `w` of the rows of labels, and `H` are the coefficients of the labels. Then the weights
and the bounds of the labels give the limit, for example by `tendsto_start_of_growth`. -/
theorem tendsto_start_of_labels {ι κ : Type*} [Fintype ι] [Fintype κ] {lam G : ℝ → ι → ℝ}
    {w H : ℝ → κ → ℝ} {row : κ → ℝ → ι → ℝ} {c : ℝ}
    (hl : ∀ᶠ x in atTop, ∀ s, lam x s = ∑ k, w x k * row k x s)
    (hr : ∀ᶠ x in atTop, ∀ k, H x k = row k x ⬝ᵥ G x)
    (h : Tendsto (fun x => w x ⬝ᵥ H x) atTop (𝓝 c)) :
    Tendsto (fun x => lam x ⬝ᵥ G x) atTop (𝓝 c) := by
  refine h.congr' ?_
  filter_upwards [hl, hr] with x h1 h2
  simp only [dotProduct, h1, h2, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring

end

end QED.FourLoop.LoopB.Passage
