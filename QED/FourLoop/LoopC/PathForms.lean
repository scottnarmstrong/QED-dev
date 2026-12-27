/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.PathFactors

/-!
# Group IV(c): the lines on the path as factors of the nine momenta

The inverse lines, the numerators and the spatial length of one momentum together are at most a
multiple of one factor `Wt.fac`, if the momentum is small, or if it is large.

* `dom_photon`, `dom_elec`, `dom_pair`, `dom_low`, `dom_loop`: the inverse lines;
* `outerWt`, `dom_outer`: the powers of one of the first six momenta;
* `dom_big_loop`: the powers of a momentum of the closed loop.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.LoopC.Path

open QED.FourLoop.LoopB.Link (len len_nonneg pathElec pathElec_nonneg sq_norm_le_sum pathElec_large)

/-- The spatial length of a momentum. -/
noncomputable def spat (i : Fin 9) (x : Point) : ℝ := len fun b => formMom i x.1 b.succ

/-- The real part of a line on the path. -/
noncomputable def reLine (M : ℝ) (h : Fin 13) (x : Point) : ℝ :=
  ((formU M).lineAt (gramAt pathC 2 x) (linesU h)).re

/-- The points with `t > 0` at which nothing vanishes. -/
def goodSet : Set Point := {x | Good x}

theorem spat_le (i : Fin 9) (x : Point) : spat i x ≤ 2 * mom i x := len_le _

/-! ### The inverse lines -/

section Lines

variable {M : ℝ}

theorem inv_le_mul_inv {a b C : ℝ} (hC : 0 < C) (hb : 0 < b) (h : b ≤ C * a) : a⁻¹ ≤ C * b⁻¹ := by
  have ha : 0 < a := by
    by_contra! h1
    nlinarith
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ ha hb]
  linarith

theorem dom_photon (h : Fin 13) (i : Fin 9) (hh : h.val < 4)
    (hi : ∀ k, momOf (coefC h) k = formMom i k) :
    Dom goodSet (fun x => (reLine M h x)⁻¹) fun x => (mom i x ^ 2)⁻¹ := by
  have key (x : Point) (hx : Good x) : mom i x ^ 2 ≤ 4 / 3 * reLine M h x := by
    have h1 := le_re_photon (M := M) h hh x
    have h2 := sq_norm_le_sum (formMom i x.1)
    rw [hi] at h1
    unfold mom reLine
    linarith
  refine .of_bound (C := 4 / 3) (by norm_num) (fun x hx => ?_) (fun x _ => by positivity)
    fun x hx => inv_le_mul_inv (by norm_num) (pow_pos (Good.mom_pos hx i) 2) (key x hx)
  have := key x hx
  have := pow_pos (Good.mom_pos hx i) 2
  exact inv_nonneg.2 (by linarith)

theorem dom_elec {h : Fin 13} {i : Fin 9} (hh : ∀ x : Point, ∑ μ, formMom i x.1 μ ^ 2 +
    half (spat i x) ≤ reLine M h x) :
    Dom goodSet (fun x => (reLine M h x)⁻¹) fun x => pathElec (formMom i x.1) := by
  refine .of_bound (C := 2) (by norm_num) (fun x hx => ?_) (fun x _ => pathElec_nonneg _)
    fun x hx => inv_re_le_pathElec (hx.ne i) (hh x)
  have h1 := hh x
  have h2 := half_nonneg (len_nonneg fun b => formMom i x.1 b.succ)
  have h3 : 0 ≤ ∑ μ, formMom i x.1 μ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold spat at h1
  exact inv_nonneg.2 (by linarith)

theorem le_line4 (x : Point) : ∑ μ, formMom 0 x.1 μ ^ 2 + half (spat 0 x) ≤ reLine M 4 x := by
  unfold spat
  rw [formMom_eq]
  exact le_re_electron 0 x

theorem le_line5 (x : Point) : ∑ μ, formMom 2 x.1 μ ^ 2 + half (spat 2 x) ≤ reLine M 5 x := by
  unfold spat
  rw [formMom_eq]
  exact le_re_electron 1 x

theorem le_line6 (x : Point) : ∑ μ, formMom 3 x.1 μ ^ 2 + half (spat 3 x) ≤ reLine M 6 x := by
  unfold spat
  rw [formMom_eq]
  exact le_re_electron 2 x

theorem le_line7 (x : Point) : ∑ μ, formMom 4 x.1 μ ^ 2 + (half (spat 0 x) + half (spat 3 x)) ≤
    reLine M 7 x := by
  unfold spat
  rw [formMom_eq, formMom_eq 0, formMom_eq 3]
  exact le_re_pair 0 x

theorem le_line8 (x : Point) : ∑ μ, formMom 5 x.1 μ ^ 2 + (half (spat 2 x) + half (spat 3 x)) ≤
    reLine M 8 x := by
  unfold spat
  rw [formMom_eq, formMom_eq 2, formMom_eq 3]
  exact le_re_pair 1 x

theorem half_spat_nonneg (i : Fin 9) (x : Point) : 0 ≤ half (spat i x) := half_nonneg (len_nonneg _)

theorem half_spat_add {i j l : Fin 9} {x : Point} (h : formMom l x.1 = formMom i x.1 +
    formMom j x.1) : half (spat l x) ≤ half (spat i x) + half (spat j x) := by
  have h1 : spat l x ≤ spat i x + spat j x := by
    unfold spat
    rw [h]
    exact len_add_le _ _
  exact (half_mono (len_nonneg _) h1).trans (half_add_le (len_nonneg _) (len_nonneg _))

theorem formMom_four (x : Point) : formMom 4 x.1 = formMom 0 x.1 + formMom 3 x.1 := by
  simp only [formMom_eq]
  rfl

theorem formMom_five (x : Point) : formMom 5 x.1 = formMom 2 x.1 + formMom 3 x.1 := by
  simp only [formMom_eq]
  rfl

/-- The bound of an electron line with two momenta by one of the spatial lengths. -/
theorem dom_pair {S : Set Point} (hS : S ⊆ goodSet) {h : Fin 13} {i : Fin 9}
    (hs : ∀ x ∈ S, mom i x < 1) (hh : ∀ x : Point, half (spat i x) ≤ reLine M h x) :
    Dom S (fun x => (reLine M h x)⁻¹) fun x => (spat i x)⁻¹ := by
  have key (x : Point) (hx : x ∈ S) : spat i x ≤ 6 * reLine M h x := by
    have h1 : 0 < spat i x := (hS hx).len i
    have h2 := spat_le i x
    have h3 := hs x hx
    have h4 : spat i x / 6 ≤ half (spat i x) :=
      div_le_div_of_nonneg_left h1.le (by positivity) (by linarith)
    linarith [hh x]
  refine .of_bound (C := 6) (by norm_num) (fun x hx => ?_) (fun x _ => inv_nonneg.2 (len_nonneg _))
    fun x hx => inv_le_mul_inv (by norm_num) ((hS hx).len i) (key x hx)
  have := key x hx
  have : 0 < spat i x := (hS hx).len i
  exact inv_nonneg.2 (by linarith)

theorem le_low (x : Point) : mom 3 x ^ 2 + 3 / 4 ≤ reLine M 12 x := by
  have h1 := le_re_low (M := M) x
  have h2 := sq_norm_le_sum (formMom 3 x.1)
  rw [formMom_eq] at h2
  unfold mom reLine
  rw [formMom_eq]
  exact (add_le_add h2 le_rfl).trans h1

theorem dom_low : Dom goodSet (fun x => (reLine M 12 x)⁻¹) fun x => (big 3 x ^ 2)⁻¹ := by
  have key (x : Point) : big 3 x ^ 2 ≤ 8 / 3 * reLine M 12 x := by
    have h1 := le_low (M := M) x
    have h2 : big 3 x = 1 + mom 3 x := by simp [big]
    rw [h2]
    nlinarith [sq_nonneg (mom 3 x - 1)]
  refine .of_bound (C := 8 / 3) (by norm_num) (fun x _ => ?_) (fun x _ => by positivity)
    fun x hx => inv_le_mul_inv (by norm_num)
      (pow_pos (zero_lt_one.trans_le (Good.one_le_big hx 3)) 2) (key x)
  have := le_low (M := M) x
  exact inv_nonneg.2 (by nlinarith [sq_nonneg (mom 3 x)])

theorem dom_loop (hM : 1 / 2 < M) (h : Fin 13) (i : Fin 9) (hh : h = 9 ∨ h = 10 ∨ h = 11)
    (h6 : 6 ≤ i.val) (hi : ∀ k, momOf (coefC h) k = formMom i k) :
    Dom goodSet (fun x => (reLine M h x)⁻¹) fun x => (big i x ^ 2)⁻¹ := by
  have hM' : 0 < M ^ 2 - 1 / 4 := by nlinarith
  set c := M ^ 2 - 1 / 4 with hc
  have key (x : Point) : big i x ^ 2 ≤ 3 * (1 + c⁻¹) * reLine M h x := by
    have h1 := le_re_loop (M := M) h hh x
    have h2 := sq_norm_le_sum (formMom i x.1)
    rw [hi] at h1
    have h3 : mom i x ^ 2 + x.2 ^ 2 + c ≤ reLine M h x := by
      unfold mom reLine
      linarith
    have h4 : big i x = 1 + mom i x + x.2 := by simp [big, h6]
    have h5 : big i x ^ 2 ≤ 3 * (1 + mom i x ^ 2 + x.2 ^ 2) := by
      rw [h4]
      nlinarith [sq_nonneg (mom i x - 1), sq_nonneg (x.2 - 1), sq_nonneg (mom i x - x.2)]
    have h6 : 0 < c⁻¹ := inv_pos.2 hM'
    have h7 : c⁻¹ * c = 1 := inv_mul_cancel₀ hM'.ne'
    have h8 : 1 + mom i x ^ 2 + x.2 ^ 2 ≤ (1 + c⁻¹) * (mom i x ^ 2 + x.2 ^ 2 + c) := by
      nlinarith [mul_nonneg h6.le (sq_nonneg (mom i x)), mul_nonneg h6.le (sq_nonneg x.2)]
    have h9 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 + c⁻¹)
    linarith
  have hC : 0 < 3 * (1 + c⁻¹) := by positivity
  refine .of_bound hC.le (fun x hx => ?_) (fun x _ => by positivity)
    fun x hx => inv_le_mul_inv hC (pow_pos (zero_lt_one.trans_le (Good.one_le_big hx i)) 2) (key x)
  have h1 := key x
  have h2 := pow_pos (zero_lt_one.trans_le (Good.one_le_big hx i)) 2
  refine inv_nonneg.2 (le_of_lt ?_)
  by_contra! h3
  nlinarith

end Lines

/-! ### Large momenta -/

section Large

variable {S : Set Point} {i : Fin 9}

theorem dom_sq_large (h : ∀ x ∈ S, 1 ≤ mom i x) (hi : i.val < 6) :
    Dom S (fun x => (mom i x ^ 2)⁻¹) fun x => (big i x ^ 2)⁻¹ := by
  refine .of_bound (C := 4) (by norm_num) (fun x _ => by positivity) (fun x _ => by positivity)
    fun x hx => ?_
  have h1 := h x hx
  have h2 : big i x = 1 + mom i x := by simp [big, not_le.2 hi]
  rw [h2]
  exact inv_le_mul_inv (by norm_num) (by positivity) (by nlinarith)

theorem dom_elec_large (h : ∀ x ∈ S, 1 ≤ mom i x) :
    Dom S (fun x => pathElec (formMom i x.1)) fun x => (mom i x ^ 2)⁻¹ := by
  refine .of_bound (C := 4 / 3) (by norm_num) (fun x _ => pathElec_nonneg _)
    (fun x _ => by positivity) fun x hx => ?_
  have h1 := pathElec_large (formMom i x.1) (h x hx)
  rwa [zpow_neg, show ‖formMom i x.1‖ ^ (2 : ℤ) = ‖formMom i x.1‖ ^ 2 from zpow_ofNat _ 2] at h1

/-- The product of the powers of a large momentum. -/
theorem dom_large (hS : S ⊆ goodSet) (h1 : ∀ x ∈ S, 1 ≤ mom i x) (hi : i.val < 6)
    {I₀ I₁ I₂ : Point → ℝ} (d0 : Dom S I₀ fun x => (mom i x ^ 2)⁻¹)
    (d1 : Dom S I₁ fun x => pathElec (formMom i x.1)) (d2 : Dom S I₂ fun x => (big i x ^ 2)⁻¹)
    {n p m h g k : ℕ} (hd : h + g ≤ 2 * (n + p + m)) {ε : ℝ} (hε : 0 ≤ ε) :
    Dom S (fun x => I₀ x ^ n * I₁ x ^ p * I₂ x ^ m * mom i x ^ h * big i x ^ g *
        spat i x ^ (k * ε))
      fun x => (Wt.large (2 * (n + p + m) - (h + g)) k).fac ε (formMom i x.1) := by
  have e0 := (d0.trans (dom_sq_large h1 hi)).pow n
  have e1 := ((d1.trans (dom_elec_large h1)).trans (dom_sq_large h1 hi)).pow p
  have hb (x : Point) : big i x = 1 + mom i x := by simp [big, not_le.2 hi]
  have e3 : Dom S (mom i) (big i) := .of_le (fun x _ => mom_nonneg i x) fun x _ => by
    rw [hb]
    linarith
  have e4 : Dom S (big i) (big i) := .refl fun x hx =>
    zero_le_one.trans (Good.one_le_big (hS hx) i)
  have e5 : Dom S (spat i) (big i) := .of_bound (C := 2) (by norm_num) (fun x _ => len_nonneg _)
    (fun x hx => zero_le_one.trans (Good.one_le_big (hS hx) i)) fun x _ => by
      have := spat_le i x
      rw [hb]
      linarith
  have e6 := ((((e0.mul e1).mul (d2.pow m)).mul (e3.pow h)).mul (e4.pow g)).mul
    (e5.rpow (r := k * ε) (by positivity))
  refine e6.congr (fun _ _ => rfl) fun x hx => ?_
  have hx0 : 0 < big i x := zero_lt_one.trans_le (Good.one_le_big (hS hx) i)
  have e7 : (Wt.large (2 * (n + p + m) - (h + g)) k).fac ε (formMom i x.1) =
      big i x ^ (-(((2 * (n + p + m) - (h + g) : ℕ) : ℝ) - k * ε)) := by
    rw [hb]
    rfl
  rw [e7, neg_sub, sub_eq_add_neg, add_comm, Real.rpow_add hx0, Real.rpow_neg hx0.le,
    Real.rpow_natCast]
  congr 1
  have e8 : big i x ^ (2 * (n + p + m)) =
      big i x ^ (2 * (n + p + m) - (h + g)) * big i x ^ (h + g) := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have e9 : (big i x ^ 2)⁻¹ ^ n * (big i x ^ 2)⁻¹ ^ p * (big i x ^ 2)⁻¹ ^ m =
      (big i x ^ (2 * (n + p + m)))⁻¹ := by
    rw [← pow_add, ← pow_add, inv_pow, pow_mul]
  rw [e9, e8, pow_add]
  field_simp

end Large

/-! ### Small momenta -/

section Small

variable {S : Set Point} {i : Fin 9}

/-- The kind of the factor of a small or large momentum with the powers `n` of a photon, `p` of an
electron, `m` of a bounded line, `h` and `g` of the numerators, `c` of the inverse of the spatial
length, and `k ε` of the spatial length. -/
def outerWt (small : Bool) (n p m h g c k : ℕ) : Wt :=
  if small then (if 2 * n - h = 0 ∧ p = 0 ∧ c = 0 then .ball else .small (2 * n - h) p c k)
  else .large (2 * (n + p + m) - (h + g)) k

theorem fac_small {a p s c : ℕ} {ε : ℝ} {x : Point} (h : mom i x < 1) :
    (Wt.small a p s c).fac ε (formMom i x.1) = smallFac a p (s - c * ε) (formMom i x.1) :=
  Set.indicator_of_mem (by exact h) _

theorem fac_ball {ε : ℝ} {x : Point} (h : mom i x < 1) : Wt.ball.fac ε (formMom i x.1) = 1 :=
  Set.indicator_of_mem (s := {v : Fin 4 → ℝ | ‖v‖ < 1}) (by exact h) fun _ => (1 : ℝ)

/-- The product of the powers of a small momentum. -/
theorem dom_small (hS : S ⊆ goodSet) (h1 : ∀ x ∈ S, mom i x < 1) (hi : i.val < 6)
    {I₀ I₁ I₂ : Point → ℝ} (d0 : Dom S I₀ fun x => (mom i x ^ 2)⁻¹)
    (d1 : Dom S I₁ fun x => pathElec (formMom i x.1)) (d2 : Dom S I₂ fun x => (big i x ^ 2)⁻¹)
    {n p m h g c k : ℕ} (hd : h ≤ 2 * n) {ε : ℝ} (hε : 0 ≤ ε) :
    Dom S (fun x => I₀ x ^ n * I₁ x ^ p * I₂ x ^ m * mom i x ^ h * big i x ^ g *
        (spat i x ^ (k * ε) * (spat i x ^ c)⁻¹))
      fun x => (outerWt true n p m h g c k).fac ε (formMom i x.1) := by
  have hb (x : Point) : big i x = 1 + mom i x := by simp [big, not_le.2 hi]
  have e2 : Dom S (fun x => (big i x ^ 2)⁻¹) fun _ => 1 := .of_le (fun x _ => by positivity)
    fun x hx => inv_le_one_of_one_le₀ (one_le_pow₀ (Good.one_le_big (hS hx) i))
  have e3 : Dom S (big i) fun _ => 1 := .of_bound (C := 2) (by norm_num)
    (fun x hx => zero_le_one.trans (Good.one_le_big (hS hx) i)) (fun _ _ => zero_le_one)
    fun x hx => by
      have := h1 x hx
      rw [hb]
      linarith
  have e4 : Dom S (fun x => spat i x ^ (k * ε) * (spat i x ^ c)⁻¹)
      fun x => spat i x ^ (-(c - k * ε : ℝ)) := by
    refine (Dom.refl fun x _ => Real.rpow_nonneg (len_nonneg _) _).congr (fun x hx => ?_)
      fun _ _ => rfl
    have hx0 : 0 < spat i x := (hS hx).len i
    change _ = spat i x ^ (-(c - k * ε : ℝ))
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_neg hx0.le, Real.rpow_natCast]
  have e6 := ((((((d0.pow n).mul (d1.pow p)).mul ((d2.trans e2).pow m)).mul
    ((Dom.refl fun x _ => mom_nonneg i x).pow h)).mul (e3.pow g))).mul e4
  have e7 : Dom S (fun x => I₀ x ^ n * I₁ x ^ p * I₂ x ^ m * mom i x ^ h * big i x ^ g *
      (spat i x ^ (k * ε) * (spat i x ^ c)⁻¹))
        fun x => smallFac (2 * n - h : ℕ) p (c - k * ε) (formMom i x.1) := by
    refine e6.congr (fun _ _ => rfl) fun x hx => ?_
    have hx0 : 0 < mom i x := Good.mom_pos (hS hx) i
    change mom i x ^ (-((2 * n - h : ℕ) : ℝ)) * pathElec (formMom i x.1) ^ (p : ℝ) *
      spat i x ^ (-(c - k * ε : ℝ)) = _
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast, Real.rpow_natCast]
    congr 1
    have e8 : mom i x ^ (2 * n) = mom i x ^ (2 * n - h) * mom i x ^ h := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    have e9 : (mom i x ^ 2)⁻¹ ^ n = (mom i x ^ (2 * n))⁻¹ := by rw [inv_pow, pow_mul]
    rw [e9, e8]
    field_simp
    simp
  by_cases hc : 2 * n - h = 0 ∧ p = 0 ∧ c = 0
  · have e : outerWt true n p m h g c k = .ball := by simp only [outerWt, hc, and_self, ite_true]
    obtain ⟨c1, rfl, rfl⟩ := hc
    rw [e]
    refine e7.trans (.of_bound (C := 2 ^ (k * ε)) (by positivity)
      (fun x _ => smallFac_nonneg _ _ _ _) (fun x hx => by rw [fac_ball (h1 x hx)]; norm_num)
        fun x hx => ?_)
    have h2 : spat i x ≤ 2 := by linarith [spat_le i x, h1 x hx]
    have h3 := Real.rpow_le_rpow (len_nonneg _) h2 (by positivity : 0 ≤ k * ε)
    rw [fac_ball (h1 x hx), c1, smallFac]
    simpa [spat] using h3
  · have e : outerWt true n p m h g c k = .small (2 * n - h) p c k := by
      simp only [outerWt, hc, ite_true, ite_false]
    rw [e]
    exact e7.congr (fun _ _ => rfl) fun x hx => fac_small (h1 x hx)

/-- The product of the powers of a momentum in a region. -/
theorem dom_outer (hS : S ⊆ goodSet) {b : Bool} (h1 : ∀ x ∈ S, (mom i x < 1 ↔ b = true))
    (hi : i.val < 6) {I₀ I₁ I₂ : Point → ℝ} (d0 : Dom S I₀ fun x => (mom i x ^ 2)⁻¹)
    (d1 : Dom S I₁ fun x => pathElec (formMom i x.1)) (d2 : Dom S I₂ fun x => (big i x ^ 2)⁻¹)
    {n p m h g c k : ℕ} (hd : if b then h ≤ 2 * n else h + g ≤ 2 * (n + p + m) ∧ c = 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Dom S (fun x => I₀ x ^ n * I₁ x ^ p * I₂ x ^ m * mom i x ^ h * big i x ^ g *
        (spat i x ^ (k * ε) * (spat i x ^ c)⁻¹))
      fun x => (outerWt b n p m h g c k).fac ε (formMom i x.1) := by
  cases b
  · obtain ⟨h2, rfl⟩ : h + g ≤ 2 * (n + p + m) ∧ c = 0 := hd
    exact (dom_large hS (fun x hx => not_lt.1 fun h => by simpa using (h1 x hx).1 h) hi d0 d1 d2 h2
      hε).congr (fun x _ => by simp) fun x _ => rfl
  · exact dom_small hS (fun x hx => (h1 x hx).2 rfl) hi d0 d1 d2 hd hε

end Small

/-! ### The closed loop -/

theorem dom_big_loop {i : Fin 9} (h6 : 6 ≤ i.val) {n g : ℕ} (hd : g ≤ 2 * n) (k : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (hk : k * ε ≤ (2 * n - g : ℕ)) :
    Dom goodSet (fun x => (big i x ^ 2)⁻¹ ^ n * big i x ^ g) fun x =>
      (Wt.large (2 * n - g) k).fac ε (formMom i x.1) * (1 + x.2) ^ (-(k * ε)) := by
  refine .of_le (fun x hx => ?_) fun x hx => ?_
  · have := zero_le_one.trans (Good.one_le_big hx i)
    positivity
  have hx0 : 0 < big i x := zero_lt_one.trans_le (Good.one_le_big hx i)
  have ht : 0 < x.2 := hx.t
  have hm := mom_nonneg i x
  have h4 : big i x = 1 + mom i x + x.2 := by simp [big, h6]
  have e8 : big i x ^ (2 * n) = big i x ^ (2 * n - g) * big i x ^ g := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have e9 : (big i x ^ 2)⁻¹ ^ n = (big i x ^ (2 * n))⁻¹ := by rw [inv_pow, pow_mul]
  have e10 : (big i x ^ 2)⁻¹ ^ n * big i x ^ g =
      big i x ^ (-(((2 * n - g : ℕ) : ℝ) - k * ε)) * big i x ^ (-(k * ε)) := by
    rw [← Real.rpow_add hx0, show -(((2 * n - g : ℕ) : ℝ) - k * ε) + -(k * ε) =
      -((2 * n - g : ℕ) : ℝ) by ring, Real.rpow_neg hx0.le, Real.rpow_natCast, e9, e8]
    field_simp
  rw [e10]
  refine mul_le_mul ?_ ?_ (by positivity) (Wt.fac_nonneg _ _ _)
  · exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by rw [h4]; change 1 + mom i x ≤ _; linarith) (by linarith)
  · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [h4]; linarith)
      (by linarith [(by positivity : 0 ≤ k * ε)])

end QED.FourLoop.LoopC.Path

end
