/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.PathForms

/-!
# Group IV(c): the bound of a product in a region

The points are divided by the sizes of the first six momenta. In each region the product of the
inverse lines, the numerators and the spatial lengths is at most a constant times a product of
factors of the single momenta and a power of `1 + t`.

* `Pat`: the powers of the lines and of the numerators; `total`: the product; `reg r`: the region;
* `wts P r o₄ o₅`: the kinds of the factors. The numbers `o₄`, `o₅` say how an electron line with
  two momenta is bounded if its momentum is small: by the weight of the sum (`0`), by the spatial
  length of `r` (`1`) or by that of the other momentum (`2`);
* `Adm`: the conditions for this;
* `dom_reg`: **the bound in a region**.
-/

@[expose] public section

open MeasureTheory QED.DimReg

namespace QED.FourLoop.LoopC.Path

open QED.FourLoop.LoopB.Link (len_nonneg pathElec pathElec_nonneg)

/-- The powers of a product. -/
structure Pat where
  /-- The powers of the lines. -/
  n : Fin 13 → ℕ
  /-- The powers of the lengths of the first four momenta in the numerator. -/
  h : Fin 4 → ℕ
  /-- The powers of the other factors of the numerator. -/
  g : Fin 9 → ℕ
  deriving DecidableEq

/-- The inverse lines, the numerators and a power of the spatial lengths. -/
noncomputable def total (M ε : ℝ) (P : Pat) (x : Point) : ℝ :=
  (∏ h, (reLine M h x)⁻¹ ^ P.n h) *
    ((∏ i : Fin 4, mom (i.castLE (by norm_num)) x ^ P.h i) * ∏ i, big i x ^ P.g i) *
      (spat 0 x * spat 2 x * spat 3 x) ^ ε

/-- The points at which the momenta `i` with `r i` are small and the others large. -/
def reg (r : Fin 6 → Bool) : Set Point :=
  {x | Good x ∧ ∀ i : Fin 6, mom (i.castLE (by norm_num)) x < 1 ↔ r i = true}

theorem reg_subset (r : Fin 6 → Bool) : reg r ⊆ goodSet := fun _ hx => hx.1

/-- The kind of the factor of an electron line with two momenta. -/
def pairWt (small : Bool) (p g : ℕ) (o : Fin 3) : Wt :=
  if p = 0 then .one else if small = true ∧ o ≠ 0 then .ball else outerWt small 0 p 0 0 g 0 0

/-- The power `p`, if the electron line is bounded in the way `o'`. -/
def charge (o o' : Fin 3) (p : ℕ) : ℕ := if o = o' then p else 0

/-- **The kinds of the factors** of the nine momenta. -/
def wts (P : Pat) (r : Fin 6 → Bool) (o₄ o₅ : Fin 3) : Fin 9 → Wt :=
  ![outerWt (r 0) (P.n 0) (P.n 4) 0 (P.h 0) (P.g 0) (charge o₄ 2 (P.n 7)) 1,
    outerWt (r 1) (P.n 1) 0 0 (P.h 1) (P.g 1) 0 0,
    outerWt (r 2) (P.n 2) (P.n 5) 0 (P.h 2) (P.g 2) (charge o₅ 2 (P.n 8)) 1,
    outerWt (r 3) (P.n 3) (P.n 6) (P.n 12) (P.h 3) (P.g 3)
      (charge o₄ 1 (P.n 7) + charge o₅ 1 (P.n 8)) 1,
    pairWt (r 4) (P.n 7) (P.g 4) o₄, pairWt (r 5) (P.n 8) (P.g 5) o₅,
    .large (2 * P.n 9 - P.g 6) 2, .large (2 * P.n 10 - P.g 7) 0, .large (2 * P.n 11 - P.g 8) 0]

/-- The condition for one of the first four momenta. -/
def OuterAdm (small : Bool) (n p m h g c : ℕ) : Prop :=
  if small then h ≤ 2 * n else h + g ≤ 2 * (n + p + m) ∧ c = 0

/-- The condition for an electron line with two momenta. -/
def PairAdm (small r r' : Bool) (p g : ℕ) (o : Fin 3) : Prop :=
  (p = 0 → g = 0) ∧ (small = false → o = 0 ∧ g ≤ 2 * p) ∧ (o = 1 → r = true) ∧ (o = 2 → r' = true)

/-- The conditions for the bound. -/
def Adm (P : Pat) (r : Fin 6 → Bool) (o₄ o₅ : Fin 3) : Prop :=
  OuterAdm (r 0) (P.n 0) (P.n 4) 0 (P.h 0) (P.g 0) (charge o₄ 2 (P.n 7)) ∧
  OuterAdm (r 1) (P.n 1) 0 0 (P.h 1) (P.g 1) 0 ∧
  OuterAdm (r 2) (P.n 2) (P.n 5) 0 (P.h 2) (P.g 2) (charge o₅ 2 (P.n 8)) ∧
  OuterAdm (r 3) (P.n 3) (P.n 6) (P.n 12) (P.h 3) (P.g 3)
    (charge o₄ 1 (P.n 7) + charge o₅ 1 (P.n 8)) ∧
  PairAdm (r 4) (r 3) (r 0) (P.n 7) (P.g 4) o₄ ∧ PairAdm (r 5) (r 3) (r 2) (P.n 8) (P.g 5) o₅ ∧
  P.g 6 < 2 * P.n 9 ∧ P.g 7 ≤ 2 * P.n 10 ∧ P.g 8 ≤ 2 * P.n 11

instance (b : Bool) (n p m h g c : ℕ) : Decidable (OuterAdm b n p m h g c) := by
  unfold OuterAdm
  infer_instance

instance (b r r' : Bool) (p g : ℕ) (o : Fin 3) : Decidable (PairAdm b r r' p g o) := by
  unfold PairAdm
  infer_instance

instance (P : Pat) (r : Fin 6 → Bool) (o₄ o₅ : Fin 3) : Decidable (Adm P r o₄ o₅) := by
  unfold Adm
  infer_instance

/-- The powers of an electron line with two momenta. -/
theorem dom_pairWt {S : Set Point} (hS : S ⊆ goodSet) {i : Fin 9} {b : Bool}
    (h1 : ∀ x ∈ S, (mom i x < 1 ↔ b = true)) (hi : i.val < 6) {I : Point → ℝ}
    (d1 : Dom S I fun x => pathElec (formMom i x.1)) {p g : ℕ} {o : Fin 3} {j l : Fin 9}
    (hj : o = 2 → Dom S I fun x => (spat j x)⁻¹) (hl : o = 1 → Dom S I fun x => (spat l x)⁻¹)
    (hd : p = 0 → g = 0) (hd' : b = false → o = 0 ∧ g ≤ 2 * p) {ε : ℝ} (hε : 0 ≤ ε) :
    Dom S (fun x => I x ^ p * big i x ^ g * (spat j x ^ charge o 2 p * spat l x ^ charge o 1 p))
      fun x => (pairWt b p g o).fac ε (formMom i x.1) := by
  by_cases hp : p = 0
  · obtain rfl := hd hp
    subst hp
    refine ⟨1, zero_le_one, fun x _ => ?_⟩
    simp [pairWt, charge, Wt.fac]
  by_cases ho : o = 0
  · subst ho
    have e : pairWt b p g 0 = outerWt b 0 p 0 0 g 0 0 := by simp [pairWt, hp]
    rw [e]
    refine (dom_outer hS h1 hi (.refl fun x _ => by positivity) d1
      (.refl fun x _ => by positivity) (n := 0) (p := p) (m := 0) (h := 0) (g := g) (c := 0)
      (k := 0) ?_ hε).congr (fun x _ => by simp [charge]) fun _ _ => rfl
    cases b
    · exact ⟨by have := (hd' rfl).2; omega, rfl⟩
    · exact Nat.zero_le _
  · have hb : b = true := by
      cases b
      · exact absurd (hd' rfl).1 ho
      · rfl
    subst hb
    have e : pairWt true p g o = .ball := by simp [pairWt, hp, ho]
    rw [e]
    have hs (x : Point) (hx : x ∈ S) : mom i x < 1 := (h1 x hx).2 rfl
    have e3 : Dom S (big i) fun _ => 1 := .of_bound (C := 2) (by norm_num)
      (fun x hx => zero_le_one.trans (Good.one_le_big (hS hx) i)) (fun _ _ => zero_le_one)
      fun x hx => by
        have := hs x hx
        have : big i x = 1 + mom i x := by simp [big, not_le.2 hi]
        linarith
    have key {q : Fin 9} (h : Dom S I fun x => (spat q x)⁻¹) :
        Dom S (fun x => I x ^ p * big i x ^ g * spat q x ^ p) fun _ => 1 := by
      refine (((h.pow p).mul (e3.pow g)).mul ((Dom.refl fun x _ => len_nonneg _).pow p)).congr
        (fun _ _ => rfl) fun x hx => ?_
      have h0 : spat q x ≠ 0 := ((hS hx).len q).ne'
      change _ = (spat q x)⁻¹ ^ p * 1 ^ g * spat q x ^ p
      rw [one_pow, mul_one, ← mul_pow, inv_mul_cancel₀ h0, one_pow]
    have ho' : o = 1 ∨ o = 2 := by omega
    rcases ho' with rfl | rfl
    · exact (key (hl rfl)).congr (fun x _ => by simp [charge]) fun x hx => fac_ball (hs x hx)
    · exact (key (hj rfl)).congr (fun x _ => by simp [charge]) fun x hx => fac_ball (hs x hx)

theorem prod_thirteen (f : Fin 13 → ℝ) : ∏ h, f h = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 *
    f 7 * f 8 * f 9 * f 10 * f 11 * f 12 := by
  simp only [Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul]
  rfl

theorem prod_nine (f : Fin 9 → ℝ) : ∏ h, f h = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 *
    f 7 * f 8 := by
  simp only [Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul]
  rfl

/-- **The bound of a product in a region.** -/
theorem dom_reg {M : ℝ} (hM : 1 / 2 < M) {P : Pat} {r : Fin 6 → Bool} {o₄ o₅ : Fin 3}
    (h : Adm P r o₄ o₅) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 12) :
    Dom (reg r) (total M ε P) fun x => (∏ i, (wts P r o₄ o₅ i).fac ε (formMom i x.1)) *
      (1 + x.2) ^ (-(2 * ε)) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  have hS := reg_subset r
  have hr (i : Fin 6) (x) (hx : x ∈ reg r) :
      mom (i.castLE (by norm_num)) x < 1 ↔ r i = true := hx.2 i
  have ph (l : Fin 13) (i : Fin 9) (hl : l.val < 4)
      (hi : ∀ k, momOf (coefC l) k = formMom i k) := (dom_photon (M := M) l i hl hi).mono hS
  have hm (l : Fin 13) (i : Fin 9) (k : Fin 4 → Fin 4 → ℝ)
      (e : (![k 0, k 1 - k 0, k 1, k 3, k 0, k 1, k 3, k 0 + k 3, k 1 + k 3, k 2, k 0 + k 2,
        k 1 + k 2, k 3] : Fin 13 → Fin 4 → ℝ) l =
        (![k 0, k 1 - k 0, k 1, k 3, k 0 + k 3, k 1 + k 3, k 2, k 0 + k 2, k 1 + k 2] :
          Fin 9 → Fin 4 → ℝ) i) : momOf (coefC l) k = formMom i k := by
    rw [momOf_coefC, formMom_eq, e]
  have bg (i : Fin 9) : Dom (reg r) (fun x => (big i x ^ 2)⁻¹) fun x => (big i x ^ 2)⁻¹ :=
    .refl fun x _ => by positivity
  have pe (i : Fin 9) : Dom (reg r) (fun x => pathElec (formMom i x.1))
      fun x => pathElec (formMom i x.1) := .refl fun x _ => pathElec_nonneg _
  have w0 (x : Point) := half_spat_nonneg 0 x
  have w2 (x : Point) := half_spat_nonneg 2 x
  have w3 (x : Point) := half_spat_nonneg 3 x
  have sq (i : Fin 9) (x : Point) : 0 ≤ ∑ μ, formMom i x.1 μ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e7 : Dom (reg r) (fun x => (reLine M 7 x)⁻¹) fun x => pathElec (formMom 4 x.1) :=
    (dom_elec fun x => (add_le_add le_rfl (half_spat_add (formMom_four x))).trans
      (le_line7 x)).mono hS
  have e8 : Dom (reg r) (fun x => (reLine M 8 x)⁻¹) fun x => pathElec (formMom 5 x.1) :=
    (dom_elec fun x => (add_le_add le_rfl (half_spat_add (formMom_five x))).trans
      (le_line8 x)).mono hS
  have hk1 : 0 ≤ ((1 : ℕ) : ℝ) * ε := by positivity
  -- the nine factors
  have d0 := dom_outer (i := 0) hS (hr 0) (by norm_num) (ph 0 0 (by norm_num) fun k => hm 0 0 k rfl)
    ((dom_elec (le_line4 (M := M))).mono hS) (bg _) (k := 1) a0 hε
  have d1 := dom_outer (i := 1) hS (hr 1) (by norm_num) (ph 1 1 (by norm_num) fun k => hm 1 1 k rfl)
    (pe _) (bg _) (k := 0) a1 hε
  have d2 := dom_outer (i := 2) hS (hr 2) (by norm_num) (ph 2 2 (by norm_num) fun k => hm 2 2 k rfl)
    ((dom_elec (le_line5 (M := M))).mono hS) (bg _) (k := 1) a2 hε
  have d3 := dom_outer (i := 3) hS (hr 3) (by norm_num) (ph 3 3 (by norm_num) fun k => hm 3 3 k rfl)
    ((dom_elec (le_line6 (M := M))).mono hS) ((dom_low (M := M)).mono hS) (k := 1) a3 hε
  have d4 := dom_pairWt (i := 4) hS (hr 4) (by norm_num) e7 (o := o₄) (j := 0) (l := 3)
    (fun h => dom_pair hS (fun x hx => (hr 0 x hx).2 (a4.2.2.2 h)) fun x => by
      linarith [le_line7 (M := M) x, w3 x, sq 4 x])
    (fun h => dom_pair hS (fun x hx => (hr 3 x hx).2 (a4.2.2.1 h)) fun x => by
      linarith [le_line7 (M := M) x, w0 x, sq 4 x]) a4.1 a4.2.1 hε
  have d5 := dom_pairWt (i := 5) hS (hr 5) (by norm_num) e8 (o := o₅) (j := 2) (l := 3)
    (fun h => dom_pair hS (fun x hx => (hr 2 x hx).2 (a5.2.2.2 h)) fun x => by
      linarith [le_line8 (M := M) x, w3 x, sq 5 x])
    (fun h => dom_pair hS (fun x hx => (hr 3 x hx).2 (a5.2.2.1 h)) fun x => by
      linarith [le_line8 (M := M) x, w2 x, sq 5 x]) a5.1 a5.2.1 hε
  have lo (l : Fin 13) (i : Fin 9) (hl : l = 9 ∨ l = 10 ∨ l = 11) (h6 : 6 ≤ i.val)
      (hi : ∀ k, momOf (coefC l) k = formMom i k) {n g : ℕ} (hd : g ≤ 2 * n) (k : ℕ)
      (hk : k * ε ≤ (2 * n - g : ℕ)) :
      Dom (reg r) (fun x => (reLine M l x)⁻¹ ^ n * big i x ^ g) fun x =>
        (Wt.large (2 * n - g) k).fac ε (formMom i x.1) * (1 + x.2) ^ (-(k * ε)) :=
    ((((dom_loop hM l i hl h6 hi).pow n).mul (Dom.refl fun x hx =>
      pow_nonneg (zero_le_one.trans (Good.one_le_big hx i)) g)).trans
        (dom_big_loop h6 hd k hε hk)).mono hS
  have d6 := lo 9 6 (by simp) (by norm_num) (fun k => hm 9 6 k rfl) a6.le 2 (by
    have : (1 : ℝ) ≤ (2 * P.n 9 - P.g 6 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt a6
    push_cast at this ⊢
    linarith)
  have d7 := lo 10 7 (by simp) (by norm_num) (fun k => hm 10 7 k rfl) a7 0 (by simp)
  have d8 := lo 11 8 (by simp) (by norm_num) (fun k => hm 11 8 k rfl) a8 0 (by simp)
  refine ((((((((d0.mul d1).mul d2).mul d3).mul d4).mul d5).mul d6).mul d7).mul d8).congr
    (fun x hx => ?_) fun x _ => ?_
  · have s0 : 0 < spat 0 x := (hS hx).len 0
    have s2 : 0 < spat 2 x := (hS hx).len 2
    have s3 : 0 < spat 3 x := (hS hx).len 3
    rw [total, prod_thirteen, prod_nine, Fin.prod_univ_four,
      Real.mul_rpow (by positivity) s3.le, Real.mul_rpow s0.le s2.le, pow_add]
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, Real.rpow_zero, pow_zero, mul_one,
      inv_one]
    have t0 := (pow_pos s0 (charge o₄ 2 (P.n 7))).ne'
    have t2 := (pow_pos s2 (charge o₅ 2 (P.n 8))).ne'
    have t3 := (pow_pos s3 (charge o₄ 1 (P.n 7))).ne'
    have t4 := (pow_pos s3 (charge o₅ 1 (P.n 8))).ne'
    change _ * ((mom 0 x ^ P.h 0 * mom 1 x ^ P.h 1 * mom 2 x ^ P.h 2 * mom 3 x ^ P.h 3) * _) * _ = _
    generalize spat 0 x ^ charge o₄ 2 (P.n 7) = c0 at *
    generalize spat 2 x ^ charge o₅ 2 (P.n 8) = c2 at *
    generalize spat 3 x ^ charge o₄ 1 (P.n 7) = c3 at *
    generalize spat 3 x ^ charge o₅ 1 (P.n 8) = c4 at *
    generalize spat 0 x ^ ε = f0
    generalize spat 2 x ^ ε = f2
    generalize spat 3 x ^ ε = f3
    have q0 : c0⁻¹ * c0 = 1 := inv_mul_cancel₀ t0
    have q2 : c2⁻¹ * c2 = 1 := inv_mul_cancel₀ t2
    have q3 : (c3 * c4)⁻¹ * (c3 * c4) = 1 := inv_mul_cancel₀ (mul_ne_zero t3 t4)
    generalize (reLine M 0 x)⁻¹ ^ P.n 0 = z0
    generalize (reLine M 1 x)⁻¹ ^ P.n 1 = z1
    generalize (reLine M 2 x)⁻¹ ^ P.n 2 = z2
    generalize (reLine M 3 x)⁻¹ ^ P.n 3 = z3
    generalize (reLine M 4 x)⁻¹ ^ P.n 4 = z4
    generalize (reLine M 5 x)⁻¹ ^ P.n 5 = z5
    generalize (reLine M 6 x)⁻¹ ^ P.n 6 = z6
    generalize (reLine M 7 x)⁻¹ ^ P.n 7 = z7
    generalize (reLine M 8 x)⁻¹ ^ P.n 8 = z8
    generalize (reLine M 9 x)⁻¹ ^ P.n 9 = z9
    generalize (reLine M 10 x)⁻¹ ^ P.n 10 = z10
    generalize (reLine M 11 x)⁻¹ ^ P.n 11 = z11
    generalize (reLine M 12 x)⁻¹ ^ P.n 12 = z12
    generalize c0⁻¹ = i0 at *
    generalize c2⁻¹ = i2 at *
    generalize (c3 * c4)⁻¹ = i3 at *
    symm
    calc _ = (z0 * z1 * z2 * z3 * z4 * z5 * z6 * z7 * z8 * z9 * z10 * z11 * z12 *
          ((mom 0 x ^ P.h 0 * mom 1 x ^ P.h 1 * mom 2 x ^ P.h 2 * mom 3 x ^ P.h 3) *
            (big 0 x ^ P.g 0 * big 1 x ^ P.g 1 * big 2 x ^ P.g 2 * big 3 x ^ P.g 3 *
              big 4 x ^ P.g 4 * big 5 x ^ P.g 5 * big 6 x ^ P.g 6 * big 7 x ^ P.g 7 *
                big 8 x ^ P.g 8)) * (f0 * f2 * f3)) * ((i0 * c0) * (i2 * c2) *
                  (i3 * (c3 * c4))) := by ring
      _ = _ := by rw [q0, q2, q3, mul_one, mul_one, mul_one]
  · rw [prod_nine]
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one, Nat.cast_ofNat]
    simp only [wts]
    simp only [Matrix.cons_val]
    ring

end QED.FourLoop.LoopC.Path

end
