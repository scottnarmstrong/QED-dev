/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import QED.ThreeLoopE.SetEF3jDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The interpolated kernel of f3j

The forest terms of f3j use four exponents, which differ only in two shifts: `α₂ α₅ / V` in the
line 4 and `α₁ (1 - Y)` in the line 3. With a factor `s` and a factor `t` in front of these shifts
they are the corners of a square. This file defines the blocks and the monomials at `(s, t)` and
differentiates the kernel times a monomial in `s` and in `t`: the result is again a finite sum of
kernels times monomials.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

/-! ### Blocks at the interpolation parameters -/

/-- The shift of line 4. -/
@[expose] noncomputable def jdDel (α : Fin 6 → ℝ) : ℝ := α 2 * α 5 / jV α

/-- The electron parameter of the second block. -/
@[expose] noncomputable def jdB (s : ℝ) (α : Fin 6 → ℝ) : ℝ := α 4 + s * jdDel α

/-- The second block. -/
@[expose] noncomputable def jdW (s : ℝ) (α : Fin 6 → ℝ) : ℝ := α 1 + jdB s α

/-- The electron parameter of the outer block. -/
@[expose] noncomputable def jdC (s t : ℝ) (α : Fin 6 → ℝ) : ℝ :=
  α 3 + t * (α 1 * jdB s α / jdW s α)

/-- The outer block. -/
@[expose] noncomputable def jdT (s t : ℝ) (α : Fin 6 → ℝ) : ℝ := α 0 + jdC s t α

/-- The exponent. -/
@[expose] noncomputable def jdPhi (s t : ℝ) (α : Fin 6 → ℝ) : ℝ :=
  α 5 ^ 2 / jV α + jdB s α ^ 2 / jdW s α + jdC s t α ^ 2 / jdT s t α

/-- The kernel `(V W T) ^ (-d / 2) exp (-Φ)`. -/
@[expose] noncomputable def jdKer (d : ℂ) (s t : ℝ) (α : Fin 6 → ℝ) : ℂ :=
  Complex.exp (-(d / 2) * (Real.log (jV α) + Real.log (jdW s α) + Real.log (jdT s t α) : ℝ) -
    (jdPhi s t α : ℝ))

/-- Exponents of `V⁻¹, W⁻¹, T⁻¹`, of `x, 1 - x`, of `y, 1 - y`, of `z`, and of `t`. -/
structure JMon where
  /-- power of `V⁻¹` -/
  i : ℤ
  /-- power of `W⁻¹` -/
  j : ℤ
  /-- power of `T⁻¹` -/
  k : ℤ
  /-- power of `x` -/
  a : ℤ
  /-- power of `1 - x` -/
  a' : ℤ
  /-- power of `y` -/
  b : ℤ
  /-- power of `1 - y` -/
  b' : ℤ
  /-- power of `z` -/
  c : ℤ
  /-- power of the interpolation parameter `t` -/
  n : ℕ
  deriving DecidableEq

/-- The value of a monomial without its power of `t`. -/
@[expose] noncomputable def jdMon (m : JMon) (s t : ℝ) (α : Fin 6 → ℝ) : ℝ :=
  (jV α)⁻¹ ^ m.i * (jdW s α)⁻¹ ^ m.j * (jdT s t α)⁻¹ ^ m.k *
    ((α 5 / jV α) ^ m.a * (α 2 / jV α) ^ m.a') *
    ((jdB s α / jdW s α) ^ m.b * (α 1 / jdW s α) ^ m.b') * (jdC s t α / jdT s t α) ^ m.c

/-- The kernel times a monomial. -/
@[expose] noncomputable def jdK (d : ℂ) (m : JMon) (s t : ℝ) (α : Fin 6 → ℝ) : ℂ :=
  ((t ^ m.n * jdMon m s t α : ℝ) : ℂ) * jdKer d s t α

variable {α : Fin 6 → ℝ} {s t : ℝ}

theorem jdV_pos (h : ∀ i, 0 < α i) : 0 < jV α := add_pos (h 2) (h 5)

theorem jdDel_pos (h : ∀ i, 0 < α i) : 0 < jdDel α := div_pos (mul_pos (h 2) (h 5)) (jdV_pos h)

theorem jdB_pos (h : ∀ i, 0 < α i) (hs : 0 ≤ s) : 0 < jdB s α :=
  add_pos_of_pos_of_nonneg (h 4) (mul_nonneg hs (jdDel_pos h).le)

theorem jdW_pos (h : ∀ i, 0 < α i) (hs : 0 ≤ s) : 0 < jdW s α := add_pos (h 1) (jdB_pos h hs)

theorem jdC_pos (h : ∀ i, 0 < α i) (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 < jdC s t α :=
  add_pos_of_pos_of_nonneg (h 3) (mul_nonneg ht
    (div_pos (mul_pos (h 1) (jdB_pos h hs)) (jdW_pos h hs)).le)

theorem jdT_pos (h : ∀ i, 0 < α i) (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 < jdT s t α :=
  add_pos (h 0) (jdC_pos h hs ht)

theorem jdMon_pos (h : ∀ i, 0 < α i) (hs : 0 ≤ s) (ht : 0 ≤ t) (m : JMon) :
    0 < jdMon m s t α := by
  have := jdV_pos h; have := jdB_pos h hs; have := jdW_pos h hs; have := jdC_pos h hs ht
  have := jdT_pos h hs ht; have := h 1; have := h 2; have := h 5
  unfold jdMon; positivity

/-! ### Derivatives -/

/-- The product of two monomials. -/
@[expose] def JMon.mul (m e : JMon) : JMon :=
  ⟨m.i + e.i, m.j + e.j, m.k + e.k, m.a + e.a, m.a' + e.a', m.b + e.b, m.b' + e.b', m.c + e.c,
    m.n + e.n⟩

/-- The terms of the derivative in `s`. The common factor is `V x (1 - x)`. -/
@[expose] noncomputable def jdDs (d : ℂ) (m : JMon) : List (ℂ × JMon) :=
  [(-(d / 2) - m.j - m.b', m.mul ⟨-1, 1, 0, 1, 1, 0, 0, 0, 0⟩),
   (m.b, m.mul ⟨-1, 1, 0, 1, 1, -1, 1, 0, 0⟩),
   (-2, m.mul ⟨-1, 0, 0, 1, 1, 1, 0, 0, 0⟩),
   (1, m.mul ⟨-1, 0, 0, 1, 1, 2, 0, 0, 0⟩),
   (-(d / 2) - m.k - m.c, m.mul ⟨-1, 0, 1, 1, 1, 0, 2, 0, 1⟩),
   (m.c, m.mul ⟨-1, 0, 1, 1, 1, 0, 2, -1, 1⟩),
   (-2, m.mul ⟨-1, 0, 0, 1, 1, 0, 2, 1, 1⟩),
   (1, m.mul ⟨-1, 0, 0, 1, 1, 0, 2, 2, 1⟩)]

/-- The terms of the derivative in `t` of a monomial without power of `t`. The common factor is
`W y (1 - y)`. -/
@[expose] noncomputable def jdDt (d : ℂ) (m : JMon) : List (ℂ × JMon) :=
  [(-(d / 2) - m.k - m.c, m.mul ⟨0, -1, 1, 0, 0, 1, 1, 0, 0⟩),
   (m.c, m.mul ⟨0, -1, 1, 0, 0, 1, 1, -1, 0⟩),
   (-2, m.mul ⟨0, -1, 0, 0, 0, 1, 1, 1, 0⟩),
   (1, m.mul ⟨0, -1, 0, 0, 0, 1, 1, 2, 0⟩)]

/-- The value of a list of terms. -/
@[expose] noncomputable def jdSum (d : ℂ) (L : List (ℂ × JMon)) (s t : ℝ) (α : Fin 6 → ℝ) : ℂ :=
  (L.map fun p => p.1 * jdK d p.2 s t α).sum

private theorem ld_mul {f g : ℝ → ℝ} {l m x : ℝ} (hf : HasDerivAt f (f x * l) x)
    (hg : HasDerivAt g (g x * m) x) :
    HasDerivAt (fun r => f r * g r) (f x * g x * (l + m)) x :=
  (hf.mul hg).congr_deriv (by ring)

private theorem ld_div {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (h0 : 0 < f x) (h1 : 0 < g x) :
    HasDerivAt (fun r => f r / g r) (f x / g x * (f' / f x - g' / g x)) x :=
  (hf.div hg h1.ne').congr_deriv (by have := h0.ne'; have := h1.ne'; field_simp)

private theorem ld_inv {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) (h1 : 0 < g x) :
    HasDerivAt (fun r => (g r)⁻¹) ((g x)⁻¹ * (-(g' / g x))) x :=
  (hg.inv h1.ne').congr_deriv (by have := h1.ne'; field_simp)

private theorem ld_zpow {f : ℝ → ℝ} {l x : ℝ} (hf : HasDerivAt f (f x * l) x) (h0 : 0 < f x)
    (n : ℤ) : HasDerivAt (fun r => f r ^ n) (f x ^ n * (n * l)) x := by
  refine ((hasDerivAt_zpow n (f x) (Or.inl h0.ne')).comp x hf).congr_deriv ?_
  rw [zpow_sub_one₀ h0.ne']; have := h0.ne'; field_simp

/-- The derivative of the kernel times a monomial, for moving `W, T, b, c`. -/
private theorem hasDerivAt_core {W T B C : ℝ → ℝ} {W' T' B' C' r : ℝ} (d : ℂ) (m : JMon)
    (a₁ v e₀ q : ℝ) (ha : 0 < a₁)
    (hW : HasDerivAt W W' r) (hT : HasDerivAt T T' r) (hB : HasDerivAt B B' r)
    (hC : HasDerivAt C C' r) (pW : 0 < W r) (pT : 0 < T r) (pB : 0 < B r) (pC : 0 < C r) :
    HasDerivAt (fun r => ((q * ((W r)⁻¹ ^ m.j * (T r)⁻¹ ^ m.k *
        ((B r / W r) ^ m.b * (a₁ / W r) ^ m.b') * (C r / T r) ^ m.c) : ℝ) : ℂ) *
        Complex.exp (-(d / 2) * (v + Real.log (W r) + Real.log (T r) : ℝ) -
          (e₀ + B r ^ 2 / W r + C r ^ 2 / T r : ℝ)))
      ((((q * ((W r)⁻¹ ^ m.j * (T r)⁻¹ ^ m.k *
        ((B r / W r) ^ m.b * (a₁ / W r) ^ m.b') * (C r / T r) ^ m.c) : ℝ) : ℂ) *
        Complex.exp (-(d / 2) * (v + Real.log (W r) + Real.log (T r) : ℝ) -
          (e₀ + B r ^ 2 / W r + C r ^ 2 / T r : ℝ))) *
        (((-m.j * (W' / W r) - m.k * (T' / T r) + m.b * (B' / B r - W' / W r) -
          m.b' * (W' / W r) + m.c * (C' / C r - T' / T r) : ℝ) : ℂ) -
          (d / 2) * ((W' / W r + T' / T r : ℝ) : ℂ) -
          (((2 * B r * B' * W r - B r ^ 2 * W') / W r ^ 2 +
            (2 * C r * C' * T r - C r ^ 2 * T') / T r ^ 2 : ℝ) : ℂ))) r := by
  have w1 := ld_zpow (ld_inv hW pW) (inv_pos.2 pW) m.j
  have t1 := ld_zpow (ld_inv hT pT) (inv_pos.2 pT) m.k
  have b1 := ld_zpow (ld_div hB hW pB pW) (div_pos pB pW) m.b
  have b2 := ld_zpow (ld_div (hasDerivAt_const r a₁) hW ha pW) (div_pos ha pW) m.b'
  have c1 := ld_zpow (ld_div hC hT pC pT) (div_pos pC pT) m.c
  have hR := ((ld_mul (ld_mul (ld_mul w1 t1) (ld_mul b1 b2)) c1).const_mul q).ofReal_comp
  have hL : HasDerivAt (fun r => ((v + Real.log (W r) + Real.log (T r) : ℝ) : ℂ))
      ((W' / W r + T' / T r : ℝ) : ℂ) r :=
    (((hW.log pW.ne').const_add v).add (hT.log pT.ne')).ofReal_comp
  have hq (F G : ℝ → ℝ) (F' G' : ℝ) (hF : HasDerivAt F F' r) (hG : HasDerivAt G G' r)
      (h0 : G r ≠ 0) :
      HasDerivAt (fun r => F r ^ 2 / G r) ((2 * F r * F' * G r - F r ^ 2 * G') / G r ^ 2) r := by
    refine ((hF.pow 2).div hG h0).congr_deriv ?_
    simp
  have hE : HasDerivAt (fun r => ((e₀ + B r ^ 2 / W r + C r ^ 2 / T r : ℝ) : ℂ))
      (((2 * B r * B' * W r - B r ^ 2 * W') / W r ^ 2 +
        (2 * C r * C' * T r - C r ^ 2 * T') / T r ^ 2 : ℝ) : ℂ) r :=
    (((hq B W B' W' hB hW pW.ne').const_add e₀).add (hq C T C' T' hC hT pT.ne')).ofReal_comp
  have hX := (hL.const_mul (-(d / 2))).fun_sub hE |>.cexp
  refine (hR.mul hX).congr_deriv ?_
  rw [zero_div]
  generalize Complex.exp _ = X
  push_cast
  ring

/-- The exponential of the kernel in the form used for differentiation. -/
private theorem jdK_eq (d : ℂ) (m : JMon) (s t : ℝ) (α : Fin 6 → ℝ) :
    jdK d m s t α = ((t ^ m.n * ((jV α)⁻¹ ^ m.i * ((α 5 / jV α) ^ m.a * (α 2 / jV α) ^ m.a')) *
      ((jdW s α)⁻¹ ^ m.j * (jdT s t α)⁻¹ ^ m.k *
        ((jdB s α / jdW s α) ^ m.b * (α 1 / jdW s α) ^ m.b') *
          (jdC s t α / jdT s t α) ^ m.c) : ℝ) : ℂ) *
      Complex.exp (-(d / 2) * (Real.log (jV α) + Real.log (jdW s α) + Real.log (jdT s t α) : ℝ) -
        (α 5 ^ 2 / jV α + jdB s α ^ 2 / jdW s α + jdC s t α ^ 2 / jdT s t α : ℝ)) := by
  unfold jdK jdMon jdKer jdPhi
  congr 2
  ring

theorem jdK_mul (d : ℂ) (m e : JMon) (h : ∀ i, 0 < α i) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    jdK d (m.mul e) s t α = ((t ^ e.n * jdMon e s t α : ℝ) : ℂ) * jdK d m s t α := by
  have pV := (jdV_pos h).ne'; have pB := (jdB_pos h hs).ne'; have pW := (jdW_pos h hs).ne'
  have pC := (jdC_pos h hs ht).ne'; have pT := (jdT_pos h hs ht).ne'
  have p1 := (h 1).ne'; have p2 := (h 2).ne'; have p5 := (h 5).ne'
  have e1 : jdMon (m.mul e) s t α = jdMon m s t α * jdMon e s t α := by
    unfold jdMon JMon.mul
    rw [zpow_add₀ (inv_ne_zero pV), zpow_add₀ (inv_ne_zero pW), zpow_add₀ (inv_ne_zero pT),
      zpow_add₀ (div_ne_zero p5 pV), zpow_add₀ (div_ne_zero p2 pV), zpow_add₀ (div_ne_zero pB pW),
      zpow_add₀ (div_ne_zero p1 pW), zpow_add₀ (div_ne_zero pC pT)]
    ring
  rw [jdK, jdK, e1, show (m.mul e).n = m.n + e.n from rfl, pow_add]
  push_cast
  ring

/-- **The derivative in `s`.** -/
theorem hasDerivAt_jdK_s (d : ℂ) (m : JMon) (h : ∀ i, 0 < α i) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasDerivAt (fun r => jdK d m r t α) (jdSum d (jdDs d m) s t α) s := by
  have pV := jdV_pos h; have pB := jdB_pos h hs; have pW := jdW_pos h hs
  have pC := jdC_pos h hs ht; have pT := jdT_pos h hs ht
  have p1 := h 1; have p2 := h 2; have p5 := h 5
  have hB : HasDerivAt (fun r => jdB r α) (jdDel α) s := by
    simpa [jdB] using ((hasDerivAt_id s).mul_const (jdDel α)).const_add (α 4)
  have hW : HasDerivAt (fun r => jdW r α) (jdDel α) s := hB.const_add (α 1)
  have hC : HasDerivAt (fun r => jdC r t α) (t * (α 1 / jdW s α) ^ 2 * jdDel α) s := by
    refine ((((hB.const_mul (α 1)).div hW pW.ne').const_mul t).const_add (α 3)).congr_deriv ?_
    have := pW.ne'
    have e : jdW s α = α 1 + jdB s α := rfl
    field_simp
    rw [e]; ring
  have hT : HasDerivAt (fun r => jdT r t α) (t * (α 1 / jdW s α) ^ 2 * jdDel α) s :=
    hC.const_add (α 0)
  have key := hasDerivAt_core d m (α 1) (Real.log (jV α)) (α 5 ^ 2 / jV α)
    (t ^ m.n * ((jV α)⁻¹ ^ m.i * ((α 5 / jV α) ^ m.a * (α 2 / jV α) ^ m.a')))
    p1 hW hT hB hC pW pT pB pC
  simp only [← jdK_eq] at key
  refine key.congr_deriv ?_
  simp only [jdSum, jdDs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    jdK_mul d m _ h hs ht]
  generalize jdK d m s t α = K
  have e : jdW s α = α 1 + jdB s α := rfl
  have hD : jdDel α = α 2 * α 5 / jV α := rfl
  simp only [jdMon, hD, zpow_neg, zpow_ofNat, pow_zero, pow_one]
  have qV : (jV α : ℂ) ≠ 0 := by exact_mod_cast pV.ne'
  have qT : (jdT s t α : ℂ) ≠ 0 := by exact_mod_cast pT.ne'
  have qC : (jdC s t α : ℂ) ≠ 0 := by exact_mod_cast pC.ne'
  have qB : (jdB s α : ℂ) ≠ 0 := by exact_mod_cast pB.ne'
  have qW : (α 1 : ℂ) + jdB s α ≠ 0 := by rw [e] at pW; exact_mod_cast pW.ne'
  have q1 : (α 1 : ℂ) ≠ 0 := by exact_mod_cast p1.ne'
  rw [e]
  push_cast
  field_simp
  ring

/-- **The derivative in `t`** of a monomial without power of `t`. -/
theorem hasDerivAt_jdK_t (d : ℂ) (m : JMon) (hn : m.n = 0) (h : ∀ i, 0 < α i) (hs : 0 ≤ s)
    (ht : 0 ≤ t) : HasDerivAt (fun r => jdK d m s r α) (jdSum d (jdDt d m) s t α) t := by
  have pV := jdV_pos h; have pB := jdB_pos h hs; have pW := jdW_pos h hs
  have pC := jdC_pos h hs ht; have pT := jdT_pos h hs ht
  have p1 := h 1; have p2 := h 2; have p5 := h 5
  have hC : HasDerivAt (fun r => jdC s r α) (α 1 * jdB s α / jdW s α) t := by
    simpa [jdC] using ((hasDerivAt_id t).mul_const (α 1 * jdB s α / jdW s α)).const_add (α 3)
  have hT : HasDerivAt (fun r => jdT s r α) (α 1 * jdB s α / jdW s α) t := hC.const_add (α 0)
  have key := hasDerivAt_core d m (α 1) (Real.log (jV α)) (α 5 ^ 2 / jV α)
    ((jV α)⁻¹ ^ m.i * ((α 5 / jV α) ^ m.a * (α 2 / jV α) ^ m.a'))
    p1 (hasDerivAt_const t (jdW s α)) hT (hasDerivAt_const t (jdB s α)) hC pW pT pB pC
  have hq (r : ℝ) := jdK_eq d m s r α
  simp only [hn, pow_zero, one_mul] at hq
  simp only [← hq] at key
  refine key.congr_deriv ?_
  simp only [jdSum, jdDt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    jdK_mul d m _ h hs ht]
  generalize jdK d m s t α = K
  simp only [jdMon, zpow_neg, zpow_ofNat, pow_zero]
  have qT : (jdT s t α : ℂ) ≠ 0 := by exact_mod_cast pT.ne'
  have qC : (jdC s t α : ℂ) ≠ 0 := by exact_mod_cast pC.ne'
  have qW : (jdW s α : ℂ) ≠ 0 := by exact_mod_cast pW.ne'
  push_cast
  field_simp
  ring

end QED.ThreeLoopE.SetEF3j
