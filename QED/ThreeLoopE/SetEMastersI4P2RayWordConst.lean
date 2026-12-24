/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayLimitValue
public import QED.ThreeLoopE.SetEMastersI4P2RayWordTree

/-!
# Set (e), master I₄: integer constants of the sector words

The constant term of the endpoint expansion of a word of length `n` is an
integer times the zeta constant of weight `n`. The pure logarithms of the
endpoint formula do not contribute, so the integer is a short product of
two-root endpoint constants.
-/

@[expose] public section

open Set Real Filter Topology Polynomial
open QED.Polylog

namespace QED.ThreeLoopE

open QED.Polylog.HPL (Letter)

/-- Structure constants: `ζ_m * ζ_n = k * ζ_(m + n)` for `m + n ≤ 4`. -/
def i4P2RayZetaMul : ℕ → ℕ → ℤ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | 2, 2 => 10
  | _ + 1, _ + 1 => 0

theorem i4_p2_ray_zeta_mul {m n : ℕ} (h : m + n ≤ 4) :
    i4P2RayZeta m * i4P2RayZeta n = i4P2RayZetaMul m n * i4P2RayZeta (m + n) := by
  have hm : m ≤ 4 := by omega
  have hn : n ≤ 4 := by omega
  interval_cases m <;> interval_cases n <;> first
    | omega
    | (norm_num [i4P2RayZeta, i4P2RayZetaMul]; try ring)

/-- Two-root endpoint words as multiples of the zeta constant of their weight. -/
def i4P2RayEndpointInt : List Letter → ℤ
  | [] => 1
  | [.zero, .one] => -1
  | [.one, .zero] => 1
  | [.zero, .zero, .one] => -1
  | [.zero, .one, .zero] => 2
  | [.zero, .one, .one] => 1
  | [.one, .zero, .zero] => -1
  | [.one, .zero, .one] => -2
  | [.one, .one, .zero] => 1
  | [.zero, .zero, .zero, .one] => -4
  | [.zero, .zero, .one, .zero] => 12
  | [.zero, .zero, .one, .one] => 1
  | [.zero, .one, .zero, .zero] => -12
  | [.zero, .one, .zero, .one] => 3
  | [.zero, .one, .one, .zero] => -5
  | [.zero, .one, .one, .one] => -4
  | [.one, .zero, .zero, .zero] => 4
  | [.one, .zero, .zero, .one] => -5
  | [.one, .zero, .one, .zero] => 7
  | [.one, .zero, .one, .one] => 12
  | [.one, .one, .zero, .zero] => -1
  | [.one, .one, .zero, .one] => -12
  | [.one, .one, .one, .zero] => 4
  | _ => 0

/-- The monomial of a multiple of a zeta constant. -/
def i4P2RayMono (c : ℤ) (n : ℕ) : I4RayLogPoly :=
  if c = 0 then 0 else match n with
  | 0 => ⟨[(c, 0, 0, 0)]⟩
  | 2 => ⟨[(c / 6, 0, 1, 0)]⟩
  | 3 => ⟨[(c, 0, 0, 1)]⟩
  | 4 => ⟨[(c / 360, 0, 2, 0)]⟩
  | _ => 0

private theorem i4_p2_ray_mono_value (c : ℤ) (n : ℕ) :
    (i4P2RayMono c n).toPoly = C (c * i4P2RayZeta n) := by
  unfold i4P2RayMono
  split_ifs with h
  · simp [h, I4RayLogPoly.toPoly_zero]
  · split <;> simp only [I4RayLogPoly.toPoly, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, I4RayLogPoly.termPoly, pow_zero, pow_one, mul_one, add_zero,
      i4P2RayZeta, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    · congr 1; ring
    · congr 1; ring
    · simp only [mul_zero, map_zero]
      rfl

private theorem i4_p2_ray_endpoint_mono {w : List Letter} (hw : w.length ≤ 4) :
    i4RayEndpoint w = i4P2RayMono (i4P2RayEndpointInt w) w.length := by
  match w, hw with
  | [], _ => decide +kernel
  | [a], _ => cases a <;> decide +kernel
  | [a, b], _ => cases a <;> cases b <;> decide +kernel
  | [a, b, c], _ => cases a <;> cases b <;> cases c <;> decide +kernel
  | [a, b, c, d], _ => cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem i4_p2_ray_endpoint_int {w : List Letter} (hw : w.length ≤ 4) :
    (i4P2RayEndpointInt w : ℝ) * i4P2RayZeta w.length =
      i4OuterTwoRootEndpoint Letter.zero Letter.one w := by
  have h := i4_ray_endpoint_value hw
  rw [i4_p2_ray_endpoint_mono hw, i4_p2_ray_mono_value] at h
  exact C_injective h

variable {α : Type*}

/-- Product of two graded integer functionals; `m` letters of the first have been read. -/
def i4P2RayConv (m : ℕ) (f g : List α → ℤ) : List α → ℤ
  | [] => f [] * g []
  | a :: w => i4P2RayZetaMul m (w.length + 1) * (f [] * g (a :: w)) +
      i4P2RayConv (m + 1) (fun u => f (a :: u)) g w

private theorem i4_p2_ray_conv_value {m : ℕ} {f g : List α → ℤ} {F G : List α → ℝ}
    (w : List α) (hm : m + w.length ≤ 4)
    (hf : ∀ u, m + u.length ≤ 4 → (f u : ℝ) * i4P2RayZeta (m + u.length) = F u)
    (hg : ∀ u, u.length ≤ 4 → (g u : ℝ) * i4P2RayZeta u.length = G u) :
    (i4P2RayConv m f g w : ℝ) * i4P2RayZeta (m + w.length) = i4LimConv F G w := by
  induction w generalizing m f F with
  | nil =>
    have h₁ := hf [] hm
    have h₂ := hg [] (Nat.zero_le _)
    have h₀ : i4P2RayZeta 0 = 1 := rfl
    simp only [List.length_nil, add_zero, h₀, mul_one] at h₁ h₂
    simp only [i4P2RayConv, i4LimConv, ← h₁, ← h₂, Int.cast_mul, List.length_nil, add_zero]
    ring
  | cons a w ih =>
    simp only [List.length_cons] at hm ⊢
    have h₁ := hf [] (by simp only [List.length_nil]; omega)
    have h₂ := hg (a :: w) (by simp only [List.length_cons]; omega)
    have h₃ := i4_p2_ray_zeta_mul hm
    have h₄ := ih (m := m + 1) (f := fun u => f (a :: u)) (F := fun u => F (a :: u))
      (by omega) (fun u hu => by
        have h := hf (a :: u) (by simp only [List.length_cons]; omega)
        rwa [List.length_cons, ← add_assoc, add_right_comm] at h)
    rw [add_right_comm, add_assoc] at h₄
    simp only [List.length_nil, add_zero] at h₁
    simp only [List.length_cons] at h₂
    simp only [i4P2RayConv, i4LimConv, ← h₁, ← h₂, ← h₄, Int.cast_add, Int.cast_mul]
    linear_combination (-(f [] : ℝ) * g (a :: w)) * h₃

private theorem i4_p2_ray_pull_value {p q : α → ℤ} {f : List Letter → ℤ} {F : List Letter → ℝ}
    {Z : ℝ} (w : List α) (hf : ∀ u, u.length = w.length → (f u : ℝ) * Z = F u) :
    ((i4LimPull Letter.zero Letter.one p q f w : ℤ) : ℝ) * Z =
      i4LimPull Letter.zero Letter.one (fun e => (p e : ℝ)) (fun e => (q e : ℝ)) F w := by
  induction w generalizing f F with
  | nil => exact hf [] rfl
  | cons a w ih =>
    simp only [i4LimPull, Int.cast_add, Int.cast_mul]
    rw [← ih fun u hu => hf (.zero :: u) (by simp [hu]),
      ← ih fun u hu => hf (.one :: u) (by simp [hu])]
    ring

private theorem i4_p2_ray_rev_value {f : List α → ℤ} {F : List α → ℝ} {Z : ℝ} (v w : List α)
    (hf : ∀ u, u.length = v.length + w.length → (f u : ℝ) * Z = F u) :
    ((i4LimRev f v w : ℤ) : ℝ) * Z = i4LimRev F v w := by
  induction w generalizing v with
  | nil => exact hf v rfl
  | cons a w ih =>
    simp only [i4LimRev, Int.cast_neg, neg_mul]
    rw [ih (a :: v) fun u hu => hf u (by simp only [List.length_cons] at hu ⊢; omega)]

private theorem i4_p2_ray_conv_value_zero {f g : List α → ℤ} {F G : List α → ℝ}
    (w : List α) (hw : w.length ≤ 4)
    (hf : ∀ u, u.length ≤ 4 → (f u : ℝ) * i4P2RayZeta u.length = F u)
    (hg : ∀ u, u.length ≤ 4 → (g u : ℝ) * i4P2RayZeta u.length = G u) :
    (i4P2RayConv 0 f g w : ℝ) * i4P2RayZeta w.length = i4LimConv F G w := by
  have h := i4_p2_ray_conv_value (m := 0) (F := F) (G := G) w (by omega)
    (fun u hu => by rw [zero_add] at hu ⊢; exact hf u hu) hg
  rwa [zero_add] at h

private theorem i4_p2_ray_pull_endpoint (p q : α → ℤ) (u : List α) (hu : u.length ≤ 4) :
    ((i4LimPull Letter.zero Letter.one p q i4P2RayEndpointInt u : ℤ) : ℝ) *
      i4P2RayZeta u.length = i4LimPull Letter.zero Letter.one (fun e => (p e : ℝ))
        (fun e => (q e : ℝ)) (i4OuterTwoRootEndpoint Letter.zero Letter.one) u :=
  i4_p2_ray_pull_value u fun v hv => by
    rw [← hv]
    exact i4_p2_ray_endpoint_int (by omega)

private theorem i4_lim_conv_log_coeff (S : α → Bool) (κ : ℝ) (P : List α → ℝ) (w : List α) :
    i4LimConv (fun u => (i4LimLog S κ u).coeff 0) P w = P w := by
  have hc (a : α) (u : List α) : (i4LimLog S κ (a :: u)).coeff 0 = 0 := by
    simp only [i4LimLog, i4LimExp, List.map_cons, List.prod_cons]
    split_ifs <;> simp [mul_coeff_zero]
  cases w with
  | nil => simp [i4LimConv, i4_lim_log_nil]
  | cons a w =>
    have h := i4_lim_conv_mul_left (0 : ℝ) (fun _ => 0) P w
    simp only [zero_mul] at h
    simp [i4LimConv, i4_lim_log_nil, hc, h]

private theorem i4_lim_conv_coeff (P Q : List α → Polynomial ℝ) (w : List α) :
    (i4LimConv P Q w).coeff 0 =
      i4LimConv (fun u => (P u).coeff 0) (fun u => (Q u).coeff 0) w :=
  i4_lim_conv_hom (φ := fun R : Polynomial ℝ => R.coeff 0) (fun _ _ => coeff_add _ _ _)
    mul_coeff_zero P Q w

private theorem i4_lim_pull_coeff (p q : α → ℝ) (F : List Letter → ℝ) (w : List α) :
    (i4LimPull Letter.zero Letter.one (fun e => C (p e)) (fun e => C (q e))
      (fun u => C (F u)) w).coeff 0 = i4LimPull Letter.zero Letter.one p q F w := by
  rw [i4_lim_pull_hom (φ := fun R : Polynomial ℝ => R.coeff 0) (fun _ _ => coeff_add _ _ _)
    mul_coeff_zero]
  simp only [coeff_C_zero]

/-- Integer constants collected over a list of scales. -/
def i4P2RayFoldConst : List (α → I4LimKind) → List α → ℤ
  | [] => fun w => if w.isEmpty then 1 else 0
  | k :: ks => i4P2RayConv 0 (i4LimPull Letter.zero Letter.one (fun e => (k e).lowCoeff)
      (fun e => (k e).negCoeff) i4P2RayEndpointInt) (i4P2RayFoldConst ks)

private theorem i4_p2_ray_low_cast (k : I4LimKind) : ((k.lowCoeff : ℤ) : ℝ) = k.lowCoeff := by
  cases k <;> simp [I4LimKind.lowCoeff]

private theorem i4_p2_ray_merge_cast (k : I4LimKind) :
    ((k.mergeCoeff : ℤ) : ℝ) = k.mergeCoeff := by
  cases k <;> simp [I4LimKind.mergeCoeff]

private theorem i4_p2_ray_neg_cast (k : I4LimKind) : ((k.negCoeff : ℤ) : ℝ) = k.negCoeff := by
  cases k <;> simp [I4LimKind.negCoeff]

private theorem i4_p2_ray_fold_const (n : ℕ) (ks : List (α → I4LimKind)) (w : List α)
    (hw : w.length ≤ 4) : (i4P2RayFoldConst ks w : ℝ) * i4P2RayZeta w.length =
      (i4LimFold Letter.zero Letter.one n ks w).coeff 0 := by
  induction ks generalizing n w with
  | nil =>
    cases w with
    | nil => simp [i4P2RayFoldConst, i4LimFold, i4_lim_log_nil, i4P2RayZeta]
    | cons a w => simp [i4P2RayFoldConst, i4LimFold, i4_lim_log_zero_cons]
  | cons k ks ih =>
    have h := i4_p2_ray_conv_value_zero w hw
      (i4_p2_ray_pull_endpoint (fun e => (k e).lowCoeff) (fun e => (k e).negCoeff))
      (fun u hu => ih (n + 1) u hu)
    simp only [i4P2RayFoldConst, i4LimFold, i4LimStage, i4_lim_conv_coeff, i4_lim_conv_log_coeff,
      i4_lim_pull_coeff]
    rw [h]
    simp only [i4_p2_ray_low_cast, i4_p2_ray_neg_cast]

/-- The integer constant of a sector word at the lower ray. -/
def i4P2RayConst (j : I4ReciprocalSector) : List I4OuterRoot → ℤ :=
  i4P2RayConv 0 (i4LimRev (i4P2RayFoldConst j.finishScales) [])
    (i4P2RayConv 0 (i4LimPull Letter.zero Letter.one (fun e => (j.limitKind e).lowCoeff)
        (fun e => (j.limitKind e).mergeCoeff) i4P2RayEndpointInt)
      (i4P2RayFoldConst j.startScales))

theorem i4_p2_ray_const_value (j : I4ReciprocalSector) {w : List I4OuterRoot}
    (hw : w.length ≤ 4) : (i4P2RayConst j w : ℝ) * i4P2RayZeta w.length =
      (i4RayLimitPoly j w).coeff 0 := by
  have h := i4_p2_ray_conv_value_zero w hw
    (fun u hu => i4_p2_ray_rev_value (f := i4P2RayFoldConst j.finishScales)
      (F := fun v => (i4LimFold Letter.zero Letter.one 0 j.finishScales v).coeff 0) [] u
      fun v hv => by
        rw [show u.length = v.length by simpa using hv.symm]
        exact i4_p2_ray_fold_const 0 j.finishScales v (by simp at hv; omega))
    (fun u hu => i4_p2_ray_conv_value_zero u hu
      (i4_p2_ray_pull_endpoint (fun e => (j.limitKind e).lowCoeff)
        (fun e => (j.limitKind e).mergeCoeff))
      (fun u hu => i4_p2_ray_fold_const 0 j.startScales u hu))
  rw [i4P2RayConst, h, i4RayLimitPoly, i4_lim_conv_coeff]
  simp only [i4_p2_ray_low_cast, i4_p2_ray_merge_cast]
  congr 1
  · funext u
    exact (i4_lim_rev_hom (φ := fun R : Polynomial ℝ => R.coeff 0) (fun _ => coeff_neg _ _)
      _ [] u).symm
  · funext u
    rw [i4_lim_conv_coeff]
    simp only [i4_lim_pull_coeff]

end QED.ThreeLoopE

end
