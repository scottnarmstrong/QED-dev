/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H2Pole
import Mathlib.Tactic.FieldSimp

/-!
# The fibre split for the first set (e) master

`h2_groupZero_swap`: for all `p, q > 0` the finite part in `t` of `i1uF p q t` (the principal value
in `u` of group `0`) equals the principal value in `u` of the finite part in `t`.
`h2_fibre_split`: if the whole density is integrable in `(t, u)`, its integral is the sum of the
iterated finite parts of group `0` (`u` first) and of the other groups (`t` first).
`i1H2_of_i1H1` is the step `I1H2` of the chain.

After subtraction of `r(t) κ(u)` every term of group `0` is a good function of one variable times
a function with limits at the edges, except `α(t) u/(u+a) (Y + L)`. There the letter `c₄` cancels:
`Y + L = log (q (1 + t) |u - a|)`, a sum of functions of one variable. So no corner terms occur.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.Polylog
open QED.ThreeLoopE.I1UData (D)

namespace QED.ThreeLoopE

variable {p q : ℝ}

theorem h2Flat_const_mul {F : ℝ → ℝ → ℝ} (h : WexpFlat F) (c : ℝ) :
    WexpFlat fun x y => c * F x y := fun m => by
  have := (h m).const_mul c
  simp only [Pi.zero_apply, mul_zero] at this
  exact this

theorem h2Exp_slice {f : ℝ → ℝ → ℝ} (hf : H2Exp f) {x : ℝ} (hx : 0 < x) : ClassE (f x) := by
  induction hf with
  | term hφ hf => exact hφ.mul (hf.slice hx)
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ h h1 => exact h1.congr fun y hy => h x hx y hy

/-! ### The prefactors -/

/-- Prefactor of `M / (u + p)` and of `N / (u - b)`. -/
noncomputable def h2P₁ (p q t : ℝ) : ℝ := p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2)

/-- Prefactor of the exact derivative. -/
noncomputable def h2P₂ (p q t : ℝ) : ℝ := p * q / (2 * (t + 1) * i1UDen p q t)

/-- Prefactor of the difference of two logarithmic terms. -/
noncomputable def h2P₄ (p q t : ℝ) : ℝ := q * t / (2 * (t + 1) * i1UDen p q t)

/-- Prefactor of `Y / (u + c₅)`. -/
noncomputable def h2P₅ (p q t : ℝ) : ℝ := p * q / (2 * i1UDen p q t)

/-- The zero of `i1UDen` in `t`, with the opposite sign. -/
noncomputable def h2Tau (p q : ℝ) : ℝ := q * (p + 1) / (p * (1 + q))

theorem h2Tau_pos (hp : 0 < p) (hq : 0 < q) : 0 < h2Tau p q := by unfold h2Tau; positivity

theorem h2Den_eq (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    i1UDen p q t = p * (1 + q) * (t + h2Tau p q) := by
  unfold i1UDen h2Tau; field_simp; ring

theorem h2P₂_classE (hp : 0 < p) (hq : 0 < q) : ClassE (h2P₂ p q) := by
  have hτ := h2Tau_pos hp hq
  refine (((h2_classE_inv one_pos).mul (h2_classE_inv hτ)).const_mul (q / (2 * (1 + q)))).congr
    fun t ht => ?_
  rw [h2P₂, h2Den_eq hp hq]
  field_simp

theorem h2P₅_classE (hp : 0 < p) (hq : 0 < q) : ClassE (h2P₅ p q) := by
  have hτ := h2Tau_pos hp hq
  refine ((h2_classE_inv hτ).const_mul (q / (2 * (1 + q)))).congr fun t ht => ?_
  rw [h2P₅, h2Den_eq hp hq]
  field_simp

theorem h2P₄_good (hp : 0 < p) (hq : 0 < q) : H2Good (h2P₄ p q) := by
  have hτ := h2Tau_pos hp hq
  have h := (h2_good_ker one_pos hτ).mul_temp (measurable_const (a := q / (2 * p * (1 + q))))
    (H2Temp.classE (classE_const _))
  convert h using 1
  ext t
  rw [h2P₄, h2Den_eq hp hq, div_mul_div_comm]
  congr 1 <;> ring

theorem h2P₁_good (hp : 0 < p) (hq : 0 < q) : H2Good (h2P₁ p q) := by
  have hτ := h2Tau_pos hp hq
  have h := (h2P₄_good hp hq).mul_temp (a := fun t => (1 + q)⁻¹ * (t + h2Tau p q)⁻¹)
    (by fun_prop) (H2Temp.classE ((h2_classE_inv hτ).const_mul _))
  convert h using 1
  ext t
  have hpq : p * (1 + q) ≠ 0 := by positivity
  rw [h2P₁, h2P₄, h2Den_eq hp hq]
  field_simp

/-- The residue in `u`, up to the logarithm `L`. -/
noncomputable def h2Rho (p q t : ℝ) : ℝ :=
  -(h2P₂ p q t * (p / q + p)⁻¹) - h2P₄ p q t -
    (h2P₅ p q t + 1 / 2 * (t / (t + h2Tau p q)))

theorem h2P₄_classE (hp : 0 < p) (hq : 0 < q) : ClassE (h2P₄ p q) := by
  have hτ := h2Tau_pos hp hq
  refine (((h2_classE_ker one_pos).mul (h2_classE_inv hτ)).const_mul
    (q / (2 * p * (1 + q)))).congr fun t ht => ?_
  rw [h2P₄, h2Den_eq hp hq]
  field_simp

theorem h2Rho_classE (hp : 0 < p) (hq : 0 < q) : ClassE (h2Rho p q) := by
  have h1 := (h2P₂_classE hp hq).const_mul (-(p / q + p)⁻¹)
  refine ((h1.sub (h2P₄_classE hp hq)).sub ((h2P₅_classE hp hq).add
    ((h2_classE_ker (h2Tau_pos hp hq)).const_mul (1 / 2)))).congr fun t _ => ?_
  rw [h2Rho]; ring

theorem h2P₆_eq (hp : 0 < p) (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    p * (q * t + q + t) / (2 * i1UDen p q t) =
      h2P₅ p q t + 1 / 2 * (t / (t + h2Tau p q)) := by
  have hτ := h2Tau_pos hp hq
  rw [h2P₅, h2Den_eq hp hq]
  field_simp
  ring

/-! ### Group zero without its pole -/

/-- `log (q (1 + t) (u + a)) - L`: the logarithm `Y` without the vanishing letter. -/
noncomputable def h2Y (p q t u : ℝ) : ℝ :=
  log (u + p / q) + (log q + log (t + 1)) - log (h2S p q t u)

/-- `(u + c₅) (1 + t)`. -/
def h2G (p t u : ℝ) : ℝ := u + p + 1 + (u + p) * t

/-- Terms that are good in `u`. -/
noncomputable def h2FU (p q t u : ℝ) : ℝ :=
  h2Ell (p / q) u * (u / (u + p)) * (h2P₁ p q t * log (h2S p q t u)) +
  u / ((u + p) * (u + p)) * (h2P₂ p q t * h2M p q t u) +
  h2Ell (p / q) u * (u / ((u + p) * (u + p))) * (h2P₂ p q t * log (h2S p q t u)) +
  u / ((u + p / q) * (u + p)) *
    (-((p - p / q) * (p / q + p)⁻¹) * h2P₂ p q t * log (h2S p q t u)) +
  u / ((u + p) * (u + p)) * (h2P₂ p q t * ((u + p) * t / h2V p t u) * log (h2S p q t u)) +
  u / ((u + p) * (u + p)) * (-1 * h2P₂ p q t * ((u + p) * (1 + 1 * t) / h2G p t u) * h2Y p q t u) +
  h2Ell (p / q) u * (u / ((u + p) * (u + p))) *
    (-1 * h2P₂ p q t * ((u + p) * (1 + 1 * t) / h2G p t u)) +
  h2Ell (p / q) u * (-1 * h2P₅ p q t * ((u + 0) * (1 + 1 * t) / h2G p t u)) +
  u / ((u + p / q) * (u + p / q)) *
    (-1 * h2P₅ p q t * ((u + p / q) * (p / q - p - 1 + (p / q - p) * t) / h2G p t u) *
      h2Y p q t u)

/-- Terms that are good in `t`. -/
noncomputable def h2FT (p q t u : ℝ) : ℝ :=
  h2P₁ p q t * (u / (u + p) * h2M p q t u) +
  h2P₄ p q t * ((u * t / h2V p t u - u / (u + p / q)) * log (h2S p q t u)) +
  h2P₁ p q t * (log (h2S p q t u) * (u / (u - h2B p q t) * log (h2Q p q t u)) +
    u / (u - h2B p q t) * (D (h2R' p q t u) - D (h2R p q t u)))

/-- The special terms. -/
noncomputable def h2FS (p q t u : ℝ) : ℝ :=
  u / (u + p / q) * (-1 * h2P₅ p q t * (log q + log (t + 1))) +
  u / (u + p / q) * log (u + p / q) * (-1 * h2P₅ p q t) +
  -(1 / 2) * (t / (t + h2Tau p q) * (u / (u + p / q) * log (h2S p q t u))) +
  h2Rho p q t * (h2Kappa (p / q) u * (log (h2S p q t u) - log (h2S p q t (p / q))))

theorem h2_Y_t (hp : 0 < p) (hq : 0 < q) : H2Exp fun u t => h2Y p q t u := by
  have ha : 0 < p / q := by positivity
  exact ((H2Exp.of_fst (measurable_log.comp (by fun_prop)) (H2Temp.classE (h2_classE_log ha))).add
    (.of_snd ((classE_const (log q)).add (h2_classE_log one_pos)))).sub (h2_L_t hp hq)

theorem h2FU_flat (hp : 0 < p) (hq : 0 < q) : WexpFlat fun u t => h2FU p q t u := by
  have ha : 0 < p / q := by positivity
  have hℓ := h2Ell_good ha
  have hm (c : ℝ) : Measurable fun u : ℝ => u / (u + c) := by fun_prop
  have hm2 : Measurable fun u : ℝ => u / ((u + p) * (u + p)) := by fun_prop
  have g1 := hℓ.mul_temp (hm p) (H2Temp.classE (h2_classE_ker hp))
  have g2 := h2_good_ker hp hp
  have g3 := hℓ.mul_temp hm2 (H2Temp.classE
    (((h2_classE_ker hp).mul (h2_classE_inv hp)).congr (g := fun u => u / ((u + p) * (u + p)))
      fun u hu => by field_simp))
  have L := h2_L_t hp hq
  have Y := h2_Y_t hp hq
  have P1 : H2Exp fun _ t => h2P₁ p q t := .of_snd <| by
    refine ((h2P₄_classE hp hq).mul ((h2_classE_inv (h2Tau_pos hp hq)).const_mul
      (1 + q)⁻¹)).congr fun t ht => ?_
    have hτ := h2Tau_pos hp hq
    rw [h2P₁, h2P₄, h2Den_eq hp hq]
    field_simp
  have P2 : H2Exp fun _ t => h2P₂ p q t := .of_snd (h2P₂_classE hp hq)
  have P5 : H2Exp fun _ t => h2P₅ p q t := .of_snd (h2P₅_classE hp hq)
  have k := h2_k5_t (p := p) hp
  exact (((((((((P1.mul L).flat g1).add ((P2.mul (h2M_t hp hq)).flat g2)).add
    ((P2.mul L).flat g3)).add (((P2.const_mul _).mul L).flat (h2_good_ker ha hp))).add
    (((P2.mul (h2_k2_t hp)).mul L).flat g2)).add
    ((((P2.const_mul (-1)).mul (k p 1 1 hp.le)).mul Y).flat g2)).add
    (((P2.const_mul (-1)).mul (k p 1 1 hp.le)).flat g3)).add
    (((P5.const_mul (-1)).mul (k 0 1 1 le_rfl)).flat hℓ)).add
    ((((P5.const_mul (-1)).mul (k (p / q) _ _ ha.le)).mul Y).flat (h2_good_ker ha ha))

theorem h2FT_flat (hp : 0 < p) (hq : 0 < q) : WexpFlat fun u t => h2FT p q t u := by
  have ha : 0 < p / q := by positivity
  have L := h2_L_u hp hq
  exact h2Flat_swap
    ((((H2Exp.of_snd (h2_classE_ker hp)).mul (h2M_u hp hq)).flat (h2P₁_good hp hq)).add
      ((((h2_k2_u hp).sub (.of_snd (h2_classE_ker ha))).mul L).flat (h2P₄_good hp hq)) |>.add
      (((L.mul (h2_N1_u hp hq)).add (h2_N2_u hp hq)).flat (h2P₁_good hp hq)))

theorem h2FS_flat (hp : 0 < p) (hq : 0 < q) : WexpFlat fun u t => h2FS p q t u := by
  have ha : 0 < p / q := by positivity
  have P5 := (h2P₅_classE hp hq).const_mul (-1)
  have k := h2_classE_ker ha
  exact (((wexpFlat_tensor k (P5.mul ((classE_const (log q)).add (h2_classE_log one_pos)))).add
    (wexpFlat_tensor (k.mul (h2_classE_log ha)) P5)).add
    (h2Flat_const_mul (h2_flat_kerL hp hq ha (h2Tau_pos hp hq)) _)).add
    (h2_flat_pole hp hq ha (h2Rho_classE hp hq))

/-- **Group zero as a sum of flat terms and the pole.** -/
theorem h2_density_eq (hp : 0 < p) (hq : 0 < q) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (ha : u ≠ p / q) (hb : u ≠ h2B p q t) :
    i1UDensity p q t u = (h2FU p q t u + h2FT p q t u + h2FS p q t u) +
      h2Rho p q t * log (h2S p q t (p / q)) * h2Kappa (p / q) u := by
  have ha0 : 0 < p / q := by positivity
  have hS := h2S_pos hp hq ht hu
  have hV := h2V_pos hp ht hu
  have hC := h2C_pos hp ht hu
  have hK : 0 < h2K p q t := by unfold h2K; positivity
  have hG : 0 < h2G p t u := by unfold h2G; positivity
  have hua : u - p / q ≠ 0 := sub_ne_zero.2 ha
  have hau : p / q - u ≠ 0 := sub_ne_zero.2 ha.symm
  rw [i1UDensity_eq hp hq ht hu (by simpa using ha) hb]
  set d := i1UData hp hq ht with hd
  have c4 : u + d.c₄ = h2S p q t u / (t * (1 + t) * (1 + q)) := by
    rw [hd, i1UData_c₄, h2S, h2H]; field_simp; ring
  have c4' : 0 < d.c₄ := d.c₄_pos
  have eL : d.L u = log (h2S p q t u) := by
    rw [d.L_eq hu, ← log_div (by positivity) c4'.ne', c4, hd]
    simp only [i1UData_l, i1UData_c₄]
    rw [← log_mul (by positivity) (by rw [← hd] at *; positivity)]
    congr 1
    field_simp
  have c2 : u + d.c₂ = h2V p t u / t := by
    rw [hd, i1UData_c₂, h2V]; field_simp
  have c3 : u + d.c₃ = h2C p t u / t := by
    rw [hd, i1UData_c₃, h2C]; field_simp; ring
  have c5 : u + d.c₅ = h2G p t u / (1 + t) := by
    rw [hd, i1UData_c₅, h2G]; field_simp; ring
  have ek : d.k = h2K p q t := rfl
  have eb : d.b = h2B p q t := rfl
  have ea : d.a = p / q := rfl
  have ex : d.x = q / (t * (1 + q)) := rfl
  have eZ : d.x * (d.a - u) / (u + d.c₄) = h2Z p q t u := by
    rw [c4, ex, ea, h2Z]; field_simp
  have eR : (u + d.c₂) / (u + d.c₄) = h2R p q t u := by
    rw [c4, c2, h2R]; field_simp
  have eR' : d.k * (u + d.c₃) / (u + d.c₄) = h2R' p q t u := by
    rw [c4, c3, ek, h2R']; field_simp
  have eQ : (u + d.c₂) / (d.k * (u + d.c₃)) = h2Q p q t u := by
    rw [c2, c3, ek, h2Q]; field_simp
  have eE : log (d.x * (d.a - u) / (u + d.c₂)) = h2Ell (p / q) u +
      log (q * (u + p / q) / ((1 + q) * h2V p t u)) := by
    have h1 : 0 < |u - p / q| := abs_pos.2 hua
    rw [h2Ell, ← log_div h1.ne' (by positivity), ← log_mul (by positivity) (by positivity),
      ← log_abs]
    congr 1
    rw [c2, ex, ea, abs_div, abs_mul, abs_sub_comm (p / q) u,
      abs_of_pos (show 0 < q / (t * (1 + q)) by positivity), abs_of_pos (show 0 < h2V p t u / t by
        positivity)]
    field_simp
  have eM : d.M u = h2M p q t u + h2Ell (p / q) u * log (h2S p q t u) := by
    rw [I1UData.M, eL, eE, eZ, eR, h2M]; ring
  have eN : d.N u = log (h2S p q t u) * log (h2Q p q t u) +
      (D (h2R' p q t u) - D (h2R p q t u)) := by
    rw [I1UData.N, eL, eQ, eR, eR']; ring
  have eY : d.Y u = h2Ell (p / q) u + h2Y p q t u := by
    have h1 : 0 < |u - p / q| := abs_pos.2 hua
    rw [d.Y_eq hu ha, eZ, h2Z, h2Y, h2Ell, log_div (mul_ne_zero (by positivity) (by
      rw [show p - q * u = q * (p / q - u) by field_simp]; exact mul_ne_zero hq.ne' hau)) hS.ne',
      show p - q * u = q * (p / q - u) by field_simp, log_mul (by positivity)
        (mul_ne_zero hq.ne' hau), log_mul hq.ne' hau, abs_sub_comm, log_abs, add_comm t 1]
    ring
  have i2 : (u + d.c₂)⁻¹ = t / h2V p t u := by rw [c2, inv_div]
  have i5 : (u + d.c₅)⁻¹ = (1 + t) / h2G p t u := by rw [c5, inv_div]
  rw [i1UF₁, i1UF₂, I1UData.dM, i2, i5, eb, ea, eM, eN, eY, eL, h2P₆_eq hp hq ht]
  -- partial fractions in `u`
  have k1 : u * (u - p / q)⁻¹ = h2Kappa (p / q) u + u / (u + p / q) := by
    rw [← div_eq_mul_inv]; exact h2Kappa_eq ha0 hu ha
  have n1 : u + p / q ≠ 0 := by positivity
  have n2 : u + p ≠ 0 := by positivity
  have n3 : p / q + p ≠ 0 := by positivity
  have k2 : u / ((u + p) * (u + p)) = u * (u + p)⁻¹ * (u + p)⁻¹ := by
    rw [div_eq_mul_inv, mul_inv, mul_assoc]
  have k3 : (p - p / q) * (u / ((u + p / q) * (u + p))) = u / (u + p / q) - u * (u + p)⁻¹ := by
    generalize p / q = a at *
    field_simp; ring
  have k4 : u * (u + p)⁻¹ * (u - p / q)⁻¹ =
      (p / q + p)⁻¹ * (u * (u - p / q)⁻¹ - u * (u + p)⁻¹) := by
    generalize p / q = a at *
    field_simp; ring
  have k5 : u / ((u + p / q) * (u + p / q)) *
      ((u + p / q) * (p / q - p - 1 + (p / q - p) * t) / h2G p t u) =
        u * ((1 + t) / h2G p t u) - u / (u + p / q) := by
    generalize p / q = a at *
    have : h2G p t u = u + p + 1 + (u + p) * t := rfl
    field_simp
    rw [this]; ring
  have k6 : u * (u + p)⁻¹ * (u + p)⁻¹ * (u + p) = u * (u + p)⁻¹ := by field_simp
  rw [h2FU, h2FT, h2FS, h2Rho]
  unfold h2P₁ h2P₂ h2P₄ h2P₅
  rw [k2, pow_two (u + p), mul_inv (u + p)]
  generalize p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2) = P1
  generalize p * q / (2 * (t + 1) * i1UDen p q t) = P2
  generalize q * t / (2 * (t + 1) * i1UDen p q t) = P4
  generalize p * q / (2 * i1UDen p q t) = P5
  have hY : h2Y p q t u =
      log (u + p / q) + (log q + log (t + 1)) - log (h2S p q t u) := rfl
  generalize t / (t + h2Tau p q) = ψ
  generalize h2Y p q t u = Y at *
  generalize log (h2S p q t u) = L at *
  generalize h2M p q t u = M
  generalize h2Ell (p / q) u = ℓ
  generalize h2Kappa (p / q) u = κ at *
  linear_combination (-P2 * L) * k4 - ((p / q + p)⁻¹ * P2 + P4 + P5 + 1 / 2 * ψ) * L * k1 +
    (p / q + p)⁻¹ * P2 * L * k3 - P2 * (t / h2V p t u) * L * k6 +
      P2 * ((1 + t) / h2G p t u) * (Y + ℓ) * k6 + P5 * Y * k5 - P5 * (u / (u + p / q)) * hY

/-! ### The exchange -/

/-- **Lemma UT.** For all `p, q > 0`: `FP_t PV_u = PV_u FP_t` for group `0`, and all finite parts
exist. -/
theorem h2_groupZero_swap (hp : 0 < p) (hq : 0 < q) : ∃ (v : ℝ) (g : ℝ → ℝ),
    HasFP (fun t => i1uF p q t) v ∧
      (∀ᵐ u ∂dlogMeasure, HasFP (fun t => i1UDensity p q t u) (g u)) ∧ HasPVFP g (p / q) v := by
  have ha : 0 < p / q := by positivity
  obtain ⟨A, B, h1, h2, h3⟩ :=
    ((((h2FU_flat hp hq).add (h2FT_flat hp hq)).add (h2FS_flat hp hq)) 0).hasIterFP
  have h0 : A = B := by
    have : (FP fun _ => (0 : ℝ)) = 0 := hasFP_zero.fp_eq
    simp only [Pi.zero_apply, zero_mul, zero_div, this, Finset.sum_const_zero] at h3
    linarith
  subst h0
  have ae_ne (c : ℝ) : ∀ᵐ x ∂dlogMeasure, x ≠ c := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact ae_restrict_of_ae (Measure.ae_ne volume c)
  have hr : FPable fun t => h2Rho p q t * log (h2S p q t (p / q)) := by
    refine ((h2Rho_classE hp hq).mul ?_).fpable
    exact h2Exp_slice (h2_L_t hp hq) ha
  have e1 : ∀ᵐ t ∂dlogMeasure, ∀ᵐ u ∂dlogMeasure, i1UDensity p q t u =
      (h2FU p q t u + h2FT p q t u + h2FS p q t u) +
        h2Rho p q t * log (h2S p q t (p / q)) * h2Kappa (p / q) u := by
    filter_upwards [ae_dlog_pos] with t ht
    filter_upwards [ae_dlog_pos, ae_ne (p / q), ae_ne (h2B p q t)] with u hu hua hub
    exact h2_density_eq hp hq ht hu hua hub
  have e2 : ∀ᵐ u ∂dlogMeasure, ∀ᵐ t ∂dlogMeasure, i1UDensity p q t u =
      (h2FU p q t u + h2FT p q t u + h2FS p q t u) +
        h2Rho p q t * log (h2S p q t (p / q)) * h2Kappa (p / q) u := by
    filter_upwards [ae_dlog_pos, ae_ne (p / q)] with u hu hua
    filter_upwards [ae_dlog_pos, ae_ne (q * (p + 1) / (u - q * p))] with t ht ht1
    refine h2_density_eq hp hq ht hu hua fun h => ht1 ?_
    have h4 : (u - q * p) * t = q * (p + 1) := by
      rw [h, h2B]; field_simp; ring
    have h5 : u - q * p ≠ 0 := by
      intro h6
      rw [h6, zero_mul] at h4
      have : 0 < q * (p + 1) := by positivity
      linarith
    rw [eq_div_iff h5]
    linarith
  obtain ⟨h4, g, h5, h6⟩ := h2_swap ha (h2Kappa_hasPVFP ha) hr h1 h2 e1 e2
    (ae_dlog_pos.mono fun t ht => i1u_principalValue hp hq ht)
  exact ⟨_, g, h4, h5, h6⟩

/-- **The fibre split** at every `p, q > 0` where the whole density is integrable in `(t, u)`. -/
theorem h2_fibre_split (hp : 0 < p) (hq : 0 < q)
    (hi : Integrable (fun y : ℝ × ℝ => i1UDensity p q y.1 y.2 + i1BDensity p q y.1 y.2)
      i1fDlog2) : ∃ (v w : ℝ) (b : ℝ → ℝ), HasFP (fun t => i1uF p q t) v ∧
    (∀ᵐ u ∂dlogMeasure, HasFP (fun t => i1BDensity p q t u) (b u)) ∧ HasPVFP b (p / q) w ∧
      i1fFibre p q = v + w := by
  obtain ⟨v, g, h1, h2, h3⟩ := h2_groupZero_swap hp hq
  obtain ⟨w, b, h4⟩ := h2_split (by positivity) h1 h2 h3 hi
  exact ⟨v, w, b, h4⟩

/-- **H2** from the integrability of almost every fibre (the third part of `I1H1`). -/
theorem i1H2_of_integrable (h : ∀ᵐ x ∂i1fDlog2, Integrable (fun y : ℝ × ℝ =>
    i1UDensity x.1 x.2 y.1 y.2 + i1BDensity x.1 x.2 y.1 y.2) i1fDlog2) : I1H2 := by
  have hpos : ∀ᵐ x ∂i1fDlog2, 0 < x.1 ∧ 0 < x.2 :=
    (Measure.quasiMeasurePreserving_fst.ae ae_dlog_pos).and
      (Measure.quasiMeasurePreserving_snd.ae ae_dlog_pos)
  filter_upwards [h, hpos] with x hx ⟨hp, hq⟩
  obtain ⟨v, w, b, h1, h2, h3, h4⟩ := h2_fibre_split hp hq hx
  have h5 : i1fA2 x.1 x.2 = v := h1.fp_eq
  have h6 : i1fB2 x.1 x.2 = w :=
    i1fPVFP_eq (i1f_hasPVFP_congr_ae h3 (h2.mono fun u hu => hu.fp_eq.symm))
  rw [h4, h5, h6]

/-- **H2 follows from H1.** -/
theorem i1H2_of_i1H1 (h : I1H1) : I1H2 := i1H2_of_integrable h.2.2

end QED.ThreeLoopE
