/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEJ2aSoft
public import QED.ThreeLoopE.SetEJ2aSharp
import Mathlib.Tactic.FieldSimp

/-!
# The sharp two-loop letter of `J2a.data` at fixed photon parameters

`trmP`: the letter `P`, the sharp vertex constant of the crossed skeleton, converges for `d > 3`,
and it is a multiple of the sharp wave function constant `wSharp` (Ward identity).
-/

@[expose] public section

open MeasureTheory Set Real MvPolynomial
open QED.DimReg.DilVal QED.ThreeLoopE.ThmR QED.ThreeLoopE.Sharp

namespace QED.ThreeLoopE.J2aFix

/-- The numerator of the sharp wave function constant of the crossed skeleton, in the parameters `x`
and the covariances `r` of the momenta `k₀`, `k₁`: twice the coefficient of the external momentum in
the massless self-energy, without the signs of the propagators. Each electron line contributes the
part `y` of the external momentum that it carries, times the covariance of the two other lines. -/
noncomputable def wNum (d : ℝ) (x : Fin 3 → ℝ) (r₀₀ r₀₁ r₁₁ : ℝ) : ℝ :=
  let y₀ := 1 - r₀₀ * (x 0 + x 1) - r₀₁ * (x 1 + x 2)
  let y₁ := 1 - r₀₁ * (x 0 + x 1) - r₁₁ * (x 1 + x 2)
  (d - 2) ^ 3 / 2 * (y₀ * (r₀₁ + r₁₁) + y₁ * (r₀₀ + r₀₁)) -
    (d - 2) * (d ^ 2 - 10 * d + 8) / 2 * (y₀ + y₁ - 1) * r₀₁

/-- The sharp wave function constant of the crossed skeleton at fixed photon parameters. -/
noncomputable def wSharp (d a b : ℝ) : ℝ :=
  ∫ x in orth (Fin 3), wNum d x ((b + x 1 + x 2) / bU a b x) (-x 1 / bU a b x)
    ((a + x 0 + x 1) / bU a b x) * bU a b x ^ (-(d / 2))

/-- The numerator of `wSharp` in the atoms. -/
noncomputable def wPoly (d : ℝ) : MvPolynomial (Atom 3) ℝ :=
  C ((d - 2) ^ 3 / 2) * ((1 - xR 0 0 - xR 1 0 - xR 2 0) * cR 1 2 +
    (1 - xR 0 2 - xR 1 2 - xR 2 2) * cR 0 1) -
  C ((d - 2) * (d ^ 2 - 10 * d + 8) / 2) * (1 - xR 0 1 - xR 1 1 - xR 2 1) * cR 0 2

/-- The three total derivatives: those of the Ward identity and of the lift to the powers of the
data. The second and third entry contain the derivatives `δ` of the vertex terms `v`, times
the power of the first Symanzik polynomial. -/
noncomputable def pPrim (d : ℝ) : Fin 3 → MvPolynomial (Atom 3) ℝ :=
  let e := (d - 2) * (d ^ 2 - 10 * d + 8) / 2
  let v₀ : MvPolynomial (Atom 3) ℝ := C ((d - 2) ^ 4 / 4) * xR 0 0 * cR 1 2 +
    C e * xR 0 1 * cR 0 2
  let v₁ : MvPolynomial (Atom 3) ℝ := -(C ((d - 2) * e / 2) * xR 1 1 * cR 0 2) -
    C ((d - 2) * (3 * d ^ 2 - 18 * d + 16) / 2) * xR 1 0 * cR 1 2
  let v₂ : MvPolynomial (Atom 3) ℝ := C ((d - 2) ^ 4 / 4) * xR 2 2 * cR 0 1 +
    C e * xR 2 0 * cR 1 2
  let δ (k : Fin 3) (v : MvPolynomial (Atom 3) ℝ) := Sharp.dil k v - C (d / 2) * xR k k * v
  ![C ((d - 2) ^ 3 / 2) * cR 1 2 + v₁ + v₂, -(C e * cR 0 2) + v₀ - δ 0 v₂,
    C ((d - 2) ^ 3 / 2) * cR 0 1 - δ 1 v₀ - δ 0 v₁]

variable {d a b : ℝ}

/-- The numerator of the letter `P`, in the covariances of the momenta. -/
noncomputable def pNum (d r₀₀ r₀₁ r₁₁ : ℝ) : ℝ :=
  (-128 + 160 * d - 16 * d ^ 2 - 48 * d ^ 3 + 16 * d ^ 4 + 2 * d ^ 5 - d ^ 6) * r₀₀ ^ 3 * r₁₁ -
    (128 * d + 192 * d ^ 2 - 40 * d ^ 3 - 60 * d ^ 4 + 2 * d ^ 5 + 3 * d ^ 6) *
      r₀₀ ^ 2 * r₀₁ * r₁₁ +
    (512 - 896 * d - 624 * d ^ 2 + 328 * d ^ 3 + 132 * d ^ 4 - 26 * d ^ 5 - 2 * d ^ 6) *
      r₀₀ * r₀₁ ^ 2 * r₁₁ +
    (-256 + 160 * d + 96 * d ^ 2 - 80 * d ^ 3 + 10 * d ^ 5 - 2 * d ^ 6) * r₀₀ ^ 2 * r₁₁ ^ 2 -
    (128 * d + 192 * d ^ 2 - 40 * d ^ 3 - 60 * d ^ 4 + 2 * d ^ 5 + 3 * d ^ 6) *
      r₀₀ * r₀₁ * r₁₁ ^ 2 +
    (-128 + 160 * d - 16 * d ^ 2 - 48 * d ^ 3 + 16 * d ^ 4 + 2 * d ^ 5 - d ^ 6) * r₀₀ * r₁₁ ^ 3 +
    (512 - 576 * d - 208 * d ^ 2 + 168 * d ^ 3 + 20 * d ^ 4 - 6 * d ^ 5) * r₀₀ ^ 2 * r₀₁ ^ 2 -
    (-768 + 1088 * d + 320 * d ^ 2 - 320 * d ^ 3 - 32 * d ^ 4 + 12 * d ^ 5) * r₀₀ * r₀₁ ^ 3 +
    (512 - 864 * d - 48 * d ^ 2 + 232 * d ^ 3 - 20 * d ^ 4 - 4 * d ^ 5) * r₀₁ ^ 4 -
    (-768 + 1088 * d + 320 * d ^ 2 - 320 * d ^ 3 - 32 * d ^ 4 + 12 * d ^ 5) * r₀₁ ^ 3 * r₁₁ +
    (512 - 576 * d - 208 * d ^ 2 + 168 * d ^ 3 + 20 * d ^ 4 - 6 * d ^ 5) * r₀₁ ^ 2 * r₁₁ ^ 2

/-- The numerator of `P` is that of `wSharp`, up to three total derivatives. -/
theorem pNum_eq (ha : 0 < a) (hb : 0 < b) (x : Fin 3 → ℝ) :
    x 0 * x 1 * x 2 * pNum d ((b + x 1 + x 2) / bU a b x) (-x 1 / bU a b x)
      ((a + x 0 + x 1) / bU a b x) = -16 * aeval ((block ha hb).pt x) (wPoly d) +
        16 * ∑ k, aeval ((block ha hb).pt x) (Block.ibp (d / 2) k (pPrim d k)) := by
  obtain ⟨r, h⟩ : ∃ r : ℝ, r = (b + x 1 + x 2) / bU a b x := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = -x 1 / bU a b x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (a + x 0 + x 1) / bU a b x := ⟨_, rfl⟩
  have e00 : (block ha hb).R 0 0 x = r := h.symm
  have e02 : (block ha hb).R 0 2 x = s := hs.symm
  have e20 : (block ha hb).R 2 0 x = s := hs.symm
  have e22 : (block ha hb).R 2 2 x = t := ht.symm
  have e01 : (block ha hb).R 0 1 x = r + s := by rw [h, hs, ← add_div]; simp [block, bN]; ring
  have e10 : (block ha hb).R 1 0 x = r + s := by rw [h, hs, ← add_div]; simp [block, bN]; ring
  have e12 : (block ha hb).R 1 2 x = s + t := by rw [ht, hs, ← add_div]; simp [block, bN]
  have e21 : (block ha hb).R 2 1 x = s + t := by rw [ht, hs, ← add_div]; simp [block, bN]
  have e11 : (block ha hb).R 1 1 x = r + 2 * s + t := by
    rw [h, ht, hs, ← mul_div_assoc, ← add_div, ← add_div]; simp [block, bN]; congr 1; ring
  rw [← h, ← hs, ← ht]
  simp [Fin.sum_univ_succ, pPrim, wPoly, pNum, Block.ibp, Sharp.dil, mkDerivation_X, Block.pt,
    e00, e01, e02, e10, e11, e12, e20, e21, e22]
  ring

theorem aeval_wPoly (ha : 0 < a) (hb : 0 < b) (x : Fin 3 → ℝ) :
    aeval ((block ha hb).pt x) (wPoly d) = wNum d x ((b + x 1 + x 2) / bU a b x)
      (-x 1 / bU a b x) ((a + x 0 + x 1) / bU a b x) := by
  simp [wPoly, wNum, Block.pt, block, bN]
  ring

/-- **The sharp two-loop letter `P`** converges, and it is a multiple of the sharp wave function
constant: the Ward identity for the crossed skeleton at fixed photon parameters. -/
theorem trmP (hd : 3 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y => trm J2a.letP d ![a, b, y 0, y 1, y 2]) (orth (Fin 3)) ∧
      ∫ y in orth (Fin 3), trm J2a.letP d ![a, b, y 0, y 1, y 2] =
        (-16 * exp (-(a + b)) * wSharp d a b : ℝ) := by
  have hs : (block ha hb).s₀ < d / 2 := by simp only [block]; linarith
  set S := block ha hb
  have iW := S.integrableOn (wPoly d) hs
  have iK (k : Fin 3) := S.integrableOn (Block.ibp (d / 2) k (pPrim d k)) hs
  have iS := integrable_finsetSum Finset.univ fun k _ => iK k
  have h (y : Fin 3 → ℝ) (hy : y ∈ orth (Fin 3)) : trm J2a.letP d ![a, b, y 0, y 1, y 2] =
      ((exp (-(a + b)) * (-16 * (aeval (S.pt y) (wPoly d) * S.U y ^ (-(d / 2))) + 16 *
        ∑ k, aeval (S.pt y) (Block.ibp (d / 2) k (pPrim d k)) * S.U y ^ (-(d / 2))) : ℝ) : ℂ) := by
    have hU := S.U_pos y hy
    rw [trm, Data.tval]
    set z := ThmR.ext ![a, b, y 0, y 1, y 2] with hz
    have e0 : ev (J2a.data.p 0) z = (S.U y : ℝ) := by
      simp [ev, evM, Data.p, J2a.data, J2a.polys, hz, ThmR.ext, S, block, bU]; ring
    have a0 : ev (J2a.data.at 0).1 z / ev (J2a.data.p (J2a.data.at 0).2) z =
        ((b + y 1 + y 2) / S.U y : ℝ) := by
      refine (congrArg _ e0).trans ?_
      simp [ev, evM, Data.at, J2a.data, J2a.atms, hz, ThmR.ext]; ring
    have a1 : ev (J2a.data.at 1).1 z / ev (J2a.data.p (J2a.data.at 1).2) z =
        -(-y 1 / S.U y : ℝ) := by
      refine (congrArg _ e0).trans ?_
      simp [ev, evM, Data.at, J2a.data, J2a.atms, hz, ThmR.ext]; ring
    have a2 : ev (J2a.data.at 2).1 z / ev (J2a.data.p (J2a.data.at 2).2) z =
        ((a + y 0 + y 1) / S.U y : ℝ) := by
      refine (congrArg _ e0).trans ?_
      simp [ev, evM, Data.at, J2a.data, J2a.atms, hz, ThmR.ext]; ring
    have hN : (J2a.letP.num.map fun m => evC m.1 (d : ℂ) * J2a.data.evA m.2 z).sum =
        (pNum d ((b + y 1 + y 2) / S.U y) (-y 1 / S.U y) ((a + y 0 + y 1) / S.U y) : ℝ) := by
      simp only [J2a.letP, Data.evA, List.map_cons, List.map_nil, a0, a1, a2, pNum]
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
      simp [evC]
      ring
    have hE : (J2a.letP.ex.map fun e => ev (J2a.data.p e.1) z / ev (J2a.data.p e.2) z).sum =
        (a + b : ℝ) := by
      simp [ev, evM, Data.p, J2a.data, J2a.polys, J2a.letP, hz, ThmR.ext, add_comm]
    have h1 := pNum_eq (d := d) ha hb y
    rw [show bU a b y = S.U y from rfl] at h1
    rw [hN, hE, show J2a.letP.u = 0 from rfl, e0,
      show (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hU.le,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Finset.sum_mul]
    have h2 : exp (-(a + b)) * (-16 * (aeval (S.pt y) (wPoly d) * S.U y ^ (-(d / 2))) + 16 *
        ((∑ k, aeval (S.pt y) (Block.ibp (d / 2) k (pPrim d k))) * S.U y ^ (-(d / 2)))) =
        y 0 * y 1 * y 2 * (pNum d ((b + y 1 + y 2) / S.U y) (-y 1 / S.U y)
          ((a + y 0 + y 1) / S.U y) * S.U y ^ (-(d / 2)) * exp (-(a + b))) := by
      linear_combination -(S.U y ^ (-(d / 2)) * exp (-(a + b))) * h1
    rw [h2]
    push_cast
    rfl
  have i := (((iW.const_mul (-16)).add (iS.const_mul 16)).const_mul (exp (-(a + b))))
  refine ⟨IntegrableOn.congr_fun (Integrable.ofReal i) (fun y hy => (h y hy).symm)
    measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth h, integral_complex_ofReal, integral_const_mul,
    integral_add (iW.const_mul (-16)) (iS.const_mul 16), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => iK k, Finset.sum_eq_zero fun k _ => S.integral_ibp _ hs k,
    wSharp]
  simp only [S, aeval_wPoly]
  congr 1
  simp only [block]
  ring

end QED.ThreeLoopE.J2aFix
