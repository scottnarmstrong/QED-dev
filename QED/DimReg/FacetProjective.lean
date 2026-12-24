/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetLine
public import QED.DimReg.TwoLoopBridgeLP
public import QED.DimReg.ThreeLoopPerm
public import QED.Integration.ChengWu
import QED.DimReg.LPCont
import QED.DimReg.TwoLoopSERel
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# From facet families to projective integrals

Let `U`, `F` be sparse polynomials, homogeneous of degrees `L` and `L + 1`, and `G = U + F`.

* `sum_lpIntegral_eq_proj`: for a homogeneous numerator `A = Σ c_α x ^ α`, the combination
  `Σ c_α ∫ x ^ α G ^ (-D/2)` is a Gamma factor times the integral of `A U ^ (-b) F ^ (-a)` over
  the open simplex, if each term converges;
* `lpIntegral_perm`, `lpConvergent_perm`: relabelling of the variables;
* `re_slack_pos`: a check of integers for convergence near an even dimension;
* `FacetFamily.slack_mul_Jline_zero`: the facet relation for the values at `λ = 0`;
* `FacetFamily.Jline_zero_eq_lpIntegral`: where the integral converges it is the value.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe Irr halfPlane eventuallyEq_nhdsNE_of_atRe zero_mem_halfPlane)
open QED.Integration.ChengWu (openSimplex)
open QED.Integration.Feynman (simplexPoint)

namespace QED.DimReg.LineCont

variable {N : ℕ}

/-! ### Sparse polynomials as a Feynman family -/

/-- The family with Symanzik polynomials `U`, `F` given by lists of monomials. -/
noncomputable def npolyFeynman (N L : ℕ) (U F : NPoly) : FeynmanFamily N :=
  ⟨L, NPoly.toMv U, NPoly.toMv F⟩

theorem npoly_toMv_isHomogeneous (P : NPoly) (n : ℕ)
    (h : ∀ t ∈ P, ∑ i : Fin N, t.1.getD i 0 = n) :
    (NPoly.toMv (N := N) P).IsHomogeneous n := by
  induction P with
  | nil => exact MvPolynomial.isHomogeneous_zero _ _ _
  | cons t P ih =>
    have hh := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin N => (MvPolynomial.X i : MvPolynomial (Fin N) ℝ) ^ t.1.getD i 0)
      (fun i => t.1.getD i 0) (fun i _ => by
        simpa only [one_mul] using (MvPolynomial.isHomogeneous_X (R := ℝ) i).pow (t.1.getD i 0))
    rw [h t List.mem_cons_self] at hh
    exact (hh.C_mul _).add (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem npolyFeynman_lpPoly (L : ℕ) (U F : NPoly) :
    (npolyFeynman N L U F).lpPoly = fun x => (U ++ F).eval x := by
  funext x
  simp [FeynmanFamily.lpPoly, npolyFeynman, NPoly.eval_toMv, NPoly.eval]

theorem npoly_eval_pos {P : NPoly} (h0 : P ≠ []) (hc : ∀ t ∈ P, 1 ≤ t.2) {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) : 0 < P.eval x := by
  have hm (t : List ℕ × ℕ) (ht : t ∈ P) : 0 < (t.2 : ℝ) * mono t.1 x :=
    mul_pos (by exact_mod_cast hc t ht) (Finset.prod_pos fun i _ => pow_pos (hx i) _)
  refine List.sum_pos _ (fun y hy => ?_) (by simpa using h0)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  exact hm t ht

/-- The powers `1 + α`. -/
def onePlus (N : ℕ) (α : List ℕ) : Fin N → ℂ := natShift (fun _ => 1) (expFn N α)

/-- **The projective form of a homogeneous insertion.** -/
theorem sum_lpIntegral_eq_proj {m : ℕ} (L k : ℕ) (U F : NPoly)
    (hU : ∀ t ∈ U, ∑ i : Fin (m + 1), t.1.getD i 0 = L)
    (hF : ∀ t ∈ F, ∑ i : Fin (m + 1), t.1.getD i 0 = L + 1)
    (hU0 : U ≠ []) (hF0 : F ≠ []) (hUc : ∀ t ∈ U, 1 ≤ t.2) (hFc : ∀ t ∈ F, 1 ≤ t.2)
    {D a b : ℂ} (ha : a = (m + 1 + k : ℕ) - L * D / 2) (hb : b = (L + 1) * D / 2 - (m + 1 + k : ℕ))
    (ha0 : 0 < a.re) (hb0 : 0 < b.re) (A : ZPoly)
    (hA : ∀ t ∈ A, ∑ i : Fin (m + 1), t.1.getD i 0 = k ∧
      LPConvergent (fun x => (U ++ F).eval x) (onePlus (m + 1) t.1) D) :
    IntegrableOn (fun x : Fin m → ℝ => ((ZPoly.eval A (simplexPoint x) : ℝ) : ℂ) *
      (U.eval (simplexPoint x) : ℂ) ^ (-b) * (F.eval (simplexPoint x) : ℂ) ^ (-a))
      (openSimplex m) ∧
    (A.map fun t => (t.2 : ℂ) *
      lpIntegral (fun x => (U ++ F).eval x) (onePlus (m + 1) t.1) D).sum =
      Gamma a * Gamma b / Gamma (D / 2) * ∫ x in openSimplex m,
        ((ZPoly.eval A (simplexPoint x) : ℝ) : ℂ) *
          (U.eval (simplexPoint x) : ℂ) ^ (-b) * (F.eval (simplexPoint x) : ℂ) ^ (-a) := by
  induction A with
  | nil => simp [ZPoly.eval]
  | cons t A ih =>
    obtain ⟨hi, hs⟩ := ih fun s hs => hA s (List.mem_cons_of_mem _ hs)
    obtain ⟨hk, hc⟩ := hA t List.mem_cons_self
    let P := npolyFeynman (m + 1) L U F
    have hP : P.IsHomogeneous := ⟨npoly_toMv_isHomogeneous U L hU,
      npoly_toMv_isHomogeneous F (L + 1) hF⟩
    have hPU (y : Fin (m + 1) → ℝ) (hy : ∀ i, 0 < y i) : 0 < MvPolynomial.eval y P.U := by
      rw [show P.U = NPoly.toMv U from rfl, NPoly.eval_toMv]
      exact npoly_eval_pos hU0 hUc hy
    have hPF (y : Fin (m + 1) → ℝ) (hy : ∀ i, 0 < y i) : 0 < MvPolynomial.eval y P.F := by
      rw [show P.F = NPoly.toMv F from rfl, NPoly.eval_toMv]
      exact npoly_eval_pos hF0 hFc hy
    have hsum : ∑ i, onePlus (m + 1) t.1 i = (m + 1 + k : ℕ) := by
      simp only [onePlus, natShift, expFn, Finset.sum_add_distrib, ← hk]
      simp
    have hpa : P.projA (onePlus (m + 1) t.1) D = a := by
      rw [FeynmanFamily.projA, hsum, ha]; rfl
    have hpb : P.projB (onePlus (m + 1) t.1) D = b := by
      rw [FeynmanFamily.projB, hsum, hb]; rfl
    have hlp : P.lpPoly = fun x => (U ++ F).eval x := npolyFeynman_lpPoly L U F
    rw [← hlp] at hc
    have hI := (LPChange.lpConvergent_iff_proj P _ D hP hPU hPF (hpa ▸ ha0) (hpb ▸ hb0)).1 hc
    have hE := LPChange.lpIntegral_eq_proj P _ D hP hPU hPF (hpa ▸ ha0) (hpb ▸ hb0) hc
    have hf : P.projIntegrand (onePlus (m + 1) t.1) D = fun x =>
        ((mono t.1 (simplexPoint x) : ℝ) : ℂ) *
          (U.eval (simplexPoint x) : ℂ) ^ (-b) * (F.eval (simplexPoint x) : ℂ) ^ (-a) := by
      funext x
      rw [FeynmanFamily.projIntegrand, hpa, hpb, show P.U = NPoly.toMv U from rfl,
        show P.F = NPoly.toMv F from rfl, NPoly.eval_toMv, NPoly.eval_toMv]
      simp [onePlus, natShift, expFn, mono]
    rw [hf] at hI hE
    rw [hpa, hpb, hlp] at hE
    have hg : (fun x : Fin m → ℝ => ((ZPoly.eval (t :: A) (simplexPoint x) : ℝ) : ℂ) *
        (U.eval (simplexPoint x) : ℂ) ^ (-b) * (F.eval (simplexPoint x) : ℂ) ^ (-a)) = fun x =>
        (t.2 : ℂ) * (((mono t.1 (simplexPoint x) : ℝ) : ℂ) *
          (U.eval (simplexPoint x) : ℂ) ^ (-b) * (F.eval (simplexPoint x) : ℂ) ^ (-a)) +
        ((ZPoly.eval A (simplexPoint x) : ℝ) : ℂ) *
          (U.eval (simplexPoint x) : ℂ) ^ (-b) * (F.eval (simplexPoint x) : ℂ) ^ (-a) := by
      funext x
      rw [ZPoly.eval_cons]
      push_cast
      ring
    rw [hg]
    refine ⟨(hI.const_mul _).add hi, ?_⟩
    rw [integral_add (hI.const_mul _) hi, integral_const_mul, List.map_cons, List.sum_cons, hs, hE]
    ring

/-! ### Relabelling -/

/-- The integrand after a relabelling of the variables. -/
theorem lpIntegrand_perm (σ : Equiv.Perm (Fin N)) (G : (Fin N → ℝ) → ℝ) (ν : Fin N → ℂ) (d : ℂ)
    (x : Fin N → ℝ) :
    lpIntegrand (fun y => G (y ∘ σ)) ν d x = lpIntegrand G (ν ∘ σ) d (x ∘ σ) := by
  simp only [lpIntegrand, Function.comp_apply]
  rw [Equiv.prod_comp σ fun i => (x i : ℂ) ^ (ν i - 1)]

theorem indicator_lpIntegrand_perm (σ : Equiv.Perm (Fin N)) (G : (Fin N → ℝ) → ℝ)
    (ν : Fin N → ℂ) (d : ℂ) :
    (posOrthant N).indicator (lpIntegrand (fun y => G (y ∘ σ)) ν d) =
      fun x => (posOrthant N).indicator (lpIntegrand G (ν ∘ σ) d) (x ∘ σ) := by
  funext x
  by_cases hx : x ∈ posOrthant N
  · rw [indicator_of_mem hx, indicator_of_mem ((comp_perm_mem_posOrthant σ).2 hx),
      lpIntegrand_perm]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt (comp_perm_mem_posOrthant σ).1 hx)]

/-- **Relabelling of a Lee–Pomeransky integral.** -/
theorem lpIntegral_perm (σ : Equiv.Perm (Fin N)) (G : (Fin N → ℝ) → ℝ) (ν : Fin N → ℂ) (d : ℂ) :
    lpIntegral (fun y => G (y ∘ σ)) ν d = lpIntegral G (ν ∘ σ) d := by
  simp only [lpIntegral, ← integral_indicator (measurableSet_posOrthant N)]
  rw [indicator_lpIntegrand_perm]
  exact (measurePreserving_comp_symm σ.symm).integral_comp' _

theorem lpConvergent_perm (σ : Equiv.Perm (Fin N)) (G : (Fin N → ℝ) → ℝ) (ν : Fin N → ℂ) (d : ℂ) :
    LPConvergent (fun y => G (y ∘ σ)) ν d ↔ LPConvergent G (ν ∘ σ) d := by
  unfold LPConvergent
  rw [← integrable_indicator_iff (measurableSet_posOrthant N),
    ← integrable_indicator_iff (measurableSet_posOrthant N), indicator_lpIntegrand_perm]
  exact (measurePreserving_comp_symm σ.symm).integrable_comp_emb
    (g := (posOrthant N).indicator (lpIntegrand G (ν ∘ σ) d))
    (MeasurableEquiv.measurableEmbedding _)

/-! ### Convergence and values -/

/-- The slack at powers `1 + α` in dimension `2 k - 2 ε` is positive for small `re ε` if its value
at `ε = 0` is a positive integer. -/
theorem re_slack_pos {u : List ℤ} {α : List ℕ} {k : ℤ} {ε : ℂ} (hε : |ε.re| < 1 / 10)
    (h : 1 ≤ ∑ i : Fin N, u.getD i 0 * (1 + (α.getD i 0 : ℤ)) + u.getD N 0 * k ∧
      |u.getD N 0| ≤ 10) : 0 < (slack u (onePlus N α) (2 * k - 2 * ε)).re := by
  have he : slack u (onePlus N α) (2 * k - 2 * ε) =
      ((∑ i : Fin N, u.getD i 0 * (1 + (α.getD i 0 : ℤ)) + u.getD N 0 * k : ℤ) : ℂ) -
        ((u.getD N 0 : ℤ) : ℂ) * ε := by
    simp only [slack, onePlus, natShift, expFn]
    push_cast
    ring
  have h1 : (1 : ℝ) ≤ ((∑ i : Fin N, u.getD i 0 * (1 + (α.getD i 0 : ℤ)) + u.getD N 0 * k : ℤ) :
    ℝ) := by exact_mod_cast h.1
  have h2 : |((u.getD N 0 : ℤ) : ℝ)| ≤ 10 := by exact_mod_cast h.2
  have h3 : |((u.getD N 0 : ℤ) : ℝ) * ε.re| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg ((u.getD N 0 : ℤ) : ℝ), abs_nonneg ε.re]
  rw [he, sub_re, intCast_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero]
  linarith [(abs_lt.1 h3).2]

namespace FacetFamily

variable (F : FacetFamily N)

/-- **Where the integral converges it is the value at `λ = 0`.** -/
theorem Jline_zero_eq_lpIntegral {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d)
    (hc : LPConvergent F.g (fun i => (n i : ℂ)) d) :
    F.Jline n d 0 = lpIntegral F.g (fun i => (n i : ℂ)) d := by
  rw [Jline, lineNu_at_zero, lineD_at_zero]
  exact F.cont_eq (fun _ => F.mem_of_mem_word) hc (F.nonRes_of_pos hn hd)

/-- **The facet relation for the values at `λ = 0`.** -/
theorem slack_mul_Jline_zero (u : List ℤ) {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℂ}
    (hd : Irr d) :
    slack u (fun i => (n i : ℂ)) d * F.Jline n d 0 = d / 2 *
      (F.G.map fun t => ((rowNat N u t.1 * t.2 : ℤ) : ℂ) *
        F.Jline (fun i => n i + (t.1.getD i 0 : ℤ)) (d + 2) 0).sum := by
  let n' (t : List ℕ × ℕ) (i : Fin N) : ℤ := n i + (t.1.getD i 0 : ℤ)
  let f (l : ℂ) : ℂ := slack u (lineNu F.w n l) (lineD F.h d l) * F.Jline n d l
  let g (l : ℂ) : ℂ := lineD F.h d l / 2 * (F.G.map fun t =>
    ((rowNat N u t.1 * t.2 : ℤ) : ℂ) * F.Jline (n' t) (d + 2) l).sum
  have hs : Differentiable ℂ fun l => slack u (lineNu F.w n l) (lineD F.h d l) := by
    simp only [slack_line]
    fun_prop
  have hD : Differentiable ℂ fun l => lineD F.h d l / 2 := by
    unfold lineD
    fun_prop
  have hfm : MeromorphicOn f halfPlane := fun l hl =>
    (hs.analyticAt l).meromorphicAt.fun_mul (F.meromorphicOn_Jline n d l hl)
  have hgm : MeromorphicOn g halfPlane := fun l hl =>
    (hD.analyticAt l).meromorphicAt.fun_mul (TwoLoopSESector.meromorphicOn_list_sum F.G
      (fun t _ l hl => (MeromorphicAt.const _ _).fun_mul
        (F.meromorphicOn_Jline (n' t) (d + 2) l hl)) l hl)
  have hfar : ∀ᶠ l in atRe, f l = g l := by
    have h2 : ∀ᶠ l in atRe, ∀ t ∈ F.G, lpIntegral F.g (lineNu F.w (n' t) l)
        (lineD F.h (d + 2) l) = F.Jline (n' t) (d + 2) l :=
      (eventually_all_finite F.G.finite_toSet).2 fun t _ =>
        (F.eventually_Jline_eq (n' t) (d + 2)).mono fun _ h => h.2
    filter_upwards [F.eventually_Jline_eq n d, h2] with l h h2
    simp only [f, g]
    rw [← h.2, F.facet_relation u _ _ h.1, shiftSum]
    refine congrArg _ (congrArg List.sum (List.map_congr_left fun t ht => ?_))
    rw [← h2 t ht]
    congr 2
    · funext i
      simp only [natShift, lineNu, expFn, n']
      push_cast
      ring
    · simp only [lineD]
      ring
  have hF : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) :=
    ((hs.continuous.continuousAt).mul (F.continuousAt_Jline_pos hn hd)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hG : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
    (hD.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (TwoLoopSESector.tendsto_list_sum F.G fun t _ => tendsto_const_nhds.mul
        ((F.continuousAt_Jline_pos (fun i => by have := hn i; simp only [n']; omega)
          hd.add_two).tendsto.mono_left nhdsWithin_le_nhds))
  have h := tendsto_nhds_unique
    (hF.congr' (eventuallyEq_nhdsNE_of_atRe hfm hgm hfar zero_mem_halfPlane)) hG
  simpa only [f, g, lineNu_at_zero, lineD_at_zero] using h

end FacetFamily

end QED.DimReg.LineCont
