/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.SplitJet
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Iterated derivatives of `U ^ (-d/2) exp (-t Φ/U)`

`insPow k f` is the iterated derivative `∏ (-∂ᵢ) ^ kᵢ f`. `Split.Jet.Rep` describes the iterated
derivatives of the functions `U ^ (-d/2) exp (-t Φ/U)` (index `some t`) and of
`Γ(d/2) (U + Φ) ^ (-d/2)` (index `none`) by the same terms. Hence the integral over `t` with the
weight `t ^ (d/2 - 1) exp (-t)` commutes with the derivatives (`Rep.integral`).
-/

@[expose] public section

open MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop

namespace QED.DimReg.F3cJet

variable {K : ℕ}

/-- Minus the partial derivative in the variable `i`. -/
noncomputable def ins (i : Fin K) (f : (Fin K → ℝ) → ℂ) : (Fin K → ℝ) → ℂ :=
  fun y => -deriv (fun t => f (Function.update y i t)) (y i)

/-- The iterated derivative `∏ (-∂ᵢ) ^ kᵢ`. -/
noncomputable def insPow (k : Fin K → ℕ) (f : (Fin K → ℝ) → ℂ) : (Fin K → ℝ) → ℂ :=
  (List.finRange K).foldr (fun i g => (ins i)^[k i] g) f

/-- Induction for the iterated derivatives of a family of functions. -/
theorem insPow_induction {ι : Type*} {p : (Fin K → ℕ) → (ι → (Fin K → ℝ) → ℂ) → Prop}
    (h : ∀ m i f, p m f → p (m + Pi.single i 1) fun s => ins i (f s))
    {f : ι → (Fin K → ℝ) → ℂ} (hf : p 0 f) (k : Fin K → ℕ) : p k fun s => insPow k (f s) := by
  have h1 (i : Fin K) (j : ℕ) {m f} (hf : p m f) :
      p (m + Pi.single i j) fun s => (ins i)^[j] (f s) := by
    induction j with
    | zero => simpa using hf
    | succ j ih =>
      simp only [Function.iterate_succ_apply', Pi.single_add, ← add_assoc]
      exact h _ i _ ih
  have h2 (l : List (Fin K)) : p (l.map fun i => Pi.single i (k i)).sum
      fun s => l.foldr (fun i g => (ins i)^[k i] g) (f s) := by
    induction l with
    | nil => simpa using hf
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, add_comm]
      exact h1 i (k i) ih
  have := h2 (List.finRange K)
  rwa [← Fin.sum_univ_def, Finset.univ_sum_single] at this

theorem insPow_smul (k : Fin K → ℕ) (f : (Fin K → ℝ) → ℂ) (t : ℝ) (y : Fin K → ℝ) :
    insPow k (fun y => f (t • y)) y = (t : ℂ) ^ (∑ i, k i) * insPow k f (t • y) := by
  refine insPow_induction (ι := Bool) (f := fun b => bif b then f else fun y => f (t • y))
    (p := fun m f => ∀ y, f false y = (t : ℂ) ^ (∑ i, m i) * f true (t • y))
    (fun m i f hf y => ?_) (fun y => by simp) k y
  have h1 : (fun r => f false (Function.update y i r)) = fun r =>
      (t : ℂ) ^ (∑ i, m i) * f true (Function.update (t • y) i (t * r)) := funext fun r => by
    rw [hf, ← Function.update_smul, smul_eq_mul]
  simp only [ins, h1, deriv_const_mul_field, Finset.sum_add_distrib, Pi.add_apply,
    Finset.sum_pi_single', Finset.mem_univ, ite_true, pow_succ]
  rw [deriv_comp_mul_left t (fun r => f true (Function.update (t • y) i r)), Complex.real_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end QED.DimReg.F3cJet

namespace QED.DimReg.LineCont.FacetFamily.Split.Jet

open QED.DimReg.F3cJet

variable {N : ℕ} {F : FacetFamily N} {S : F.Split} {K : ℕ} (T : S.Jet K)

/-- The domain `U > 0`, `U + Φ > 0`. -/
def dom : Set (Fin K → ℝ) := {y | 0 < ZPoly.eval T.U y ∧ 0 < ZPoly.eval T.U y + ZPoly.eval T.Φ y}

/-- **The common form of the iterated derivatives.** -/
inductive Rep (d : ℝ) : (Option ℝ → (Fin K → ℝ) → ℝ) → Prop
  | term (c : ℝ) (Q : ZPoly) (a j : ℕ) : Rep d fun s y => c * ZPoly.eval Q y *
      s.elim (Real.Gamma (d / 2 + j) * ZPoly.eval T.U y ^ ((j : ℝ) - a) *
          (ZPoly.eval T.U y + ZPoly.eval T.Φ y) ^ (-(d / 2 + j)))
        fun t => ZPoly.eval T.U y ^ (-(d / 2) - a) * t ^ j *
          Real.exp (-(t * ZPoly.eval T.Φ y / ZPoly.eval T.U y))
  | add {f g} : Rep d f → Rep d g → Rep d fun s y => f s y + g s y

variable {T} {d : ℝ}

/-- The derivatives have the common form. -/
theorem Rep.deriv (h0 : 0 < d) {f : Option ℝ → (Fin K → ℝ) → ℝ} (h : T.Rep d f) (i : Fin K) :
    ∃ f', T.Rep d f' ∧ ∀ s, ∀ y ∈ T.dom,
      HasDerivAt (fun r => f s (Function.update y i r)) (-f' s y) (y i) := by
  induction h with
  | add _ _ hf hg =>
    obtain ⟨f', h1, h2⟩ := hf
    obtain ⟨g', h3, h4⟩ := hg
    refine ⟨_, h1.add h3, fun s y hy => ((h2 s y hy).add (h4 s y hy)).congr_deriv (by ring)⟩
  | term c Q a j =>
    let U' := ZPoly.diff i T.U
    let Φ' := ZPoly.diff i T.Φ
    refine ⟨_, ((Rep.term (-c) (ZPoly.diff i Q) a j).add
      (.term (c * (d / 2 + a)) (ZPoly.mul Q U') (a + 1) j)).add
      ((Rep.term c (ZPoly.mul Q Φ') (a + 1) (j + 1)).add
        (.term (-c) (ZPoly.mul (ZPoly.mul Q T.Φ) U') (a + 2) (j + 1))), fun s y hy => ?_⟩
    have hQ := ZPoly.hasDerivAt_eval_update Q y i
    have hU := ZPoly.hasDerivAt_eval_update T.U y i
    have hΦ := ZPoly.hasDerivAt_eval_update T.Φ y i
    have e := Function.update_eq_self i y
    have hu := hy.1
    have hp := hy.2
    have hu' : ZPoly.eval T.U (Function.update y i (y i)) ≠ 0 := by rw [e]; exact hu.ne'
    simp only [ZPoly.eval_mul, U', Φ']
    rcases s with _ | t
    · have h1 := (hQ.const_mul c).mul (((hU.rpow_const (p := (j : ℝ) - a) (.inl hu')).const_mul
        (Real.Gamma (d / 2 + j))).mul ((hU.add hΦ).rpow_const (p := -(d / 2 + j))
          (.inl (by simp only [Pi.add_apply, e]; exact hp.ne'))))
      refine h1.congr_deriv ?_
      simp only [Option.elim_none, Pi.add_apply, Pi.mul_apply, e]
      have hm : d / 2 + j ≠ 0 := by positivity
      have hA (r : ℝ) (h : r = j - a - 1 + 1) : ZPoly.eval T.U y ^ r =
          ZPoly.eval T.U y ^ ((j : ℝ) - a - 1) * ZPoly.eval T.U y := by
        rw [h, Real.rpow_add_one hu.ne']
      have hB : (ZPoly.eval T.U y + ZPoly.eval T.Φ y) ^ (-(d / 2 + j)) =
          (ZPoly.eval T.U y + ZPoly.eval T.Φ y) ^ (-(d / 2 + j) - 1) *
            (ZPoly.eval T.U y + ZPoly.eval T.Φ y) := by
        rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
      rw [hA (j - a) (by ring), hA (((j + 1 : ℕ) : ℝ) - (a + 1 : ℕ)) (by push_cast; ring), hB,
        show (j : ℝ) - (a + 1 : ℕ) = j - a - 1 by push_cast; ring,
        show ((j + 1 : ℕ) : ℝ) - (a + 2 : ℕ) = j - a - 1 by push_cast; ring,
        show -(d / 2 + ((j + 1 : ℕ) : ℝ)) = -(d / 2 + j) - 1 by push_cast; ring,
        show d / 2 + ((j + 1 : ℕ) : ℝ) = d / 2 + j + 1 by push_cast; ring, Real.Gamma_add_one hm]
      ring
    · have h1 := (hQ.const_mul c).mul (((hU.rpow_const (p := -(d / 2) - a) (.inl hu')).mul_const
        (t ^ j)).mul (((hΦ.const_mul t).div hU hu').neg.exp))
      refine h1.congr_deriv ?_
      simp only [Option.elim_some, Pi.div_apply, Pi.neg_apply, Pi.mul_apply, e]
      have hA (r : ℝ) (k : ℕ) (h : r = -(d / 2) - a - 2 + k) : ZPoly.eval T.U y ^ r =
          ZPoly.eval T.U y ^ (-(d / 2) - a - 2) * ZPoly.eval T.U y ^ k := by
        rw [h, Real.rpow_add_natCast hu.ne']
      rw [hA (-(d / 2) - a) 2 (by push_cast; ring), hA (-(d / 2) - a - 1) 1 (by push_cast; ring),
        hA (-(d / 2) - (a + 1 : ℕ)) 1 (by push_cast; ring),
        hA (-(d / 2) - (a + 2 : ℕ)) 0 (by push_cast; ring)]
      field_simp
      ring

variable (T d)

/-- The factor `U ^ (-d/2) exp (-t Φ/U)`. -/
noncomputable def gaussT (t : ℝ) (y : Fin K → ℝ) : ℂ := (ZPoly.eval T.U y : ℂ) ^ (-(d : ℂ) / 2) *
  (Real.exp (-(t * ZPoly.eval T.Φ y / ZPoly.eval T.U y)) : ℂ)

/-- The family of all these factors and `Γ(d/2) (U + Φ) ^ (-d/2)`. -/
noncomputable def gaussO : Option ℝ → (Fin K → ℝ) → ℂ
  | some t => T.gaussT d t
  | none => fun y => Real.Gamma (d / 2) *
      ((ZPoly.eval T.U y + ZPoly.eval T.Φ y : ℝ) : ℂ) ^ (-((d : ℂ) / 2))

theorem isOpen_dom : IsOpen T.dom := by
  have h (P : ZPoly) : Continuous fun y : Fin K → ℝ => ZPoly.eval P y := by
    simpa only [jetPolyR_eval] using MvPolynomial.continuous_eval (jetPolyR K P)
  exact (isOpen_lt continuous_const (h _)).inter
    (isOpen_lt continuous_const ((h _).add (h _)))

variable {d}

/-- **The iterated derivatives have the common form.** -/
theorem exists_rep (h0 : 0 < d) (k : Fin K → ℕ) : ∃ f, T.Rep d f ∧
    ∀ s, ∀ y ∈ T.dom, insPow k (T.gaussO d s) y = (f s y : ℂ) := by
  refine insPow_induction (p := fun _ g => ∃ f, T.Rep d f ∧ ∀ s, ∀ y ∈ T.dom, g s y = (f s y : ℂ))
    (fun _ i g ⟨f, h1, h2⟩ => ?_) ⟨_, .term 1 [([], 1)] 0 0, fun s y hy => ?_⟩ k
  · obtain ⟨f', h3, h4⟩ := h1.deriv h0 i
    refine ⟨f', h3, fun s y hy => ?_⟩
    have h5 : Filter.Tendsto (Function.update y i) (nhds (y i)) (nhds y) := by
      simpa using (continuous_const.update i continuous_id :
        Continuous (Function.update y i)).tendsto (y i)
    have h6 : (fun r => g s (Function.update y i r)) =ᶠ[nhds (y i)] fun r =>
        (f s (Function.update y i r) : ℂ) :=
      (h5.eventually (T.isOpen_dom.mem_nhds hy)).mono fun r hr => h2 s _ hr
    change -_root_.deriv (fun r => g s (Function.update y i r)) (y i) = _
    rw [h6.deriv_eq, (h4 s y hy).ofReal_comp.deriv]
    simp
  · have h1 : ZPoly.eval ([([], 1)] : ZPoly) y = 1 := by simp [ZPoly.eval, mono]
    rcases s with _ | t
    · simp [gaussO, h1, Complex.ofReal_cpow hy.2.le]
    · simp [gaussO, gaussT, h1, Complex.ofReal_cpow hy.1.le, neg_div]

/-- **The integral over the dilation parameter commutes with the derivatives.** -/
theorem Rep.integral {T : S.Jet K} (h0 : 0 < d) {f : Option ℝ → (Fin K → ℝ) → ℝ} (h : T.Rep d f)
    {y : Fin K → ℝ} (hy : y ∈ T.dom) :
    IntegrableOn (fun t => t ^ (d / 2 - 1) * Real.exp (-t) * f (some t) y) (Ioi 0) ∧
      ∫ t in Ioi 0, t ^ (d / 2 - 1) * Real.exp (-t) * f (some t) y = f none y := by
  induction h with
  | add _ _ hf hg =>
    simp only [mul_add]
    exact ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩
  | term c Q a j =>
    have hu := hy.1
    have hq : 0 < 1 + ZPoly.eval T.Φ y / ZPoly.eval T.U y := by
      rw [one_add_div hu.ne']; exact div_pos hy.2 hu
    have hj : 0 < d / 2 + j := by positivity
    have h1 : ∀ t ∈ Ioi (0 : ℝ), c * ZPoly.eval Q y * ZPoly.eval T.U y ^ (-(d / 2) - a) *
        (t ^ (d / 2 + j - 1) * Real.exp (-((1 + ZPoly.eval T.Φ y / ZPoly.eval T.U y) * t))) =
        t ^ (d / 2 - 1) * Real.exp (-t) * (c * ZPoly.eval Q y * (ZPoly.eval T.U y ^ (-(d / 2) - a) *
          t ^ j * Real.exp (-(t * ZPoly.eval T.Φ y / ZPoly.eval T.U y)))) := fun t ht => by
      rw [show d / 2 + j - 1 = d / 2 - 1 + j by ring, Real.rpow_add_natCast (ne_of_gt ht),
        show -((1 + ZPoly.eval T.Φ y / ZPoly.eval T.U y) * t) =
          -t + -(t * ZPoly.eval T.Φ y / ZPoly.eval T.U y) by ring, Real.exp_add]
      ring
    simp only [Option.elim_some, Option.elim_none]
    refine ⟨IntegrableOn.congr_fun ((integrable_wt hj hq).const_mul _) h1 measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hj hq, one_add_div hu.ne', one_div_div,
      Real.div_rpow hu.le hy.2.le, Real.rpow_neg hy.2.le,
      show ZPoly.eval T.U y ^ ((j : ℝ) - a) = ZPoly.eval T.U y ^ (-(d / 2) - a) *
        ZPoly.eval T.U y ^ (d / 2 + j) by rw [← Real.rpow_add hu]; congr 1; ring]
    ring

end QED.DimReg.LineCont.FacetFamily.Split.Jet
