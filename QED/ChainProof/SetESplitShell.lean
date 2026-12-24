/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetESplit
public import QED.GradedProof.GEx2Solve
public import QED.GradedProof.SE2Clause3
public import QED.GradedProof.SE2RealLim

/-!
# Set (e): the calculus of the shell and charge conditions

Helper for the level-`1` split (packet P8). The conditions `IsShellZero` and `IsChargeZero` of
`SetESplit.lean` are the frozen conditions (Gs₂), (Gs₃) for an arbitrary family of amplitudes.

* `IsShellZero.add`, `.sub`, `.congr` and `IsChargeZero.add`, `.sub`, `.congr`.
* `IsShellZero.tree_unique`, `IsChargeZero.tree_unique`: at most one tree term makes a family
  satisfy the condition.
* `exists_isShellZero`: a family with a covariant limit, differentiable along lines and `♯`-fixed,
  satisfies the condition after subtraction of a real tree term.
-/

@[expose] public section

open Complex Filter Topology Matrix

namespace QED.ChainProof.SetESplit

open QED.GradedProof

/-- The tree term `a p̸ + b M`. -/
noncomputable def treeMat (M a b : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (a : ℂ) • Dirac.slash p + ((b * M : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

variable {M : ℝ} {G H : ℝ → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℂ}

theorem region_mono (hM : 0 < M) {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') {s : ℝ}
    (hs : -(M + r) ^ 2 < s) : -(M + r') ^ 2 < s := by nlinarith

theorem IsShellZero.congr (hG : IsShellZero M G)
    (h : ∀ p α β, ∀ᶠ ε in 𝓝[>] (0 : ℝ), G ε p α β = H ε p α β) : IsShellZero M H := by
  obtain ⟨r, hr, A, B, hl, h0, h1⟩ := hG
  exact ⟨r, hr, A, B, fun p hp α β => (hl p hp α β).congr' (h p α β), h0, h1⟩

theorem IsShellZero.lin (hM : 0 < M) (c : ℂ) (hG : IsShellZero M G) (hH : IsShellZero M H) :
    IsShellZero M fun ε p α β => G ε p α β + c * H ε p α β := by
  obtain ⟨r, hr, A, B, hl, h0, h1⟩ := hG
  obtain ⟨r', hr', A', B', hl', h0', h1'⟩ := hH
  have hρ : 0 < min r r' := lt_min hr hr'
  refine ⟨min r r', hρ, fun s => A s + c * A' s, fun s => B s + c * B' s, fun p hp α β => ?_,
    ?_, ?_⟩
  · have := (hl p (region_mono hM hρ (min_le_left _ _) hp) α β).add
      ((hl' p (region_mono hM hρ (min_le_right _ _) hp) α β).const_mul c)
    convert this using 2
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · linear_combination h0 + c * h0'
  · have := h1.add (h1'.const_mul c)
    simp only [mul_zero, add_zero] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply]
    ring

theorem IsShellZero.add (hM : 0 < M) (hG : IsShellZero M G) (hH : IsShellZero M H) :
    IsShellZero M fun ε p α β => G ε p α β + H ε p α β := by
  simpa only [one_mul] using hG.lin hM 1 hH

theorem IsShellZero.sub (hM : 0 < M) (hG : IsShellZero M G) (hH : IsShellZero M H) :
    IsShellZero M fun ε p α β => G ε p α β - H ε p α β := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hG.lin hM (-1) hH

/-- A tree term on shell vanishes. -/
theorem IsShellZero.tree_eq_zero (hM : 0 < M) {a b : ℝ}
    (h : IsShellZero M fun _ p α β => treeMat M a b p α β) : a = 0 ∧ b = 0 := by
  obtain ⟨r, hr, A, B, hl, h0, h1⟩ := h
  have hl' : ∀ p : Fin 4 → ℝ, -(M + r) ^ 2 < Minkowski.dot p p → ∀ α β : Fin 4,
      Tendsto (fun _ : ℝ => treeMat M a b p α β) (𝓝[>] 0)
        (𝓝 (((fun _ : ℝ => (a : ℂ)) (Minkowski.dot p p) • Dirac.slash p
          + ((fun _ : ℝ => (b : ℂ)) (Minkowski.dot p p) * M) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ)) α β)) := fun p _ α β => by
    simp only [treeMat, Complex.ofReal_mul]
    exact tendsto_const_nhds
  obtain ⟨e0, e1⟩ := (onShell_congr (eventuallyEq_of_tendsto (A' := fun _ => (a : ℂ))
    (B' := fun _ => (b : ℂ)) hM hr hr hl hl')).1 ⟨h0, h1⟩
  have hd : HasDerivAt (fun z : ℝ => (a : ℂ) * (z : ℂ) + (b : ℂ) * M) (a : ℂ) (-M) := by
    simpa using ((hasDerivAt_id (-M)).ofReal_comp.const_mul (a : ℂ)).add_const ((b : ℂ) * M)
  have ha : (a : ℂ) = 0 := hd.unique e1
  have ha' : a = 0 := by exact_mod_cast ha
  refine ⟨ha', ?_⟩
  simp only [ha, zero_mul, zero_add] at e0
  have := (mul_eq_zero.1 e0).resolve_right (by exact_mod_cast hM.ne')
  exact_mod_cast this

/-- **At most one tree term puts a family on shell.** -/
theorem IsShellZero.tree_unique (hM : 0 < M) {a b a' b' : ℝ}
    (h : IsShellZero M fun ε p α β => G ε p α β - treeMat M a b p α β)
    (h' : IsShellZero M fun ε p α β => G ε p α β - treeMat M a' b' p α β) :
    a = a' ∧ b = b' := by
  have := (h'.sub hM h).congr (H := fun _ p α β => treeMat M (a - a') (b - b') p α β)
    fun p α β => Eventually.of_forall fun ε => by
      simp only [treeMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
  obtain ⟨h1, h2⟩ := this.tree_eq_zero hM
  exact ⟨by linarith, by linarith⟩

/-- **A family with a covariant, differentiable, real limit is on shell after subtraction of one
real tree term.** -/
theorem exists_isShellZero (hM : 0 < M) {r : ℝ} (hr : 0 < r) (h₁ : SE2.HasSEForm (M + r) G)
    (h₂ : SE2.HasSEFormD (M + r) G) (h₃ : SE2Real.HasSharpLim (M + r) 1 G) :
    ∃ a b : ℝ, IsShellZero M fun ε p α β => G ε p α β - treeMat M a b p α β := by
  obtain ⟨AB, hAB, -⟩ := SE2.existsUnique_of_hasSEForm hM.ne' h₁
  set A : ℝ → ℂ := fun s => if h : -(M + r) ^ 2 < s then (AB ⟨s, h⟩).1 else 0
  set B : ℝ → ℂ := fun s => if h : -(M + r) ^ 2 < s then (AB ⟨s, h⟩).2 else 0
  have hlim : ∀ p : Fin 4 → ℝ, -(M + r) ^ 2 < Minkowski.dot p p → ∀ α β : Fin 4,
      Tendsto (fun ε : ℝ => G ε p α β) (𝓝[>] 0)
        (𝓝 ((A (Minkowski.dot p p) • Dirac.slash p
          + (B (Minkowski.dot p p) * M) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) α β)) := by
    intro p hp α β
    have h := hAB p hp α β
    simp only [A, B, hp, dite_true]
    exact h
  have hd : DifferentiableAt ℝ (GEx2.shellFun A B M) (-M) :=
    SE2.differentiableAt_of_hasSEFormD h₂ hM (by linarith) A B hlim
  obtain ⟨W, hW⟩ := h₃
  have hreal : ∀ z : ℝ, z < 0 → -(M + r) < z → (GEx2.shellFun A B M z).im = 0 := by
    intro z hz0 hz1
    have hpp : Minkowski.dot ((-z) • SE2.timeVec) ((-z) • SE2.timeVec) = -z ^ 2 := by
      rw [SE2.dot_smul_timeVec, neg_sq]
    have hlt : -(M + r) ^ 2 < Minkowski.dot ((-z) • SE2.timeVec) ((-z) • SE2.timeVec) := by
      rw [hpp]
      nlinarith
    have h1 := hW _ hlt
    have h2 := hlim _ hlt
    rw [hpp] at h2
    obtain ⟨ha, hb⟩ := SE2Real.im_eq_zero_of_limit h1.1 (by rw [h1.2, one_smul]) hM.ne'
      (by rw [hpp]; nlinarith) h2
    simp only [GEx2.shellFun, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, ha, hb]
    ring
  have h0 := hreal (-M) (by linarith) (by linarith)
  have h1 : (deriv (GEx2.shellFun A B M) (-M)).im = 0 := by
    refine SE2Real.im_deriv_eq_zero ?_
    filter_upwards [Ioo_mem_nhds (show -(M + r) < -M by linarith) (show -M < 0 by linarith)]
      with z hz
    exact hreal z hz.2 hz.1
  set v := GEx2.shellFun A B M (-M) with hv
  set d := deriv (GEx2.shellFun A B M) (-M) with hddef
  have hvre : ((v.re : ℝ) : ℂ) = v := Complex.ext (by simp) (by simp [h0])
  have hdre : ((d.re : ℝ) : ℂ) = d := Complex.ext (by simp) (by simp [h1])
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨d.re, (v.re + d.re * M) / M, r, hr, fun s => A s - d.re,
    fun s => B s - ((v.re + d.re * M) / M : ℝ), fun p hp α β => ?_, ?_, ?_⟩
  · have h := (hlim p hp α β).sub (tendsto_const_nhds
      (x := treeMat M d.re ((v.re + d.re * M) / M) p α β))
    convert h using 2
    simp only [treeMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · have hv' : A (-M ^ 2) * ((-M : ℝ) : ℂ) + B (-M ^ 2) * M = v := by
      simp only [hv, GEx2.shellFun, neg_sq]
    push_cast at hv' ⊢
    rw [hvre, hdre]
    field_simp
    linear_combination hv'
  · have hD := hd.hasDerivAt.sub (((hasDerivAt_id (-M)).ofReal_comp.const_mul
      (d.re : ℂ)).add_const ((((v.re + d.re * M) / M : ℝ) : ℂ) * M))
    have e : d - (d.re : ℂ) * ((1 : ℝ) : ℂ) = 0 := by rw [hdre]; simp
    rw [← hddef, e] at hD
    refine hD.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [GEx2.shellFun, Pi.sub_apply, id]
    ring

/-! ### The charge condition -/

variable {V W : ℝ → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}

theorem IsChargeZero.congr (hV : IsChargeZero M V)
    (h : ∀ p μ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), V ε p μ = W ε p μ) : IsChargeZero M W :=
  fun p hp hp0 μ u w hu hw => (hV p hp hp0 μ u w hu hw).congr' <| by
    filter_upwards [h p μ] with ε hε
    rw [hε]

theorem IsChargeZero.add (hV : IsChargeZero M V) (hW : IsChargeZero M W) :
    IsChargeZero M fun ε p μ => V ε p μ + W ε p μ := fun p hp hp0 μ u w hu hw => by
  simpa only [Matrix.add_mulVec, dotProduct_add, add_zero] using
    (hV p hp hp0 μ u w hu hw).add (hW p hp hp0 μ u w hu hw)

theorem IsChargeZero.sub (hV : IsChargeZero M V) (hW : IsChargeZero M W) :
    IsChargeZero M fun ε p μ => V ε p μ - W ε p μ := fun p hp hp0 μ u w hu hw => by
  simpa only [Matrix.sub_mulVec, dotProduct_sub, sub_zero] using
    (hV p hp hp0 μ u w hu hw).sub (hW p hp hp0 μ u w hu hw)

/-- **At most one tree term normalizes the charge of a family.** -/
theorem IsChargeZero.tree_unique (hM : 0 < M) {a b : ℝ}
    (h : IsChargeZero M fun ε p μ => V ε p μ + (a : ℂ) • Dirac.gamma μ)
    (h' : IsChargeZero M fun ε p μ => V ε p μ + (b : ℂ) • Dirac.gamma μ) : a = b := by
  set pr : Fin 4 → ℝ := Pi.single 0 M
  have hpr : Minkowski.dot pr pr = -M ^ 2 := by simp [pr, Minkowski.dot_eq]; ring
  have hpr0 : 0 < pr 0 := by simp [pr, hM]
  obtain ⟨u, w, hu, hw, hne⟩ :=
    QED.OneLoop.VertexLimit.exists_sandwich_gamma_zero_ne_zero hM hpr hpr0
  have hs := h.sub h' pr hpr hpr0 0 u w hu hw
  simp only [add_sub_add_left_eq_sub, ← sub_smul, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at hs
  have h0 := tendsto_nhds_unique tendsto_const_nhds hs
  have := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hne)
  exact_mod_cast this

end QED.ChainProof.SetESplit

end
