/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerAnalytic
public import QED.FourLoop.SetFour.InnerTurnMatrix
import QED.TotalProof.LblWordDirac

/-!
# Group IV(d): the half turn about a direction

The half turn about a real unit vector `u` keeps `u` and changes the sign of the orthogonal
vectors. It is the similarity of the gamma matrices by the slash of `u`, and every direction is the
image of the time axis under a half turn.

* `halfTurn`: the half turn of a complex vector;
* `conj_half`: its similarity;
* `sum_multi`: a sum over four indices of a product of two multilinear functions of the gamma
  matrices is the same for the turned gamma matrices;
* `sum_box_half`: **the contraction of a line with the light-by-light tensor** does not change when
  all momenta and the matrices of the line are turned.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-! ### The half turn -/

/-- The half turn about `u`, of a complex vector. -/
def halfTurn (u : Fin 4 → ℝ) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := fun μ => 2 * (∑ ρ, (u ρ : ℂ) * x ρ) * u μ - x μ
  map_add' x y := by
    funext μ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext μ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c, ← Finset.mul_sum]
    ring

theorem halfTurn_apply (u : Fin 4 → ℝ) (x : Fin 4 → ℂ) (μ : Fin 4) :
    halfTurn u x μ = 2 * (∑ ρ, (u ρ : ℂ) * x ρ) * u μ - x μ := rfl

/-- A unit vector. -/
def IsUnitE (u : Fin 4 → ℝ) : Prop := ∑ μ, u μ ^ 2 = 1

theorem IsUnitE.cast {u : Fin 4 → ℝ} (h : IsUnitE u) : ∑ μ, (u μ : ℂ) * u μ = 1 := by
  have : ((∑ μ, u μ ^ 2 : ℝ) : ℂ) = 1 := by rw [h, ofReal_one]
  simpa [sq] using this

theorem halfTurn_twice {u : Fin 4 → ℝ} (h : IsUnitE u) (x : Fin 4 → ℂ) :
    halfTurn u (halfTurn u x) = x := by
  have h1 : ∑ ρ, (u ρ : ℂ) * halfTurn u x ρ = ∑ ρ, (u ρ : ℂ) * x ρ := by
    simp only [halfTurn_apply]
    obtain ⟨c, hc⟩ : ∃ c, c = ∑ ρ, (u ρ : ℂ) * x ρ := ⟨_, rfl⟩
    have e : ∑ ρ, (u ρ : ℂ) * (2 * c * u ρ - x ρ) =
        2 * c * ∑ ρ, (u ρ : ℂ) * u ρ - ∑ ρ, (u ρ : ℂ) * x ρ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    rw [← hc, e, h.cast, ← hc]
    ring
  funext μ
  rw [halfTurn_apply, h1, halfTurn_apply]
  ring

theorem sqC_halfTurn {u : Fin 4 → ℝ} (h : IsUnitE u) (x : Fin 4 → ℂ) :
    sqC (halfTurn u x) = sqC x := by
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ ρ, (u ρ : ℂ) * x ρ := ⟨_, rfl⟩
  have e : sqC (halfTurn u x) = 4 * c ^ 2 * ∑ μ, (u μ : ℂ) * u μ -
      4 * c * (∑ ρ, (u ρ : ℂ) * x ρ) + sqC x := by
    have s (a b : ℂ) : (2 * c * a - b) ^ 2 = 4 * c ^ 2 * (a * a) - 4 * c * (a * b) + b ^ 2 := by
      ring
    simp only [sqC, halfTurn_apply, ← hc, s, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [e, h.cast, ← hc]
  ring

/-- The slash of a half turn. -/
theorem slashE_halfTurn (u : Fin 4 → ℝ) (x : Fin 4 → ℂ) :
    slashE (halfTurn u x) = (2 * ∑ ρ, (u ρ : ℂ) * x ρ) • slashE (castE u) - slashE x := by
  simp only [slashE, halfTurn_apply, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul,
    castE]

private theorem slash_mul (x y : Fin 4 → ℂ) :
    slashE x * slashE y = (-2 * ∑ ρ, x ρ * y ρ) • (1 : Spin) - slashE y * slashE x := by
  rw [eq_sub_iff_add_eq]
  have h := Word.slashE_sq (x + y)
  have hx := Word.slashE_sq x
  have hy := Word.slashE_sq y
  have ha : slashE (x + y) = slashE x + slashE y := by
    simp only [slashE, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [ha, add_mul, mul_add, mul_add, hx, hy] at h
  have e : ∑ μ, (x + y) μ ^ 2 = ∑ μ, x μ ^ 2 + ∑ μ, y μ ^ 2 + 2 * ∑ ρ, x ρ * y ρ := by
    simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  rw [e] at h
  linear_combination (norm := module) (1 : ℂ) • h

/-- **The half turn is a similarity** of the gamma matrices. -/
theorem conj_half {u : Fin 4 → ℝ} (h : IsUnitE u) : ∃ V W : Spin, V * W = 1 ∧ W * V = 1 ∧
    ∀ x, V * slashE x * W = slashE (halfTurn u x) := by
  have hs : slashE (castE u) * slashE (castE u) = -1 := by
    rw [Word.slashE_sq]
    have : ∑ μ, castE u μ ^ 2 = 1 := by simpa [castE, sq] using h.cast
    rw [this]
    simp
  refine ⟨slashE (castE u), -slashE (castE u), by rw [mul_neg, hs, neg_neg],
    by rw [neg_mul, hs, neg_neg], fun x => ?_⟩
  rw [slash_mul, sub_mul, mul_assoc (slashE x), mul_neg, mul_neg, hs, slashE_halfTurn]
  simp only [castE, neg_neg, mul_one, smul_mul_assoc, one_mul]
  module

/-! ### Multilinear functions of four matrices -/

/-- A function of four matrices which is linear in each of them. -/
def Multi (f : (Fin 4 → Spin) → ℂ) : Prop :=
  ∀ H i, IsLinearMap ℂ fun A => f (Function.update H i A)

theorem Multi.sum {ι : Type*} {s : Finset ι} {f : ι → (Fin 4 → Spin) → ℂ}
    (h : ∀ j ∈ s, Multi (f j)) : Multi fun H => ∑ j ∈ s, f j H := fun H i =>
  ⟨fun A B => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => (h j hj H i).map_add A B, fun c A => by
    rw [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => (h j hj H i).map_smul c A⟩

theorem Multi.add {f g : (Fin 4 → Spin) → ℂ} (hf : Multi f) (hg : Multi g) :
    Multi fun H => f H + g H := fun H i =>
  ⟨fun A B => by
    beta_reduce
    rw [(hf H i).map_add, (hg H i).map_add]
    ring, fun c A => by
    beta_reduce
    rw [(hf H i).map_smul, (hg H i).map_smul]
    simp only [smul_eq_mul]
    ring⟩

theorem Multi.mul_const {f : (Fin 4 → Spin) → ℂ} (hf : Multi f) (c : ℂ) :
    Multi fun H => f H * c := fun H i =>
  ⟨fun A B => by
    beta_reduce
    rw [(hf H i).map_add]
    ring, fun c A => by
    beta_reduce
    rw [(hf H i).map_smul]
    simp only [smul_eq_mul]
    ring⟩

/-- A permutation of the four matrices. -/
theorem Multi.comp {f : (Fin 4 → Spin) → ℂ} (hf : Multi f) (o : Equiv.Perm (Fin 4)) :
    Multi fun H => f fun j => H (o j) := fun H i => by
  have e (A : Spin) : (fun j => Function.update H i A (o j)) =
      Function.update (fun j => H (o j)) (o.symm i) A := by
    funext j
    simp only [Function.update_apply, Equiv.eq_symm_apply]
  simp only [e]
  exact hf _ _

theorem multi_ringWord (S : Fin 4 → Spin) : Multi fun H => ringWord H S := by
  intro H i
  constructor
  · intro A B
    fin_cases i <;> simp [ringWord, mul_add, add_mul, trace_add]
  · intro c A
    fin_cases i <;> simp [ringWord, trace_smul]

theorem multi_ringWord_right (H : Fin 4 → Spin) : Multi fun S => ringWord H S := by
  intro S i
  constructor
  · intro A B
    fin_cases i <;> simp [ringWord, mul_add, add_mul, trace_add]
  · intro c A
    fin_cases i <;> simp [ringWord, trace_smul]

/-- The turned gamma matrix. -/
noncomputable def gammaT (u : Fin 4 → ℝ) (μ : Fin 4) : Spin :=
  (2 * (u μ : ℂ)) • slashE (castE u) - gammaE μ

/-- **One pair of indices**: the sum does not see the turn. -/
theorem sum_pair {u : Fin 4 → ℝ} (h : IsUnitE u) {β : Spin → Spin → ℂ}
    (h1 : ∀ B, IsLinearMap ℂ fun A => β A B) (h2 : ∀ A, IsLinearMap ℂ (β A)) :
    ∑ μ, β (gammaT u μ) (gammaT u μ) = ∑ μ, β (gammaE μ) (gammaE μ) := by
  set s := slashE (castE u) with hs
  have a1 (B : Spin) : β s B = ∑ μ, (u μ : ℂ) * β (gammaE μ) B := by
    have := map_sum (IsLinearMap.mk' _ (h1 B)) (fun μ => (u μ : ℂ) • gammaE μ) Finset.univ
    simp only [IsLinearMap.mk'_apply] at this
    rw [hs, slashE]
    refine this.trans (Finset.sum_congr rfl fun μ _ => ?_)
    exact (h1 B).map_smul _ _
  have a2 (A : Spin) : β A s = ∑ μ, (u μ : ℂ) * β A (gammaE μ) := by
    have := map_sum (IsLinearMap.mk' _ (h2 A)) (fun μ => (u μ : ℂ) • gammaE μ) Finset.univ
    simp only [IsLinearMap.mk'_apply] at this
    rw [hs, slashE]
    refine this.trans (Finset.sum_congr rfl fun μ _ => ?_)
    exact (h2 A).map_smul _ _
  have e (μ : Fin 4) : β (gammaT u μ) (gammaT u μ) = 4 * β s s * ((u μ : ℂ) * u μ) -
      2 * ((u μ : ℂ) * β s (gammaE μ)) - 2 * ((u μ : ℂ) * β (gammaE μ) s) +
        β (gammaE μ) (gammaE μ) := by
    have m1 (B : Spin) : β (gammaT u μ) B = 2 * (u μ : ℂ) * β s B - β (gammaE μ) B := by
      rw [gammaT, (h1 B).map_sub, (h1 B).map_smul, smul_eq_mul]
    have m2 (A : Spin) : β A (gammaT u μ) = 2 * (u μ : ℂ) * β A s - β A (gammaE μ) := by
      rw [gammaT, (h2 A).map_sub, (h2 A).map_smul, smul_eq_mul]
    rw [m1, m2, m2]
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h.cast,
    ← a1, ← a2]
  ring

/-- **Four pairs of indices.** -/
theorem sum_multi {u : Fin 4 → ℝ} (h : IsUnitE u) {f g : (Fin 4 → Spin) → ℂ} (hf : Multi f)
    (hg : Multi g) :
    ∑ ν : Fin 4 → Fin 4, f (fun j => gammaT u (ν j)) * g (fun j => gammaT u (ν j)) =
      ∑ ν : Fin 4 → Fin 4, f (fun j => gammaE (ν j)) * g fun j => gammaE (ν j) := by
  let H (s : Finset (Fin 4)) (ν : Fin 4 → Fin 4) (j : Fin 4) : Spin :=
    if j ∈ s then gammaT u (ν j) else gammaE (ν j)
  have key (s : Finset (Fin 4)) : ∑ ν, f (H s ν) * g (H s ν) =
      ∑ ν : Fin 4 → Fin 4, f (fun j => gammaE (ν j)) * g fun j => gammaE (ν j) := by
    induction s using Finset.induction_on with
    | empty => simp [H]
    | insert i s hi ih =>
      rw [← ih]
      let e := Equiv.funSplitAt i (Fin 4)
      rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right,
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun w _ => ?_
      have val (a j : Fin 4) : e.symm (a, w) j = if hj : j = i then a else w ⟨j, hj⟩ := by
        simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
      have e1 (a : Fin 4) : H (insert i s) (e.symm (a, w)) =
          Function.update (H s (e.symm (0, w))) i (gammaT u a) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [H, val]
        · simp [H, val, hj]
      have e2 (a : Fin 4) : H s (e.symm (a, w)) =
          Function.update (H s (e.symm (0, w))) i (gammaE a) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [H, val, hi]
        · simp [H, val, hj]
      have p := sum_pair h (β := fun A B => f (Function.update (H s (e.symm (0, w))) i A) *
        g (Function.update (H s (e.symm (0, w))) i B))
        (fun B => ⟨fun A A' => by rw [(hf _ _).map_add]; ring, fun c A => by
          rw [(hf _ _).map_smul]; simp only [smul_eq_mul]; ring⟩)
        (fun A => ⟨fun B B' => by rw [(hg _ _).map_add]; ring, fun c B => by
          rw [(hg _ _).map_smul]; simp only [smul_eq_mul]; ring⟩)
      exact (Finset.sum_congr rfl fun a _ => by rw [e1 a]).trans
        (p.trans (Finset.sum_congr rfl fun a _ => by rw [e2 a]))
  simpa [H] using key Finset.univ

/-! ### The tensor -/

variable {V W : Spin}

/-- One order of the loop with arbitrary matrices at the photons. -/
noncomputable def ringTermM (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (H : Fin 4 → Spin)
    (x : Fin 4 → ℝ) : ℂ :=
  let S := fun j => numE 1 (ringMom o k j - ringMean o k x)
  let D := ringDen o k x
  ringWord (fun j => H (o j)) S / D ^ 2 + ringWord₂ (fun j => H (o j)) S / (2 * D) -
    Complex.log D / 4 * ringWord₄ fun j => H (o j)

theorem ringTerm_eq (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4)
    (x : Fin 4 → ℝ) : ringTerm o k ν x = ringTermM o k (fun j => gammaE (ν j)) x := rfl

theorem multi_ringTermM (o : Equiv.Perm (Fin 4)) (k : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    Multi fun H => ringTermM o k H x := by
  have w (S : Fin 4 → Spin) := (multi_ringWord S).comp o
  have h1 := (w fun j => numE 1 (ringMom o k j - ringMean o k x)).mul_const
    (ringDen o k x ^ 2)⁻¹
  have h2 : Multi fun H => ringWord₂ (fun j => H (o j))
      (fun j => numE 1 (ringMom o k j - ringMean o k x)) * (2 * ringDen o k x)⁻¹ :=
    (Multi.sum fun i _ => Multi.sum fun j _ => Multi.sum fun μ _ => w _).mul_const _
  have h3 : Multi fun H => ringWord₄ (fun j => H (o j)) * -(Complex.log (ringDen o k x) / 4) :=
    (Multi.sum fun μ _ => Multi.sum fun τ _ => ((w _).add (w _)).add (w _)).mul_const _
  have e : (fun H => ringTermM o k H x) = fun H => ringWord (fun j => H (o j))
      (fun j => numE 1 (ringMom o k j - ringMean o k x)) * (ringDen o k x ^ 2)⁻¹ +
        ringWord₂ (fun j => H (o j)) (fun j => numE 1 (ringMom o k j - ringMean o k x)) *
          (2 * ringDen o k x)⁻¹ + ringWord₄ (fun j => H (o j)) *
            -(Complex.log (ringDen o k x) / 4) := by
    funext H
    simp only [ringTermM]
    ring
  rw [e]
  exact (h1.add h2).add h3

private theorem word_turn (h1 : V * W = 1) (H S : Fin 4 → Spin) :
    ringWord H (fun j => V * S j * W) = ringWord (fun j => W * H j * V) S := by
  have e : ringWord H (fun j => V * S j * W) = trace (V * (W * H 0 * V * S 0 * (W * H 1 * V) *
      S 1 * (W * H 2 * V) * S 2 * (W * H 3 * V) * S 3) * W) := by
    have c (A : Spin) : V * (W * A) = A := by rw [← mul_assoc, h1, one_mul]
    simp only [ringWord, mul_assoc, c]
  rw [e, conj_trace (mul_eq_one_comm.1 h1)]
  rfl

section Turn

variable {u : Fin 4 → ℝ} (h : IsUnitE u) (h1 : V * W = 1)
  (hg : ∀ x, V * slashE x * W = slashE (halfTurn u x))

include hg in
private theorem conj_gamma (μ : Fin 4) : V * gammaE μ * W = gammaT u μ := by
  have e : slashE (Pi.single μ 1) = gammaE μ := by
    simp [slashE, Pi.single_apply]
  rw [← e, hg, slashE_halfTurn, gammaT, e]
  simp [Pi.single_apply]

include h h1 hg in
private theorem conj_gamma' (μ : Fin 4) : W * gammaE μ * V = gammaT u μ := by
  have h2 := mul_eq_one_comm.1 h1
  have e : slashE (Pi.single μ 1) = gammaE μ := by
    simp [slashE, Pi.single_apply]
  have e2 : W * slashE (Pi.single μ 1) * V = slashE (halfTurn u (Pi.single μ 1)) := by
    nth_rewrite 1 [← halfTurn_twice h (Pi.single μ 1)]
    rw [← hg]
    calc _ = W * V * slashE (halfTurn u (Pi.single μ 1)) * (W * V) := by simp only [mul_assoc]
      _ = _ := by rw [h2, one_mul, mul_one]
  rw [← e, e2, slashE_halfTurn, gammaT, e]
  simp [Pi.single_apply]

private theorem conj_update' {m : ℕ} (S : Fin m → Spin) (i : Fin m) (A : Spin) :
    (fun j => V * Function.update S i A j * W) =
      Function.update (fun j => V * S j * W) i (V * A * W) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

include h in
/-- One contracted pair in a word. -/
private theorem pair_word (H S : Fin 4 → Spin) {i j : Fin 4} (hij : i ≠ j) :
    ∑ μ, ringWord H (Function.update (Function.update S i (gammaT u μ)) j (gammaT u μ)) =
      ∑ μ, ringWord H (Function.update (Function.update S i (gammaE μ)) j (gammaE μ)) := by
  refine sum_pair h (β := fun A B => ringWord H (Function.update (Function.update S i A) j B))
    (fun B => ?_) fun A => multi_ringWord_right H _ j
  simp only [Function.update_comm hij]
  exact multi_ringWord_right H _ i

include h h1 hg in
theorem ringWord₂_half (H S : Fin 4 → Spin) :
    ringWord₂ H (fun j => V * S j * W) = ringWord₂ (fun j => W * H j * V) S := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [← pair_word h H _ (Finset.mem_Ioi.1 hj).ne]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← word_turn h1, conj_update', conj_update', conj_gamma hg]

include h h1 hg in
theorem ringWord₄_half (H : Fin 4 → Spin) :
    ringWord₄ (fun j => W * H j * V) = ringWord₄ H := by
  have vec (A B C D : Spin) : (fun j => V * (![A, B, C, D] : Fin 4 → Spin) j * W) =
      ![V * A * W, V * B * W, V * C * W, V * D * W] := by
    funext j; fin_cases j <;> rfl
  have up (S : Fin 4 → Spin) {i j : Fin 4} (hij : i ≠ j) (F : Spin → Spin → Fin 4 → Spin)
      (hF : ∀ A B, F A B = Function.update (Function.update S i A) j B) :
      ∑ μ, ringWord H (F (gammaT u μ) (gammaT u μ)) =
        ∑ μ, ringWord H (F (gammaE μ) (gammaE μ)) := by
    simp only [hF]
    exact pair_word h H S hij
  simp only [ringWord₄, Finset.sum_add_distrib, ← word_turn h1, vec, conj_gamma hg]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · calc _ = ∑ μ, ∑ τ, ringWord H ![gammaT u μ, gammaT u μ, gammaE τ, gammaE τ] :=
          Finset.sum_congr rfl fun μ _ => up ![gammaT u μ, gammaT u μ, 0, 0]
            (show (2 : Fin 4) ≠ 3 by decide) (fun A B => ![gammaT u μ, gammaT u μ, A, B])
            fun A B => by funext l; fin_cases l <;> rfl
      _ = ∑ τ, ∑ μ, ringWord H ![gammaT u μ, gammaT u μ, gammaE τ, gammaE τ] := Finset.sum_comm
      _ = ∑ τ, ∑ μ, ringWord H ![gammaE μ, gammaE μ, gammaE τ, gammaE τ] :=
          Finset.sum_congr rfl fun τ _ => up ![0, 0, gammaE τ, gammaE τ]
            (show (0 : Fin 4) ≠ 1 by decide) (fun A B => ![A, B, gammaE τ, gammaE τ])
            fun A B => by funext l; fin_cases l <;> rfl
      _ = _ := Finset.sum_comm
  · calc _ = ∑ μ, ∑ τ, ringWord H ![gammaT u μ, gammaE τ, gammaT u μ, gammaE τ] :=
          Finset.sum_congr rfl fun μ _ => up ![gammaT u μ, 0, gammaT u μ, 0]
            (show (1 : Fin 4) ≠ 3 by decide) (fun A B => ![gammaT u μ, A, gammaT u μ, B])
            fun A B => by funext l; fin_cases l <;> rfl
      _ = ∑ τ, ∑ μ, ringWord H ![gammaT u μ, gammaE τ, gammaT u μ, gammaE τ] := Finset.sum_comm
      _ = ∑ τ, ∑ μ, ringWord H ![gammaE μ, gammaE τ, gammaE μ, gammaE τ] :=
          Finset.sum_congr rfl fun τ _ => up ![0, gammaE τ, 0, gammaE τ]
            (show (0 : Fin 4) ≠ 2 by decide) (fun A B => ![A, gammaE τ, B, gammaE τ])
            fun A B => by funext l; fin_cases l <;> rfl
      _ = _ := Finset.sum_comm
  · calc _ = ∑ μ, ∑ τ, ringWord H ![gammaT u μ, gammaE τ, gammaE τ, gammaT u μ] :=
          Finset.sum_congr rfl fun μ _ => up ![gammaT u μ, 0, 0, gammaT u μ]
            (show (1 : Fin 4) ≠ 2 by decide) (fun A B => ![gammaT u μ, A, B, gammaT u μ])
            fun A B => by funext l; fin_cases l <;> rfl
      _ = ∑ τ, ∑ μ, ringWord H ![gammaT u μ, gammaE τ, gammaE τ, gammaT u μ] := Finset.sum_comm
      _ = ∑ τ, ∑ μ, ringWord H ![gammaE μ, gammaE τ, gammaE τ, gammaE μ] :=
          Finset.sum_congr rfl fun τ _ => up ![0, gammaE τ, gammaE τ, 0]
            (show (0 : Fin 4) ≠ 3 by decide) (fun A B => ![A, gammaE τ, gammaE τ, B])
            fun A B => by funext l; fin_cases l <;> rfl
      _ = _ := Finset.sum_comm

include h1 hg in
theorem numE_half (M : ℝ) (x : Fin 4 → ℂ) : numE M (halfTurn u x) = V * numE M x * W := by
  rw [numE, numE, mul_sub, sub_mul, hg, mul_smul_comm, smul_mul_assoc, mul_one, h1]

include h h1 hg in
/-- One order at turned momenta. -/
theorem ringTermM_half (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (H : Fin 4 → Spin)
    (x : Fin 4 → ℝ) : ringTermM o (fun j => halfTurn u (k j)) H x =
      ringTermM o k (fun j => W * H j * V) x := by
  have m (j : Fin 4) : ringMom o (fun j => halfTurn u (k j)) j = halfTurn u (ringMom o k j) := by
    simp only [ringMom, map_neg, map_sum]
  have mm : ringMean o (fun j => halfTurn u (k j)) x = halfTurn u (ringMean o k x) := by
    simp only [ringMean, m, map_sum, map_smul]
  have hD : ringDen o (fun j => halfTurn u (k j)) x = ringDen o k x := by
    simp only [ringDen, m, mm, sqC_halfTurn h]
  simp only [ringTermM, hD, m, mm, ← map_sub, numE_half h1 hg]
  rw [word_turn h1, ringWord₂_half h h1 hg, ← ringWord₄_half h h1 hg fun j => H (o j)]

/-- The order of the photons as a permutation. -/
theorem order_perm (σ : Equiv.Perm (Fin 3)) : ∃ o : Equiv.Perm (Fin 4), ⇑o = order σ := by
  have hi : Function.Injective (order σ) := by
    revert σ
    decide
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hi), rfl⟩

/-- The open line with arbitrary matrices at the photons, closed with `G`. -/
noncomputable def lineTr (G : Spin) (X : Fin 3 → Spin) (H : Fin 4 → Spin) : ℂ :=
  trace (G * (H 0 * X 0 * H 1 * X 1 * H 2 * X 2 * H 3))

theorem multi_lineTr (G : Spin) (X : Fin 3 → Spin) : Multi (lineTr G X) := by
  intro H i
  constructor
  · intro A B
    fin_cases i <;> simp [lineTr, mul_add, add_mul, trace_add]
  · intro c A
    fin_cases i <;> simp [lineTr, trace_smul]

theorem lineTr_eq (G : Spin) (X : Fin 3 → Spin) (ν : Fin 4 → Fin 4) :
    trace (G * lineWord ν X) = lineTr G X fun j => gammaE (ν j) := rfl

include h1 in
theorem lineTr_half (G : Spin) (X : Fin 3 → Spin) (H : Fin 4 → Spin) :
    lineTr (V * G * W) (fun j => V * X j * W) H = lineTr G X fun j => W * H j * V := by
  have e : lineTr (V * G * W) (fun j => V * X j * W) H = trace (V * (G * (W * H 0 * V * X 0 *
      (W * H 1 * V) * X 1 * (W * H 2 * V) * X 2 * (W * H 3 * V))) * W) := by
    simp only [lineTr, mul_assoc, h1, mul_one]
  rw [e, conj_trace (mul_eq_one_comm.1 h1)]
  rfl

include h h1 hg in
/-- **The contraction of the open line with the light-by-light tensor** does not change if all
momenta are turned and all matrices of the line are changed by the similarity. -/
theorem sum_box_half {k : Fin 4 → Fin 4 → ℂ} (hk : Good k)
    (hk' : Good fun j => halfTurn u (k j)) (G : Spin) (X : Fin 3 → Spin) :
    ∑ ν : Fin 4 → Fin 4, trace (V * G * W * lineWord ν fun j => V * X j * W) *
        box (fun j => halfTurn u (k j)) ν =
      ∑ ν : Fin 4 → Fin 4, trace (G * lineWord ν X) * box k ν := by
  have pull {k : Fin 4 → Fin 4 → ℂ} (hk : Good k) (c : (Fin 4 → Fin 4) → ℂ) :
      ∑ ν, c ν * box k ν = ∫ x in simplex, ∑ ν, c ν * boxTerm k ν x := by
    rw [integral_finsetSum _ fun ν _ => (hk.integrableOn ν).const_mul _]
    exact Finset.sum_congr rfl fun ν _ => by rw [integral_const_mul]; rfl
  rw [pull hk', pull hk]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have key (k : Fin 4 → Fin 4 → ℂ) (σ : Equiv.Perm (Fin 3)) : ∑ ν : Fin 4 → Fin 4,
      trace (V * G * W * lineWord ν fun j => V * X j * W) *
        ringTerm (order σ) (fun j => halfTurn u (k j)) ν (weights x) =
      ∑ ν : Fin 4 → Fin 4, trace (G * lineWord ν X) * ringTerm (order σ) k ν (weights x) := by
    obtain ⟨o, ho⟩ := order_perm σ
    simp only [ringTerm_eq, lineTr_eq, ringTermM_half h h1 hg, lineTr_half h1,
      conj_gamma' h h1 hg, ← ho]
    exact sum_multi h (multi_lineTr G X) (multi_ringTermM o k (weights x))
  have hz : (fun j => halfTurn u ((0 : Fin 4 → Fin 4 → ℂ) j)) = 0 := by
    funext j
    simp
  have key0 (σ : Equiv.Perm (Fin 3)) := key 0 σ
  rw [hz] at key0
  have sw (k : Fin 4 → Fin 4 → ℂ) (c : (Fin 4 → Fin 4) → ℂ) : ∑ ν, c ν * boxTerm k ν x =
      ∑ σ : Equiv.Perm (Fin 3), (∑ ν, c ν * ringTerm (order σ) k ν (weights x) -
        ∑ ν, c ν * ringTerm (order σ) 0 ν (weights x)) := by
    simp only [boxTerm, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
    exact Finset.sum_comm
  simp only [sw, key, key0]

end Turn

end QED.FourLoop.InnerLight

end
