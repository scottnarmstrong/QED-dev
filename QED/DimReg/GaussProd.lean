/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussVanish

/-!
# Products of values

If the loop momenta and the variables of a `GaussForm` fall into two groups that do not mix, the
value of a label is the product of the values of the two parts.

* `Splits E E₁ E₂ a b`: the loop momenta of `E` are those of `E₁` and of `E₂`, numbered by `a`, and
  the variables with the numbers `b` are those of `E₁` and `E₂`. Variables of `E` outside `b` are
  allowed. They may mix the groups, and labels have the power `0` there;
* `Splits.isVal`, `Splits.val_eq`: the value of the product.
-/

@[expose] public section

open Matrix Set QED.DimReg.F3cJet QED.DimReg.DilVal QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussForm

variable {L L₁ L₂ K K₁ K₂ N N₁ N₂ : ℕ}

/-- **The momenta fall into two groups.** The entries of the forms are compared one by one; the
external momentum belongs to both groups. -/
structure Splits (E : GaussForm L K) (E₁ : GaussForm L₁ K₁) (E₂ : GaussForm L₂ K₂)
    (a : Fin L₁ ⊕ Fin L₂ ≃ Fin L) (b : Fin K₁ ⊕ Fin K₂ ↪ Fin K) : Prop where
  massL : ∀ h, E.m (b (.inl h)) = E₁.m h
  massR : ∀ h, E.m (b (.inr h)) = E₂.m h
  loopL : ∀ h i j, E.B (b (.inl h)) (a (.inl i)).castSucc (a (.inl j)).castSucc =
    E₁.B h i.castSucc j.castSucc
  loopR : ∀ h i j, E.B (b (.inr h)) (a (.inr i)).castSucc (a (.inr j)).castSucc =
    E₂.B h i.castSucc j.castSucc
  lineL : ∀ h i, E.B (b (.inl h)) (a (.inl i)).castSucc (Fin.last L) =
    E₁.B h i.castSucc (Fin.last L₁)
  lineR : ∀ h i, E.B (b (.inr h)) (a (.inr i)).castSucc (Fin.last L) =
    E₂.B h i.castSucc (Fin.last L₂)
  lastL : ∀ h, E.B (b (.inl h)) (Fin.last L) (Fin.last L) = E₁.B h (Fin.last L₁) (Fin.last L₁)
  lastR : ∀ h, E.B (b (.inr h)) (Fin.last L) (Fin.last L) = E₂.B h (Fin.last L₂) (Fin.last L₂)
  rowL : ∀ h i j, E.B (b (.inl h)) (a (.inr i)).castSucc j = 0
  rowR : ∀ h i j, E.B (b (.inr h)) (a (.inl i)).castSucc j = 0
  colL : ∀ h i j, E.B (b (.inl h)) (a (.inl i)).castSucc (a (.inr j)).castSucc = 0
  colR : ∀ h i j, E.B (b (.inr h)) (a (.inr i)).castSucc (a (.inl j)).castSucc = 0

/-- The parameters of the two groups together; the other variables are `0`. -/
noncomputable def glue (b : Fin K₁ ⊕ Fin K₂ ↪ Fin K) (y₁ : Fin K₁ → ℝ) (y₂ : Fin K₂ → ℝ) :
    Fin K → ℝ :=
  Function.extend b (Sum.elim y₁ y₂) fun _ => 0

theorem glue_apply (b : Fin K₁ ⊕ Fin K₂ ↪ Fin K) (y₁ : Fin K₁ → ℝ) (y₂ : Fin K₂ → ℝ) (h) :
    glue b y₁ y₂ (b h) = Sum.elim y₁ y₂ h := b.injective.extend_apply _ _ h

theorem glue_off (b : Fin K₁ ⊕ Fin K₂ ↪ Fin K) (y₁ : Fin K₁ → ℝ) (y₂ : Fin K₂ → ℝ) {h}
    (hh : h ∉ range b) : glue b y₁ y₂ h = 0 := Function.extend_apply' _ _ _ hh

theorem glue_updateL (b : Fin K₁ ⊕ Fin K₂ ↪ Fin K) (y₁ : Fin K₁ → ℝ) (y₂ : Fin K₂ → ℝ) (i)
    (t : ℝ) : Function.update (glue b y₁ y₂) (b (.inl i)) t =
      glue b (Function.update y₁ i t) y₂ := by
  funext h
  by_cases hh : h ∈ range b
  · obtain ⟨h, rfl⟩ := hh
    rw [Function.update_apply_of_injective _ b.injective, glue_apply,
      ← Sum.update_elim_inl]
    simp only [glue_apply]
  · rw [glue_off b _ _ hh, Function.update_of_ne fun e => hh ⟨_, e.symm⟩, glue_off b _ _ hh]

theorem glue_updateR (b : Fin K₁ ⊕ Fin K₂ ↪ Fin K) (y₁ : Fin K₁ → ℝ) (y₂ : Fin K₂ → ℝ) (i)
    (t : ℝ) : Function.update (glue b y₁ y₂) (b (.inr i)) t =
      glue b y₁ (Function.update y₂ i t) := by
  funext h
  by_cases hh : h ∈ range b
  · obtain ⟨h, rfl⟩ := hh
    rw [Function.update_apply_of_injective _ b.injective, glue_apply,
      ← Sum.update_elim_inr]
    simp only [glue_apply]
  · rw [glue_off b _ _ hh, Function.update_of_ne fun e => hh ⟨_, e.symm⟩, glue_off b _ _ hh]

theorem sum_glue {M : Type*} [AddCommMonoid M] [Module ℝ M] (b : Fin K₁ ⊕ Fin K₂ ↪ Fin K)
    (y₁ : Fin K₁ → ℝ) (y₂ : Fin K₂ → ℝ) (f : Fin K → M) :
    ∑ h, glue b y₁ y₂ h • f h = ∑ h, y₁ h • f (b (.inl h)) + ∑ h, y₂ h • f (b (.inr h)) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map b)) (fun h _ hh => by
    rw [glue_off b _ _ (by simpa using hh), zero_smul]), Finset.sum_map, Fintype.sum_sum_type]
  simp only [glue_apply, Sum.elim_inl, Sum.elim_inr]

namespace Splits

variable {E : GaussForm L K} {E₁ : GaussForm L₁ K₁} {E₂ : GaussForm L₂ K₂}
  {a : Fin L₁ ⊕ Fin L₂ ≃ Fin L} {b : Fin K₁ ⊕ Fin K₂ ↪ Fin K} {d s : ℝ}
  {y₁ : Fin K₁ → ℝ} {y₂ : Fin K₂ → ℝ}

theorem Q_apply (E : GaussForm L K) (b : Fin K₁ ⊕ Fin K₂ ↪ Fin K) (y₁ : Fin K₁ → ℝ)
    (y₂ : Fin K₂ → ℝ) (i j : Fin (L + 1)) : E.Q (glue b y₁ y₂) i j =
      ∑ h, y₁ h * E.B (b (.inl h)) i j + ∑ h, y₂ h * E.B (b (.inr h)) i j := by
  rw [Q, sum_glue]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem Q_apply' (E : GaussForm L K) (y : Fin K → ℝ) (i j : Fin (L + 1)) :
    E.Q y i j = ∑ h, y h * E.B h i j := by
  simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem loopBlock_glue (S : Splits E E₁ E₂ a b) (y₁ : Fin K₁ → ℝ) (y₂ : Fin K₂ → ℝ) :
    loopBlock (E.Q (glue b y₁ y₂)) =
      (fromBlocks (loopBlock (E₁.Q y₁)) 0 0 (loopBlock (E₂.Q y₂))).submatrix a.symm a.symm := by
  ext i j
  obtain ⟨i, rfl⟩ := a.surjective i
  obtain ⟨j, rfl⟩ := a.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [loopBlock, Q_apply, Q_apply' E₁, Q_apply' E₂, S.loopL, S.loopR, S.rowL, S.rowR,
      S.colL, S.colR]

theorem det_glue (S : Splits E E₁ E₂ a b) (y₁ : Fin K₁ → ℝ) (y₂ : Fin K₂ → ℝ) :
    (loopBlock (E.Q (glue b y₁ y₂))).det =
      (loopBlock (E₁.Q y₁)).det * (loopBlock (E₂.Q y₂)).det := by
  rw [S.loopBlock_glue, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

theorem schur_glue (S : Splits E E₁ E₂ a b) (h₁ : y₁ ∈ E₁.dom) (h₂ : y₂ ∈ E₂.dom) :
    schur (E.Q (glue b y₁ y₂)) = schur (E₁.Q y₁) + schur (E₂.Q y₂) := by
  have hv : (fun i : Fin L => E.Q (glue b y₁ y₂) i.castSucc (Fin.last L)) =
      Sum.elim (fun i : Fin L₁ => E₁.Q y₁ i.castSucc (Fin.last L₁))
        (fun i : Fin L₂ => E₂.Q y₂ i.castSucc (Fin.last L₂)) ∘ a.symm := by
    funext i
    obtain ⟨i, rfl⟩ := a.surjective i
    rcases i with i | i <;>
      simp [Q_apply, Q_apply' E₁, Q_apply' E₂, S.lineL, S.lineR, S.rowL, S.rowR]
  have hi : (fromBlocks (loopBlock (E₁.Q y₁)) 0 0 (loopBlock (E₂.Q y₂)))⁻¹ =
      fromBlocks (loopBlock (E₁.Q y₁))⁻¹ 0 0 (loopBlock (E₂.Q y₂))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [fromBlocks_multiply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (ne_of_gt h₁)),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (ne_of_gt h₂))]
    simp
  have hl : E.Q (glue b y₁ y₂) (Fin.last L) (Fin.last L) =
      E₁.Q y₁ (Fin.last L₁) (Fin.last L₁) + E₂.Q y₂ (Fin.last L₂) (Fin.last L₂) := by
    simp [Q_apply, Q_apply' E₁, Q_apply' E₂, S.lastL, S.lastR]
  rw [schur, hv, hl, S.loopBlock_glue, Matrix.inv_submatrix_equiv, hi,
    Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.symm_symm, Equiv.symm_comp_self,
    Function.comp_id, fromBlocks_mulVec, comp_equiv_dotProduct_comp_equiv]
  simp only [schur, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim]
  ring

/-- **The integral over the loop momenta is a product.** -/
theorem gauss_glue (S : Splits E E₁ E₂ a b) (h₁ : y₁ ∈ E₁.dom) (h₂ : y₂ ∈ E₂.dom) :
    E.gauss d s (glue b y₁ y₂) = E₁.gauss d s y₁ * E₂.gauss d s y₂ := by
  have hm := sum_glue b y₁ y₂ E.m
  simp only [smul_eq_mul, S.massL, S.massR] at hm
  rw [gauss, gauss, gauss, S.det_glue, S.schur_glue h₁ h₂, hm,
    Real.mul_rpow (le_of_lt h₁) (le_of_lt h₂), mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

theorem insPow_zero {K : ℕ} (f : (Fin K → ℝ) → ℂ) : insPow 0 f = f := by
  unfold insPow
  induction List.finRange K with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih]; rfl

/-- The derivatives of a product, at points where the variables outside of `b` vanish. -/
theorem insPow_glue {Ω₁ : Set (Fin K₁ → ℝ)} {Ω₂ : Set (Fin K₂ → ℝ)} {F₁ : (Fin K₁ → ℝ) → ℂ}
    {F₂ : (Fin K₂ → ℝ) → ℂ} {F : (Fin K → ℝ) → ℂ} (s₁ : Smooth Ω₁ F₁) (s₂ : Smooth Ω₂ F₂)
    (hF : ∀ y₁ ∈ Ω₁, ∀ y₂ ∈ Ω₂, F (glue b y₁ y₂) = F₁ y₁ * F₂ y₂) (k : Fin K → ℕ)
    (hk : ∀ h ∉ range b, k h = 0) : ∀ y₁ ∈ Ω₁, ∀ y₂ ∈ Ω₂, insPow k F (glue b y₁ y₂) =
      insPow (fun h => k (b (.inl h))) F₁ y₁ * insPow (fun h => k (b (.inr h))) F₂ y₂ := by
  refine insPow_induction (ι := Unit) (p := fun k f => (∀ h ∉ range b, k h = 0) →
    ∀ y₁ ∈ Ω₁, ∀ y₂ ∈ Ω₂, f () (glue b y₁ y₂) =
      insPow (fun h => k (b (.inl h))) F₁ y₁ * insPow (fun h => k (b (.inr h))) F₂ y₂)
    (fun m i f hf h0 y₁ h₁ y₂ h₂ => ?_) (f := fun _ => F) (fun _ y₁ h₁ y₂ h₂ => ?_) k hk
  · have hi : i ∈ range b := by
      by_contra hi
      simpa using h0 i hi
    have h0' : ∀ h ∉ range b, m h = 0 := fun h hh => by
      have := h0 h hh
      simp only [Pi.add_apply] at this
      omega
    obtain ⟨i | i, rfl⟩ := hi
    · have h3 : ∀ᶠ t in nhds (y₁ i), Function.update y₁ i t ∈ Ω₁ :=
        (by simpa using (continuous_const.update i continuous_id :
          Continuous (Function.update y₁ i)).tendsto (y₁ i) : Filter.Tendsto
            (Function.update y₁ i) (nhds (y₁ i)) (nhds y₁)).eventually (s₁.isOpen.mem_nhds h₁)
      have e1 : (fun h => (m + Pi.single (b (.inl i)) 1 : Fin K → ℕ) (b (.inl h))) =
          (fun h => m (b (.inl h))) + Pi.single i 1 := by
        funext h
        by_cases hh : h = i
        · subst hh; simp
        · simp [hh]
      have e2 : (fun h => (m + Pi.single (b (.inl i)) 1 : Fin K → ℕ) (b (.inr h))) =
          fun h => m (b (.inr h)) := by
        funext h
        simp
      rw [e1, e2, ← s₁.ins_insPow _ i h₁]
      simp only [F3cJet.ins]
      rw [glue_apply, Sum.elim_inl, neg_mul, ← deriv_mul_const_field]
      refine congrArg _ (Filter.EventuallyEq.deriv_eq (h3.mono fun t ht => ?_))
      simp only [glue_updateL]
      exact hf h0' _ ht _ h₂
    · have h3 : ∀ᶠ t in nhds (y₂ i), Function.update y₂ i t ∈ Ω₂ :=
        (by simpa using (continuous_const.update i continuous_id :
          Continuous (Function.update y₂ i)).tendsto (y₂ i) : Filter.Tendsto
            (Function.update y₂ i) (nhds (y₂ i)) (nhds y₂)).eventually (s₂.isOpen.mem_nhds h₂)
      have e1 : (fun h => (m + Pi.single (b (.inr i)) 1 : Fin K → ℕ) (b (.inr h))) =
          (fun h => m (b (.inr h))) + Pi.single i 1 := by
        funext h
        by_cases hh : h = i
        · subst hh; simp
        · simp [hh]
      have e2 : (fun h => (m + Pi.single (b (.inr i)) 1 : Fin K → ℕ) (b (.inl h))) =
          fun h => m (b (.inl h)) := by
        funext h
        simp
      rw [e1, e2, ← s₂.ins_insPow _ i h₂]
      simp only [F3cJet.ins]
      rw [glue_apply, Sum.elim_inr, mul_neg, ← deriv_const_mul_field]
      refine congrArg _ (Filter.EventuallyEq.deriv_eq (h3.mono fun t ht => ?_))
      simp only [glue_updateR]
      exact hf h0' _ h₁ _ ht
  · have e1 : (fun h => (0 : Fin K → ℕ) (b (.inl h))) = 0 := rfl
    have e2 : (fun h => (0 : Fin K → ℕ) (b (.inr h))) = 0 := rfl
    rw [e1, e2, insPow_zero, insPow_zero, hF _ h₁ _ h₂]

variable {g : Fin N ↪ Fin K} {g₁ : Fin N₁ ↪ Fin K₁} {g₂ : Fin N₂ ↪ Fin K₂}
  {c : Fin N₁ ⊕ Fin N₂ ≃ Fin N}

/-- The point of the lines of `E` consists of the points of the two parts. -/
theorem extend_glue (hL : ∀ i, g (c (.inl i)) = b (.inl (g₁ i)))
    (hR : ∀ i, g (c (.inr i)) = b (.inr (g₂ i))) (x : Fin N → ℝ) :
    mellinZeroExtend g x = glue b (mellinZeroExtend g₁ fun i => x (c (.inl i)))
      (mellinZeroExtend g₂ fun i => x (c (.inr i))) := by
  have hr (h) (hh : h ∈ range g) : h ∈ range b := by
    obtain ⟨i, rfl⟩ := hh
    obtain ⟨i | i, rfl⟩ := c.surjective i
    · exact ⟨_, (hL i).symm⟩
    · exact ⟨_, (hR i).symm⟩
  funext h
  by_cases hh : h ∈ range b
  · obtain ⟨h, rfl⟩ := hh
    rw [glue_apply]
    by_cases h' : b h ∈ range g
    · obtain ⟨i, hi⟩ := h'
      obtain ⟨i | i, rfl⟩ := c.surjective i
      · obtain rfl := b.injective ((hL i).symm.trans hi)
        rw [← hL, mellinZeroExtend_apply, Sum.elim_inl, mellinZeroExtend_apply]
      · obtain rfl := b.injective ((hR i).symm.trans hi)
        rw [← hR, mellinZeroExtend_apply, Sum.elim_inr, mellinZeroExtend_apply]
    · rw [mellinZeroExtend_off _ _ h']
      rcases h with h | h
      · rw [Sum.elim_inl, mellinZeroExtend_off]
        rintro ⟨i, rfl⟩
        exact h' ⟨_, hL i⟩
      · rw [Sum.elim_inr, mellinZeroExtend_off]
        rintro ⟨i, rfl⟩
        exact h' ⟨_, hR i⟩
  · rw [glue_off b _ _ hh, mellinZeroExtend_off _ _ fun h' => hh (hr h h')]

/-- **The value of a product.** The powers vanish for the variables that belong to no part. -/
theorem isVal (S : Splits E E₁ E₂ a b) (hL : ∀ i, g (c (.inl i)) = b (.inl (g₁ i)))
    (hR : ∀ i, g (c (.inr i)) = b (.inr (g₂ i))) (l₁ : E₁.Lines g₁ s) (l₂ : E₂.Lines g₂ s)
    {n : Fin K → ℤ} (h0 : ∀ h ∉ range b, n h = 0) {v₁ v₂ : ℂ}
    (h₁ : E₁.IsVal g₁ d s (fun h => n (b (.inl h))) v₁)
    (h₂ : E₂.IsVal g₂ d s (fun h => n (b (.inr h))) v₂) : E.IsVal g d s n (v₁ * v₂) := by
  intro k hk
  have hr (h) (hh : h ∈ range g) : h ∈ range b := by
    obtain ⟨i, rfl⟩ := hh
    obtain ⟨i | i, rfl⟩ := c.surjective i
    · exact ⟨_, (hL i).symm⟩
    · exact ⟨_, (hR i).symm⟩
  have k₁ : Lift g₁ (fun h => n (b (.inl h))) fun h => k (b (.inl h)) :=
    ⟨fun i => by have := hk.one_le (c (.inl i)); rwa [hL] at this, fun h hh => hk.off _ (by
      rintro ⟨i, hi⟩
      obtain ⟨i | i, rfl⟩ := c.surjective i
      · exact hh ⟨i, Sum.inl_injective (b.injective ((hL i).symm.trans hi))⟩
      · exact Sum.inr_ne_inl (b.injective ((hR i).symm.trans hi)))⟩
  have k₂ : Lift g₂ (fun h => n (b (.inr h))) fun h => k (b (.inr h)) :=
    ⟨fun i => by have := hk.one_le (c (.inr i)); rwa [hR] at this, fun h hh => hk.off _ (by
      rintro ⟨i, hi⟩
      obtain ⟨i | i, rfl⟩ := c.surjective i
      · exact Sum.inl_ne_inr (b.injective ((hL i).symm.trans hi))
      · exact hh ⟨i, Sum.inr_injective (b.injective ((hR i).symm.trans hi))⟩)⟩
  have hk0 : ∀ h ∉ range b, k h = 0 := fun h hh => by
    have h1 := hk.off h fun h' => hh (hr h h')
    rw [h0 h hh] at h1
    omega
  refine (((h₁ _ k₁).prod (h₂ _ k₂)).comp_equiv c).congr fun x hx => ?_
  have hx₁ : ∀ i, 0 < x (c (.inl i)) := fun i => mem_orth.1 hx _
  have hx₂ : ∀ i, 0 < x (c (.inr i)) := fun i => mem_orth.1 hx _
  have key := insPow_glue (b := b) (E₁.smooth_gauss d s) (E₂.smooth_gauss d s)
    (F := fun y => (E.gauss d s y : ℂ)) (fun y₁ h₁ y₂ h₂ => by
      rw [S.gauss_glue h₁ h₂, Complex.ofReal_mul]) k hk0 _ (l₁.mem_dom hx₁) _ (l₂.mem_dom hx₂)
  have hp : (∏ i, (x i : ℂ) ^ (n (g i) + k (g i) - 1) *
      (Complex.Gamma (n (g i) + k (g i)))⁻¹) =
      (∏ i, (x (c (.inl i)) : ℂ) ^ (n (b (.inl (g₁ i))) + k (b (.inl (g₁ i))) - 1) *
        (Complex.Gamma (n (b (.inl (g₁ i))) + k (b (.inl (g₁ i)))))⁻¹) *
      ∏ i, (x (c (.inr i)) : ℂ) ^ (n (b (.inr (g₂ i))) + k (b (.inr (g₂ i))) - 1) *
        (Complex.Gamma (n (b (.inr (g₂ i))) + k (b (.inr (g₂ i)))))⁻¹ := by
    rw [← Equiv.prod_comp c, Fintype.prod_sum_type]
    simp only [hL, hR]
  rw [dens, dens, dens, extend_glue hL hR, key, hp]
  simp only [Function.comp_def]
  ring

theorem off_left (hR : ∀ i, g (c (.inr i)) = b (.inr (g₂ i)))
    (hL : ∀ i, g (c (.inl i)) = b (.inl (g₁ i))) {n : Fin K → ℤ} (hn : Off g n) :
    Off g₁ fun h => n (b (.inl h)) := fun h hh => hn _ (by
  rintro ⟨i, hi⟩
  obtain ⟨i | i, rfl⟩ := c.surjective i
  · exact hh ⟨i, Sum.inl_injective (b.injective ((hL i).symm.trans hi))⟩
  · exact Sum.inr_ne_inl (b.injective ((hR i).symm.trans hi)))

theorem off_right (hR : ∀ i, g (c (.inr i)) = b (.inr (g₂ i)))
    (hL : ∀ i, g (c (.inl i)) = b (.inl (g₁ i))) {n : Fin K → ℤ} (hn : Off g n) :
    Off g₂ fun h => n (b (.inr h)) := fun h hh => hn _ (by
  rintro ⟨i, hi⟩
  obtain ⟨i | i, rfl⟩ := c.surjective i
  · exact Sum.inl_ne_inr (b.injective ((hL i).symm.trans hi))
  · exact hh ⟨i, Sum.inr_injective (b.injective ((hR i).symm.trans hi))⟩)

/-- **The value of a label with two independent groups of momenta** is the product of the values of
the parts. -/
theorem val_eq (S : Splits E E₁ E₂ a b) (hL : ∀ i, g (c (.inl i)) = b (.inl (g₁ i)))
    (hR : ∀ i, g (c (.inr i)) = b (.inr (g₂ i))) (l₁ : E₁.Lines g₁ s) (l₂ : E₂.Lines g₂ s)
    (v₁ : E₁.Valued g₁ d s) (v₂ : E₂.Valued g₂ d s) {n : Fin K → ℤ} (hn : Off g n)
    (h0 : ∀ h ∉ range b, n h = 0) : E.val g d s n =
      E₁.val g₁ d s (fun h => n (b (.inl h))) * E₂.val g₂ d s fun h => n (b (.inr h)) :=
  (S.isVal hL hR l₁ l₂ h0 (v₁.isVal (off_left hR hL hn))
    (v₂.isVal (off_right hR hL hn))).val_eq hn

end Splits

end QED.DimReg.GaussForm
