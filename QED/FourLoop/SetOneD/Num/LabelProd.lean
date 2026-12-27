/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussTadpole
public import QED.FourLoop.SetOneD.Num.LabelLink

/-!
# Labels with a factor that splits off

* `Label.val_prod`: if the loop momenta, the lines and the scalar products of a label fall into two
  groups that do not mix, its value is the product of the values of the two parts.
* `TadSplit`: a finite check that one line `p ^ 2 + 1` alone contains one loop momentum and that the
  rest is a given sector with one loop less. `Label.val_tadpole` is the value of such a label.
* `tadFactor n d`: the factor of a tadpole with the power `n`, divided by `loopGamma d`. It is a
  rational function of `d` (`tadFactor_eq`).
* `expands_tadpole`: the relation between the two values, in the form of `Relations`.
-/

@[expose] public section

open Matrix Set QED.DimReg QED.DimReg.F3cJet QED.DimReg.DilVal QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num

namespace Label

/-- The powers of the lines are at least `1`, and there is one power for each scalar product. -/
def Proper (l : Label) : Prop :=
  (∀ i < l.sector.lines.length, 1 ≤ l.den.getD i 0) ∧ l.num.length = l.sector.dots.length

instance (l : Label) : Decidable l.Proper := inferInstanceAs (Decidable (_ ∧ _))

/-- The value of a label from the value of its quadratic form. -/
theorem val_of_isVal {l : Label} (hl : l.Proper) {d s : ℝ} {v : ℂ}
    (h : (toForm l.sector).IsVal (lineEmb l.sector) d s l.pow v) : (l.val d s : ℂ) = v := by
  have h1 := (h l.ord (l.lift_ord hl.1)).congr fun x _ => (dens_eq l hl.1 hl.2 d s x).symm
  have h2 := h1.ofReal_re
  rw [← h2] at h1 ⊢
  rw [val_eq h1]

/-- **The value of a product.** The variables outside of `b` are scalar products with the
power `0`. -/
theorem val_prod {l l₁ l₂ : Label} (hl : l.Proper) (hl₁ : l₁.Proper) (hl₂ : l₂.Proper)
    {a : Fin l₁.sector.loops ⊕ Fin l₂.sector.loops ≃ Fin l.sector.loops}
    {b : Fin (l₁.sector.lines.length + l₁.sector.dots.length) ⊕
      Fin (l₂.sector.lines.length + l₂.sector.dots.length) ↪
        Fin (l.sector.lines.length + l.sector.dots.length)}
    {c : Fin l₁.sector.lines.length ⊕ Fin l₂.sector.lines.length ≃ Fin l.sector.lines.length}
    (S : (toForm l.sector).Splits (toForm l₁.sector) (toForm l₂.sector) a b)
    (hL : ∀ i, lineEmb l.sector (c (.inl i)) = b (.inl (lineEmb l₁.sector i)))
    (hR : ∀ i, lineEmb l.sector (c (.inr i)) = b (.inr (lineEmb l₂.sector i)))
    (p₁ : ∀ h, l.pow (b (.inl h)) = l₁.pow h) (p₂ : ∀ h, l.pow (b (.inr h)) = l₂.pow h)
    (h0 : ∀ h ∉ range b, l.pow h = 0) {d s : ℝ}
    (o₁ : (toForm l₁.sector).Lines (lineEmb l₁.sector) s)
    (o₂ : (toForm l₂.sector).Lines (lineEmb l₂.sector) s)
    (v₁ : (toForm l₁.sector).Valued (lineEmb l₁.sector) d s)
    (v₂ : (toForm l₂.sector).Valued (lineEmb l₂.sector) d s) :
    l.val d s = l₁.val d s * l₂.val d s := by
  have h1 := v₁.isVal l₁.off_pow
  have h2 := v₂.isVal l₂.off_pow
  have h3 := S.isVal hL hR o₁ o₂ h0 (by simpa only [p₁] using h1) (by simpa only [p₂] using h2)
  have h4 := val_of_isVal hl h3
  rw [← val_of_isVal hl₁ h1, ← val_of_isVal hl₂ h2] at h4
  exact_mod_cast h4

end Label

/-! ### Tadpoles -/

/-- The coefficient of the momentum `i` in the line `k`. -/
def Sector.vec (S : Sector) (k i : ℕ) : ℤ := (S.lines.getD k (0, [])).2.getD i 0

/-- The squared mass of the line `k`. -/
def Sector.sqMass (S : Sector) (k : ℕ) : ℕ := (S.lines.getD k (0, [])).1

/-- Twice the entry `(i, j)` of the form of the scalar product `k`. -/
def Sector.dot (S : Sector) (k i j : ℕ) : ℤ :=
  (if i = (S.dots.getD k (0, 0)).1 ∧ j = (S.dots.getD k (0, 0)).2 then 1 else 0) +
    if i = (S.dots.getD k (0, 0)).2 ∧ j = (S.dots.getD k (0, 0)).1 then 1 else 0

theorem toForm_line (S : Sector) (k : Fin S.lines.length) (i j : Fin (S.loops + 1)) :
    (toForm S).B (Fin.castAdd _ k) i j = S.vec k i * S.vec k j := by
  simp [toForm, Sector.vec]

theorem toForm_dot (S : Sector) (k : Fin S.dots.length) (i j : Fin (S.loops + 1)) :
    (toForm S).B (Fin.natAdd _ k) i j = S.dot k i j / 2 := by
  simp [toForm, Sector.dot]

theorem toForm_line_m (S : Sector) (k : Fin S.lines.length) :
    (toForm S).m (Fin.castAdd _ k) = S.sqMass k := by
  simp [toForm, Sector.sqMass]

theorem toForm_dot_m (S : Sector) (k : Fin S.dots.length) :
    (toForm S).m (Fin.natAdd _ k) = 0 := by
  simp [toForm]

/-- **A tadpole splits off**: the line `k₀` of `S` is `p ^ 2 + 1` for the loop momentum `j₀`, which
is in no other line. The other loop momenta `e` and lines `f`, and the scalar products `g`, are
those of the sector `S₁`. -/
def TadSplit (S S₁ : Sector) (j₀ : Fin S.loops) (k₀ : Fin S.lines.length)
    (e : Fin S₁.loops → Fin S.loops) (f : Fin S₁.lines.length → Fin S.lines.length)
    (g : Fin S₁.dots.length → Fin S.dots.length) : Prop :=
  (Function.Bijective (Sum.elim e fun _ : Fin 1 => j₀) ∧
    Function.Bijective (Sum.elim f fun _ : Fin 1 => k₀) ∧ Function.Injective g) ∧
  (∀ k, S.sqMass (f k) = S₁.sqMass k ∧ S.vec (f k) j₀ = 0 ∧
    S.vec (f k) S.loops = S₁.vec k S₁.loops ∧ ∀ i, S.vec (f k) (e i) = S₁.vec k i) ∧
  (S.sqMass k₀ = 1 ∧ S.vec k₀ j₀ * S.vec k₀ j₀ = 1 ∧ S.vec k₀ S.loops = 0 ∧
    ∀ i, S.vec k₀ (e i) = 0) ∧
  ∀ k, (∀ i j, S.dot (g k) (e i) (e j) = S₁.dot k i j) ∧
    (∀ i, S.dot (g k) (e i) S.loops = S₁.dot k i S₁.loops) ∧
    S.dot (g k) S.loops S.loops = S₁.dot k S₁.loops S₁.loops ∧
    (∀ j : Fin (S.loops + 1), S.dot (g k) j₀ j = 0) ∧ ∀ i, S.dot (g k) (e i) j₀ = 0

instance (S S₁ : Sector) (j₀ : Fin S.loops) (k₀ : Fin S.lines.length)
    (e : Fin S₁.loops → Fin S.loops) (f : Fin S₁.lines.length → Fin S.lines.length)
    (g : Fin S₁.dots.length → Fin S.dots.length) : Decidable (TadSplit S S₁ j₀ k₀ e f g) :=
  inferInstanceAs (Decidable (_ ∧ _))

namespace TadSplit

variable {S S₁ : Sector} {j₀ : Fin S.loops} {k₀ : Fin S.lines.length}
  {e : Fin S₁.loops → Fin S.loops} {f : Fin S₁.lines.length → Fin S.lines.length}
  {g : Fin S₁.dots.length → Fin S.dots.length}

/-- The variables of `S₁` and the line of the tadpole among the variables of `S`. -/
def emb (T : TadSplit S S₁ j₀ k₀ e f g) : Fin (S₁.lines.length + S₁.dots.length) ⊕ Fin 1 ↪
    Fin (S.lines.length + S.dots.length) where
  toFun := Sum.elim (Fin.addCases (fun k => Fin.castAdd _ (f k)) fun k => Fin.natAdd _ (g k))
    fun _ => Fin.castAdd _ k₀
  inj' := by
    have hf (i j) (h : f i = f j) : i = j := Sum.inl_injective (T.1.2.1.1 (a₁ := .inl i)
      (a₂ := .inl j) h)
    have hk (i) (h : f i = k₀) : False := Sum.inl_ne_inr (T.1.2.1.1 (a₁ := .inl i)
      (a₂ := .inr 0) h)
    have hne (i : Fin S.lines.length) (j : Fin S.dots.length) :
        Fin.castAdd S.dots.length i ≠ Fin.natAdd S.lines.length j := fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    rintro (x | x) (y | y) h
    · induction x using Fin.addCases with
      | left x => induction y using Fin.addCases with
        | left y =>
          simp only [Sum.elim_inl, Fin.addCases_left] at h
          rw [hf _ _ (Fin.castAdd_injective _ _ h)]
        | right y =>
          simp only [Sum.elim_inl, Fin.addCases_left, Fin.addCases_right] at h
          exact absurd h (hne _ _)
      | right x => induction y using Fin.addCases with
        | left y =>
          simp only [Sum.elim_inl, Fin.addCases_left, Fin.addCases_right] at h
          exact absurd h.symm (hne _ _)
        | right y =>
          simp only [Sum.elim_inl, Fin.addCases_right] at h
          rw [T.1.2.2 (Fin.natAdd_injective _ _ h)]
    · induction x using Fin.addCases with
      | left x =>
        simp only [Sum.elim_inl, Sum.elim_inr, Fin.addCases_left] at h
        exact (hk _ (Fin.castAdd_injective _ _ h)).elim
      | right x =>
        simp only [Sum.elim_inl, Sum.elim_inr, Fin.addCases_right] at h
        exact absurd h.symm (hne _ _)
    · induction y using Fin.addCases with
      | left y =>
        simp only [Sum.elim_inl, Sum.elim_inr, Fin.addCases_left] at h
        exact (hk _ (Fin.castAdd_injective _ _ h).symm).elim
      | right y =>
        simp only [Sum.elim_inl, Sum.elim_inr, Fin.addCases_right] at h
        exact absurd h (hne _ _)
    · rw [Subsingleton.elim x y]

theorem emb_line (T : TadSplit S S₁ j₀ k₀ e f g) (k : Fin S₁.lines.length) :
    T.emb (.inl (Fin.castAdd _ k)) = Fin.castAdd _ (f k) := by simp [emb]

theorem emb_dot (T : TadSplit S S₁ j₀ k₀ e f g) (k : Fin S₁.dots.length) :
    T.emb (.inl (Fin.natAdd _ k)) = Fin.natAdd _ (g k) := by simp [emb]

theorem emb_tad (T : TadSplit S S₁ j₀ k₀ e f g) (k : Fin 1) :
    T.emb (.inr k) = Fin.castAdd _ k₀ := by simp [emb]

/-- The numbers of the loop momenta. -/
noncomputable def loopEquiv (T : TadSplit S S₁ j₀ k₀ e f g) :
    Fin S₁.loops ⊕ Fin 1 ≃ Fin S.loops := Equiv.ofBijective _ T.1.1

/-- The numbers of the lines. -/
noncomputable def lineEquiv (T : TadSplit S S₁ j₀ k₀ e f g) :
    Fin S₁.lines.length ⊕ Fin 1 ≃ Fin S.lines.length := Equiv.ofBijective _ T.1.2.1

theorem loopEquiv_inl (T : TadSplit S S₁ j₀ k₀ e f g) (i) : T.loopEquiv (.inl i) = e i := rfl

theorem loopEquiv_inr (T : TadSplit S S₁ j₀ k₀ e f g) (i) : T.loopEquiv (.inr i) = j₀ := rfl

/-- The finite check gives the splitting of the forms. -/
theorem splits (T : TadSplit S S₁ j₀ k₀ e f g) :
    (toForm S).Splits (toForm S₁) GaussForm.tadForm T.loopEquiv T.emb := by
  obtain ⟨-, h1, ⟨t1, t2, t3, t4⟩, h2⟩ := id T
  constructor
  case massL =>
    intro h
    induction h using Fin.addCases with
    | left k => rw [emb_line, toForm_line_m, toForm_line_m, (h1 k).1]
    | right k => rw [emb_dot, toForm_dot_m, toForm_dot_m]
  case massR => intro h; rw [emb_tad, toForm_line_m, t1]; simp [GaussForm.tadForm]
  case loopL =>
    intro h i j
    induction h using Fin.addCases with
    | left k =>
      simp only [emb_line, toForm_line, loopEquiv_inl, Fin.val_castSucc, (h1 k).2.2.2]
    | right k => simp only [emb_dot, toForm_dot, loopEquiv_inl, Fin.val_castSucc, (h2 k).1]
  case loopR =>
    intro h i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [emb_tad, toForm_line, loopEquiv_inr, Fin.val_castSucc, ← Int.cast_mul, t2]
    simp [GaussForm.tadForm]
  case lineL =>
    intro h i
    induction h using Fin.addCases with
    | left k =>
      simp only [emb_line, toForm_line, loopEquiv_inl, Fin.val_castSucc, Fin.val_last,
        (h1 k).2.2.2, (h1 k).2.2.1]
    | right k =>
      simp only [emb_dot, toForm_dot, loopEquiv_inl, Fin.val_castSucc, Fin.val_last, (h2 k).2.1]
  case lineR =>
    intro h i
    simp only [emb_tad, toForm_line, Fin.val_last, t3, Int.cast_zero, mul_zero]
    simp [GaussForm.tadForm, single]
  case lastL =>
    intro h
    induction h using Fin.addCases with
    | left k => simp only [emb_line, toForm_line, Fin.val_last, (h1 k).2.2.1]
    | right k => simp only [emb_dot, toForm_dot, Fin.val_last, (h2 k).2.2.1]
  case lastR =>
    intro h
    simp only [emb_tad, toForm_line, Fin.val_last, t3, Int.cast_zero, mul_zero]
    simp [GaussForm.tadForm, single]
  case rowL =>
    intro h i j
    induction h using Fin.addCases with
    | left k =>
      simp only [emb_line, toForm_line, loopEquiv_inr, Fin.val_castSucc, (h1 k).2.1,
        Int.cast_zero, zero_mul]
    | right k =>
      simp only [emb_dot, toForm_dot, loopEquiv_inr, Fin.val_castSucc, (h2 k).2.2.2.1,
        Int.cast_zero, zero_div]
  case rowR =>
    intro h i j
    simp only [emb_tad, toForm_line, loopEquiv_inl, Fin.val_castSucc, t4, Int.cast_zero, zero_mul]
  case colL =>
    intro h i j
    induction h using Fin.addCases with
    | left k =>
      simp only [emb_line, toForm_line, loopEquiv_inr, Fin.val_castSucc, (h1 k).2.1,
        Int.cast_zero, mul_zero]
    | right k =>
      simp only [emb_dot, toForm_dot, loopEquiv_inl, loopEquiv_inr, Fin.val_castSucc,
        (h2 k).2.2.2.2, Int.cast_zero, zero_div]
  case colR =>
    intro h i j
    simp only [emb_tad, toForm_line, loopEquiv_inl, Fin.val_castSucc, t4, Int.cast_zero, mul_zero]

end TadSplit

/-- **The powers** of the label `l` are those of `l₁`, and `0` for the other scalar products. -/
def TadPow (l l₁ : Label) (f : Fin l₁.sector.lines.length → Fin l.sector.lines.length)
    (g : Fin l₁.sector.dots.length → Fin l.sector.dots.length) : Prop :=
  (∀ k, l.den.getD (f k) 0 = l₁.den.getD k 0) ∧ (∀ k, l.num.getD (g k) 0 = l₁.num.getD k 0) ∧
    ∀ k, (∀ j, g j ≠ k) → l.num.getD k 0 = 0

instance (l l₁ : Label) (f : Fin l₁.sector.lines.length → Fin l.sector.lines.length)
    (g : Fin l₁.sector.dots.length → Fin l.sector.dots.length) : Decidable (TadPow l l₁ f g) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The value of a label with a tadpole.** -/
theorem Label.val_tadpole {l l₁ : Label} (hl : l.Proper) (hl₁ : l₁.Proper)
    {j₀ : Fin l.sector.loops} {k₀ : Fin l.sector.lines.length}
    {e : Fin l₁.sector.loops → Fin l.sector.loops}
    {f : Fin l₁.sector.lines.length → Fin l.sector.lines.length}
    {g : Fin l₁.sector.dots.length → Fin l.sector.dots.length}
    (T : TadSplit l.sector l₁.sector j₀ k₀ e f g) (hp : TadPow l l₁ f g) {d s : ℝ} (hd : Irr d)
    (o : (toForm l₁.sector).Lines (lineEmb l₁.sector) s)
    (v : (toForm l₁.sector).Valued (lineEmb l₁.sector) d s) :
    l.val d s = Real.Gamma (l.den.getD k₀ 0 - d / 2) / Real.Gamma (l.den.getD k₀ 0) *
      l₁.val d s := by
  have hk : l.pow (Fin.castAdd _ k₀) = (l.den.getD k₀ 0 : ℤ) := by simp [pow]
  have p₁ (h) : l.pow (T.emb (.inl h)) = l₁.pow h := by
    induction h using Fin.addCases with
    | left k => rw [T.emb_line]; simp only [pow, Fin.addCases_left, hp.1]
    | right k => rw [T.emb_dot]; simp only [pow, Fin.addCases_right, hp.2.1]
  have h0 (h) (hh : h ∉ range T.emb) : l.pow h = 0 := by
    induction h using Fin.addCases with
    | left k =>
      obtain ⟨k | k, rfl⟩ := T.lineEquiv.surjective k
      · exact absurd ⟨_, T.emb_line k⟩ hh
      · exact absurd ⟨_, T.emb_tad k⟩ hh
    | right k =>
      simp only [pow, Fin.addCases_right]
      rw [hp.2.2 k fun j hj => hh ⟨_, (T.emb_dot j).trans (by rw [hj])⟩]
      simp
  have h1 := v.isVal l₁.off_pow
  have h2 := GaussForm.isVal_tadpole (d := d) (s := s) (n := fun h => l.pow (T.emb (.inr h))) hd
    o.sq (by
      rw [T.emb_tad, hk]
      exact_mod_cast hl.1 k₀ k₀.2)
  have h3 := T.splits.isVal (c := T.lineEquiv) (g := lineEmb l.sector)
    (g₁ := lineEmb l₁.sector) (g₂ := Function.Embedding.refl _)
    (fun i => (T.emb_line i).symm) (fun i => (T.emb_tad i).symm) o
    (GaussForm.lines_tadForm o.sq) h0 (by simpa only [p₁] using h1) h2
  have h4 := val_of_isVal hl h3
  rw [← val_of_isVal hl₁ h1, T.emb_tad, hk, Int.cast_natCast] at h4
  rw [mul_comm]
  exact_mod_cast h4

/-- **The factor of a tadpole** with the power `n`, divided by `loopGamma d`. -/
noncomputable def tadFactor (n : ℕ) (d : ℝ) : ℝ :=
  (∏ j ∈ Finset.Ico 3 n, (j - d / 2)) /
    ((∏ j ∈ Finset.Ico n 3, (j - d / 2)) * (n - 1).factorial)

theorem gamma_div_eq {d : ℝ} (hd : Irr d) {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma (n - d / 2) / Real.Gamma n = tadFactor n d * loopGamma d := by
  have h0 (z : ℕ) : (z : ℝ) - d / 2 ≠ 0 := fun h => hd (2 * z) (by
    have h1 : d = 2 * z := by linarith
    rw [h1]
    push_cast
    rfl)
  have hs (z : ℕ) : Real.Gamma ((z + 1 : ℕ) - d / 2) = (z - d / 2) * Real.Gamma (z - d / 2) := by
    rw [← Real.Gamma_add_one (h0 z)]
    push_cast
    congr 1
    ring
  have hf : Real.Gamma n = (n - 1).factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
  have key : Real.Gamma (n - d / 2) * ∏ j ∈ Finset.Ico n 3, ((j : ℝ) - d / 2) =
      (∏ j ∈ Finset.Ico 3 n, ((j : ℝ) - d / 2)) * loopGamma d := by
    rw [loopGamma]
    rcases lt_or_ge n 3 with h | h
    · interval_cases n
      · have h1 := hs 1
        have h2 := hs 2
        norm_num [Finset.prod_Ico_succ_top] at h1 h2 ⊢
        rw [h2, h1]
        ring
      · have h2 := hs 2
        norm_num [Finset.prod_Ico_succ_top] at h2 ⊢
        rw [h2]
        ring
    · induction n, h using Nat.le_induction with
      | base => norm_num
      | succ n h ih =>
        have := ih (by omega) (by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
          rw [Nat.add_sub_cancel, Nat.cast_add_one, Real.Gamma_nat_eq_factorial])
        rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, mul_one] at this ⊢
        rw [hs, Finset.prod_Ico_succ_top h, this]
        ring
  have hp : ∏ j ∈ Finset.Ico n 3, ((j : ℝ) - d / 2) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  have hq : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [hf, tadFactor, div_mul_eq_mul_div, div_eq_div_iff hq (mul_ne_zero hp hq), ← key]
  ring

private theorem irr_dims {d : ℝ} (hd : d ∈ Dims) : Irr (d : ℂ) := fun q h =>
  hd.2.2 ⟨q, by exact_mod_cast h.symm⟩

/-- **The relation for a tadpole**, in the form of `Relations`: the first point has one tadpole more
than the second one. Both are at `s` or both are at rest. -/
theorem expands_tadpole {l l₁ : Label} (r : Bool) (hl : l.Proper) (hl₁ : l₁.Proper)
    {j₀ : Fin l.sector.loops} {k₀ : Fin l.sector.lines.length}
    {e : Fin l₁.sector.loops → Fin l.sector.loops}
    {f : Fin l₁.sector.lines.length → Fin l.sector.lines.length}
    {g : Fin l₁.sector.dots.length → Fin l.sector.dots.length}
    (T : TadSplit l.sector l₁.sector j₀ k₀ e f g) (hp : TadPow l l₁ f g)
    (o : ∀ s, 0 < s → (toForm l₁.sector).Lines (lineEmb l₁.sector) (if r then 0 else s))
    (v : ∀ d ∈ Dims, ∀ s, 0 < s →
      (toForm l₁.sector).Valued (lineEmb l₁.sector) d (if r then 0 else s)) :
    Expands (fun _ _ => 0)
      [(fun _ _ => 1, ⟨l, r⟩), (fun d _ => -tadFactor (l.den.getD k₀ 0) d, ⟨l₁, r⟩)] := by
  intro d hd s hs
  have h1 : l.sector.loops = l₁.sector.loops + 1 := by
    simpa using (Fintype.card_congr T.loopEquiv).symm
  have h2 : loopGamma d ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hd.2.2, hd.2.1])).ne'
  have h3 := Label.val_tadpole hl hl₁ T hp (irr_dims hd) (o s hs) (v d hd s hs)
  rw [gamma_div_eq (irr_dims hd) (hl.1 k₀ k₀.2)] at h3
  simp only [Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Point.val, h1, h3]
  field_simp
  ring

end QED.FourLoop.QuenchedLoop.Num
