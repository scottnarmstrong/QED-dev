/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Limit
public import QED.DimReg.GaussCert.Comb
public import QED.DimReg.GaussCert.LineSlope
public import QED.FourLoop.LoopB.Rows

/-!
# The derivative of a combination of labels in the mass

A combination of labels of the eight families has polynomials in `x` and `y` as coefficients, where
`x` is the square of the mass in the closed loop. Its derivative in `x` is again such a
combination: the derivative of each coefficient, and for each line of the closed loop the label
with the power raised by one, times the negative of the power.

* `slopeSide S`: **the derivative as a combination**, computed from `S`;
* `slopeSide_flatMap`, `slopeSide_perm`: the derivative of a combination in pieces;
* `hasDerivAt_sideVal`: `slopeSide S` is the derivative of `S`, if `seedsOk S`, a finite check that
  the labels of `S` belong to the families and have powers between `-5` and `7`;
* `hasDerivAt_of_slopeOk`: **the same for each combination `b` that passes the check `slopeOk`**.
  The check compares `b` with `slopeSide S` label by label. Labels which the test `zeroLab`
  recognizes may be left out in `b`, because their value is zero.
-/

@[expose] public section

open QED.Algebra.RowCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.FourLoop.LoopB.Families

/-! ### The derivative of a label -/

/-- The lines of the closed loop in the eight families. -/
def loops : List (List ℕ) := [[7, 8, 9, 10], [7, 8, 9, 10], [7, 8, 9, 10], [6, 7, 8, 9, 10],
  [6, 7, 8, 9, 10], [8, 9, 10], [8, 9, 10], [8, 9, 10]]

/-- The constants of these lines are `t`, and no other constant depends on `t`. -/
theorem loops_spec : ∀ k : Fin 8, (nthL loops k).Nodup ∧ (∀ h ∈ nthL loops k, h < 14) ∧
    ∀ h < 14, ((prob.sec k).var h).b = if h ∈ nthL loops k then 1 else 0 := by decide +kernel

variable {d x : ℝ} {κ : ℕ}

/-- The label with a power raised belongs to the same family. -/
theorem fam_raise {h : ℕ} (hh : h < 14) (h1 : dgt κ h ≤ 14) :
    (κ + 16 ^ h) / 16 ^ 14 = κ / 16 ^ 14 := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hh
  have hp : 0 < 16 ^ h := by positivity
  rw [hc, show 16 ^ (h + c + 1) = 16 ^ h * (16 * 16 ^ c) by ring,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, Nat.add_div_right _ hp]
  rw [dgt] at h1
  congr 1
  omega

/-- **The derivative of a label**: the power of each line of the closed loop is raised. -/
theorem hasDerivAt_packVal (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) {k : Fin 8}
    (hκ : IsSeed 14 11 k κ) : HasDerivAt (fun x => prob.packVal 14 d x κ)
      ((nthL loops k).map fun h =>
        ((6 - (dgt κ h : ℤ) : ℤ) : ℂ) * prob.packVal 14 d x (κ + 16 ^ h)).sum x := by
  obtain ⟨h1, h2, h3⟩ := loops_spec k
  have hK := card_eq k
  have hS : prob.Seed 14 k κ := ⟨hκ.fam, fun a ha => ⟨(hκ.dig a ha).1, by
    have := (hκ.dig a ha).2
    omega⟩, fun a ha hN => hκ.num a ha (lines_eq k ▸ hN)⟩
  have h4 := (shell k).hasDerivAt hd h0 hx (hS.off hK)
  simp only [Prob.packVal_eq hK hκ.fam]
  refine h4.congr_deriv ?_
  have h5 (h : ℕ) (hh : h < 14) : prob.packVal 14 d x (κ + 16 ^ h) =
      prob.val d x k (idx _ κ + Pi.single ⟨h, hh.trans_eq hK.symm⟩ 1) := by
    have h6 := hκ.dig h hh
    have h7 : (κ + 16 ^ h) / 16 ^ 14 = k := (fam_raise hh (by omega)).trans hκ.fam
    rw [Prob.packVal_eq hK h7, idx_add (by omega)]
  rw [← List.sum_toFinset _ h1, ← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij_ne_zero (fun h hh _ => ⟨h, (h2 h (List.mem_toFinset.1 hh)).trans_eq
    hK.symm⟩) (fun _ _ _ => Finset.mem_univ _) (fun a _ _ b _ _ hab => congrArg Fin.val hab)
    (fun v _ hv => ?_) fun h hh _ => ?_
  · have h6 : (v : ℕ) ∈ nthL loops k := by
      by_contra h6
      refine hv ?_
      rw [h3 v (v.2.trans_eq hK), ite_eq_right h6]
      simp
    refine ⟨v, List.mem_toFinset.2 h6, ?_, rfl⟩
    rw [h3 v (v.2.trans_eq hK), ite_eq_left h6] at hv
    rw [h5 v (v.2.trans_eq hK)]
    intro h7
    refine hv ?_
    rw [← h7, idx]
    push_cast
    ring
  · have h6 := List.mem_toFinset.1 hh
    rw [h5 h (h2 h h6)]
    simp only
    rw [h3 h (h2 h h6), ite_eq_left h6, idx]
    push_cast
    ring

/-! ### The derivative of a combination -/

/-- The derivative of a polynomial in the first variable. -/
def diffX (p : Poly) : Poly :=
  List.rec (motive := fun _ => Poly) []
    (fun u _ ih => bif Nat.beq u.1 0 then ih else (u.1 - 1, u.2.1, (u.1 : ℤ) * u.2.2) :: ih) p

/-- The label with the power of the line `h` raised, and the coefficient. -/
def raised (κ : ℕ) (p : Poly) (h : ℕ) : ℕ × Poly :=
  (κ + 16 ^ h, p.map fun u => (u.1, u.2.1, (6 - (dgt κ h : ℤ)) * u.2.2))

/-- **The derivative of a combination** in `x`. -/
def slopeSide (S : Side) : Side :=
  S.flatMap fun v => (v.1, diffX v.2) ::
    ((nthL loops (v.1 / 16 ^ 14)).filter fun h => !Nat.beq (dgt v.1 h) 6).map (raised v.1 v.2)

/-- The derivative of a combination in pieces consists of the derivatives of the pieces. -/
theorem slopeSide_flatMap {α : Type*} (l : List α) (f : α → Side) :
    slopeSide (l.flatMap f) = l.flatMap fun a => slopeSide (f a) := List.flatMap_assoc

theorem slopeSide_perm {S S' : Side} (h : S.Perm S') : (slopeSide S).Perm (slopeSide S') :=
  h.flatMap_right _

/-- The labels belong to the eight families, with digits between `1` and `13` and at most `6` for
the numerators. -/
def seedsOk (S : Side) : Bool :=
  S.all fun v => Nat.blt (v.1 / 16 ^ 14) 8 && seedOk seedC 56 (v.1 / 16 ^ 14) v.1

theorem seedsOk_spec {S : Side} (h : seedsOk S = true) :
    ∀ v ∈ S, ∃ k : Fin 8, IsSeed 14 11 k v.1 := by
  intro v hv
  have h1 := List.all_eq_true.1 h v hv
  rw [Bool.and_eq_true] at h1
  exact ⟨⟨v.1 / 16 ^ 14, by simpa using h1.1⟩, seedOk_sound (N := 14) seedC_eq rfl h1.2⟩

theorem hasDerivAt_eval (y : ℂ) (x : ℝ) : ∀ p : Poly,
    HasDerivAt (fun x : ℝ => Poly.eval (x : ℂ) y p) (Poly.eval (x : ℂ) y (diffX p)) x
  | [] => by simpa [Poly.eval, diffX] using hasDerivAt_const x (0 : ℂ)
  | u :: p => by
    have h1 : HasDerivAt (fun x : ℝ => (u.2.2 : ℂ) * ((x : ℂ) ^ u.1 * y ^ u.2.1))
        ((u.2.2 : ℂ) * ((u.1 : ℂ) * (x : ℂ) ^ (u.1 - 1) * y ^ u.2.1)) x :=
      ((hasDerivAt_pow u.1 (x : ℂ)).comp_ofReal.mul_const _).const_mul _
    have h2 := h1.add (hasDerivAt_eval y x p)
    have h3 : diffX (u :: p) = bif Nat.beq u.1 0 then diffX p else
      (u.1 - 1, u.2.1, (u.1 : ℤ) * u.2.2) :: diffX p := rfl
    refine h2.congr_deriv ?_
    rw [h3]
    cases h4 : Nat.beq u.1 0
    · simp only [Bool.cond_false, Poly.eval, List.map_cons, List.sum_cons]
      push_cast
      ring
    · rw [Nat.eq_of_beq_eq_true h4]
      simp

theorem eval_map_mul (x y : ℂ) (c : ℤ) (p : Poly) :
    Poly.eval x y (p.map fun u => (u.1, u.2.1, c * u.2.2)) = c * Poly.eval x y p := by
  induction p with
  | nil => simp [Poly.eval]
  | cons u p ih =>
    simp only [Poly.eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

theorem sideVal_append (I : ℕ → ℂ) (x y : ℂ) (S S' : Side) :
    sideVal I x y (S ++ S') = sideVal I x y S + sideVal I x y S' := by simp [sideVal]

theorem sideVal_cons (I : ℕ → ℂ) (x y : ℂ) (v : ℕ × Poly) (S : Side) :
    sideVal I x y (v :: S) = Poly.eval x y v.2 * I v.1 + sideVal I x y S := rfl

/-- **The derivative of a combination of labels**, for irrational `d > 0` and each `x > 0`. The
second variable `y` of the coefficients is fixed. -/
theorem hasDerivAt_sideVal (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) (y : ℂ) : ∀ {S : Side},
    seedsOk S = true → HasDerivAt (fun x : ℝ => sideVal (prob.packVal 14 d x) (x : ℂ) y S)
      (sideVal (prob.packVal 14 d x) (x : ℂ) y (slopeSide S)) x
  | [], _ => by simpa [sideVal, slopeSide] using hasDerivAt_const x (0 : ℂ)
  | v :: S, h => by
    obtain ⟨k, hk⟩ := seedsOk_spec h v List.mem_cons_self
    have hS : seedsOk S = true := by
      rw [seedsOk, List.all_cons, Bool.and_eq_true] at h
      exact h.2
    have h1 := ((hasDerivAt_eval y x v.2).mul (hasDerivAt_packVal hd h0 hx hk)).add
      (hasDerivAt_sideVal hd h0 hx y hS)
    refine h1.congr_deriv ?_
    have h2 : slopeSide (v :: S) = ((v.1, diffX v.2) :: ((nthL loops (v.1 / 16 ^ 14)).filter
      fun h => !Nat.beq (dgt v.1 h) 6).map (raised v.1 v.2)) ++ slopeSide S := rfl
    rw [h2, sideVal_append, sideVal_cons, hk.fam]
    refine congrArg (· + _) (congrArg (HAdd.hAdd _) ?_)
    clear h1 h2
    induction nthL loops k with
    | nil => simp [sideVal]
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, mul_add, ih, List.filter_cons]
      cases h6 : Nat.beq (dgt v.1 a) 6
      · rw [Bool.not_false, ite_eq_left rfl, List.map_cons, sideVal_cons, raised, eval_map_mul]
        ring
      · rw [Bool.not_true, ite_eq_right Bool.false_ne_true, Nat.eq_of_beq_eq_true h6]
        simp

/-! ### The check for another form of the derivative -/

/-- Leaves out labels with the value zero, and labels with an empty coefficient. -/
noncomputable def dropZero (S : Side) : Side :=
  S.filter fun v => !(v.2.isEmpty || zeroLab v.1)

/-- The labels of the derivative are labels of the families. -/
theorem lab_slopeSide {S : Side} (h : seedsOk S = true) : ∀ v ∈ slopeSide S, Lab v.1 := by
  intro w hw
  obtain ⟨v, hv, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨k, hk⟩ := seedsOk_spec h v hv
  rcases List.mem_cons.1 hw with rfl | hw
  · exact ⟨hk.fam ▸ k.2, fun a ha => (hk.dig a ha).2.trans (by norm_num), hk.num⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    rw [hk.fam] at ha
    have h2 := List.mem_filter.1 ha
    have h3 : 6 ≤ a ∧ a < 11 := by
      have : ∀ k : Fin 8, ∀ a ∈ nthL loops k, 6 ≤ a ∧ a < 11 := by decide +kernel
      exact this k a h2.1
    have h4 := hk.dig a (by omega)
    have h5 := fam_raise (κ := v.1) (show a < 14 by omega) (by omega)
    refine ⟨?_, fun b hb => ?_, fun b hb hb' => ?_⟩
    · change (v.1 + 16 ^ a) / 16 ^ 14 < 8
      rw [h5, hk.fam]
      exact k.2
    · change dgt (v.1 + 16 ^ a) b ≤ 14
      have := (hk.dig b hb).2
      rw [dgt_add (by omega)]
      split_ifs <;> omega
    · change dgt (v.1 + 16 ^ a) b ≤ 6
      rw [dgt_add (by omega), ite_eq_right (by omega), add_zero]
      exact hk.num b hb hb'

theorem sideVal_dropZero (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) (X y : ℂ) : ∀ {S : Side},
    (∀ v ∈ S, Lab v.1) →
      sideVal (prob.packVal 14 d x) X y (dropZero S) = sideVal (prob.packVal 14 d x) X y S
  | [], _ => rfl
  | v :: S, h => by
    have ih := sideVal_dropZero hd h0 hx X y fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [dropZero, List.filter_cons, ← dropZero, sideVal_cons, ← ih]
    split_ifs with h1
    · rw [sideVal_cons]
    · rw [Bool.not_eq_true, Bool.not_eq_false', Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · rw [List.isEmpty_iff.1 h1]
        simp [Poly.eval]
      · rw [zeroLab_eq hd h0 hx (h v List.mem_cons_self) h1, mul_zero, zero_add]

theorem cmb_eq_sideVal (I : ℕ → ℂ) (x y : ℂ) (S : Side) : cmb I x y S = sideVal I x y S := by
  rw [cmb, sideVal]
  refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
  rw [evL, Poly.eval]
  exact congrArg (· * _) (congrArg List.sum (List.map_congr_left fun u _ => mul_assoc _ _ _))

/-- **The check that `b` is the derivative of `S`.** `T` is a search tree with the labels of `b` and
of `slopeSide S`, `D` is greater than the degree in the first variable, and `W` is a number of bits
for the sums of the coefficients. -/
noncomputable def slopeOk (W D : ℕ) (T : T) (S b : Side) : Bool :=
  seedsOk S && checkI W D T [([], b), ([[(0, 0, -1)]], dropZero (slopeSide S))]

/-- **A combination that passes the check is the derivative.** -/
theorem hasDerivAt_of_slopeOk {W D : ℕ} {T : T} {S b : Side} (h : slopeOk W D T S b = true)
    (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) (y : ℂ) :
    HasDerivAt (fun x : ℝ => sideVal (prob.packVal 14 d x) (x : ℂ) y S)
      (sideVal (prob.packVal 14 d x) (x : ℂ) y b) x := by
  rw [slopeOk, Bool.and_eq_true] at h
  refine (hasDerivAt_sideVal hd h0 hx y h.1).congr_deriv ?_
  have h1 := checkI_sound h.2 (prob.packVal 14 d x) (x : ℂ) y
  simp only [cmbs_cons, cmbs_nil, facs_cons, facs_nil, evL_cons, evL_nil, cmb_eq_sideVal,
    sideVal_dropZero hd h0 hx _ _ (lab_slopeSide h.1)] at h1
  push_cast at h1
  linear_combination -h1

end QED.FourLoop.LoopB.Families

end
