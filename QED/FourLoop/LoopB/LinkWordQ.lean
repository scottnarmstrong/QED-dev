/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkValue

/-!
# Group IV(b): the values of the words over their lines

* `denom_eq`: the product of the lines of a word by the powers;
* `front E w M`: the coefficient of the word over the outer photons and the electron lines;
* `wordValue_bare`, `wordValueX_sub`, `wordValue_mass`, `wordValueX_mass`: the four kinds of values
  in the combinations, as values of `front`, the lines of the inner photon, and `wordQ`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.TwoLoopSESector

namespace QED.DimReg.Frac

variable {L : ℕ}

/-- **The product of the lines of a word** by their powers. -/
theorem denom_eq {n : ℕ} (M : ℝ) {q : Fin n → Fin (L + 1) → ℤ} (hq : Function.Injective q)
    (s : List (Factor (Fin (L + 1) → ℤ))) (hs : ∀ v, .prop v ∈ s → ∃ i, v = q i) :
    denom M s = ∏ i, lineV M (q i) ^ propCount (fun v => decide (v = q i)) s := by
  induction s with
  | nil => simp [propCount]
  | cons z s ih =>
    have ih := ih fun v hv => hs v (List.mem_cons_of_mem _ hv)
    rcases z with z | v
    · rw [denom_site, ih]; rfl
    · obtain ⟨i, rfl⟩ := hs v (by simp)
      rw [denom_prop, ih]
      simp only [propCount, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hq.ne hj.symm]) (by simp)]
      simp

theorem propCount_eq_zero {V : Type*} {p : V → Bool} {s : List (Factor V)}
    (h : ∀ v, .prop v ∈ s → p v = false) : propCount p s = 0 := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    have ih := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    rcases z with z | v
    · exact ih
    · rw [propCount, ih, h v (by simp)]; rfl

/-- The line of a propagator is a line of the family. -/
theorem lineV_eq {N : ℕ} {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {M : ℝ} {i : Fin N}
    {v : Fin (L + 1) → ℤ} (e : ℤ) (he : e * e = 1) (hu : ∀ a, u i a = (e * v a : ℤ))
    (hm : m i = M ^ 2) : lineV M v = line u m i := by
  rw [line_eq, lineV, dotV, hm, map_pow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hu, hu, ← Int.cast_mul, ← Int.cast_mul, show e * v a * (e * v b) = v a * v b by
    linear_combination v a * v b * he, map_intCast]

end QED.DimReg.Frac

namespace QED.FourLoop.LoopB.Link

open QED.DimReg.Frac (wordQ denom lineV)

/-- The number of the line of a momentum of the loop. -/
def loopNo (E : Fin 3) : Fin 5 → Fin 13 :=
  ![![6, 11, 8, 7, 9], ![7, 8, 10, 9, 6], ![7, 8, 11, 6, 9]] E

theorem lineV_loop (M : ℝ) (E : Fin 3) (i : Fin 5) :
    lineV M (line E i) = lineU M (loopNo E i) := by
  refine Frac.lineV_eq (if (secU.var (loopNo E i)).u.getD 3 0 = 1 then 1 else -1)
    (by split_ifs <;> rfl) (fun a => ?_) ?_
  · rw [vecU, Var.vec]
    congr 1
    revert E i a; decide
  · have h : (secU.var (loopNo E i)).a = 0 ∧ (secU.var (loopNo E i)).b = 1 := by
      revert E i; decide
    simp [massU, h.1, h.2]

theorem lineV_inner (M : ℝ) : lineV M inner = lineU M 12 := by
  refine Frac.lineV_eq (-1) rfl (fun a => ?_) (by simp [massU, secU, outerVars, Sec.var])
  rw [vecU, Var.vec]
  congr 1
  revert a; decide

/-- The coefficient of the word `w` over the three outer photons and the electron lines. -/
noncomputable def front (E : Fin 3) (w : Fin 27) (M : ℝ) : Frac.Fld 4 :=
  wordCoef E w (Frac.dot (L := 4)) *
    (lineU M 0 * lineU M 1 * lineU M 2 * lineU M 4 * lineU M 5)⁻¹

/-- The momenta of the loop and the one of the inner photon. -/
def momX (E : Fin 3) : Fin 6 → Mom := Fin.snoc (line E) inner

theorem line_injective (E : Fin 3) : Function.Injective (line E) := by revert E; decide

theorem momX_injective (E : Fin 3) : Function.Injective (momX E) := by revert E; decide

/-- The momenta of the loop without inner photon. -/
def momMass : Fin 3 → Mom := ![line 0 0, line 0 3, line 0 4]

theorem momMass_injective : Function.Injective momMass := by decide

/-! ### The powers -/

section Powers

variable {K : Type*} [Field K] (l : Fin 13 → K) (E : Fin 3) (s : List (Factor Mom))

/-- The number of propagators with the momentum number `i`. -/
def cnt (E : Fin 3) (s : List (Factor Mom)) (i : Fin 5) : ℕ :=
  propCount (fun v => decide (v = line E i)) s

theorem loopPower_eq (i : Fin 5) : loopPower E s (lineNo E i) = cnt E s i := by
  have h : Function.Injective (lineNo E) := by revert E; decide
  rw [loopPower, Finset.sum_eq_single i (fun j _ hj => ite_eq_right (h.ne hj)) (by simp),
    ite_eq_left rfl]
  rfl

/-- The outer lines and the lines of the loop. -/
theorem prod_split (l : Fin 13 → K) (f : ℕ → ℕ) (n : ℕ) : ∏ i : Fin 11, l (toU E i) ^
    (-((if i.val = 3 then n else if i.val < 6 then 1 else f i.val : ℕ) : ℤ)) =
      (l 0 * l 1 * l 2 * l 4 * l 5)⁻¹ * (l 3 ^ n)⁻¹ * (∏ i, l (loopNo E i) ^ f (lineNo E i))⁻¹ := by
  simp only [zpow_neg, zpow_natCast, Finset.prod_inv_distrib, ← mul_inv]
  congr 1
  rw [Fin.prod_univ_five, show (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
    from by decide]
  fin_cases E
  all_goals
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    simp only [toU, loopNo, lineNo]
    simp
    ring

theorem prod_powers : ∏ i : Fin 11, l (toU E i) ^ (-(powers E s (lines i) : ℤ)) =
    (l 0 * l 1 * l 2 * l 4 * l 5)⁻¹ * (l 3)⁻¹ * (∏ i, l (loopNo E i) ^ cnt E s i)⁻¹ := by
  have h := prod_split E l (loopPower E s) 1
  simp only [loopPower_eq, pow_one] at h
  rw [← h]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 3
  change (if i.val < 6 then 1 else loopPower E s i.val) = _
  split_ifs <;> first | rfl | omega

theorem prod_last (f : Fin 15 → ℕ) : ∏ i : Fin 12, l (toUX E i) ^ (-(f (linesX i) : ℤ)) =
    (∏ i : Fin 11, l (toU E i) ^ (-(f (linesX i.castSucc) : ℤ))) * (l 12 ^ f 11)⁻¹ := by
  have h1 : ∀ i : Fin 11, toUX E i.castSucc = toU E i := by revert E; decide
  have h2 : toUX E (Fin.last 11) = 12 := by revert E; decide
  rw [Fin.prod_univ_castSucc, h2, zpow_neg, zpow_natCast]
  simp only [h1]
  rfl

theorem prod_powersX : ∏ i : Fin 12, l (toUX E i) ^ (-(powersX E s (linesX i) : ℤ)) =
    (l 0 * l 1 * l 2 * l 4 * l 5)⁻¹ * (l 3)⁻¹ * ((∏ i, l (loopNo E i) ^ cnt E s i) *
      l 12 ^ propCount (fun v => decide (v = inner)) s)⁻¹ := by
  rw [prod_last, mul_inv (∏ i, _), ← mul_assoc, ← prod_powers]
  congr 1

theorem prod_powersMass (h2 : cnt 0 s 2 = 0) :
    ∏ i : Fin 11, l (toU 0 i) ^ (-(powersMass s (lines i) : ℤ)) =
      (l 0 * l 1 * l 2 * l 4 * l 5)⁻¹ * (l 11)⁻¹ ^ 2 *
        (l 6 ^ cnt 0 s 0 * l 7 ^ cnt 0 s 3 * l 9 ^ cnt 0 s 4)⁻¹ := by
  have h := prod_split 0 l (fun h => if h = 7 then 2 else loopPower 0 s h) 0
  have h3 : ∏ i, l (loopNo 0 i) ^ (if lineNo 0 i = 7 then 2 else loopPower 0 s (lineNo 0 i)) =
      l 6 ^ cnt 0 s 0 * l 11 ^ 2 * l 8 ^ cnt 0 s 2 * l 7 ^ cnt 0 s 3 * l 9 ^ cnt 0 s 4 := by
    simp only [loopPower_eq, Fin.prod_univ_five]
    rfl
  rw [h3, h2] at h
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) (h.trans ?_)
  · rfl
  · simp only [pow_zero, inv_one, inv_pow, mul_one, ← mul_inv]
    congr 1
    ring

theorem prod_powersMassX (h1 : cnt 0 s 1 = 0) (h2 : cnt 0 s 2 = 0) :
    ∏ i : Fin 12, l (toUX 0 i) ^ (-(powersMassX s (linesX i) : ℤ)) =
      (l 0 * l 1 * l 2 * l 4 * l 5)⁻¹ * (l 12)⁻¹ ^ 3 *
        (l 6 ^ cnt 0 s 0 * l 7 ^ cnt 0 s 3 * l 9 ^ cnt 0 s 4)⁻¹ := by
  have h := prod_split 0 l (loopPower 0 s) 0
  have h3 : ∏ i, l (loopNo 0 i) ^ loopPower 0 s (lineNo 0 i) =
      l 6 ^ cnt 0 s 0 * l 11 ^ cnt 0 s 1 * l 8 ^ cnt 0 s 2 * l 7 ^ cnt 0 s 3 *
        l 9 ^ cnt 0 s 4 := by
    simp only [loopPower_eq, Fin.prod_univ_five]
    rfl
  rw [h3, h1, h2] at h
  rw [prod_last]
  refine (congrArg (· * _) ((Finset.prod_congr rfl fun i _ => ?_).trans h)).trans ?_
  · congr 3
    change (if i.val = 3 then 0 else if i.val < 6 then 1 else if i.val = 11 then 3 else
      loopPower 0 s i.val) = _
    rw [ite_eq_right (c := i.val = 11) (by omega)]
  · change _ * (l 12 ^ 3)⁻¹ = _
    simp only [pow_zero, inv_one, inv_pow, mul_one, ← mul_inv]
    congr 1
    ring

end Powers

/-! ### The four kinds of values -/

section Words

variable {d M : ℝ} (hM : 0 < M) (hd : Irr d) (hd0 : 0 < d) (E : Fin 3) (w : Fin 27)
  {s : List (Factor Mom)}

include hM hd hd0

theorem wordValue_bare (hs : ∀ v, .prop v ∈ s → ∃ i, v = line E i) :
    wordValue E w d M (powers E s) s =
      valueU d M (front E w M * (lineU M 3)⁻¹ * wordQ d M s) := by
  rw [wordValue_eq hM hd hd0 E w s (fun h hh => by
    have h1 : ∀ i, lineNo E i ≠ h.val := fun i => by
      have : ∀ E i, lineNo E i < 11 := by decide
      exact ((this E i).trans_le hh).ne
    rw [powers, ite_eq_right (by omega), loopPower]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (h1 i))]
  rw [prod_powers (l := lineU M), numer, wordQ, Frac.denom_eq M (line_injective E) s hs, front]
  simp only [lineV_loop]
  change valueU d M (_ * wordTrace _ Frac.dotV _ s * (_ * _ * (∏ i, _ ^ cnt E s i)⁻¹)) =
    valueU d M (_ * _ * ((∏ i, _ ^ cnt E s i)⁻¹ * _))
  exact congrArg _ (by ring)

theorem wordValueX_sub (hs : ∀ v, .prop v ∈ s → ∃ i, v = momX E i) :
    wordValueX E w d M (powersX E s) s =
      valueU d M (front E w M * (lineU M 3)⁻¹ * wordQ d M s) := by
  rw [wordValueX_eq hM hd hd0 E w s (fun h hh => by
    have h1 : ∀ i, lineNo E i ≠ h.val := fun i => by
      have : ∀ E i, lineNo E i < 11 := by decide
      exact ((this E i).trans_le (by omega)).ne
    rw [powersX, ite_eq_right (by omega), ite_eq_right (by omega), loopPower]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (h1 i))]
  have h1 : denom M s = (∏ i, lineU M (loopNo E i) ^ cnt E s i) *
      lineU M 12 ^ propCount (fun v => decide (v = inner)) s := by
    rw [Frac.denom_eq M (momX_injective E) s hs, Fin.prod_univ_castSucc]
    simp only [momX, Fin.snoc_castSucc (α := fun _ => Mom), Fin.snoc_last (α := fun _ => Mom),
      lineV_loop, lineV_inner]
    rfl
  rw [prod_powersX (l := lineU M), numer, wordQ, h1, front]
  change valueU d M (_ * wordTrace _ Frac.dotV _ s * _) = _
  exact congrArg _ (by ring)

omit hM hd hd0 in
theorem cnt_mass (hs : ∀ v, .prop v ∈ s → ∃ i, v = momMass i) {j : Fin 5}
    (hj : ∀ i, momMass i ≠ line 0 j) : cnt 0 s j = 0 :=
  Frac.propCount_eq_zero fun v hv => by
    obtain ⟨i, rfl⟩ := hs v hv
    simpa using hj i

omit hM hd hd0 in
theorem denom_mass (M : ℝ) (hs : ∀ v, .prop v ∈ s → ∃ i, v = momMass i) : denom M s =
    lineU M 6 ^ cnt 0 s 0 * lineU M 7 ^ cnt 0 s 3 * lineU M 9 ^ cnt 0 s 4 := by
  rw [Frac.denom_eq M momMass_injective s hs, Fin.prod_univ_three]
  exact congrArg₂ _ (congrArg₂ _ (congrArg (· ^ _) (lineV_loop M 0 0))
    (congrArg (· ^ _) (lineV_loop M 0 3))) (congrArg (· ^ _) (lineV_loop M 0 4))

theorem wordValue_mass (hs : ∀ v, .prop v ∈ s → ∃ i, v = momMass i) :
    wordValue 0 w d M (powersMass s) s =
      valueU d M (front 0 w M * (lineU M 11)⁻¹ ^ 2 * wordQ d M s) := by
  rw [wordValue_eq hM hd hd0 0 w s (fun h hh => by
    have h1 : ∀ i, lineNo 0 i ≠ h.val := fun i => by
      have : ∀ E i, lineNo E i < 11 := by decide
      exact ((this 0 i).trans_le hh).ne
    rw [powersMass, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      loopPower]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (h1 i))]
  have h2 : cnt 0 s 2 = 0 := cnt_mass hs (by decide)
  rw [prod_powersMass (l := lineU M) (s := s) h2, numer, wordQ, denom_mass M hs, front]
  change valueU d M (_ * wordTrace _ Frac.dotV _ s * _) = _
  exact congrArg _ (by ring)

theorem wordValueX_mass (hs : ∀ v, .prop v ∈ s → ∃ i, v = momMass i) :
    wordValueX 0 w d M (powersMassX s) s =
      valueU d M (front 0 w M * (lineU M 12)⁻¹ ^ 3 * wordQ d M s) := by
  rw [wordValueX_eq hM hd hd0 0 w s (fun h hh => by
    have h1 : ∀ i, lineNo 0 i ≠ h.val := fun i => by
      have : ∀ E i, lineNo E i < 11 := by decide
      exact ((this 0 i).trans_le (by omega)).ne
    rw [powersMassX, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      loopPower]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (h1 i))]
  have h1 : cnt 0 s 1 = 0 := cnt_mass hs (by decide)
  have h2 : cnt 0 s 2 = 0 := cnt_mass hs (by decide)
  rw [prod_powersMassX (l := lineU M) (s := s) h1 h2, numer, wordQ, denom_mass M hs, front]
  change valueU d M (_ * wordTrace _ Frac.dotV _ s * _) = _
  exact congrArg _ (by ring)

end Words

end QED.FourLoop.LoopB.Link

end
