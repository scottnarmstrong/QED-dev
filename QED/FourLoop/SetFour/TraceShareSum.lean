/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceShareVec
public import QED.FourLoop.SetFour.TraceColsExec
public import QED.FourLoop.SetFour.TraceStepsLoop
public import QED.FourLoop.SetFour.TraceDirections

/-!
# The model of the trace program gives the sum of the traces of group IV(b)

* `nameC`: the names of the indices of a word, for the two names in its number;
  `code_spec`, `codeV_spec`, `codeS_spec`: the numbers `codeV`, `codeS` contain the letters of the
  words (a finite check);
* `toSteps_V`, `toSteps_S`: the lists of steps are those of `placeSteps`;
* `run_value`: the value of the model for vectors with complex entries is the sum over the words and
  the places;
* `run_poly`, `run_polyV`, `run_polyS`: **the identity for polynomials in the dimension and the
  fourteen variables**.
-/

@[expose] public section

open Finset

open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Link QED.FourLoop.TraceModel

open QED.FourLoop.TraceKernel (Steps)

namespace QED.FourLoop.TraceBlade.Code

/-! ### The letters of the words -/

/-- The name in the word `w` of the index that has the name `q` in the number `r`. -/
def nameC (r : ℕ) (w : Fin 27) (q : ℕ) : ℕ :=
  ((electronWords.getD w ([], [])).1).getD
    (((List.range 5).find? fun s => dg r s == 8 + q).getD 0) 0 - 10

/-- The number `r` contains the letters of the word `w`. -/
structure Spec (E : Fin 3) (w : Fin 27) (r : ℕ) : Prop where
  at_word : WordAt (letterMom E) r (nameC r w) (wordLetter E w)
  image : (nms r).image (nameC r w) = nameSet w

/-- The letter is the one with the digit `z`. -/
def isLetter (E : Fin 3) (r : ℕ) (w : Fin 27) (z : ℕ) : Letter Mom → Bool
  | .vec v => decide (z ≤ 5 ∧ v = letterMom E z)
  | .idx q => decide (¬z ≤ 5 ∧ q = nameC r w (z - 8))

theorem eq_of_isLetter {E : Fin 3} {r : ℕ} {w : Fin 27} {z : ℕ} {a : Letter Mom}
    (h : isLetter E r w z a = true) : a = if z ≤ 5 then .vec (letterMom E z) else
      .idx (nameC r w (z - 8)) := by
  rcases a with v | q
  · obtain ⟨h1, h2⟩ := of_decide_eq_true h
    rw [ite_eq_left h1, h2]
  · obtain ⟨h1, h2⟩ := of_decide_eq_true h
    rw [ite_eq_right h1, ← h2]

/-- The conditions of `Spec` as a finite check. -/
theorem code_spec {E : Fin 3} {w : Fin 27} {r : ℕ} (h : (r < 16 ^ 5 ∧ (∀ s < 5, dg r s ≤ 9) ∧
      (∀ s < 5, dg r s ≠ 2 ∧ dg r s ≠ 4) ∧ ∀ i < 2, Paired (kinds r i) = true) ∧
    (∀ s < 5, dg r s ≠ 0 ∧ dg r s ≠ 6 ∧ dg r s ≠ 7) ∧
    (∀ s < 5, isLetter E r w (dg r s) (wordLetter E w s) = true) ∧
    (∀ a ∈ nms r, ∀ b ∈ nms r, nameC r w a = nameC r w b → a = b) ∧
    (nms r).image (nameC r w) = nameSet w) : Spec E w r := by
  obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7, a8⟩ := h
  exact ⟨⟨⟨a1, a2, a3, a4⟩, a5, fun s hs => eq_of_isLetter (a6 s hs),
    fun a ha b hb => a7 a ha b hb⟩, a8⟩

theorem codeV_spec (E : Fin 3) (w : Fin 27) : Spec E w (codeV E w) :=
  code_spec (by revert E w; decide +kernel)

theorem codeS_spec (E : Fin 3) (w : Fin 27) : Spec E w (codeS E w) :=
  code_spec (by revert E w; decide +kernel)

/-! ### The lists of steps -/

/-- The list of steps `l` is the one of the places with `vert = b`. -/
structure Fit (E : Fin 3) (b : Bool) (l : Steps) : Prop where
  ok : StepsOk l
  once : Once l
  sites : sites l = {0, 1, 2}
  lines : ∀ p : ℕ → Prop, (∀ i : Fin 5, p (i + 1)) → AllLines p l
  steps : ∀ w, toSteps (momS E) (wordLetter E w) l = placeSteps E w b

theorem momS_succ (E : Fin 3) (i : Fin 5) : momS E (i + 1) = line E i := by
  revert E i; decide +kernel

theorem site_outer (E : Fin 3) (w : Fin 27) (j : Fin 3) :
    wordLetter E w (siteS E j) = outerLetter E w j := by
  have h : ∀ E j : Fin 3, siteS E j = (E + j).val := by decide
  rw [outerLetter, h]

theorem fit_V (E : Fin 3) : Fit E true (stepsV E) where
  ok := by
    have h (i : ℕ) : siteS E i < 5 := by unfold siteS; omega
    exact ⟨by norm_num, h 1, by norm_num, h 2, by norm_num, by norm_num, h 0, by norm_num,
      by norm_num, trivial⟩
  once := by
    simp only [stepsV, Once, sites]
    revert E; decide
  sites := by
    simp only [stepsV, sites]
    revert E; decide
  lines := fun p h => ⟨h 3, h 4, h 0, h 1, h 2, h 0, trivial⟩
  steps := fun w => by
    have e1 : wordLetter E w (siteS E 0) = _ := site_outer E w 0
    have e2 : wordLetter E w (siteS E 1) = _ := site_outer E w 1
    have e3 : wordLetter E w (siteS E 2) = _ := site_outer E w 2
    have m0 : momS E 1 = _ := momS_succ E 0
    have m1 : momS E 2 = _ := momS_succ E 1
    have m2 : momS E 3 = _ := momS_succ E 2
    have m3 : momS E 4 = _ := momS_succ E 3
    have m4 : momS E 5 = _ := momS_succ E 4
    simp only [stepsV, toSteps, e1, e2, e3, m0, m1, m2, m3, m4]
    rfl

theorem fit_S (E : Fin 3) : Fit E false (stepsS E) where
  ok := by
    have h (i : ℕ) : siteS E i < 5 := by unfold siteS; omega
    exact ⟨by norm_num, h 0, by norm_num, h 1, by norm_num, h 2, by norm_num, by norm_num,
      by norm_num, trivial⟩
  once := by
    simp only [stepsS, Once, sites]
    revert E; decide
  sites := by
    simp only [stepsS, sites]
    revert E; decide
  lines := fun p h => ⟨h 0, h 3, h 4, h 0, h 1, h 2, trivial⟩
  steps := fun w => by
    have e1 : wordLetter E w (siteS E 0) = _ := site_outer E w 0
    have e2 : wordLetter E w (siteS E 1) = _ := site_outer E w 1
    have e3 : wordLetter E w (siteS E 2) = _ := site_outer E w 2
    have m0 : momS E 1 = _ := momS_succ E 0
    have m1 : momS E 2 = _ := momS_succ E 1
    have m2 : momS E 3 = _ := momS_succ E 2
    have m3 : momS E 4 = _ := momS_succ E 3
    have m4 : momS E 5 = _ := momS_succ E 4
    simp only [stepsS, toSteps, e1, e2, e3, m0, m1, m2, m3, m4]
    rfl

/-! ### The value for complex vectors -/

/-- **The model gives the sum over the words and the places**, for five vectors `u` in an even
number of directions, with their scalar products and the factors of the lines. -/
theorem run_value {E : Fin 3} {b : Bool} {l : Steps} (hl : Fit E b l) {r : Fin 27 → ℕ}
    (hr : ∀ w, Spec E w (r w)) {D : ℕ} (hD : Even D) (i₀ : Fin D) (u : Fin 5 → Fin D → ℂ)
    (M : ℂ) (x : ℕ → ℂ) (hx : ∀ i : Fin 5, x (i + 1) = norm M (vecS u) (line E i))
    (S : Finset (Fin 27)) (c : Fin 27 → ℂ) :
    let G := fun a b => ∑ μ, u a μ * u b μ
    x 1 * (∏ i : Fin 5, x (i + 1)) *
      ((shareData E (D : ℂ) M G x).runC (shareDot E G) l (startC S r c)).s3 0 0 =
      ∑ w ∈ S, c w * ∑ p ∈ places with p.vert = b, (p.sign : ℂ) * power E x (bareWord E w p) *
        wordTrace (D : ℂ) (pair (vecS u)) M (bareWord E w p) := by
  intro G
  obtain ⟨A, _, _, g, τ, hτ, h1⟩ := exists_gammas D
  have hs : startC S r c = ⟨∑ w ∈ S, (4 * c w) • .single (r w) (.single 0 1), 0, 0, 0⟩ := by
    simp only [startC, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h := runC_exec (G := g) (z := wordLetter E) (y := letterMom E) (q := momS E)
    (r := r) (σ := fun w => nameC (r w) w) hD hτ h1 (isData_share u E M x) (fun _ => rfl) hl.ok
    hl.once (hl.lines _ fun i => ⟨rfl, by rw [momS_succ]; exact hx i⟩) S
    (fun w _ => (hr w).at_word) (fun w => 4 * c w) i₀ hl.sites
  have h2 : ((shareData E (D : ℂ) M G x).runC (shareDot E G) l (startC S r c)).s3 0 0 =
      ∑ w ∈ S, c w * ∑ i : nameSet w → Fin D,
        τ (exec g M (vecS u) (names (nameSet w) i₀ i) (wordLetter E w 3) (wordLetter E w 4)
          (placeSteps E w b) 1).both := by
    refine mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num) ?_
    rw [hs, h, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [(hr w).image, hl.steps, mul_assoc]
    rfl
  rw [h2, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_left_comm, sum_placeSteps g M (vecS u) hτ h1 hD E w b i₀ x hx]

/-! ### The identity for polynomials -/

theorem polyX_succ (E : Fin 3) (i : Fin 5) :
    polyX E (i + 1) = 2 * MvPolynomial.X (some (lineVar E i)) := by
  have h : ∀ (E : Fin 3) (i : Fin 5), (Fin.ofNat 14 (lineNo E (Fin.ofNat 5 (i.val + 1 + 4))) :
      Fin 14) = lineVar E i := by decide
  rw [polyX, ite_eq_right (Nat.succ_ne_zero _), h]

theorem lineX_succ (E : Fin 3) (i : Fin 5) :
    lineX E (i + 1) = MvPolynomial.X (some (lineVar E i)) := by
  have h : ∀ i : Fin 5, Fin.ofNat 5 (i.val + 1 + 4) = i := by decide
  rw [lineX, h]

/-- **The factor of a line** is the square of its momentum plus the square of the mass. -/
theorem dot_line (E : Fin 3) (i : Fin 5) :
    dotMom (gramZ E) (line E i) (line E i) + 1 = polyX E (i + 1) := by
  have h : ∀ (E : Fin 3) (i : Fin 5), dotC E (line E i) (line E i) =
      (2 : ℤ) • unitC (lineVar E i).castSucc - unitC 14 := by decide +kernel
  have h3 : mono15 (lineVar E i).castSucc = MvPolynomial.X (some (lineVar E i)) :=
    dite_eq_left (lineVar E i).is_lt
  have h4 : mono15 14 = 1 := dite_eq_right (by decide)
  rw [dotMom_gramZ, h, map_sub, map_smul, form15_unit, form15_unit, h3, h4, polyX_succ,
    zsmul_eq_mul]
  push_cast
  ring

theorem gramZ_comm (E : Fin 3) (a b : Fin 5) : gramZ E a b = gramZ E b a := by
  have h : ∀ (E : Fin 3) (a b : Fin 5), gramC E a b = gramC E b a := by decide +kernel
  rw [gramZ, h, gramZ]

theorem map_power {C C' : Type*} [CommRing C] [CommRing C'] (φ : C →+* C') (E : Fin 3)
    {x : ℕ → C} {x' : ℕ → C'} (h : ∀ i : Fin 5, φ (x (i + 1)) = x' (i + 1))
    (s : List (Factor Mom)) : φ (power E x s) = power E x' s := by
  simp only [power, map_prod, map_pow, h]

/-- **The sum of the traces of group IV(b)** is what the model computes: for a list of steps for
the places with `vert = b`, and numbers `r` with the letters of the words. -/
theorem run_poly {E : Fin 3} {b : Bool} {l : Steps} (hl : Fit E b l) {r : Fin 27 → ℕ}
    (hr : ∀ w, Spec E w (r w)) (S : Finset (Fin 27)) :
    ((polyData E).runC (shareDot E (gramZ E)) l
        (startC S r fun w => wordCoef E w (gramZ E))).s3 0 0 *
      (2 * MvPolynomial.X (some (lineVar E 0))) *
        ∏ i, (2 * MvPolynomial.X (some (lineVar E i))) =
      2 ^ 11 * traceSum E S {p ∈ places | p.vert = b} := by
  rw [← sub_eq_zero]
  refine eq_zero_of_even _ fun n y hn => ?_
  let φ : PolyZ →+* ℂ :=
    (MvPolynomial.aeval fun i : Option (Fin 14) => i.elim ((2 * n : ℕ) : ℂ) y).toRingHom
  change φ _ = 0
  obtain ⟨u, hu⟩ := exists_vectors (G := fun a b => φ (gramZ E a b))
    (fun a b => by rw [gramZ_comm]) (D := 2 * n) (by omega)
  have hG : (fun a b => ∑ μ : Fin (2 * n), u a μ * u b μ) = fun a b => φ (gramZ E a b) := by
    funext a b; exact hu a b
  have hd : φ (MvPolynomial.X none) = ((2 * n : ℕ) : ℂ) := MvPolynomial.aeval_X _ _
  have hp (v w : Mom) : pair (vecS u) v w = φ (dotMom (gramZ E) v w) := by
    rw [pair_vecS, hG, map_dotMom]
  have hx (i : Fin 5) : φ (polyX E (i + 1)) = norm 1 (vecS u) (line E i) := by
    rw [← dot_line, map_add, map_one, ← hp, norm, one_pow]
    rfl
  have h := run_value hl hr (even_two_mul n) ⟨0, by omega⟩ u 1 (fun i => φ (polyX E i)) hx S
    fun w => φ (wordCoef E w (gramZ E))
  have hT : φ (((polyData E).runC (shareDot E (gramZ E)) l
      (startC S r fun w => wordCoef E w (gramZ E))).s3 0 0) =
      ((shareData E ((2 * n : ℕ) : ℂ) 1 (fun a b => φ (gramZ E a b)) fun i => φ (polyX E i)).runC
        (shareDot E fun a b => φ (gramZ E a b)) l
          (startC S r fun w => φ (wordCoef E w (gramZ E)))).s3 0 0 := by
    have h2 := map_runC φ (polyData E) (shareDot E (gramZ E)) l
      (startC S r fun w => wordCoef E w (gramZ E))
    rw [polyData, map_shareData, map_one, hd, base_startC] at h2
    simp only [map_shareDot] at h2
    rw [h2]
    rfl
  have h0 : φ (polyX E 1) = φ (2 * MvPolynomial.X (some (lineVar E 0))) :=
    congrArg φ (polyX_succ E 0)
  simp only [hG, polyX_succ] at h
  rw [map_sub, map_mul, map_mul, map_prod, hT, sub_eq_zero, ← h0]
  refine Eq.trans (by ring) (h.trans ?_)
  rw [map_mul, traceSum, map_sum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [map_mul, map_sum, mul_left_comm]
  refine congrArg (φ (wordCoef E w (gramZ E)) * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun p hp' => ?_
  have h3 : power E (fun i => φ (polyX E i)) (bareWord E w p) =
      φ (2 ^ 11 * power E (lineX E) (bareWord E w p)) := by
    rw [← power_two_mul E w (mem_filter.1 hp').1, map_power φ E fun i => ?_]
    rw [polyX_succ, lineX_succ]
  have h4 : wordTrace ((2 * n : ℕ) : ℂ) (pair (vecS u)) 1 (bareWord E w p) =
      φ (wordTrace (MvPolynomial.X none) (dotMom (gramZ E)) 1 (bareWord E w p)) := by
    rw [map_wordTrace, hd, map_one]
    exact congrArg (fun B => wordTrace ((2 * n : ℕ) : ℂ) B 1 (bareWord E w p))
      (funext fun v => funext fun w => hp v w)
  rw [h3, h4]
  simp only [map_mul, map_intCast]
  ring

theorem run_polyV (E : Fin 3) (S : Finset (Fin 27)) :
    ((polyData E).runC (shareDot E (gramZ E)) (stepsV E)
        (startC S (codeV E) fun w => wordCoef E w (gramZ E))).s3 0 0 *
      (2 * MvPolynomial.X (some (lineVar E 0))) *
        ∏ i, (2 * MvPolynomial.X (some (lineVar E i))) =
      2 ^ 11 * traceSum E S {p ∈ places | p.vert = true} :=
  run_poly (fit_V E) (codeV_spec E) S

theorem run_polyS (E : Fin 3) (S : Finset (Fin 27)) :
    ((polyData E).runC (shareDot E (gramZ E)) (stepsS E)
        (startC S (codeS E) fun w => wordCoef E w (gramZ E))).s3 0 0 *
      (2 * MvPolynomial.X (some (lineVar E 0))) *
        ∏ i, (2 * MvPolynomial.X (some (lineVar E i))) =
      2 ^ 11 * traceSum E S {p ∈ places | p.vert = false} :=
  run_poly (fit_S E) (codeS_spec E) S

end QED.FourLoop.TraceBlade.Code

end
