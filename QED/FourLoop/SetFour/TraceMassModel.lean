/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkNumer
public import QED.FourLoop.SetFour.TraceMassSum
public import QED.FourLoop.SetFour.TraceShareSum

/-!
# From traces of matrices to the sum without inner photon

* `norm_line`: the square of a line plus the square of the mass is the factor `X_a = 2 x_a`;
* `massPoly`: the polynomial of the run with all words, from the model of the program;
* `massPoly_mul_lines`: **it is the sum `massSum`** without one factor for each of the three lines;
* `mul_lines_of_traces`: **a polynomial whose value in each even dimension is the sum of the traces
  of the steps** is the sum `massSum` without one factor for each of the three lines.
-/

@[expose] public section

open Finset MvPolynomial
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Link QED.FourLoop.TraceBlade
open QED.FourLoop.TraceBlade.Code

namespace QED.FourLoop.TraceModel

/-- The factor `X_a = 2 x_a` of the line number `k`. -/
noncomputable def massX (k : ℕ) : PolyM := 2 * lineM k

theorem gramM_comm (a b : Fin 5) : gramM a b = gramM b a := by
  have h : ∀ a b, gramMC a b = gramMC b a := by decide +kernel
  rw [gramM, h, gramM]

/-- **The square of a line plus the square of the mass** is the factor of the line. -/
theorem norm_line (i : Fin 5) :
    dotMom gramM (line 0 i) (line 0 i) + massM ^ 2 = massX (i + 1) := by
  have h1 : ∀ i, dotMC (line 0 i) (line 0 i) + Pi.single 15 1 =
      2 • Pi.single (Fin.castLE (by norm_num) (lineVar 0 i)) 1 := by decide +kernel
  have h2 (i : Fin 16) : formM (Pi.single i 1) = mono16 i := by
    rw [formM, Fintype.linearCombination_apply_single, one_smul]
  have h15 : mono16 15 = massM ^ 2 := by
    rw [mono16, dite_eq_right (by decide), ite_eq_right (by decide)]
  have h3 (j : Fin 14) : mono16 (Fin.castLE (by norm_num) j) = X (some (some j)) :=
    dite_eq_left j.is_lt
  have h4 : ∀ i : Fin 5, Fin.ofNat 5 (i.val + 1 + 4) = i := by decide
  rw [dotMom_gramM, ← h15, ← h2, ← map_add, h1, map_nsmul, h2, h3, massX, lineM, h4, nsmul_eq_mul,
    Nat.cast_ofNat]

/-- **From the traces of matrices to the sum over the places.** The hypothesis gives the value of
`T` in each even dimension as the sum over the words of the traces of the steps. -/
theorem mul_lines_of_traces {T : PolyM}
    (hT : ∀ {A : Type} [Ring A] [Algebra ℂ A] {D : ℕ} (g : Gammas ℂ A D) (τ : A →ₗ[ℂ] ℂ),
      (∀ x y, τ (x * y) = τ (y * x)) → τ 1 = 4 → Even D → ∀ (i₀ : Fin D) (V : Fin 5 → Fin D → ℂ)
        (φ : PolyM →+* ℂ), φ (X none) = D → (∀ a b, ∑ μ, V a μ * V b μ = φ (gramM a b)) →
          φ T = ∑ w : Fin 27, wordCoef 0 w (fun a b => φ (gramM a b)) *
            ∑ i : nameSet w → Fin D, τ (exec g (φ massM) (vecS V) (names (nameSet w) i₀ i)
              (wordLetter 0 w 3) (wordLetter 0 w 4) ((plain w).map withAll) 1).both) :
    T * ∏ i, (2 * X (some (some (lineVar 0 (orderOne i))))) = 2 ^ 4 * massSum := by
  refine sub_eq_zero.mp (eq_zero_of_even _ fun n y hn => ?_)
  obtain ⟨A, _, _, g, τ, hτ, h1⟩ := exists_gammas (2 * n)
  let φ : PolyM →+* ℂ := (aeval fun i : Option (Option (Fin 14)) =>
    i.elim ((2 * n : ℕ) : ℂ) y).toRingHom
  change φ _ = 0
  have hφ : φ (X none) = ((2 * n : ℕ) : ℂ) := aeval_X _ _
  obtain ⟨V, hV⟩ := exists_vectors (G := fun a b => φ (gramM a b))
    (fun a b => congrArg φ (gramM_comm a b)) (D := 2 * n) (by omega)
  have hD : Even (2 * n) := even_two_mul n
  have i₀ : Fin (2 * n) := ⟨0, by omega⟩
  have hG : (fun a b => ∑ μ, V a μ * V b μ) = fun a b => φ (gramM a b) := by
    funext a b; exact hV a b
  have hp : pair (vecS V) = dotMom fun a b => φ (gramM a b) := by
    funext p q; rw [pair_vecS, hG]
  have hdot (p q : Mom) : dotMom (fun a b => φ (gramM a b)) p q = φ (dotMom gramM p q) := by
    simp only [dotMom, map_sum, map_mul, map_intCast]
  have hx (i : Fin 5) : φ (massX (i + 1)) =
      TraceBlade.norm (φ massM) (vecS V) (line 0 i) := by
    rw [← norm_line, map_add, map_pow, ← hdot, ← hp]
    rfl
  have h3 : φ (∏ i, (2 * X (some (some (lineVar 0 (orderOne i)))))) =
      φ (massX 1) * φ (massX 4) * φ (massX 5) := by
    rw [Fin.prod_univ_three, map_mul, map_mul]
    rfl
  rw [map_sub, sub_eq_zero, map_mul, hT g τ hτ h1 hD i₀ V φ hφ hV, h3, sum_mul, massSum, map_mul,
    map_sum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have h4 := sum_plainSteps g (φ massM) (vecS V) hτ h1 hD w i₀ (fun k => φ (massX k)) hx
  have h5 : φ (wordCoef 0 w gramM) = wordCoef 0 w fun a b => φ (gramM a b) := map_wordCoef φ 0 w _
  rw [mul_assoc, mul_comm (∑ i, _), h4, map_mul, h5, mul_left_comm]
  congr 1
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun p hp' => ?_
  have h6 : (2 : ℂ) ^ 4 * φ (powerOne lineM (loopWord w p)) =
      powerOne (fun k => φ (massX k)) (loopWord w p) := by
    rw [← map_ofNat φ 2, ← map_pow, ← map_mul, ← powerOne_two_mul w hp', powerOne_eq, powerOne_eq,
      map_prod]
    simp only [map_pow]
    rfl
  have h7 : φ (wordTrace (X none) (dotMom gramM) massM (loopWord w p)) =
      wordTrace ((2 * n : ℕ) : ℂ) (pair (vecS V)) (φ massM) (loopWord w p) := by
    rw [map_wordTrace, hφ, hp]
    congr 1
    funext p q
    exact (hdot p q).symm
  rw [map_mul, map_mul, map_intCast, h7, ← h6, map_pow, map_ofNat]
  ring

/-! ### The polynomial of the run -/

/-- The data of the loop without inner photon, with the mass as a variable. -/
noncomputable def massData : Data PolyM := shareData 0 (X none) massM gramM massX

/-- **The polynomial of the run with all words**, from the model of the program. -/
noncomputable def massPoly : PolyM :=
  (massData.runC (shareDot 0 gramM) stepsO
    (startC univ (codeS 0) fun w => wordCoef 0 w gramM)).s3 0 0

theorem toSteps_O (w : Fin 27) :
    toSteps (momS 0) (wordLetter 0 w) stepsO = (plain w).map withAll := by
  have m0 : momS 0 1 = _ := momS_succ 0 0
  have m3 : momS 0 4 = _ := momS_succ 0 3
  have m4 : momS 0 5 = _ := momS_succ 0 4
  simp only [stepsO, toSteps, m0, m3, m4]
  rfl

/-- The factors of the lines are the squares of the vectors plus the square of the mass. -/
theorem massX_norm {D : ℕ} (V : Fin 5 → Fin D → ℂ) (φ : PolyM →+* ℂ)
    (hV : ∀ a b, ∑ μ, V a μ * V b μ = φ (gramM a b)) (i : Fin 5) :
    φ (massX (i + 1)) = TraceBlade.norm (φ massM) (vecS V) (line 0 i) := by
  have hG : (fun a b => ∑ μ, V a μ * V b μ) = fun a b => φ (gramM a b) := by
    funext a b; exact hV a b
  have h := pair_vecS V (line 0 i) (line 0 i)
  rw [hG, ← map_dotMom] at h
  rw [← norm_line, map_add, map_pow, ← h]
  rfl

/-- **The polynomial of the run is the sum over the words and the places**, without one factor for
each of the three lines. -/
theorem massPoly_mul_lines :
    massPoly * ∏ i, (2 * X (some (some (lineVar 0 (orderOne i))))) = 2 ^ 4 * massSum := by
  refine mul_lines_of_traces fun {A} _ _ {D} g τ hτ h1 hD i₀ V φ hφ hV => ?_
  have hG : (fun a b => ∑ μ, V a μ * V b μ) = fun a b => φ (gramM a b) := by
    funext a b; exact hV a b
  have hT : φ massPoly = ((shareData 0 (D : ℂ) (φ massM) (fun a b => φ (gramM a b))
      fun i => φ (massX i)).runC (shareDot 0 fun a b => φ (gramM a b)) stepsO
        (startC univ (codeS 0) fun w => φ (wordCoef 0 w gramM))).s3 0 0 := by
    have h2 := map_runC φ massData (shareDot 0 gramM) stepsO
      (startC univ (codeS 0) fun w => wordCoef 0 w gramM)
    rw [massData, map_shareData, hφ, base_startC] at h2
    simp only [map_shareDot] at h2
    rw [h2]
    rfl
  have hs (c : Fin 27 → ℂ) : startC univ (codeS 0) c =
      ⟨∑ w, (4 * c w) • .single (codeS 0 w) (.single 0 1), 0, 0, 0⟩ := by
    simp only [startC, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hx := massX_norm V φ hV
  have hd := isData_share V 0 (φ massM) fun i => φ (massX i)
  simp only [hG] at hd
  have h := runC_exec (G := g) (τ := τ) hD hτ h1 hd (v := vecS V) (y := letterMom 0) (q := momS 0)
    (fun _ => rfl) (l := stepsO) (by simp [stepsO, StepsOk]) (by simp [stepsO, Once, sites])
    ⟨⟨rfl, hx 0⟩, ⟨rfl, hx 3⟩, ⟨rfl, hx 4⟩, trivial⟩ univ
    (fun w _ => (codeS_spec 0 w).at_word)
    (fun w => 4 * φ (wordCoef 0 w gramM)) i₀ (by decide)
  refine mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num) ?_
  rw [hT, hs, h, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [(codeS_spec 0 w).image, toSteps_O, mul_assoc, map_wordCoef]
  rfl

end QED.FourLoop.TraceModel

end
