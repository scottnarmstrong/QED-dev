/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkMass

/-!
# Group IV(b): the words with a mass insertion in four dimensions

* `massWord_eq`: the trace of a word with a mass insertion is a trace with five sites;
* `massAt_units`: the loop with a mass insertion in units of the mass `M` of the loop;
* `massArm_eq`: **the words with a mass insertion** are the places contracted with the electron
  line. The momentum of the inner photon is only in the factor `lineDen k M inner ^ 3`.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.TotalProof.Lbl Matrix
open QED.FourLoop.LoopB.Labels hiding Place momAt

namespace QED.FourLoop.LoopB.Link

open QED.FourLoop.Ring

/-! ### The words with a mass insertion -/

theorem massPlace_mem : ∀ p ∈ massPlaces, p.toPlace ∈ places := by decide +kernel

/-- The word with a mass insertion as a loop with five sites. -/
theorem massWord_eq (S : Mom → Mat) (N : FormalTrace.Letter Mom → Mat) (w : Fin 27)
    {p : MassPlace} (hp : p ∈ massPlaces) : ((massWord w p).map (facMat S N)).prod.trace =
      five (p.toPlace.mats N 0 w) (Function.update (fun j => S (line 0 (p.toPlace.lineOf j))) p.ins
        (S (line 0 (p.toPlace.lineOf p.ins)) * S (line 0 (p.toPlace.lineOf p.ins)))) := by
  obtain ⟨-, -, hs, hl⟩ := shape_spec _ (massPlace_mem p hp)
  have hle : p.fst ≤ p.snd := (Finset.mem_filter.1 hp).2
  have hN : p.toPlace.mats N 0 w = fun j => N (![outerLetter 0 w 0, outerLetter 0 w 1,
      outerLetter 0 w 2, (p.toPlace.pair 0 w).1, (p.toPlace.pair 0 w).2]
        ((shape p.toPlace.vert p.toPlace.fst p.toPlace.snd).2.2.1 j)) := by
    funext j
    rw [Place.mats, hs]
  have hw : massWord w p = double p.ins (segment (line 0 0) (p.toPlace.pair 0 w).1
      (p.toPlace.pair 0 w).2 (decide (0 = p.fst)) (decide (0 = p.snd)) ++
        .site (outerLetter 0 w 0) :: segment (line 0 3) (p.toPlace.pair 0 w).1
          (p.toPlace.pair 0 w).2 (decide (1 = p.fst)) (decide (1 = p.snd)) ++
            .site (outerLetter 0 w 1) :: segment (line 0 4) (p.toPlace.pair 0 w).1
              (p.toPlace.pair 0 w).2 (decide (2 = p.fst)) (decide (2 = p.snd)) ++
                [.site (outerLetter 0 w 2)]) := by
    cases h : p.swap <;> simp [massWord, Place.pair, MassPlace.toPlace, h]
  rw [hN, hl, hw]
  generalize p.toPlace.pair 0 w = q
  obtain ⟨x, y⟩ := q
  obtain ⟨fst, snd, ins, sw⟩ := p
  clear hs hl hp hN hw
  simp only [MassPlace.toPlace] at hle ⊢
  fin_cases fst <;> fin_cases snd
  all_goals try exact absurd hle (by decide)
  all_goals fin_cases ins
  all_goals
    simp [shape, segment, double, facMat, five_eq, Matrix.mul_assoc,
      Matrix.trace_mul_comm (N (outerLetter 0 w 2))]

/-! ### The sum over the indices -/

private theorem countF_massWord (w : Fin 27) {p : MassPlace} (hp : p ∈ massPlaces) (q : ℕ) :
    countF q (massWord w p) = ∑ z : Fin 5, isIdx q (wordLetter 0 w z) := by
  have hle : p.fst ≤ p.snd := (Finset.mem_filter.1 hp).2
  have h0 (i : Fin 3) : outerLetter 0 w i = wordLetter 0 w (i.castLE (by decide : 3 ≤ 5)) := by
    fin_cases i <;> rfl
  have h4 : countF q ([] : List (Factor Mom)) = 0 := rfl
  rw [Fin.sum_univ_five]
  simp only [massWord, h0]
  generalize wordLetter 0 w = L
  obtain ⟨fst, snd, ins, sw⟩ := p
  simp only at hle ⊢
  clear hp h0
  cases sw <;> fin_cases fst <;> fin_cases snd
  all_goals try exact absurd hle (by decide)
  all_goals
    fin_cases ins <;>
    simp [segment, double, countF_site, countF_prop, h4] <;> ring

theorem moms_massWord (w : Fin 27) {p : MassPlace} (hp : p ∈ massPlaces) :
    ∀ v ∈ moms (massWord w p), ∃ i, v = line 0 i := by
  have hle : p.fst ≤ p.snd := (Finset.mem_filter.1 hp).2
  simp only [massWord]
  generalize outerLetter 0 w = L
  generalize wordLetter 0 w = L'
  obtain ⟨fst, snd, ins, sw⟩ := p
  simp only at hle ⊢
  clear hp
  cases sw <;> fin_cases fst <;> fin_cases snd
  all_goals try exact absurd hle (by decide)
  all_goals
    fin_cases ins <;> simp [segment, double, moms]

private theorem sum_trace_massWord (k : Fin 4 → E4) (M : ℝ) (w : Fin 27) {p : MassPlace}
    (hp : p ∈ massPlaces) :
    ∑ i : wordIdx w → Fin 4, (((massWord w p).map (facMat (fun v => resM M (real k v))
        (lettMat k (idxExt i)))).prod).trace =
      ((moms (massWord w p)).map (lineDen k M)).prod⁻¹ *
        wordTrace 4 (dotOf (gramAt 0 2 (k, 0))) (M : ℂ) (massWord w p) := by
  have hQ (q : ℕ) : countF q (massWord w p) = if q ∈ wordIdx w then 2 else 0 := by
    rw [countF_massWord w hp, sum_isIdx]
  have h := trace_eq_wordTrace gammaE_add (momVal k) (M : ℂ) hQ
  simp only [← dotProduct.eq_1, dot_momVal] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prod_facMat k M _ _ fun v hv => by
    obtain ⟨j, rfl⟩ := moms_massWord w hp v hv
    exact line_last 0 j, trace_smul, smul_eq_mul]
  rfl

/-! ### The contraction with the electron line -/

private theorem massLabel_bijective : ∀ p ∈ massPlaces,
    Function.Bijective (p.toPlace.label 0) := by
  decide +kernel

/-- One word contracted with the loop, for fixed values of the indices. -/
private theorem sum_massWord (k : Fin 4 → E4) (M : ℝ) {p : MassPlace} (hp : p ∈ massPlaces)
    (w : Fin 27) (i : ℕ → Fin 4) :
    ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
      (∏ z, letterVec (momVal k (photonMom 0).1) (momVal k (photonMom 0).2) (restE 1) i
        (wordNo w z) (labIdx a u ρ z)) *
        five (fun j => gammaE (labIdx a u ρ (p.toPlace.label 0 j)))
          (Function.update (fun j => resM M (real k (line 0 (p.toPlace.lineOf j)))) p.ins
            (resM M (real k (line 0 (p.toPlace.lineOf p.ins))) *
              resM M (real k (line 0 (p.toPlace.lineOf p.ins))))) =
      (((massWord w p).map (facMat (fun v => resM M (real k v)) (lettMat k i))).prod).trace := by
  rw [massWord_eq _ _ _ hp, sum_labels (fun z => letterVec (momVal k (photonMom 0).1)
    (momVal k (photonMom 0).2) (restE 1) i (wordNo w z)) (massLabel_bijective p hp)
      fun m => five (fun j => gammaE (m j)) _]
  refine (five_sum _ _).trans ?_
  congr 1
  funext j
  have h := lettMat_letter k i (i 3) 0 w (p.toPlace.label 0 j)
  rw [Function.update_eq_self] at h
  refine h.symm.trans ?_
  rw [Place.mats]
  congr 1
  rw [Place.label, Place.pair]
  generalize p.toPlace.site j = z
  cases p.toPlace.swap <;> fin_cases z <;> rfl

private theorem sum_mass_words (k : Fin 4 → E4) (M : ℝ) {p : MassPlace} (hp : p ∈ massPlaces) :
    ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
      wordTensor (momVal k (photonMom 0).1) (momVal k (photonMom 0).2) (restE 1) a u ρ *
        five (fun j => gammaE (labIdx a u ρ (p.toPlace.label 0 j)))
          (Function.update (fun j => resM M (real k (line 0 (p.toPlace.lineOf j)))) p.ins
            (resM M (real k (line 0 (p.toPlace.lineOf p.ins))) *
              resM M (real k (line 0 (p.toPlace.lineOf p.ins))))) =
      ∑ w, wordNumber (momVal k (photonMom 0).1) (momVal k (photonMom 0).2) (restE 1) w *
        (((moms (massWord w p)).map (lineDen k M)).prod⁻¹ *
          wordTrace 4 (dotOf (gramAt 0 2 (k, 0))) (M : ℂ) (massWord w p)) := by
  have h4 (a : Fin 3 → Fin 4) (u ρ : Fin 4) : wordTensor (momVal k (photonMom 0).1)
      (momVal k (photonMom 0).2) (restE 1) a u ρ = ∑ w, wordNumber (momVal k (photonMom 0).1)
        (momVal k (photonMom 0).2) (restE 1) w * ∑ i : wordIdx w → Fin 4,
          ∏ z, letterVec (momVal k (photonMom 0).1) (momVal k (photonMom 0).2) (restE 1) (idxExt i)
            (wordNo w z) (labIdx a u ρ z) := by
    simp only [wordTensor, wordsAt, dotProduct_single_one]
    rfl
  have h5 := sum_rearrange (fun w => wordNumber (momVal k (photonMom 0).1)
    (momVal k (photonMom 0).2) (restE 1) w) (fun w (i : wordIdx w → Fin 4)
      (t : (Fin 3 → Fin 4) × Fin 4 × Fin 4) => ∏ z, letterVec (momVal k (photonMom 0).1)
        (momVal k (photonMom 0).2) (restE 1) (idxExt i) (wordNo w z) (labIdx t.1 t.2.1 t.2.2 z)) 1
    fun t => five (fun j => gammaE (labIdx t.1 t.2.1 t.2.2 (p.toPlace.label 0 j)))
      (Function.update (fun j => resM M (real k (line 0 (p.toPlace.lineOf j)))) p.ins
        (resM M (real k (line 0 (p.toPlace.lineOf p.ins))) *
          resM M (real k (line 0 (p.toPlace.lineOf p.ins)))))
  simp only [one_mul] at h5
  simp only [h4]
  rw [sum_triple]
  refine h5.trans (Finset.sum_congr rfl fun w _ => ?_)
  rw [← sum_trace_massWord k M w hp]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [← sum_massWord k M hp w (idxExt i), sum_triple]

/-! ### The denominators -/

private theorem prod_massPowers (V : Fin 14 → ℂ) (s : List (Factor Mom)) :
    ∏ h, V h ^ powersMassX s (Fin.succAbove 11 h) = V 0 * V 1 * V 2 * (V 4 * V 5) *
      ∏ i, V (Fin.ofNat 14 (lineNo 0 i)) ^ propCount (fun v => decide (v = line 0 i)) s := by
  have e (h : Fin 14) : powersMassX s (Fin.succAbove 11 h) = ![1, 1, 1, 0, 1, 1, loopPower 0 s 6,
      loopPower 0 s 7, loopPower 0 s 8, loopPower 0 s 9, loopPower 0 s 10, loopPower 0 s 12,
        loopPower 0 s 13, loopPower 0 s 14] h := by
    fin_cases h <;> rfl
  have e2 (f : Fin 14 → ℂ) : ∏ h, f h = f 0 * f 1 * f 2 * f 3 * (f 4 * f 5) *
      (f 6 * f 7 * f 8 * f 9 * f 10 * (f 11 * f 12 * f 13)) := by
    simp only [Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul]
    simp only [mul_assoc]
    rfl
  simp only [e, e2, Matrix.cons_val, Fin.prod_univ_five, loopPower, Fin.sum_univ_five]
  simp [lineNo]

private theorem propCount_inner {s : List (Factor Mom)} (hs : ∀ v ∈ moms s, ∃ i, v = line 0 i) :
    propCount (fun v => decide (v = inner)) s = 0 := by
  have hne : ∀ i, line 0 i ≠ inner := by decide
  induction s with
  | nil => rfl
  | cons z s ih =>
    rcases z with z | v
    · exact ih hs
    · simp only [moms, List.filterMap_cons, List.mem_cons, forall_eq_or_imp] at hs ih
      obtain ⟨⟨i, rfl⟩, hs⟩ := hs
      simp [propCount, hne i, ih hs]

private theorem prod_lineAt_mass (M : ℝ) (k : Fin 4 → E4) (s : List (Factor Mom))
    (hs : ∀ v ∈ moms s, ∃ i, v = line 0 i) :
    ∏ h, (formX 0 M).lineAt (gramAt 0 2 (k, 0)) h ^ powersMassX s h =
      lineDen k M inner ^ 3 * massDen k * ((moms s).map (lineDen k M)).prod := by
  have h4 (h : Fin 14) : (formX 0 M).lineAt (gramAt 0 2 (k, 0)) (Fin.succAbove 11 h) =
      valuesAt 0 M (gramAt 0 2 (k, 0)) h := lineAt_skip 0 M (gramAt_comm k) h
  rw [prod_moms _ 0 s fun v hv => .inr (hs v hv), Fin.prod_univ_succAbove _ 11, lineAt_inner,
    massDen_eq k 0 M, propCount_inner hs]
  simp only [h4, lineDen_line, prod_massPowers, pow_zero, one_mul]
  exact (mul_assoc _ _ _).symm

/-! ### The mass insertion as a sum over the places -/

private theorem five_smul (c : Fin 5 → ℂ) (N S : Fin 5 → Mat) :
    five N (fun j => c j • S j) = (∏ j, c j) * five N S := by
  simp only [five_eq, Fin.prod_univ_five, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  ring

/-- The loop with a mass insertion in the units of the loop mass. -/
theorem massAt_units {M : ℝ} (hM : 0 < M) (m : Fin 5 → Fin 4) (P : Fin 5 → E4) :
    massAt m (fun j => M⁻¹ • P j) = (M : ℂ) ^ 6 * ∑ j, five (fun j => gammaE (m j))
      (Function.update (fun j => resM M (P j)) j (resM M (P j) * resM M (P j))) := by
  rw [massAt, massFive, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Function.update (props fun j => M⁻¹ • P j) j
      (propE (M⁻¹ • P j) * propE (M⁻¹ • P j)) = fun i =>
        Function.update (fun _ => (M : ℂ)) j ((M : ℂ) ^ 2) i •
          Function.update (fun j => resM M (P j)) j (resM M (P j) * resM M (P j)) i := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self, propE_units hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        sq]
    · simp [hi, props, propE_units hM]
  have h' : ∏ i, Function.update (fun _ => (M : ℂ)) j ((M : ℂ) ^ 2) i = (M : ℂ) ^ 6 := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.prod_const, ← pow_add]
    simp [Finset.card_sdiff]
  rw [h, five_smul, h']

/-- A place of the two letters with the propagator of the insertion and the order of the external
photon and the derivative. -/
private def massOf (x : MassPlace × Fin 5 × Bool) : MassPlace :=
  ⟨x.1.fst, x.1.snd, x.2.1, x.2.2⟩

private theorem massPlaces_eq :
    massPlaces = (massBase ×ˢ (Finset.univ : Finset (Fin 5 × Bool))).image massOf := by
  decide +kernel

private theorem massOf_injOn : ∀ x ∈ massBase ×ˢ (Finset.univ : Finset (Fin 5 × Bool)),
    ∀ y ∈ massBase ×ˢ (Finset.univ : Finset (Fin 5 × Bool)), massOf x = massOf y → x = y := by
  rintro ⟨⟨a, b, c, d⟩, e, f⟩ hx ⟨⟨a', b', c', d'⟩, e', f'⟩ hy h
  simp only [Finset.mem_product, massBase, massPlain, Finset.mem_filter] at hx hy
  simp only [massOf, MassPlace.mk.injEq] at h
  simp_all

private theorem sum_massPlaces (F : MassPlace → ℂ) : ∑ p ∈ massPlaces, F p =
    ∑ p ∈ massBase, ∑ j, (F (massOf (p, j, false)) + F (massOf (p, j, true))) := by
  rw [massPlaces_eq, Finset.sum_image massOf_injOn, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by rw [Fintype.sum_bool, add_comm]

theorem labIdx_swapSite (a : Fin 3 → Fin 4) (u ρ : Fin 4) (z : Fin 5) :
    labIdx a u ρ (swapSite z) = labIdx a ρ u z := by
  fin_cases z <;> rfl

/-- **The words with a mass insertion** as places contracted with the electron line. -/
theorem massArm_eq (k : Fin 4 → E4) {M : ℝ} (hM : 0 < M) : massArm M (gramAt 0 2 (k, 0)) =
    ((M : ℂ) ^ 6 * (lineDen k M inner ^ 3 * massDen k))⁻¹ *
      ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
        wordTensor (momVal k (photonMom 0).1) (momVal k (photonMom 0).2) (restE 1) a u ρ *
          ∑ p ∈ massBase, (massAt (fun j => labIdx a u ρ (turnSite 0 (p.toPlace.site j)))
              (fun j => M⁻¹ • real k (line 0 (p.toPlace.lineOf j))) -
            massAt (fun j => labIdx a ρ u (turnSite 0 (p.toPlace.site j)))
              fun j => M⁻¹ • real k (line 0 (p.toPlace.lineOf j))) := by
  have hM' : (M : ℂ) ^ 6 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  have h1 {p : MassPlace} (hp : p ∈ massPlaces) (w : Fin 27) :
      wordFrac 0 w 4 M (powersMassX (massWord w p)) (gramAt 0 2 (k, 0)) (massWord w p) =
        (lineDen k M inner ^ 3 * massDen k)⁻¹ * (wordNumber (momVal k (photonMom 0).1)
          (momVal k (photonMom 0).2) (restE 1) w *
            (((moms (massWord w p)).map (lineDen k M)).prod⁻¹ *
              wordTrace 4 (dotOf (gramAt 0 2 (k, 0))) (M : ℂ) (massWord w p))) := by
    rw [wordFrac, prod_lineAt_mass M k _ (moms_massWord w hp), numer, wordCoef_eq, div_eq_mul_inv,
      mul_inv _ (List.prod _)]
    push_cast
    ring
  let T (a : Fin 3 → Fin 4) (u ρ : Fin 4) (p : MassPlace) (j : Fin 5) : ℂ :=
    five (fun i => gammaE (labIdx a u ρ (turnSite 0 (p.toPlace.site i))))
      (Function.update (fun i => resM M (real k (line 0 (p.toPlace.lineOf i)))) j
        (resM M (real k (line 0 (p.toPlace.lineOf j))) *
          resM M (real k (line 0 (p.toPlace.lineOf j)))))
  have h2 (a : Fin 3 → Fin 4) (u ρ : Fin 4) (p : MassPlace) :
      massAt (fun j => labIdx a u ρ (turnSite 0 (p.toPlace.site j)))
        (fun j => M⁻¹ • real k (line 0 (p.toPlace.lineOf j))) = (M : ℂ) ^ 6 * ∑ j, T a u ρ p j :=
    massAt_units hM _ _
  let W := wordTensor (momVal k (photonMom 0).1) (momVal k (photonMom 0).2) (restE 1)
  have hmem (p : MassPlace) (hp : p ∈ massBase) (j : Fin 5) (b : Bool) :
      massOf (p, j, b) ∈ massPlaces := by
    rw [massPlaces_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨hp, Finset.mem_univ _⟩)
  have h3 (p : MassPlace) (hp : p ∈ massBase) (j : Fin 5) : ∑ w, wordFrac 0 w 4 M
      (powersMassX (massWord w (massOf (p, j, false)))) (gramAt 0 2 (k, 0))
        (massWord w (massOf (p, j, false))) =
      (lineDen k M inner ^ 3 * massDen k)⁻¹ * ∑ a, ∑ u, ∑ ρ, W a u ρ * T a u ρ p j := by
    simp only [h1 (hmem p hp j false)]
    rw [← Finset.mul_sum, ← sum_mass_words k M (hmem p hp j false)]
    rfl
  have h4 (p : MassPlace) (hp : p ∈ massBase) (j : Fin 5) : ∑ w, wordFrac 0 w 4 M
      (powersMassX (massWord w (massOf (p, j, true)))) (gramAt 0 2 (k, 0))
        (massWord w (massOf (p, j, true))) =
      (lineDen k M inner ^ 3 * massDen k)⁻¹ * ∑ a, ∑ u, ∑ ρ, W a u ρ * T a ρ u p j := by
    simp only [h1 (hmem p hp j true)]
    rw [← Finset.mul_sum, ← sum_mass_words k M (hmem p hp j true)]
    refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun ρ _ => ?_)
    simp only [T, ← labIdx_swapSite a u ρ]
    rfl
  rw [massArm, Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [sum_massPlaces]
  have h5 : ∑ p ∈ massBase, ∑ j, (((massOf (p, j, false)).sign : ℂ) * ∑ w, wordFrac 0 w 4 M
      (powersMassX (massWord w (massOf (p, j, false)))) (gramAt 0 2 (k, 0))
        (massWord w (massOf (p, j, false))) + ((massOf (p, j, true)).sign : ℂ) *
          ∑ w, wordFrac 0 w 4 M (powersMassX (massWord w (massOf (p, j, true))))
            (gramAt 0 2 (k, 0)) (massWord w (massOf (p, j, true)))) =
      ∑ p ∈ massBase, ∑ j, (lineDen k M inner ^ 3 * massDen k)⁻¹ *
        ∑ a, ∑ u, ∑ ρ, W a u ρ * (T a u ρ p j - T a ρ u p j) := by
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun j _ => ?_
    rw [h3 p hp j, h4 p hp j]
    simp only [MassPlace.sign, massOf, mul_sub, Finset.sum_sub_distrib]
    simp
    ring
  have h6 : ∑ a, ∑ u, ∑ ρ, W a u ρ * ∑ p ∈ massBase, ((M : ℂ) ^ 6 * ∑ j, T a u ρ p j -
      (M : ℂ) ^ 6 * ∑ j, T a ρ u p j) = (M : ℂ) ^ 6 * ∑ p ∈ massBase, ∑ j,
        ∑ a, ∑ u, ∑ ρ, W a u ρ * (T a u ρ p j - T a ρ u p j) := by
    simp only [sum_triple, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.mul_sum,
      mul_left_comm _ ((M : ℂ) ^ 6)]
    refine congrArg₂ (· * ·) rfl ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  simp only [h2]
  rw [h5, h6]
  simp only [← Finset.mul_sum]
  rw [mul_inv ((M : ℂ) ^ 6), mul_comm ((M : ℂ) ^ 6)⁻¹, mul_assoc, inv_mul_cancel_left₀ hM']

end QED.FourLoop.LoopB.Link

end
