/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkPlace
public import QED.FourLoop.LoopB.LinkElectron
public import QED.FourLoop.LoopB.LinkGram

/-!
# Group IV(b): the products of one arrangement in four dimensions

The four momenta `k` of `gramAt` are given; `real k v` is the value of a combination `v` of them and
`momVal k v` the same as a complex vector, with the electron at rest as fifth momentum.

* `subPlace_units`: a place in units of the mass `M` of the closed loop;
* `sum_trace_subWords`: the sum over the contracted indices is the formal trace `wordTrace 4`;
* `sum_place_words`: a place contracted with the words of the electron line is the sum of the formal
  traces of its products;
* `prod_lineAt`: the denominator of `wordFrac`; `outerDen` are the photons and the electrons;
* `armSum_eq`: **the products of one arrangement** are the places contracted with the electron
  line.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.TotalProof.Lbl Matrix
open QED.FourLoop.LoopB.Labels hiding Place momAt

namespace QED.FourLoop.LoopB.Link

open QED.FourLoop.Ring

/-! ### Maps and units -/

section Between

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The momenta may be the values of a linear map. -/
theorem placeSum_map (r : G →+ H) (S T : H → Mat) (P : Fin 5 → G) (l : G) (N : Fin 5 → Mat)
    (p : Labels.Place) : placeSum S T (fun j => r (P j)) (r l) N p =
      placeSum (fun q => S (r q)) (fun q => T (r q)) P l N p := by
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun b _ => ?_
  have h (q : G) : (if b then r q + r l else r l) = r (if b then q + l else l) := by
    cases b <;> simp
  obtain ⟨k, j⟩ := p
  refine congrArg (fun Y => betweenSign b (k, j) * five N Y) ?_
  fin_cases k
  · simp [between, Function.comp_def]
  · simp [between, Function.comp_def, h]
  · simp [between, Function.comp_def]

/-- The dependence on the unit of mass: seven propagators remain. -/
theorem placeSum_scale {c : ℂ} (hc : c ≠ 0) (S T : G → Mat) (P : Fin 5 → G) (l : G)
    (N : Fin 5 → Mat) (p : Labels.Place) :
    placeSum (fun q => c • S q) (fun q => c⁻¹ • T q) P l N p = c ^ 7 * placeSum S T P l N p := by
  have h4 : (-1 : Fin 5) = 4 := rfl
  obtain ⟨k, j⟩ := p
  simp only [placeSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_left_comm]
  congr 1
  fin_cases k <;> fin_cases j <;> cases b <;>
    simp [between, five_eq, h4, smul_smul] <;> field_simp <;> simp

end Between

/-- The propagator of mass `M`. -/
noncomputable def resM (M : ℝ) (q : E4) : Mat := ((sqE q + M ^ 2 : ℝ) : ℂ)⁻¹ • numE M (castE q)

theorem propE_units {M : ℝ} (hM : 0 < M) (q : E4) : propE (M⁻¹ • q) = (M : ℂ) • resM M q := by
  have h1 : sqE (M⁻¹ • q) + 1 = (sqE q + M ^ 2) / M ^ 2 := by
    simp only [sqE, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    field_simp
  have h2 : castE (M⁻¹ • q) = (M : ℂ)⁻¹ • castE q := by
    funext μ
    simp [castE]
  have h3 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h4 : ((sqE q + M ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : 0 ≤ sqE q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact_mod_cast (by positivity : (0 : ℝ) < sqE q + M ^ 2).ne'
  have h5 : numE 1 (castE (M⁻¹ • q)) = (M : ℂ)⁻¹ • numE M (castE q) := by
    simp only [numE, h2, slashE, Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum,
      smul_sub]
    rw [smul_smul, inv_mul_cancel₀ h3, Complex.ofReal_one]
  rw [propE, resM, h1, h5, smul_smul, smul_smul]
  congr 1
  push_cast at h4 ⊢
  field_simp

theorem resM_step {M : ℝ} (hM : 0 < M) (v l : E4) :
    resM M (v + l) = resM M l - resM M l * slashE (castE v) * resM M (v + l) := by
  have h := Joint.propE_step (M⁻¹ • v) (M⁻¹ • l)
  have h2 : slashE (castE (M⁻¹ • v)) = (M : ℂ)⁻¹ • slashE (castE v) := by
    simp [slashE, castE, Finset.smul_sum, mul_smul]
  have h3 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← smul_add, propE_units hM, propE_units hM, h2] at h
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h3, mul_one] at h
  rw [← smul_sub] at h
  exact smul_right_injective _ h3 h

/-! ### Sums over the five sites -/

/-- The components of the five sites as one sum, in another order. -/
theorem sum_labels (c : Fin 5 → Fin 4 → ℂ) {s : Fin 5 → Fin 5} (hs : Function.Bijective s)
    (F : (Fin 5 → Fin 4) → ℂ) :
    ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4, (∏ z, c z (labIdx a u ρ z)) *
      F (fun j => labIdx a u ρ (s j)) = ∑ m : Fin 5 → Fin 4, (∏ j, c (s j) (m j)) * F m := by
  let e : ((Fin 3 → Fin 4) × Fin 4 × Fin 4) ≃ (Fin 5 → Fin 4) :=
    { toFun := fun x => labIdx x.1 x.2.1 x.2.2
      invFun := fun m => (![m 0, m 1, m 2], m 3, m 4)
      left_inv := fun x => Prod.ext (by funext r; fin_cases r <;> rfl) rfl
      right_inv := fun m => by funext z; fin_cases z <;> rfl }
  have h1 : ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4, (∏ z, c z (labIdx a u ρ z)) *
      F (fun j => labIdx a u ρ (s j)) =
        ∑ m : Fin 5 → Fin 4, (∏ z, c z (m z)) * F fun j => m (s j) := by
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type]
    rfl
  let e' := Equiv.ofBijective s hs
  rw [h1]
  conv_rhs => rw [← Equiv.sum_comp (e'.arrowCongr (Equiv.refl (Fin 4))).symm]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  exact (Equiv.prod_comp e' fun z => c z (m z)).symm

/-! ### The momenta -/

section Momenta

variable (k : Fin 4 → E4)

/-- The value of a combination of the loop momenta. -/
def real : Mom →+ E4 where
  toFun v := ∑ a : Fin 4, v a.castSucc • k a
  map_zero' := by simp
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]

/-- The complex value of a combination of all five momenta. The electron has the mass `1`. -/
noncomputable def momVal (v : Mom) (μ : Fin 4) : ℂ :=
  ∑ a : Fin 4, (v a.castSucc : ℂ) * k a μ + v 4 * restE 1 μ

theorem momVal_real {v : Mom} (h : v 4 = 0) : momVal k v = castE (real k v) := by
  funext μ
  simp [momVal, h, castE, real]

theorem momVal_ext : momVal k ext = restE 1 := by
  funext μ
  simp [momVal, ext, Fin.sum_univ_four]

theorem line_last : ∀ E i, line E i 4 = 0 := by decide

/-- The five momenta as complex vectors. -/
noncomputable def five4 : Fin 5 → Fin 4 → ℂ :=
  Fin.snoc (α := fun _ => Fin 4 → ℂ) (fun i μ => (k i μ : ℂ)) (restE 1)

theorem gramAt_real (a b : Fin 5) : gramAt 0 2 (k, 0) a b = five4 k a ⬝ᵥ five4 k b := by
  have h (a : Fin 5) (μ : Fin 4) : momAt 0 2 (k, 0) a μ.castSucc = five4 k a μ := by
    cases a using Fin.lastCases with
    | last =>
      rw [momAt, five4, Fin.snoc_last, Fin.snoc_last]
      fin_cases μ <;> simp [restE]
    | cast i =>
      simp only [momAt, five4, Fin.snoc_castSucc]
      cases μ using Fin.cases <;> simp
  have h' (a : Fin 5) : momAt 0 2 (k, 0) a (Fin.last 4) = 0 := by
    cases a using Fin.lastCases with
    | last =>
      rw [momAt, Fin.snoc_last]
      rfl
    | cast i =>
      rw [momAt, Fin.snoc_castSucc, Fin.snoc_last]
      split_ifs <;> simp
  rw [gramAt, Fin.sum_univ_castSucc, h', zero_mul, add_zero]
  exact Finset.sum_congr rfl fun μ _ => by rw [h, h]

/-- The scalar products are those of `gramAt`. -/
theorem dot_momVal (v w : Mom) : momVal k v ⬝ᵥ momVal k w = dotOf (gramAt 0 2 (k, 0)) v w := by
  have h (v : Mom) : momVal k v = ∑ a, (v a : ℂ) • five4 k a := by
    funext μ
    have h1 : five4 k (Fin.last 4) = restE 1 := by rw [five4, Fin.snoc_last]
    have h2 (a : Fin 4) : five4 k a.castSucc = fun μ => (k a μ : ℂ) := by
      rw [five4, Fin.snoc_castSucc]
    simp only [momVal, Fin.sum_univ_castSucc (n := 4), h1, h2, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rfl
  simp only [h, dotOf, gramAt_real, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

end Momenta

/-! ### The words as traces of matrices -/

/-- The matrices of the letters for given values of the indices. -/
noncomputable def lettMat (k : Fin 4 → E4) (i : ℕ → Fin 4) : FormalTrace.Letter Mom → Mat :=
  letterMat gammaE (momVal k) i

/-- The denominator of a propagator. -/
noncomputable def lineDen (k : Fin 4 → E4) (M : ℝ) (v : Mom) : ℂ := (sqE (real k v) + M ^ 2 : ℝ)

/-- The momenta of the propagators of a word. -/
def moms (s : List (Factor Mom)) : List Mom :=
  s.filterMap fun | .site _ => none | .prop v => some v

theorem prod_facMat (k : Fin 4 → E4) (M : ℝ) (i : ℕ → Fin 4) (s : List (Factor Mom))
    (hs : ∀ v ∈ moms s, v 4 = 0) :
    (s.map (facMat (fun v => resM M (real k v)) (lettMat k i))).prod =
      ((moms s).map (lineDen k M)).prod⁻¹ • (s.map (factorMat gammaE M (momVal k) i)).prod := by
  induction s with
  | nil => simp [moms]
  | cons z s ih =>
    rcases z with z | v
    · simp only [moms, List.filterMap_cons] at hs ih ⊢
      rw [List.map_cons, List.prod_cons, ih hs, List.map_cons, List.prod_cons, Matrix.mul_smul]
      rfl
    · simp only [moms, List.filterMap_cons, List.mem_cons, forall_eq_or_imp] at hs ih ⊢
      rw [List.map_cons, List.prod_cons, ih hs.2, List.map_cons, List.prod_cons, Matrix.mul_smul,
        List.map_cons, List.prod_cons, mul_inv, mul_comm (lineDen k M v)⁻¹, ← smul_smul,
        ← Matrix.smul_mul (lineDen k M v)⁻¹]
      congr 2
      rw [facMat, resM, lineDen, factorMat, numE, momVal_real k hs.1]
      rfl

/-! ### The contracted indices of the words -/

/-- The number of times that a letter is the index `q`. -/
def isIdx (q : ℕ) (z : FormalTrace.Letter Mom) : ℕ := countF q [Factor.site z]

theorem countF_site (q : ℕ) (z : FormalTrace.Letter Mom) (l : List (Factor Mom)) :
    countF q (.site z :: l) = isIdx q z + countF q l := by
  rw [isIdx, countF, countF, countF, ← List.countP_append]
  rfl

theorem countF_prop (q : ℕ) (v : Mom) (l : List (Factor Mom)) :
    countF q (.prop v :: l) = countF q l := by
  simp [countF]

private theorem countF_subWords (E : Fin 3) (w : Fin 27) {p : Place} (hp : p ∈ places)
    {s : ℤ × List (Factor Mom)} (hs : s ∈ subWords E w p) (q : ℕ) :
    countF q s.2 = ∑ z : Fin 5, isIdx q (wordLetter E w z) + if q = 3 then 2 else 0 := by
  have h1 : ∑ z : Fin 5, isIdx q (wordLetter E w z) = isIdx q (outerLetter E w 0) +
      isIdx q (outerLetter E w 1) + isIdx q (outerLetter E w 2) + isIdx q (p.pair E w).1 +
        isIdx q (p.pair E w).2 := by
    rw [Fin.sum_univ_five]
    obtain ⟨-, -, -, sw⟩ := p
    fin_cases E <;> cases sw <;> simp [outerLetter, Place.pair] <;> ring
  have h2 : isIdx q (.idx 3) = if q = 3 then 1 else 0 := by simp [isIdx, countF, eq_comm]
  have h3 (v : Mom) : isIdx q (.vec v) = 0 := by simp [isIdx, countF]
  have h4 : countF q ([] : List (Factor Mom)) = 0 := rfl
  have hle : p.fst ≤ p.snd := (Finset.mem_filter.1 hp).2
  rw [h1]
  simp only [subWords, Place.inside, Place.seg, Place.around, Place.after] at hs
  generalize p.pair E w = xy at hs ⊢
  obtain ⟨x, y⟩ := xy
  obtain ⟨vert, fst, snd, sw⟩ := p
  simp only at hle hs ⊢
  clear h1 hp
  cases vert <;> fin_cases fst <;> fin_cases snd
  all_goals try exact absurd hle (by decide)
  all_goals
    simp [segment, subInside] at hs
    obtain rfl | rfl := hs
  all_goals
    simp only [countF_site, countF_prop, h2, h3, h4]
    split_ifs <;> ring

private theorem wordNo_mem : ∀ w z, wordNo w z = 1 ∨ wordNo w z = 3 ∨ wordNo w z = 5 ∨
    wordNo w z = 11 ∨ wordNo w z = 12 := by decide +kernel

private theorem count_wordNo : ∀ w, (∑ z, if wordNo w z = 11 then 1 else 0) = 2 ∧ 1 ∈ wordIdx w ∧
    (∑ z, if wordNo w z = 12 then 1 else 0) = if 2 ∈ wordIdx w then 2 else 0 := by
  decide +kernel

private theorem mem_wordIdx {w : Fin 27} {q : ℕ} (h : q ∈ wordIdx w) : q = 1 ∨ q = 2 := by
  unfold wordIdx at h
  split_ifs at h <;> simp at h <;> omega

theorem wordLetter_eq (E : Fin 3) (w : Fin 27) (z : Fin 5) :
    wordLetter E w z = letter E (wordNo w z) := rfl

theorem sum_isIdx (E : Fin 3) (w : Fin 27) (q : ℕ) :
    ∑ z : Fin 5, isIdx q (wordLetter E w z) = if q ∈ wordIdx w then 2 else 0 := by
  have h (z : Fin 5) : isIdx q (wordLetter E w z) =
      if wordNo w z = 10 + q ∧ (q = 1 ∨ q = 2) then 1 else 0 := by
    rw [wordLetter_eq]
    obtain h | h | h | h | h := wordNo_mem w z <;> rw [h] <;>
      simp [letter, isIdx, countF] <;> (try split_ifs) <;> omega
  obtain ⟨h1, h2, h3⟩ := count_wordNo w
  simp only [h]
  by_cases hq : q = 1
  · subst hq
    simpa [h2] using h1
  by_cases hq' : q = 2
  · subst hq'
    simpa using h3
  · rw [ite_eq_right fun h => (mem_wordIdx h).elim hq hq']
    simp [hq, hq']

/-- **The sum over the indices is the formal trace** in four dimensions. -/
theorem sum_trace_subWords (k : Fin 4 → E4) (M : ℝ) (E : Fin 3) (w : Fin 27) {p : Place}
    (hp : p ∈ places) (hm : ∀ s ∈ subWords E w p, ∀ v ∈ moms s.2, v 4 = 0) :
    ∑ i : wordIdx w → Fin 4, ∑ ν, ((subWords E w p).map fun s => (s.1 : ℂ) *
        ((s.2.map (facMat (fun v => resM M (real k v))
          (lettMat k (Function.update (idxExt i) 3 ν)))).prod).trace).sum =
      ((subWords E w p).map fun s => (s.1 : ℂ) * (((moms s.2).map (lineDen k M)).prod⁻¹ *
        wordTrace 4 (dotOf (gramAt 0 2 (k, 0))) (M : ℂ) s.2)).sum := by
  have h3 : 3 ∉ wordIdx w := fun h => by obtain h | h := mem_wordIdx h <;> omega
  rw [← sum_idx_insert h3 fun i => ((subWords E w p).map fun s => (s.1 : ℂ) *
        ((s.2.map (facMat (fun v => resM M (real k v)) (lettMat k i))).prod).trace).sum]
  have hsum (l : List (ℤ × List (Factor Mom)))
      (f : (↥(insert 3 (wordIdx w)) → Fin 4) → ℤ × List (Factor Mom) → ℂ) :
      ∑ i, (l.map (f i)).sum = (l.map fun s => ∑ i, f i s).sum := by
    induction l with
    | nil => simp
    | cons s l ih => simp [Finset.sum_add_distrib, ih]
  rw [hsum]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  rw [← Finset.mul_sum]
  congr 1
  have hQ (q : ℕ) : countF q s.2 = if q ∈ insert 3 (wordIdx w) then 2 else 0 := by
    rw [countF_subWords E w hp hs, sum_isIdx]
    by_cases h : q = 3
    · subst h
      simp [h3]
    · simp [h]
  have h := trace_eq_wordTrace gammaE_add (momVal k) (M : ℂ) hQ
  simp only [← dotProduct.eq_1, dot_momVal] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prod_facMat k M _ s.2 (hm s hs), trace_smul, smul_eq_mul]
  rfl

/-! ### The contraction of a place with the words -/

theorem lettMat_letter (k : Fin 4 → E4) (i : ℕ → Fin 4) (ν : Fin 4) (E : Fin 3) (w : Fin 27)
    (z : Fin 5) : lettMat k (Function.update i 3 ν) (wordLetter E w z) =
      slashE (letterVec (momVal k (photonMom E).1) (momVal k (photonMom E).2) (restE 1) i
        (wordNo w z)) := by
  rw [wordLetter_eq]
  obtain h | h | h | h | h := wordNo_mem w z <;> rw [h] <;>
    simp [letter, letterVec, lettMat, letterMat, slashE, momVal_ext, Pi.single_apply]

/-- The label of the site number `j`. -/
def Place.label (p : Place) (E : Fin 3) (j : Fin 5) : Fin 5 :=
  if p.swap then swapSite (turnSite E (p.site j)) else turnSite E (p.site j)

theorem label_bijective : ∀ E : Fin 3, ∀ p ∈ places, Function.Bijective (p.label E) := by
  decide +kernel

theorem moms_subWords (E : Fin 3) (w : Fin 27) {p : Place} (hp : p ∈ places)
    {s : ℤ × List (Factor Mom)} (hs : s ∈ subWords E w p) :
    ∀ v ∈ moms s.2, v = inner ∨ ∃ i, v = line E i := by
  have hle : p.fst ≤ p.snd := (Finset.mem_filter.1 hp).2
  simp only [subWords, Place.inside, Place.seg, Place.around, Place.after] at hs
  generalize p.pair E w = xy at hs
  obtain ⟨x, y⟩ := xy
  obtain ⟨vert, fst, snd, sw⟩ := p
  simp only at hle hs
  clear hp
  cases vert <;> fin_cases fst <;> fin_cases snd
  all_goals try exact absurd hle (by decide)
  all_goals
    simp [segment, subInside] at hs
    obtain rfl | rfl := hs
  all_goals simp [moms]

theorem last_subWords (E : Fin 3) (w : Fin 27) {p : Place} (hp : p ∈ places) :
    ∀ s ∈ subWords E w p, ∀ v ∈ moms s.2, v 4 = 0 := by
  intro s hs v hv
  obtain rfl | ⟨i, rfl⟩ := moms_subWords E w hp hs v hv
  exacts [rfl, line_last E i]

/-- A place in the units of the loop mass. -/
theorem subPlace_units (r : Mom →+ E4) {M : ℝ} (hM : 0 < M) (m : Fin 5 → Fin 4) (P : Fin 5 → Mom)
    (l : Mom) (q : Labels.Place) :
    subPlace m (fun j => M⁻¹ • r (P j)) (M⁻¹ • r l) q = (M : ℂ) ^ 7 *
      placeSum (fun v => resM M (r v)) (fun v => slashE (castE (r v))) P l
        (fun j => gammaE (m j)) q := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  let r' : Mom →+ E4 := (DistribSMul.toAddMonoidHom E4 M⁻¹).comp r
  have h2 (q : Mom) : slashE (castE (r' q)) = (M : ℂ)⁻¹ • slashE (castE (r q)) := by
    simp [r', slashE, castE, Finset.smul_sum, mul_smul]
  have h3 (q : Mom) : propE (r' q) = (M : ℂ) • resM M (r q) := propE_units hM _
  have h4 := placeSum_map r' propE (fun q => slashE (castE q)) P l (fun j => gammaE (m j)) q
  simp only [h2, h3] at h4
  rw [subPlace_eq, ← placeSum_scale hM', ← h4]
  rfl

/-- Two orders of summation. -/
theorem sum_rearrange {ω τ : Type*} [Fintype ω] [Fintype τ] {ι : ω → Type*}
    [∀ w, Fintype (ι w)] (n : ω → ℂ) (X : ∀ w, ι w → τ → ℂ) (c : ℂ) (F : τ → ℂ) :
    ∑ t, (∑ w, n w * ∑ i, X w i t) * (c * F t) = c * ∑ w, n w * ∑ i, ∑ t, X w i t * F t := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- The components of a tensor as one index. -/
theorem sum_triple (F : (Fin 3 → Fin 4) → Fin 4 → Fin 4 → ℂ) :
    ∑ a, ∑ u, ∑ ρ, F a u ρ = ∑ t : (Fin 3 → Fin 4) × Fin 4 × Fin 4, F t.1 t.2.1 t.2.2 := by
  simp only [Fintype.sum_prod_type]

/-- One word contracted with a place, for fixed values of the indices. -/
private theorem sum_place_word (k : Fin 4 → E4) {M : ℝ} (hM : 0 < M) (E : Fin 3) {p : Place}
    (hp : p ∈ places) (w : Fin 27) (i : ℕ → Fin 4) :
    ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
      (∏ z, letterVec (momVal k (photonMom E).1) (momVal k (photonMom E).2) (restE 1) i
        (wordNo w z) (labIdx a u ρ z)) *
        placeSum (fun v => resM M (real k v)) (fun v => slashE (castE (real k v)))
          (p.mom (line E)) (p.dir (line E)) (fun j => gammaE (labIdx a u ρ (p.label E j))) p.code =
      p.sign * ∑ ν, ((subWords E w p).map fun s => (s.1 : ℂ) *
        ((s.2.map (facMat (fun v => resM M (real k v))
          (lettMat k (Function.update i 3 ν)))).prod).trace).sum := by
  have hs : (p.sign : ℂ) * p.sign = 1 := by
    rw [Place.sign]
    split_ifs <;> simp
  rw [sum_labels (fun z => letterVec (momVal k (photonMom E).1) (momVal k (photonMom E).2)
    (restE 1) i (wordNo w z)) (label_bijective E p hp)
      fun m => placeSum _ _ _ _ (fun j => gammaE (m j)) _]
  refine (placeSum_sum _ _ _ _ _ _).trans ?_
  change placeSum _ _ _ _ (fun j => slashE (letterVec (momVal k (photonMom E).1)
    (momVal k (photonMom E).2) (restE 1) i (wordNo w (p.label E j)))) _ = _
  rw [placeSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [subWords_eq _ (fun v => slashE (castE (real k v))) _ E w
    (fun i => by
      simp only [map_add]
      exact resM_step hM _ _)
    (fun i => by
      simp only [lettMat, letterMat, momVal_real k (line_last E i)]
      rfl) p hp, ← mul_assoc, hs, one_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h7 : lettMat k (Function.update i 3 ν) (.idx 3) = gammaE ν := by simp [lettMat, letterMat]
  have h8 : (fun j => slashE (letterVec (momVal k (photonMom E).1) (momVal k (photonMom E).2)
      (restE 1) i (wordNo w (p.label E j)))) = p.mats (lettMat k (Function.update i 3 ν)) E w := by
    funext j
    rw [← lettMat_letter k i ν E w, Place.mats]
    congr 1
    rw [Place.label, Place.pair]
    generalize p.site j = z
    cases p.swap <;> fin_cases z <;> fin_cases E <;> rfl
  rw [h7, h8]

/-- **A place contracted with the words of the electron line** is the sum of the formal traces. The
loop has the mass `1` on the left and the mass `M` on the right. -/
theorem sum_place_words (k : Fin 4 → E4) {M : ℝ} (hM : 0 < M) (E : Fin 3) {p : Place}
    (hp : p ∈ places) :
    ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
      wordTensor (momVal k (photonMom E).1) (momVal k (photonMom E).2) (restE 1) a u ρ *
        subPlace (fun j => labIdx a u ρ (p.label E j))
          (fun j => M⁻¹ • real k (p.mom (line E) j)) (M⁻¹ • real k (p.dir (line E))) p.code =
      (M : ℂ) ^ 7 * (p.sign * ∑ w, wordNumber (momVal k (photonMom E).1)
        (momVal k (photonMom E).2) (restE 1) w * ((subWords E w p).map fun s => (s.1 : ℂ) *
          (((moms s.2).map (lineDen k M)).prod⁻¹ *
            wordTrace 4 (dotOf (gramAt 0 2 (k, 0))) (M : ℂ) s.2)).sum) := by
  have h4 (a : Fin 3 → Fin 4) (u ρ : Fin 4) : wordTensor (momVal k (photonMom E).1)
      (momVal k (photonMom E).2) (restE 1) a u ρ = ∑ w, wordNumber (momVal k (photonMom E).1)
        (momVal k (photonMom E).2) (restE 1) w * ∑ i : wordIdx w → Fin 4,
          ∏ z, letterVec (momVal k (photonMom E).1) (momVal k (photonMom E).2) (restE 1) (idxExt i)
            (wordNo w z) (labIdx a u ρ z) := by
    simp only [wordTensor, wordsAt, dotProduct_single_one]
    rfl
  simp only [h4, subPlace_units _ hM]
  rw [sum_triple, sum_rearrange _ fun w (i : wordIdx w → Fin 4)
    (t : (Fin 3 → Fin 4) × Fin 4 × Fin 4) => ∏ z, letterVec (momVal k (photonMom E).1)
      (momVal k (photonMom E).2) (restE 1) (idxExt i) (wordNo w z) (labIdx t.1 t.2.1 t.2.2 z)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← sum_trace_subWords k M E w hp (last_subWords E w hp), mul_left_comm,
    Finset.mul_sum _ _ (p.sign : ℂ)]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [← sum_place_word k hM E hp w (idxExt i), sum_triple]

/-! ### The denominators -/

private theorem line_injective : ∀ E, Function.Injective (line E) := by decide

private theorem line_ne_inner : ∀ E i, line E i ≠ inner := by decide

/-- The denominators of a word, collected by the lines. -/
theorem prod_moms (D : Mom → ℂ) (E : Fin 3) (s : List (Factor Mom))
    (hs : ∀ v ∈ moms s, v = inner ∨ ∃ i, v = line E i) : ((moms s).map D).prod =
      D inner ^ propCount (fun v => decide (v = inner)) s *
        ∏ i, D (line E i) ^ propCount (fun v => decide (v = line E i)) s := by
  induction s with
  | nil => simp [moms, propCount]
  | cons z s ih =>
    rcases z with z | v
    · exact ih hs
    · simp only [moms, List.filterMap_cons, List.mem_cons, forall_eq_or_imp] at hs ih ⊢
      rw [List.map_cons, List.prod_cons, ih hs.2]
      simp only [propCount, pow_add, Finset.prod_mul_distrib]
      obtain h | ⟨j, h⟩ := hs.1
      · have h1 : (∏ i, D (line E i) ^ (if decide (v = line E i) = true then 1 else 0)) = 1 :=
          Finset.prod_eq_one fun i _ => by simp [h, (line_ne_inner E i).symm]
        rw [h1]
        simp [h]
        ring
      · have h1 : (∏ i, D (line E i) ^ (if decide (v = line E i) = true then 1 else 0)) = D v := by
          rw [Finset.prod_eq_single j]
          · simp [h]
          · intro i _ hi
            have : line E j ≠ line E i := fun e => hi (line_injective E e).symm
            simp [h, this]
          · simp
        rw [h1]
        simp [h, line_ne_inner]
        ring

/-- The three outer photons and the two electrons. -/
noncomputable def massDen (k : Fin 4 → E4) : ℂ :=
  sqE (k 0) * sqE (k 0 - k 1) * sqE (k 1) * (electronDen 1 (-k 0) * electronDen 1 (-k 1))

/-- The four photons and the two electrons. -/
noncomputable def outerDen (k : Fin 4 → E4) : ℂ := massDen k * sqE (k 2)

theorem gramAt_comm (k : Fin 4 → E4) (a b : Fin 5) :
    gramAt 0 2 (k, 0) a b = gramAt 0 2 (k, 0) b a := by
  rw [gramAt_real, gramAt_real, dotProduct_comm]

theorem sqE_real (k : Fin 4 → E4) {v : Mom} (h : v 4 = 0) :
    (sqE (real k v) : ℂ) = dotOf (gramAt 0 2 (k, 0)) v v := by
  rw [← dot_momVal, momVal_real k h]
  simp [castE, sqE, dotProduct, sq]

theorem lineDen_line (k : Fin 4 → E4) (M : ℝ) (E : Fin 3) (i : Fin 5) : lineDen k M (line E i) =
    valuesAt E M (gramAt 0 2 (k, 0)) (Fin.ofNat 14 (lineNo E i)) := by
  rw [lineDen, Complex.ofReal_add, sqE_real k (line_last E i)]
  have hG := gramAt_comm k
  generalize gramAt 0 2 (k, 0) = G at hG ⊢
  have s1 := hG 1 0
  have s2 := hG 2 0
  have s3 := hG 3 0
  have s5 := hG 2 1
  have s6 := hG 3 1
  have s8 := hG 3 2
  fin_cases E <;> fin_cases i <;>
    simp [dotOf, line, lineNo, valuesAt, Fin.sum_univ_five, s1, s2, s3, s5, s6, s8] <;> ring

theorem lineAt_inner (k : Fin 4 → E4) (E : Fin 3) (M : ℝ) :
    (formX E M).lineAt (gramAt 0 2 (k, 0)) 11 = lineDen k M inner := by
  rw [lineDen, Complex.ofReal_add, sqE_real k rfl]
  rw [show (formX E M).lineAt (gramAt 0 2 (k, 0)) 11 = _ from
    lineAt_form (secX E) (M ^ 2) _ (11 : Fin 15)]
  generalize gramAt 0 2 (k, 0) = G
  fin_cases E <;> simp [secX, outerVars, loopVars, loopVars₀, loopVars₁, numVars, Sec.var,
    Var.mat, Fin.sum_univ_five, dotOf, inner]

theorem massDen_eq (k : Fin 4 → E4) (E : Fin 3) (M : ℝ) :
    let V := valuesAt E M (gramAt 0 2 (k, 0))
    massDen k = V 0 * V 1 * V 2 * (V 4 * V 5) := by
  have h (v : Mom) (hv : v 4 = 0) := sqE_real k hv
  have h0 := h ![1, 0, 0, 0, 0] rfl
  have h1 := h ![1, -1, 0, 0, 0] rfl
  have h2 := h ![0, 1, 0, 0, 0] rfl
  have e (j : Fin 4) : electronDen 1 (-k j) = sqE (k j) + 2 * (five4 k j.castSucc ⬝ᵥ restE 1) := by
    rw [five4, Fin.snoc_castSucc]
    simp [electronDen, sqE, dotProduct, restE, Fin.sum_univ_four]
    ring
  have e2 (j : Fin 4) : five4 k j.castSucc ⬝ᵥ restE 1 = gramAt 0 2 (k, 0) j.castSucc 4 := by
    rw [gramAt_real]
    congr 1
  have e3 : gramAt 0 2 (k, 0) 4 4 = -1 := by
    have h5 : five4 k 4 = restE 1 := Fin.snoc_last (α := fun _ => Fin 4 → ℂ) _ _
    rw [gramAt_real, h5]
    simp [restE, dotProduct, Fin.sum_univ_four]
  have hG := gramAt_comm k 1 0
  have e4 := e2 0
  have e5 := e2 1
  rw [massDen, e 0, e 1, e4, e5]
  simp [real, Fin.sum_univ_four, dotOf, Fin.sum_univ_five, hG, ← sub_eq_add_neg] at h0 h1 h2
  rw [h0, h1, h2]
  generalize gramAt 0 2 (k, 0) = G at e3
  fin_cases E <;> simp [valuesAt, e3] <;> ring_nf <;> simp

theorem outerDen_eq (k : Fin 4 → E4) (E : Fin 3) (M : ℝ) :
    let V := valuesAt E M (gramAt 0 2 (k, 0))
    outerDen k = V 0 * V 1 * V 2 * V 3 * (V 4 * V 5) := by
  have h3 := sqE_real k (v := ![0, 0, 1, 0, 0]) rfl
  simp [real, Fin.sum_univ_four, dotOf, Fin.sum_univ_five] at h3
  have h4 : valuesAt E M (gramAt 0 2 (k, 0)) 3 = gramAt 0 2 (k, 0) 2 2 := by
    fin_cases E <;> simp [valuesAt]
  simp only [outerDen, massDen_eq k E M, h3, h4]
  ring

private theorem prod_powers (V : Fin 14 → ℂ) (E : Fin 3) (s : List (Factor Mom)) :
    ∏ h, V h ^ powersX E s (Fin.succAbove 11 h) = V 0 * V 1 * V 2 * V 3 * (V 4 * V 5) *
      ∏ i, V (Fin.ofNat 14 (lineNo E i)) ^ propCount (fun v => decide (v = line E i)) s := by
  have e (h : Fin 14) : powersX E s (Fin.succAbove 11 h) = ![1, 1, 1, 1, 1, 1, loopPower E s 6,
      loopPower E s 7, loopPower E s 8, loopPower E s 9, loopPower E s 10, loopPower E s 12,
        loopPower E s 13, loopPower E s 14] h := by
    fin_cases h <;> rfl
  have e2 (f : Fin 14 → ℂ) : ∏ h, f h = f 0 * f 1 * f 2 * f 3 * (f 4 * f 5) *
      (f 6 * f 7 * f 8 * f 9 * f 10 * (f 11 * f 12 * f 13)) := by
    simp only [Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul]
    simp only [mul_assoc]
    rfl
  simp only [e, e2, Matrix.cons_val, Fin.prod_univ_five, loopPower, Fin.sum_univ_five]
  fin_cases E <;> simp [lineNo] <;> ring_nf <;> simp

/-- **The denominator of `wordFrac`** for a product of the subtracted loop. -/
theorem prod_lineAt (E : Fin 3) (M : ℝ) (k : Fin 4 → E4) (s : List (Factor Mom))
    (hs : ∀ v ∈ moms s, v = inner ∨ ∃ i, v = line E i) :
    ∏ h, (formX E M).lineAt (gramAt 0 2 (k, 0)) h ^ powersX E s h =
      outerDen k * ((moms s).map (lineDen k M)).prod := by
  have h4 (h : Fin 14) : (formX E M).lineAt (gramAt 0 2 (k, 0)) (Fin.succAbove 11 h) =
      valuesAt E M (gramAt 0 2 (k, 0)) h := lineAt_skip E M (gramAt_comm k) h
  rw [prod_moms _ E s hs, Fin.prod_univ_succAbove _ 11, lineAt_inner, outerDen_eq k E M]
  simp only [h4, lineDen_line, prod_powers]
  exact mul_left_comm _ _ _

/-! ### The integrand of one arrangement -/

/-- The products of the subtracted loop for the arrangement `E`. -/
noncomputable def armSum (E : Fin 3) (M : ℝ) (G : Fin 5 → Fin 5 → ℂ) : ℂ :=
  ∑ w : Fin 27, ∑ p ∈ places, ((subWords E w p).map fun s =>
    (s.1 : ℂ) * wordFrac E w 4 M (powersX E s.2) G s.2).sum

/-- The words with a mass insertion. -/
noncomputable def massArm (M : ℝ) (G : Fin 5 → Fin 5 → ℂ) : ℂ :=
  ∑ w : Fin 27, ∑ p ∈ massPlaces,
    p.sign * wordFrac 0 w 4 M (powersMassX (massWord w p)) G (massWord w p)

theorem wordCoef_eq (k : Fin 4 → E4) (E : Fin 3) (w : Fin 27) :
    wordCoef E w (gramAt 0 2 (k, 0)) =
      wordNumber (momVal k (photonMom E).1) (momVal k (photonMom E).2) (restE 1) w := by
  simp only [wordCoef, wordNumber, ← momVal_ext k, dot_momVal]

/-- **The products of one arrangement** as places contracted with the electron line. -/
theorem armSum_eq (k : Fin 4 → E4) {M : ℝ} (hM : 0 < M) (E : Fin 3) :
    armSum E M (gramAt 0 2 (k, 0)) = ((M : ℂ) ^ 7 * outerDen k)⁻¹ * ∑ p ∈ places, p.sign *
      ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
        wordTensor (momVal k (photonMom E).1) (momVal k (photonMom E).2) (restE 1) a u ρ *
          subPlace (fun j => labIdx a u ρ (p.label E j))
            (fun j => M⁻¹ • real k (p.mom (line E) j)) (M⁻¹ • real k (p.dir (line E))) p.code := by
  have hM' : (M : ℂ) ^ 7 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  rw [armSum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hs : (p.sign : ℂ) * p.sign = 1 := by
    rw [Place.sign]
    split_ifs <;> simp
  rw [sum_place_words k hM E hp, mul_left_comm (p.sign : ℂ), ← mul_assoc (p.sign : ℂ), hs, one_mul,
    mul_inv, mul_comm _ (outerDen k)⁻¹, mul_assoc, inv_mul_cancel_left₀ hM', Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  rw [wordFrac, prod_lineAt E M k s.2 (moms_subWords E w hp hs), numer, wordCoef_eq, div_eq_mul_inv,
    mul_inv]
  push_cast
  ring

end QED.FourLoop.LoopB.Link

end
