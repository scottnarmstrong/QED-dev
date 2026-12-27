/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkTerms
public import QED.FourLoop.LoopC.PathCerts

/-!
# Group IV(c): the products converge on the path

* `patOf`: the powers of a product; `patOf_mem`: they are the sum of those of a closed loop and of
  an open line of the lists of `PathCerts`;
* `path_bound`: the bound of a product by an integrable function of the four momenta, for
  `0 < d - 4 ≤ 1 / 12`;
* `path_integrable_at`, `pathConv`: **each product converges on the path with the real parts
  of the lines**.
-/

@[expose] public section

open MeasureTheory Filter Topology QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

open QED.FourLoop.LoopB
open QED.FourLoop.LoopB.Link (len len_nonneg len_sq ae_comb_ne_zero ae_halfSpace)
open QED.FourLoop.SetThree.Num (toFour toFour_dims)

namespace Path

/-! ### The powers of the products -/

/-- The powers of the lines `l` and of the factors of the word `w`. -/
def powersOf (l : List ℕ) (w : List (Factor Mom)) : Pat :=
  ⟨fun h => l.count h.val, fun i => (w.map cls).count (.hom i), fun i => (w.map cls).count (.inh i)⟩

/-- The powers of a product. -/
def patOf (τ : List (Factor Mom) × Term) : Pat := powersOf τ.2.den (τ.1 ++ τ.2.word)

theorem powersOf_append (l l' : List ℕ) (w w' : List (Factor Mom)) :
    powersOf (l ++ l') (w ++ w') = (powersOf l w).add (powersOf l' w') := by
  simp only [powersOf, Pat.add, List.count_append, List.map_append]

/-- The open lines of the products. -/
def openLines : List Term := lineTerms rU ++ [treeTerm [12, 12, 12]] ++ insTerms [12, 12, 12]

/-- The powers are the same. -/
def Pat.Same (P Q : Pat) : Prop :=
  (∀ i, P.n i = Q.n i) ∧ (∀ i, P.h i = Q.h i) ∧ ∀ i, P.g i = Q.g i

instance (P Q : Pat) : Decidable (P.Same Q) := by unfold Pat.Same; infer_instance

theorem Pat.Same.eq {P Q : Pat} (h : P.Same Q) : P = Q := by
  obtain ⟨n, a, g⟩ := P
  obtain ⟨n', a', g'⟩ := Q
  obtain rfl : n = n' := funext h.1
  obtain rfl : a = a' := funext h.2.1
  obtain rfl : g = g' := funext h.2.2
  rfl

theorem loop_pat : ∀ a ∈ loops lU, ∃ i,
    (powersOf ([0, 1, 2] ++ a.den) a.word).Same (loopPats i) := by decide +kernel

theorem line_pat : ∀ b ∈ openLines, ∀ e ∈ ends, ∃ i,
    (powersOf b.den (b.word ++ e.word)).Same (linePats i) := by decide +kernel

/-- The indices of a word are below `6`. -/
def low6 : Factor Mom → Bool
  | .site (.idx q) => q < 6
  | _ => true

theorem countF_eq_zero {q : ℕ} (hq : 6 ≤ q) {w : List (Factor Mom)} (h : ∀ f ∈ w, low6 f = true) :
    countF q w = 0 := by
  refine List.countP_eq_zero.2 fun f hf => ?_
  have h1 := h f hf
  rcases f with (v | r) | v
  · simp
  · simp only [low6, decide_eq_true_eq] at h1
    simp only [decide_eq_true_eq]
    omega
  · simp

theorem loop_word : ∀ a ∈ loops lU, ∀ f ∈ a.word, Fits f ∧ low6 f = true := by decide +kernel

theorem line_word : ∀ b ∈ openLines, ∀ e ∈ ends, ∀ f ∈ b.word ++ e.word,
    Fits f ∧ low6 f = true := by decide +kernel

theorem index_count : ∀ a ∈ loops lU, ∀ b ∈ openLines, ∀ e ∈ ends, ∀ q < 6,
    countF q a.word ≤ 1 ∧ (countF q a.word + countF q (b.word ++ e.word) = 0 ∨
      countF q a.word + countF q (b.word ++ e.word) = 2) := by decide +kernel

/-- The words and lines of a product. -/
theorem mem_terms {τ : List (Factor Mom) × Term} (h : τ ∈ subTerms ++ treeTerms ++ slashTerms) :
    ∃ a ∈ loops lU, ∃ b ∈ openLines, ∃ e ∈ ends, τ.1 = a.word ∧ τ.2.word = b.word ++ e.word ∧
      τ.2.den = ([0, 1, 2] ++ a.den) ++ b.den := by
  have key {L : List Term} (hL : ∀ b ∈ L, b ∈ openLines) (hτ : τ ∈ full lU L) :
      ∃ a ∈ loops lU, ∃ b ∈ openLines, ∃ e ∈ ends, τ.1 = a.word ∧ τ.2.word = b.word ++ e.word ∧
        τ.2.den = ([0, 1, 2] ++ a.den) ++ b.den := by
    simp only [full, List.mem_flatMap, List.mem_map] at hτ
    obtain ⟨a, ha, b, hb, e, he, rfl⟩ := hτ
    exact ⟨a, ha, b, hL b hb, e, he, rfl, rfl, rfl⟩
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · exact key (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)) h
    · exact key (fun b hb => List.mem_append_left _ (List.mem_append_right _ hb)) h
  · exact key (fun b hb => List.mem_append_right _ hb) h

variable {τ : List (Factor Mom) × Term}

/-- **The powers of a product** are those of the lists. -/
theorem patOf_mem (h : τ ∈ subTerms ++ treeTerms ++ slashTerms) :
    ∃ a b, patOf τ = (loopPats b).add (linePats a) := by
  obtain ⟨a, ha, b, hb, e, he, h1, h2, h3⟩ := mem_terms h
  obtain ⟨i, hi⟩ := loop_pat a ha
  obtain ⟨j, hj⟩ := line_pat b hb e he
  exact ⟨j, i, by rw [patOf, h1, h2, h3, powersOf_append, hi.eq, hj.eq]⟩

theorem fine_of_mem (h : τ ∈ subTerms ++ treeTerms ++ slashTerms) : Fine τ := by
  obtain ⟨a, ha, b, hb, e, he, h1, h2, -⟩ := mem_terms h
  rw [Fine, h1, h2]
  refine ⟨fun f hf => ?_, fun q => ?_⟩
  · rcases List.mem_append.1 hf with hf | hf
    · exact (loop_word a ha f hf).1
    · exact (line_word b hb e he f hf).1
  · rcases lt_or_ge q 6 with hq | hq
    · exact index_count a ha b hb e he q hq
    · rw [countF_eq_zero hq fun f hf => (loop_word a ha f hf).2,
        countF_eq_zero hq fun f hf => (line_word b hb e he f hf).2]
      exact ⟨Nat.zero_le _, .inl rfl⟩

/-! ### Almost all points are good -/

/-- The spatial part of a combination of the momenta vanishes only on a set of measure zero. -/
theorem ae_spat_pos {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    ∀ᵐ k : Fin 4 → Fin 4 → ℝ, 0 < len fun b => (∑ i, v i • k i) b.succ := by
  let f : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun k => ∑ i, v i * k i 1
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have hf : LinearMap.ker f ≠ ⊤ := fun h => by
    have h1 : f (Pi.single j (Pi.single 1 1)) = 0 := LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
    have h2 : f (Pi.single j (Pi.single 1 1)) = v j := by
      change ∑ i, v i * (Pi.single j (Pi.single 1 1) : Fin 4 → Fin 4 → ℝ) i 1 = v j
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp
    exact hj (h2.symm.trans h1)
  have h0 := Measure.addHaar_submodule volume (LinearMap.ker f) hf
  refine measure_mono_null (fun k hk => ?_) h0
  have hk' : len (fun b => (∑ i, v i • k i) b.succ) = 0 :=
    le_antisymm (not_lt.1 hk) (len_nonneg _)
  have h1 : ∑ b : Fin 3, (∑ i, v i • k i) b.succ ^ 2 = 0 := by rw [← len_sq, hk']; norm_num
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).1 h1 0 (Finset.mem_univ _)
  have h3 : (∑ i, v i • k i) 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
  simpa [f, Finset.sum_apply] using h3

theorem ae_good : ∀ᵐ x ∂halfSpace, Good x := by
  have key : ∀ i : Fin 9, ∃ j, formVec i j ≠ 0 := by decide
  have hv (i : Fin 9) : (fun j => (formVec i j : ℝ)) ≠ 0 := fun h0 => by
    obtain ⟨j, hj⟩ := key i
    exact hj (Int.cast_eq_zero.1 (congrFun h0 j))
  filter_upwards [ae_halfSpace ((ae_all_iff.2 fun i => ae_comb_ne_zero (hv i)).and
    (ae_all_iff.2 fun i => ae_spat_pos (hv i)))] with x hx
  exact ⟨hx.2, hx.1.1, hx.1.2⟩

/-! ### The determinant -/

theorem abs_le_len (q : Fin 3 → ℝ) (b : Fin 3) : |q b| ≤ len q :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun b => q b ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ b))

/-- The determinant of the spatial parts is at most a multiple of the product of the lengths. -/
theorem abs_det_le (x : Point) : |spatialDet 2 x.1| ≤ 6 * (spat 0 x * spat 2 x * spat 3 x) := by
  have e0 : spat 0 x = len (spatial x.1 0) := by unfold spat; rw [formMom_eq]; rfl
  have e2 : spat 2 x = len (spatial x.1 1) := by unfold spat; rw [formMom_eq]; rfl
  have e3 : spat 3 x = len (spatial x.1 3) := by unfold spat; rw [formMom_eq]; rfl
  have h (a b c : Fin 3) : |spatial x.1 0 a * spatial x.1 1 b * spatial x.1 3 c| ≤
      spat 0 x * spat 2 x * spat 3 x := by
    rw [abs_mul, abs_mul, e0, e2, e3]
    have := abs_le_len (spatial x.1 0) a
    have := abs_le_len (spatial x.1 1) b
    have := abs_le_len (spatial x.1 3) c
    have := len_nonneg (spatial x.1 0)
    have := len_nonneg (spatial x.1 1)
    gcongr
  have e : spatialDet 2 x.1 =
      spatial x.1 0 0 * spatial x.1 1 1 * spatial x.1 3 2 -
      spatial x.1 0 0 * spatial x.1 1 2 * spatial x.1 3 1 -
      spatial x.1 0 1 * spatial x.1 1 0 * spatial x.1 3 2 +
      spatial x.1 0 1 * spatial x.1 1 2 * spatial x.1 3 0 +
      spatial x.1 0 2 * spatial x.1 1 0 * spatial x.1 3 1 -
      spatial x.1 0 2 * spatial x.1 1 1 * spatial x.1 3 0 := by
    rw [spatialDet, Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    rw [s0, s1, s2]
  have h1 := abs_le.1 (h 0 1 2)
  have h2 := abs_le.1 (h 0 2 1)
  have h3 := abs_le.1 (h 1 0 2)
  have h4 := abs_le.1 (h 1 2 0)
  have h5 := abs_le.1 (h 2 0 1)
  have h6 := abs_le.1 (h 2 1 0)
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-! ### The bound -/

/-- A product with the real parts of the lines on the path. -/
noncomputable def pathQuot (d M : ℝ) (τ : List (Factor Mom) × Term) (x : Point) : ℝ :=
  ‖numer (d : ℂ) (M : ℂ) (gramAt pathC 2 x) τ‖ /
    ∏ h : Fin 15, ((formU M).lineAt (gramAt pathC 2 x) h).re ^ powers τ h

theorem pathQuot_eq (d M : ℝ) (h : τ ∈ subTerms ++ treeTerms ++ slashTerms) (x : Point) :
    pathQuot d M τ x = ‖numer (d : ℂ) (M : ℂ) (gramAt pathC 2 x) τ‖ *
      ∏ h, (reLine M h x)⁻¹ ^ (patOf τ).n h := by
  have h1 : ∏ h : Fin 15, ((formU M).lineAt (gramAt pathC 2 x) h).re ^ powers τ h =
      ∏ h : Fin 13, reLine M h x ^ (patOf τ).n h := by
    refine (Fin.prod_univ_add (M := ℝ) (a := 13) (b := 2) _).trans ?_
    have h2 (i : Fin 2) : ((formU M).lineAt (gramAt pathC 2 x) (Fin.natAdd 13 i)).re ^
        powers τ (Fin.natAdd 13 i) = 1 := by
      rw [powers_off h, pow_zero]
      rintro ⟨j, hj⟩
      have h3 : j.val = 13 + i.val := congrArg Fin.val hj
      omega
    rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_const_one, mul_one]
    rfl
  rw [pathQuot, h1, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  simp only [inv_pow]

theorem inv_nonneg_of_good {M : ℝ} (hM : 1 / 2 < M) {x : Point} (hx : Good x) (n : Fin 13 → ℕ) :
    0 ≤ ∏ h, (reLine M h x)⁻¹ ^ n h := by
  refine Finset.prod_nonneg fun h _ => pow_nonneg (inv_nonneg.2 (le_of_lt ?_)) _
  refine re_pos hM h x ?_
  have h2 : ∀ h : Fin 13, ∃ i : Fin 9, ∀ j : Fin 4, coefC h j.castSucc = formVec i j := by decide
  obtain ⟨i, hi⟩ := h2 h
  have h3 : momOf (coefC h) x.1 = formMom i x.1 := by simp only [momOf, formMom, hi]
  rw [h3]
  exact hx.ne i

/-- **The bound of a product on the path**: times the power of the determinant it is at most an
integrable function of the four momenta times a power of `1 + t`. -/
theorem path_bound {d M : ℝ} (hM : 1 / 2 < M) (hd : 4 < d) (hd' : d ≤ 4 + 1 / 12)
    (h : τ ∈ subTerms ++ treeTerms ++ slashTerms) : ∃ H : (Fin 4 → Fin 4 → ℝ) → ℝ,
      Integrable H ∧ Measurable H ∧ (∀ k, 0 ≤ H k) ∧ ∀ x, Good x →
        pathQuot d M τ x * |spatialDet 2 x.1| ^ (d - 4) ≤
          H x.1 * (1 + x.2) ^ (-(2 * (d - 4))) := by
  set ε := d - 4 with hε
  have h0 : 0 < ε := by linarith
  have h1 : ε ≤ 1 / 12 := by linarith
  obtain ⟨a, b, hP⟩ := patOf_mem h
  choose o₄ o₅ l X Y hA hC hO using exists_cert a b
  rw [← hP] at hA hO
  let W (r : Fin 6 → Bool) (k : Fin 4 → Fin 4 → ℝ) : ℝ :=
    ∏ i, (wts (patOf τ) r (o₄ r) (o₅ r) i).fac ε (formMom i k)
  have hWi (r) : Integrable (W r) := integrable_cert (hC r) (hO r) h0 h1
  have hW0 (r k) : 0 ≤ W r k := Finset.prod_nonneg fun i _ => Wt.fac_nonneg _ _ _
  have hfm (i : Fin 9) : Measurable (formMom i) := by
    unfold formMom
    fun_prop
  have hWm (r) : Measurable (W r) := Finset.measurable_fun_prod _ fun i _ =>
    (Wt.measurable_fac ε _).comp (hfm i)
  choose C hC0 hC1 using fun r => dom_reg hM (hA r) h0.le h1
  obtain ⟨D, hD0, hD1⟩ := dom_numer d M (fine_of_mem h)
  refine ⟨fun k => D * 6 ^ ε * ∑ r, C r * W r k, ?_, ?_, fun k => ?_, fun x hx => ?_⟩
  · exact (integrable_finsetSum _ fun r _ => (hWi r).const_mul _).const_mul _
  · exact (Finset.measurable_fun_sum _ fun r _ => (hWm r).const_mul _).const_mul _
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => mul_nonneg (hC0 r) (hW0 r k))
  let r : Fin 6 → Bool := fun i => decide (mom (i.castLE (by norm_num)) x < 1)
  have hr : x ∈ reg r := ⟨hx, fun i => by simp [r]⟩
  obtain ⟨n0, n1, n2⟩ := hD1 x hx
  obtain ⟨t0, t1, t2⟩ := hC1 r x hr
  have s0 : 0 < spat 0 x := hx.len 0
  have s2 : 0 < spat 2 x := hx.len 2
  have s3 : 0 < spat 3 x := hx.len 3
  have hdet : |spatialDet 2 x.1| ^ ε ≤ 6 ^ ε * (spat 0 x * spat 2 x * spat 3 x) ^ ε := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_det_le x) h0.le
  have hR : 0 ≤ ∏ h, (reLine M h x)⁻¹ ^ (patOf τ).n h := inv_nonneg_of_good hM hx _
  have ht : 0 < 1 + x.2 := by linarith [hx.t]
  rw [pathQuot_eq d M h]
  set R := ∏ h, (reLine M h x)⁻¹ ^ (patOf τ).n h
  set N := ‖numer (d : ℂ) (M : ℂ) (gramAt pathC 2 x) τ‖
  have hT : total M ε (patOf τ) x = R * ((∏ i : Fin 4, mom (i.castLE (by norm_num)) x ^
      ((τ.1 ++ τ.2.word).map cls).count (.hom i)) *
        ∏ i : Fin 9, big i x ^ ((τ.1 ++ τ.2.word).map cls).count (.inh i)) *
          (spat 0 x * spat 2 x * spat 3 x) ^ ε := rfl
  have hsum : C r * W r x.1 ≤ ∑ r, C r * W r x.1 := Finset.single_le_sum
    (f := fun r => C r * W r x.1) (fun r _ => mul_nonneg (hC0 r) (hW0 r _)) (Finset.mem_univ r)
  calc N * R * |spatialDet 2 x.1| ^ ε
      ≤ D * _ * R * (6 ^ ε * (spat 0 x * spat 2 x * spat 3 x) ^ ε) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right n2 hR) hdet (by positivity) ?_
        exact mul_nonneg (mul_nonneg hD0 n1) hR
    _ = D * 6 ^ ε * total M ε (patOf τ) x := by rw [hT]; ring
    _ ≤ D * 6 ^ ε * (C r * (W r x.1 * (1 + x.2) ^ (-(2 * ε)))) :=
        mul_le_mul_of_nonneg_left t2 (by positivity)
    _ = D * 6 ^ ε * (C r * W r x.1) * (1 + x.2) ^ (-(2 * ε)) := by ring
    _ ≤ D * 6 ^ ε * (∑ r, C r * W r x.1) * (1 + x.2) ^ (-(2 * ε)) := by gcongr

/-! ### The theorem -/

theorem measurable_pathQuot (d M : ℝ) (τ : List (Factor Mom) × Term) :
    Measurable (pathQuot d M τ) :=
  (measurable_numer d M τ).norm.div (Finset.measurable_fun_prod _ fun h _ =>
    (Complex.measurable_re.comp
      (measurable_lineAt (formU M) 2 (measurable_pathShiftOn _) h)).pow_const _)

/-- **Each product converges on the path in each dimension** `4 < d ≤ 4 + 1 / 12`. -/
theorem path_integrable_at {d M : ℝ} (hM : 1 / 2 < M) (hd : 4 < d) (hd' : d ≤ 4 + 1 / 12)
    (h : τ ∈ subTerms ++ treeTerms ++ slashTerms) :
    Integrable (pathQuot d M τ) (dimMeasure d 2) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := path_bound hM hd hd' h
  have hdm : Measurable fun k => |spatialDet 2 k| ^ (d - 4) :=
    (measurable_norm.comp (continuous_spatialDet 2).measurable).pow_const _
  have key : Integrable (fun x => (pathQuot d M τ x : ℂ)) (dimMeasure d 2) := by
    refine integrable_dimMeasure_of_le hd (δ := 2 * (d - 4)) (by linarith) 2
      (G := fun k => H k / |spatialDet 2 k| ^ (d - 4))
      (Complex.measurable_ofReal.comp (measurable_pathQuot d M τ)).aestronglyMeasurable ?_ ?_
    · refine h1.mono' ((h2.div hdm).mul hdm).aestronglyMeasurable (.of_forall fun k => ?_)
      have h5 : 0 ≤ |spatialDet 2 k| ^ (d - 4) := by positivity
      change ‖H k / |spatialDet 2 k| ^ (d - 4) * |spatialDet 2 k| ^ (d - 4)‖ ≤ H k
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (h3 k) h5) h5)]
      rcases h5.eq_or_lt with h6 | h6
      · rw [← h6, mul_zero]
        exact h3 k
      · rw [div_mul_cancel₀ _ h6.ne']
    · filter_upwards [ae_good, ae_halfSpace (ae_spatialDet_ne_zero 2)] with x hx hx'
      have h5 : 0 < |spatialDet 2 x.1| ^ (d - 4) := Real.rpow_pos_of_pos (abs_pos.2 hx'.1) _
      have h6 : 0 ≤ pathQuot d M τ x := by
        rw [pathQuot_eq d M h]
        exact mul_nonneg (norm_nonneg _) (inv_nonneg_of_good hM hx _)
      rw [Complex.norm_real, Real.norm_of_nonneg h6, div_mul_eq_mul_div, le_div_iff₀ h5]
      exact h4 x hx
  exact key.re

end Path

/-- **Each product converges on the path** with the real parts of the lines, for dimensions above
four and near four and loop masses near `M`. -/
theorem pathConv {M : ℝ} (hM : 1 / 2 < M) {τ : List (Factor Mom) × Term} (h : IsTerm τ) :
    PathConv M τ := by
  have h1 : ∀ᶠ d : ℝ in toFour, d ≤ 4 + 1 / 12 :=
    nhdsWithin_le_nhds (eventually_le_nhds (by norm_num))
  filter_upwards [(toFour_dims.and h1).prod_mk (eventually_gt_nhds hM)] with z hz
  exact Path.path_integrable_at hz.2 hz.1.1.1 hz.1.2 h

end QED.FourLoop.LoopC

end
