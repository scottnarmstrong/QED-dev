/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetCertRows
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Relations between the numerators of a face

Let `n` be a nonnegative label supported on the face. The value at `n - e_b` is
`-W(∂_b P)`, and the value at `n` is `-W(Lp P - Σ_a x_a ∂_a P)`, with one functional
`W = JetFamily.numSum n d` on polynomials: a combination of the values of the face family in
dimension `d + 2` (`JetFamily.jetVal_eq_numSum`). `W` depends on the monomials off the face not at
all, and on those of the face only up to the relabellings of the face polynomial.

So a change of the loop momenta that maps the lines of the face to themselves gives a relation
between the numerators, and the relation is a finite check (`numRelOk`): an identity between the
first derivatives of `P` on the face, modulo relabellings (`JetFamily.certVal_numRel`).
-/

@[expose] public section

open Complex Filter Topology Set MvPolynomial QED.DimReg QED.DimReg.Sector QED.Algebra.IBPCert
open QED.DimReg.ThreeLoop
open QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe halfPlane zero_mem_halfPlane poch Irr analyticAt_poch
  inv_Gamma_eq_poch eventuallyEq_nhdsNE_of_atRe mul_inv_Gamma_add_one)

namespace QED.DimReg.F3cJet

variable {N K : ℕ}

/-! ### The terms of a relation -/

/-- The label of a term: `n` for `none`, `n - e_b` for `some b`. -/
def numLab (K : ℕ) (n : List ℤ) (t : Option (Fin K)) : List ℤ :=
  (List.range K).map fun i => n.getD i 0 - t.elim 0 fun b => if i = b then 1 else 0

/-- The polynomial of a term: `Lp P - Σ_a x_a ∂_a P` for `none`, `∂_b P` for `some b`. -/
def numPoly (K L : ℕ) (P : ZPoly) : Option (Fin K) → ZPoly
  | none => jetEuler K L P
  | some b => (ZPoly.diff b P).filter fun t => t.2 != 0

/-- The sign of a term in the Minkowski sign of the certificates. -/
def numSgn : Option (Fin K) → ℤ
  | none => -1
  | some _ => 1

/-- The monomial does not contain the variables off the face `g`. -/
def numOn (K : ℕ) (g : List ℕ) (t : List ℕ × ℤ) : Bool :=
  (List.range K).all fun b => g.contains b || t.1.getD b 0 == 0

/-- The label of the face family at a monomial. -/
def numFace (g : List ℕ) (n : List ℤ) (t : List ℕ × ℤ) : List ℤ :=
  g.map fun i => n.getD i 0 + (t.1.getD i 0 : ℤ)

/-- The relabelling of a label, where the list `σ` has one. -/
def numCanon (σ : List (List ℤ × List ℕ)) (l : List ℤ) : List ℤ :=
  match σ.find? fun e => e.1 == l with
  | some e => permLabel e.2 l
  | none => l

/-- A monomial as a term of a linear combination: the label is the degree and the relabelled label
of the face family. -/
def numTerm (K : ℕ) (g : List ℕ) (n : List ℤ) (σ : List (List ℤ × List ℕ)) (t : List ℕ × ℤ) :
    List ℤ × Poly :=
  ((((List.range K).map fun b => t.1.getD b 0).sum : ℕ) :: numCanon σ (numFace g n t),
    [t.2 * (((g.map fun i => pochN (n.getD i 0).toNat (t.1.getD i 0)).prod : ℕ) : ℤ)])

/-- The polynomial of a relation with the coefficients and terms `T`. -/
def numRelPoly (K L : ℕ) (P : ZPoly) (T : List (ℤ × Option (Fin K))) : ZPoly :=
  T.flatMap fun t => ZPoly.smul (numSgn t.2 * t.1) (numPoly K L P t.2)

/-- **The check of a relation** `Σ_t c_t I(lab t) = 0` at the label `n`: `n` is nonnegative and
vanishes off the face `g`, the polynomials have degree less than `L`, the relabellings `σ` are
symmetries of the face polynomial `G`, and the polynomial of the relation vanishes on the face
modulo these relabellings. -/
def numRelOk (N K L : ℕ) (g : List ℕ) (P : ZPoly) (G : NPoly) (n : List ℤ)
    (σ : List (List ℤ × List ℕ)) (B : List (ℕ × List ℤ)) (T : List (ℤ × Option (Fin K))) : Bool :=
  decide (∀ b : Fin K, 0 ≤ n.getD b 0 ∧ (g.contains (b : ℕ) = true ∨ n.getD b 0 = 0)) &&
  (T.all fun t => (numPoly K L P t.2).all fun u =>
    decide (∑ b : Fin K, u.1.getD b 0 + 1 ≤ L)) &&
  (σ.all fun e => faceRelabelOk N G G e.2 e.1 B) &&
  (LinComb.ofTerms (((numRelPoly K L P T).filter (numOn K g)).map (numTerm K g n σ))).isEmpty

/-- The polynomial `Lp P - Σ_a x_a ∂_a P` or `∂_b P`. -/
theorem jetPoly_numPoly (L : ℕ) (P : ZPoly) (t : Option (Fin K)) :
    jetPoly K (numPoly K L P t) = t.elim
      (C (L : ℂ) * jetPoly K P - ∑ b, X b * pderiv b (jetPoly K P))
      fun b => pderiv b (jetPoly K P) := by
  have h (b : Fin K) : pderiv b (jetPoly K P) = map ofRealHom (pderiv b (jetPolyR K P)) := by
    rw [jetPoly, pderiv_map]
  rcases t with _ | b
  · have h1 : jetPolyR K (jetEuler K L P) =
        C (L : ℝ) * jetPolyR K P - ∑ b, X b * pderiv b (jetPolyR K P) :=
      MvPolynomial.funext fun y => by
        simp only [jetPolyR_eval, jetEuler_eval, map_sub, map_mul, map_sum, eval_C, eval_X,
          eval_pderiv_toMv]
    simp only [numPoly, Option.elim_none, h]
    rw [jetPoly, h1]
    simp [jetPoly]
  · rw [Option.elim_some, h, numPoly, jetPoly]
    congr 1
    exact MvPolynomial.funext fun y => by
      rw [jetPolyR_eval, zpoly_eval_filter, eval_pderiv_toMv]

theorem jetDeg_jetPoly {L : ℕ} {R : ZPoly} (h : ∀ u ∈ R, ∑ b : Fin K, u.1.getD b 0 + 1 ≤ L) :
    JetDeg L 1 (jetC (jetPoly K R) * jetS) := by
  classical
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hα)
  rw [jetS, support_X, Finset.mem_singleton] at hγ
  subst hγ
  rw [jetC, support_rename_of_injective (Option.some_injective _), Finset.mem_image] at hβ
  obtain ⟨u, hu, rfl⟩ := hβ
  have hR : R ≠ [] := by
    rintro rfl
    simp [jetPoly, jetPolyR] at hu
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil R hR
  have h1 := jetPoly_deg R (L - 1) (fun t ht => by have := h t ht; omega) u hu
  have h2 := h v hv
  have hn : (Finsupp.mapDomain some u : Option (Fin K) →₀ ℕ) none = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, reduceCtorEq, ite_false, add_zero,
    hn, Finsupp.mapDomain_apply_of_injective (Option.some_injective _)]
  omega

namespace JetFamily

open LineFamily (natZ)

variable (A : JetFamily N K)

/-! ### The functional -/

open Classical in
/-- The combination of values of the face family at a symbol `m`, at the label `n`. -/
noncomputable def numSum (n : Fin K → ℤ) (d : ℂ) : JetSym K →ₗ[ℂ] ℂ :=
  jetLin fun α => if A.OnFace α then
    (-1) ^ α none * poch (A.F.Lp * d / 2 - ∑ b, (n b : ℂ) + 1)
        (A.F.Lp * α none - (∑ b, α (some b) + 1)) *
      (∏ i, poch (n (A.g i) : ℂ) (A.faceExp α i)) *
      A.F.val (n ∘ A.g + natZ (A.faceExp α)) (d + 2 * α none) else 0

open Classical in
/-- The same combination along the line. -/
noncomputable def numLine (n : Fin K → ℤ) (d l : ℂ) : JetSym K →ₗ[ℂ] ℂ :=
  jetLin fun α => if A.OnFace α then
    (-1) ^ α none * poch (A.F.Lp * lineD A.F.h d l / 2 - (∑ b, (n b : ℂ) + ∑ i, A.F.w i * l) + 1)
        (A.F.Lp * α none - (∑ b, α (some b) + 1)) *
      (∏ i, poch (lineNu A.F.w (n ∘ A.g) l i) (A.faceExp α i)) *
      A.F.Iline (n ∘ A.g + natZ (A.faceExp α)) (d + 2 * α none) l else 0

theorem tendsto_numLine (n : Fin K → ℤ) {d : ℂ} (hd : Irr d) (m : JetSym K) :
    Tendsto (fun l => A.numLine n d l m) (𝓝[≠] 0) (𝓝 (A.numSum n d m)) := by
  unfold numLine numSum
  simp only [jetLin_apply]
  refine tendsto_finsetSum _ fun α _ => Tendsto.const_mul _ ?_
  by_cases hα : A.OnFace α
  · simp only [hα, ite_true]
    refine Tendsto.mul (Tendsto.mul (Tendsto.mul tendsto_const_nhds ?_) ?_)
      (A.F.tendsto_Iline _ (irr_add_two_mul hd _))
    · have : AnalyticAt ℂ (fun l => poch (A.F.Lp * lineD A.F.h d l / 2 -
          (∑ b, (n b : ℂ) + ∑ i, A.F.w i * l) + 1)
          (A.F.Lp * α none - (∑ b, α (some b) + 1))) 0 :=
        analyticAt_poch (by unfold lineD; fun_prop) _
      simpa [lineD] using this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have : AnalyticAt ℂ (fun l => ∏ i, poch (lineNu A.F.w (n ∘ A.g) l i)
          (A.faceExp α i)) 0 :=
        Finset.analyticAt_fun_prod _ fun i _ => analyticAt_poch (by unfold lineNu; fun_prop) _
      simpa [lineNu] using this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · simp only [hα, ite_false]
    exact tendsto_const_nhds

theorem meromorphicOn_numLine (n : Fin K → ℤ) (d : ℂ) (m : JetSym K) :
    MeromorphicOn (fun l => A.numLine n d l m) halfPlane := by
  intro l hl
  unfold numLine
  simp only [jetLin_apply]
  refine MeromorphicAt.fun_sum fun α _ => (MeromorphicAt.const _ _).fun_mul ?_
  by_cases hα : A.OnFace α
  · simp only [hα, ite_true]
    refine (((MeromorphicAt.const _ _).fun_mul ?_).fun_mul ?_).fun_mul
      (A.F.meromorphicOn_Iline _ _ l hl)
    · exact (analyticAt_poch (by unfold lineD; fun_prop) _).meromorphicAt
    · exact (Finset.analyticAt_fun_prod _ fun i _ =>
        analyticAt_poch (by unfold lineNu; fun_prop) _).meromorphicAt
  · simp only [hα, ite_false]
    exact MeromorphicAt.const _ _

/-- The functional is `Γ(d/2) / Γ(Lp d/2 - |ν| + 1) · T(n; m)` for `re λ` large. -/
theorem eventually_numLine {n : Fin K → ℤ} (h0 : ∀ b, 0 ≤ n b)
    (hn : ∀ b ∉ Set.range A.g, n b = 0) (d : ℂ) {m : JetSym K}
    (hm : JetDeg A.F.Lp 1 m) : ∀ᶠ l in atRe,
    A.numLine n d l m = Gamma (lineD A.F.h d l / 2) *
      (Gamma (A.F.Lp * lineD A.F.h d l / 2 - ∑ b, A.nuAll n l b + 1))⁻¹ * A.jetT n d l m := by
  classical
  have hpk : A.offPart n = 0 := by
    funext b
    have := h0 b
    simp only [offPart, negPart, Pi.zero_apply]
    split_ifs <;> omega
  filter_upwards [A.eventually_lineD_re_pos d] with l hz
  rw [A.jetT_apply, hpk, jetPow_zero, Module.End.one_apply, sum_nuAll, numLine, jetInt,
    jetLin_apply, jetLin_apply]
  simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, one_mul]
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  by_cases hα' : A.OnFace α
  swap
  · simp [hα']
  rw [ite_eq_left hα', ite_eq_left hα']
  have hdeg := hm α hα
  set j := α none
  set z := lineD A.F.h d l / 2 with hzd
  have hsα : ∑ b, α (some b) = ∑ i, A.faceExp α i := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map A.g)) (fun b _ hb =>
      hα' b (by simpa using hb)), Finset.sum_map]
    rfl
  have hsn : ∑ b, (n b : ℂ) = ∑ i, (n (A.g i) : ℂ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map A.g)) (fun b _ hb => by
      rw [hn b (by simpa using hb), Int.cast_zero]), Finset.sum_map]
  have hG1 : lineD A.F.h (d + 2 * (j : ℂ)) l / 2 = z + j := by
    simp only [hzd, lineD]; ring
  have hν (i : Fin N) : lineNu A.F.w (n ∘ A.g + natZ (A.faceExp α)) l i =
      lineNu A.F.w (n ∘ A.g) l i + (A.faceExp α i : ℕ) := by
    simp only [lineNu, natZ, Pi.add_apply]; push_cast; ring
  have hG2 : A.F.Lp * lineD A.F.h (d + 2 * (j : ℂ)) l / 2 -
      ∑ i, lineNu A.F.w (n ∘ A.g + natZ (A.faceExp α)) l i =
      A.F.Lp * lineD A.F.h d l / 2 - (∑ b, (n b : ℂ) + ∑ i, A.F.w i * l) + 1 +
        ((A.F.Lp * j - (∑ b, α (some b) + 1) : ℕ) : ℂ) := by
    rw [Nat.cast_sub hdeg, hsn, hsα]
    simp only [lineNu, natZ, Pi.add_apply, Int.cast_add, Int.cast_natCast,
      Finset.sum_add_distrib, lineD, Function.comp_apply]
    push_cast
    ring
  have hP : ∏ i, (Gamma (lineNu A.F.w (n ∘ A.g) l i))⁻¹ =
      (∏ i, poch (lineNu A.F.w (n ∘ A.g) l i) (A.faceExp α i)) *
        ∏ i, (Gamma (lineNu A.F.w (n ∘ A.g + natZ (A.faceExp α)) l i))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hν, ← inv_Gamma_eq_poch]
  rw [LineFamily.Iline, LineFamily.normF, hG1, hG2, Gamma_add_nat_of_re_pos hz, hP,
    inv_Gamma_eq_poch (A.F.Lp * lineD A.F.h d l / 2 - (∑ b, (n b : ℂ) + ∑ i, A.F.w i * l) + 1)
      (A.F.Lp * j - (∑ b, α (some b) + 1)), fallC_neg]
  ring

/-! ### The values as the functional -/

/-- **The value at a term** is the functional at the polynomial of the term. -/
theorem jetVal_eq_numSum {L : ℕ} (hL : A.F.Lp = L) {P : ZPoly} (hP : A.P = jetPoly K P)
    {n : Fin K → ℤ} (h0 : ∀ b, 0 ≤ n b) (hn : ∀ b ∉ Set.range A.g, n b = 0) (t : Option (Fin K))
    (ht : ∀ u ∈ numPoly K L P t, ∑ b : Fin K, u.1.getD b 0 + 1 ≤ L) {d : ℂ} (hd : Irr d) :
    A.jetVal (n - t.elim 0 fun b => Pi.single b 1) d =
      -A.numSum n d (jetC (jetPoly K (numPoly K L P t)) * jetS) := by
  subst hL
  have ho : A.Off n := fun b hb => (hn b hb).le
  have hm := meromorphicOn_numLine A n d (jetC (jetPoly K (numPoly K A.F.Lp P t)) * jetS)
  refine eq_neg_of_add_eq_zero_left (tendsto_nhds_unique
    (((A.tendsto_jetIline _ hd).add (A.tendsto_numLine n hd _)).congr'
      (eventuallyEq_nhdsNE_of_atRe
        (fun l hl => (A.meromorphicOn_jetIline _ d l hl).fun_add (hm l hl))
        (fun z _ => analyticAt_const.meromorphicAt) ?_ zero_mem_halfPlane)) tendsto_const_nhds)
  have h4 := A.eventually_numLine h0 hn d (jetDeg_jetPoly ht)
  rw [jetPoly_numPoly, ← hP] at h4 ⊢
  rcases t with _ | b
  · simp only [Option.elim_none, sub_zero] at h4 ⊢
    filter_upwards [A.eventually_jetIline_eq ho d, A.eventually_jetT_jetKer n d 1,
      A.eventually_jetT_euler ho d 1, h4] with l h1 h2 h3 h4
    have he : jetKer A.P (lineD A.F.h d l / 2) 1 =
        jetC A.P * jetS + (lineD A.F.h d l / 2) • (1 : JetSym K) := by
      simp [jetKer, smul_eq_C_mul]
    have he' : ∑ b, X (some b) * jetDer A.P b 1 =
        jetC (∑ b, X b * pderiv b A.P) * jetS := by
      simp only [jetDer_one, jetC, map_sum, map_mul, rename_X, Finset.sum_mul, mul_assoc]
    have hp : jetC (C (A.F.Lp : ℂ) * A.P - ∑ b, X b * pderiv b A.P) * jetS =
        (A.F.Lp : ℂ) • (jetC A.P * jetS) - jetC (∑ b, X b * pderiv b A.P) * jetS := by
      rw [jetC, map_sub, map_mul, rename_C, sub_mul, smul_eq_C_mul, mul_assoc]
    rw [he, map_add, map_smul, smul_eq_mul] at h2
    rw [he'] at h3
    rw [h4, h1, hp, map_sub, map_smul, smul_eq_mul, h3,
      ← mul_inv_Gamma_add_one (A.F.Lp * lineD A.F.h d l / 2 - ∑ b, A.nuAll n l b)]
    linear_combination (A.F.Lp * Gamma (lineD A.F.h d l / 2) *
      (Gamma (A.F.Lp * lineD A.F.h d l / 2 - ∑ b, A.nuAll n l b + 1))⁻¹) * h2
  · simp only [Option.elim_some] at h4 ⊢
    filter_upwards [A.eventually_jetIline_eq (A.off_sub_single ho b) d,
      A.eventually_jetT_jetDer ho d b 1, h4] with l h1 h2 h4
    have hs : A.F.Lp * lineD A.F.h d l / 2 - ∑ b', A.nuAll (n - Pi.single b 1) l b' =
        A.F.Lp * lineD A.F.h d l / 2 - ∑ b, A.nuAll n l b + 1 := by
      rw [sub_eq_add_neg n, ← Pi.single_neg, A.nuAll_add_single]
      push_cast
      ring
    rw [h4, h1, hs, ← jetDer_one, h2]
    ring

/-! ### The check -/

/-- The value of a label of `numTerm`. -/
noncomputable def numJ (n : Fin K → ℤ) (d : ℂ) (l : List ℤ) : ℂ :=
  -poch (A.F.Lp * d / 2 - ∑ b, (n b : ℂ) + 1) (A.F.Lp - ((l.getD 0 0).toNat + 1)) *
    A.F.val (toVec N l.tail) (d + 2)

theorem val_numCanon {G : NPoly} (hG : A.F.S.G = G) {σ : List (List ℤ × List ℕ)}
    {B : List (ℕ × List ℤ)} (h : (σ.all fun e => faceRelabelOk N G G e.2 e.1 B) = true)
    (l : List ℤ) {d : ℂ} (hd : Irr d) :
    A.F.val (toVec N (numCanon σ l)) d = A.F.val (toVec N l) d := by
  unfold numCanon
  split
  next e he =>
    have h1 := List.all_eq_true.1 h e (List.mem_of_find?_eq_some he)
    have h2 : (e.1 == l) = true := List.find?_some (p := fun e : List ℤ × List ℕ => e.1 == l) he
    rw [← eq_of_beq h2]
    exact A.F.val_permLabel_of_faceCheck A.F rfl G G hG hG e.2 e.1 B h1 hd
  next => rfl

/-- The functional as a sum over the monomials on the face. -/
theorem numSum_eq_eval {G : NPoly} (hG : A.F.S.G = G) {n : List ℤ}
    (h0 : ∀ b : Fin K, 0 ≤ n.getD b 0) {σ : List (List ℤ × List ℕ)} {B : List (ℕ × List ℤ)}
    (h : (σ.all fun e => faceRelabelOk N G G e.2 e.1 B) = true) {d : ℂ} (hd : Irr d)
    (R : ZPoly) :
    A.numSum (toVec K n) d (jetC (jetPoly K R) * jetS) =
      LinComb.eval (A.numJ (toVec K n) d) d
        ((R.filter (numOn K (List.ofFn fun i => (A.g i : ℕ)))).map
          (numTerm K (List.ofFn fun i => (A.g i : ℕ)) n σ)) := by
  classical
  rw [← pow_one (jetS : JetSym K), numSum, jetLin_jetPoly]
  induction R with
  | nil => rfl
  | cons t R ih =>
    have hon : numOn K (List.ofFn fun i => (A.g i : ℕ)) t = true ↔
        A.OnFace (jetExp K t.1 1) := by
      simp only [numOn, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_iff_mem,
        List.mem_ofFn, beq_iff_eq, OnFace, Set.mem_range]
      refine ⟨fun h i hi => (h i i.isLt).resolve_left fun ⟨j, hj⟩ => hi ⟨j, Fin.ext hj⟩,
        fun h b hb => ?_⟩
      by_cases h' : ∃ i, (A.g i : ℕ) = b
      · exact Or.inl h'
      · exact Or.inr (h ⟨b, hb⟩ fun ⟨i, hi⟩ => h' ⟨i, congrArg Fin.val hi⟩)
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases h' : A.OnFace (jetExp K t.1 1)
    · rw [ite_eq_left h', ite_eq_left (hon.2 h'), List.map_cons, LinComb.eval_cons]
      congr 1
      have h1 : ∑ b, jetExp K t.1 1 (some b) = ((List.range K).map fun b => t.1.getD b 0).sum :=
        (sum_map_range fun b => t.1.getD b 0).symm
      have h2 : jetExp K t.1 1 none = 1 := rfl
      have h3 : ∏ i, poch (toVec K n (A.g i) : ℂ) (A.faceExp (jetExp K t.1 1) i) =
          ((((List.ofFn fun i => (A.g i : ℕ)).map fun i =>
            pochN (n.getD i 0).toNat (t.1.getD i 0)).prod : ℕ) : ℂ) := by
        rw [List.map_ofFn, List.prod_ofFn, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Function.comp_apply, ← poch_natCast]
        congr 1
        rw [toVec, ← Int.cast_natCast, Int.toNat_of_nonneg (h0 _)]
      have h4 : toVec K n ∘ A.g + natZ (A.faceExp (jetExp K t.1 1)) =
          toVec N (numFace (List.ofFn fun i => (A.g i : ℕ)) n t) := by
        funext i
        simp only [numFace, toVec, List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          i.isLt, dite_true, Option.getD_some, Function.comp_apply]
        rfl
      rw [h1, h2, h3, h4, numTerm, numJ, List.getD_cons_zero, List.tail_cons, Int.toNat_natCast,
        A.val_numCanon hG h _ (by simpa using irr_add_two_mul hd 1)]
      simp only [Poly.eval, Nat.cast_one, mul_one, pow_one]
      generalize ((List.ofFn fun i => (A.g i : ℕ)).map fun i =>
        pochN (n.getD i 0).toNat (t.1.getD i 0)).prod = q
      push_cast
      ring
    · rw [ite_eq_right h', ite_eq_right (mt hon.1 h')]
      ring

theorem toVec_numLab (n : List ℤ) (t : Option (Fin K)) :
    toVec K (numLab K n t) = toVec K n - t.elim 0 fun b => Pi.single b 1 := by
  funext i
  rw [toVec, numLab, getD_range_map_int _ i.isLt]
  rcases t with _ | b
  · simp [toVec]
  · simp [toVec, Pi.single_apply, Fin.ext_iff]

/-- **A checked relation between numerators** holds for the values, at every irrational
dimension. The terms are those of `R` followed by terms `Z` with value zero. -/
theorem certVal_numRel {L : ℕ} (hL : A.F.Lp = L) {P : ZPoly} (hP : A.P = jetPoly K P)
    {G : NPoly} (hG : A.F.S.G = G) {g : List ℕ} (hg : (List.ofFn fun i => (A.g i : ℕ)) = g)
    {n : List ℤ} {σ : List (List ℤ × List ℕ)} {B : List (ℕ × List ℤ)}
    {T : List (ℤ × Option (Fin K))} (h : numRelOk N K L g P G n σ B T = true) {R Z : LinComb}
    (hT : (T.map fun t => (numLab K n t.2, [t.1])) = R ++ Z) {d : ℂ} (hd : Irr d)
    (hZ : ∀ t ∈ Z, A.certVal (toVec K t.1) d = 0) :
    LinComb.eval (fun l => A.certVal (toVec K l) d) d R = 0 := by
  subst hg
  simp only [numRelOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h0 (b : Fin K) : 0 ≤ n.getD b 0 := (h1 b).1
  have hn : ∀ b ∉ Set.range A.g, toVec K n b = 0 := fun b hb => (h1 b).2.resolve_left fun hc => by
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 (List.contains_iff_mem.1 hc)
    exact hb ⟨i, Fin.ext hi⟩
  -- the relation is the functional at the polynomial of the relation
  have key : LinComb.eval (fun l => A.certVal (toVec K l) d) d
      (T.map fun t => (numLab K n t.2, [t.1])) = (-1) ^ (∑ b, toVec K n b) *
        A.numSum (toVec K n) d (jetC (jetPoly K (numRelPoly K L P T)) * jetS) := by
    clear hT h4
    induction T with
    | nil => simp [numRelPoly, jetPoly, jetPolyR]
    | cons t T ih =>
      rw [List.all_cons, Bool.and_eq_true] at h2
      have h5 := A.jetVal_eq_numSum hL hP (n := toVec K n) h0 hn t.2
        (fun u hu => of_decide_eq_true (List.all_eq_true.1 h2.1 u hu)) hd
      have hs : (-1 : ℂ) ^ (∑ b, toVec K (numLab K n t.2) b) =
          -(-1) ^ (∑ b, toVec K n b) * (numSgn t.2 : ℂ) := by
        rw [toVec_numLab]
        rcases t.2 with _ | b
        · simp [numSgn]
        · simp [numSgn, Finset.sum_sub_distrib, zpow_sub₀, div_neg]
      have hp : jetPoly K (numRelPoly K L P (t :: T)) =
          C ((numSgn t.2 : ℂ) * t.1) * jetPoly K (numPoly K L P t.2) +
            jetPoly K (numRelPoly K L P T) := by
        have h6 : jetPolyR K (numRelPoly K L P (t :: T)) =
            C ((numSgn t.2 : ℝ) * t.1) * jetPolyR K (numPoly K L P t.2) +
              jetPolyR K (numRelPoly K L P T) := MvPolynomial.funext fun y => by
          simp only [numRelPoly, List.flatMap_cons, map_add, map_mul, eval_C, jetPolyR_eval,
            ZPoly.eval_append, ZPoly.eval_smul, Int.cast_mul]
        rw [jetPoly, h6]
        simp [jetPoly]
      have hq (c : ℂ) (Q Q' : MvPolynomial (Fin K) ℂ) :
          (jetC (C c * Q + Q') * jetS : JetSym K) = c • (jetC Q * jetS) + jetC Q' * jetS := by
        rw [jetC, map_add, map_mul, rename_C, add_mul, smul_eq_C_mul, mul_assoc]
      rw [List.map_cons, LinComb.eval_cons, ih h2.2, hp, hq, map_add, map_smul, smul_eq_mul,
        certVal, hs, toVec_numLab, h5]
      simp only [Poly.eval]
      ring
  have h6 := LinComb.eval_ofTerms (J := A.numJ (toVec K n) d) (d := d) (((numRelPoly K L P T).filter
    (numOn K (List.ofFn fun i => (A.g i : ℕ)))).map (numTerm K (List.ofFn fun i => (A.g i : ℕ)) n σ))
  rw [List.isEmpty_iff.1 h4, LinComb.eval_nil] at h6
  rw [A.numSum_eq_eval hG h0 h3 hd, ← h6, mul_zero, hT] at key
  have hz : LinComb.eval (fun l => A.certVal (toVec K l) d) d Z = 0 := by
    rw [LinComb.eval_eq_sum]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact mul_eq_zero_of_right _ (hZ t ht)
  rw [LinComb.eval_eq_sum, List.map_append, List.sum_append] at key
  rw [LinComb.eval_eq_sum] at hz ⊢
  rwa [hz, add_zero] at key

end JetFamily

end QED.DimReg.F3cJet
