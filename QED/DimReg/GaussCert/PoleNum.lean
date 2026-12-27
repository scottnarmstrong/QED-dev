/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Pole
public import QED.DimReg.GaussFace
public import QED.DimReg.JetQuotient
public import QED.DimReg.FacetPerm
public import QED.DimReg.MassFamily
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The order of the pole of a label with numerators

`Tab.fullOk` checks the two polynomials of a sector in all its variables. The variables with
positive powers of a label form a face `gl` of the lines. On the face the polynomials have the
exponents of a facet family `F`, in some order and after a renaming of the variables, and `F` has
tables for the total power of the numerators. `Prob.isBigO_val` gives the bound for the pole of the
value `Prob.val`, for `d → 4` and locally uniformly in the parameter `t > 0`. The same family `F`
and the same tables serve all faces, in all sectors, that have the exponents of `F`.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.LineCont QED.DimReg.Sector Matrix Set Filter Topology
open Asymptotics QED.DimReg.LineCont.FacetPole QED.DimReg.LineCont.JetBound MvPolynomial
open QED.DimReg.LineCont.Pack (coefT faceD MassOk massJet massParams polyT dimMass offL offF
  offL_eq eval_monomial_face)
open QED.DimReg.LineCont.FacetFamily (irr4)
open QED.DimReg.ThreeLoop (mellinZeroExtend mellinZeroExtend_apply)
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.DilVal (orth mem_orth)

namespace QED.DimReg.GaussCert

/-! ### The polynomials in all variables -/

/-- **The check of the polynomials of a sector in all variables**: the quadratic forms are squares,
the polynomials are the two determinants, and their degrees are `L` and `L + 1`. -/
def Tab.fullOk (τ : Tab) (P : Prob) (k : ℕ) : Bool :=
  let S := P.sec k
  let K := S.N + S.M
  let S' : Sec := ⟨K, 0, S.vars⟩
  let v := PolyL.det K (P.L + 1) S'.entry
  let part (s : ℤ) (f : ℕ → ℤ) (c : ℤ × ℤ → ℤ) : Bool :=
    PolyL.isZero (PolyL.add (PolyL.add (PolyL.mul (PolyL.linear K f) τ.U)
      (PolyL.scale ([], s) v)) (τ.Φ.map fun p => (p.1, -c p.2)))
  ((List.range K).all fun h => decide ((S.var h).u = (S.var h).v)) &&
  ((τ.U.all fun p => decide (∑ i : Fin K, p.1.getD i 0 = P.L)) &&
  (τ.Φ.all fun p => decide (∑ i : Fin K, p.1.getD i 0 = P.L + 1))) &&
  (PolyL.isZero (PolyL.add (PolyL.det K P.L S'.entry) (τ.U.map fun p => (p.1, -p.2))) &&
  (part P.s₀ (fun h => (S.var h).a) Prod.fst && part P.s₁ (fun h => (S.var h).b) Prod.snd))

variable {P : Prob} {k : ℕ} {t : ℝ} {τ : Tab}

/-- The matrix of a sector at a point. -/
theorem Sec.entry_eval_all {S : Sec} {L : ℕ} (h : ∀ h < S.N + S.M, (S.var h).u = (S.var h).v)
    (y : Fin (S.N + S.M) → ℝ) (i j : Fin (L + 1)) :
    PolyL.eval y (Sec.entry ⟨S.N + S.M, 0, S.vars⟩ i j) = (S.form L t).Q y i j := by
  rw [Sec.entry, PolyL.eval_linear, GaussForm.Q, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_apply, Sec.form_apply, smul_eq_mul, Var.mat, ← h b b.2]
  change (((S.var b).u.getD i 0 * (S.var b).u.getD j 0 : ℤ) : ℝ) * y b = _
  push_cast
  ring

theorem Tab.eval_polyU (h : τ.fullOk P k = true) (y : Fin ((P.sec k).N + (P.sec k).M) → ℝ) :
    eval y ((P.sec k).form P.L t).polyU = (τ.U.map fun p => (p.2 : ℝ) * mono p.1 y).sum := by
  simp only [Tab.fullOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  have h1 := PolyL.eval_isZero (x := y) h.2.1
  rw [PolyL.eval_add, eval_neg_map τ.U fun c => c, PolyL.eval_det] at h1
  rw [GaussForm.eval_polyU, ← sub_eq_zero, ← h1, sub_eq_add_neg]
  congr 2
  ext i j
  exact (Sec.entry_eval_all (t := t) h.1.1 y i.castSucc j.castSucc).symm

theorem Tab.eval_phi (h : τ.fullOk P k = true) (y : Fin ((P.sec k).N + (P.sec k).M) → ℝ) :
    eval y (((P.sec k).form P.L t).phi (P.sq t)) =
      (τ.Φ.map fun p => coefT p t * mono p.1 y).sum := by
  have h0 := Tab.eval_polyU (t := t) h y
  simp only [Tab.fullOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  have h1 : (τ.Φ.map fun p => coefT p t * mono p.1 y).sum =
      (τ.Φ.map fun p => (p.2.1 : ℝ) * mono p.1 y).sum +
      (τ.Φ.map fun p => (p.2.2 : ℝ) * mono p.1 y).sum * t := by
    rw [← List.sum_map_mul_right, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    rw [coefT]
    ring
  have h2 : (of fun i j : Fin (P.L + 1) => PolyL.eval y
      (Sec.entry ⟨(P.sec k).N + (P.sec k).M, 0, (P.sec k).vars⟩ i j)) =
      ((P.sec k).form P.L t).Q y := by
    ext i j
    exact Sec.entry_eval_all h.1.1 y i j
  have h3 : ∑ i, ((P.sec k).form P.L t).m i * y i =
      ∑ i : Fin ((P.sec k).N + (P.sec k).M), (((P.sec k).var i).a : ℝ) * y i +
        (∑ i : Fin ((P.sec k).N + (P.sec k).M), (((P.sec k).var i).b : ℝ) * y i) * t := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : ((P.sec k).form P.L t).m i = ((P.sec k).var i).a + ((P.sec k).var i).b * t := rfl
    rw [h4]
    ring
  have h5 := PolyL.eval_isZero (x := y) h.2.2.1
  have h6 := PolyL.eval_isZero (x := y) h.2.2.2
  have h7 : PolyL.eval y τ.U = (τ.U.map fun p => (p.2 : ℝ) * mono p.1 y).sum := rfl
  rw [PolyL.eval_add, PolyL.eval_add, PolyL.eval_mul, PolyL.eval_scale, PolyL.eval_det, h2,
    PolyL.eval_linear, mono_nil, eval_neg_map τ.Φ Prod.fst] at h5
  rw [PolyL.eval_add, PolyL.eval_add, PolyL.eval_mul, PolyL.eval_scale, PolyL.eval_det, h2,
    PolyL.eval_linear, mono_nil, eval_neg_map τ.Φ Prod.snd] at h6
  rw [GaussForm.eval_phi, h0, ← h7, h1, h3, GaussForm.eval_polyV, Prob.sq]
  linear_combination h5 + t * h6

/-- The real polynomial of a list of monomials. -/
noncomputable def polyR (K : ℕ) (D : List (List ℕ × ℤ × ℤ)) (T : ℝ) : MvPolynomial (Fin K) ℝ :=
  (D.map fun t => monomial (Finsupp.equivFunOnFinite.symm (exF K t.1)) (coefT t T)).sum

theorem eval_polyR {K : ℕ} (D : List (List ℕ × ℤ × ℤ)) (T : ℝ) (y : Fin K → ℝ) :
    eval y (polyR K D T) = (D.map fun t => coefT t T * mono t.1 y).sum := by
  induction D with
  | nil => simp [polyR]
  | cons a D ih =>
    simp only [polyR, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl

theorem map_polyR {K : ℕ} (D : List (List ℕ × ℤ × ℤ)) (T : ℝ) :
    MvPolynomial.map Complex.ofRealHom (polyR K D T) = polyT K D T := by
  induction D with
  | nil => simp [polyR, polyT]
  | cons a D ih =>
    simp only [polyR, polyT, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, map_monomial]
    rfl

/-- **The sum of the two polynomials of a sector.** -/
theorem Tab.total_eq (h : τ.fullOk P k = true) :
    PolyJet.total ((P.sec k).form P.L t).polyU (((P.sec k).form P.L t).phi (P.sq t)) =
      polyT ((P.sec k).N + (P.sec k).M) τ.all t := by
  rw [PolyJet.total, ← map_polyR]
  congr 1
  refine MvPolynomial.funext fun y => ?_
  rw [map_add, Tab.eval_polyU h, Tab.eval_phi h, eval_polyR, Tab.all, List.map_append,
    List.sum_append, List.map_map]
  congr 2
  exact List.map_congr_left fun p _ => by simp [coefT]

theorem Tab.degree_le (h : τ.fullOk P k = true) (T : ℝ) :
    ∀ β ∈ (polyT ((P.sec k).N + (P.sec k).M) τ.all T).support, ∑ b, β b ≤ P.L + 1 := by
  classical
  simp only [Tab.fullOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  have h1 : ∀ p ∈ τ.all, ∑ i : Fin ((P.sec k).N + (P.sec k).M), p.1.getD i 0 ≤ P.L + 1 := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (h.1.2.1 q hq).le.trans (Nat.le_succ _)
    · exact (h.1.2.2 p hp).le
  generalize τ.all = D at h1
  clear h
  intro β hβ
  induction D with
  | nil => simp [polyT] at hβ
  | cons a D ih =>
    rw [polyT, List.map_cons, List.sum_cons] at hβ
    rcases Finset.mem_union.1 (support_add hβ) with hβ | hβ
    · rw [Finset.mem_singleton.1 (support_monomial_subset hβ)]
      exact h1 a List.mem_cons_self
    · exact ih (fun p hp => h1 p (List.mem_cons_of_mem _ hp)) hβ

/-- The restriction of a sum of monomials to a face. -/
theorem sum_face {N K : ℕ} {g : Fin N ↪ Fin K} {gl : List ℕ}
    (hg : gl = List.ofFn fun i => (g i : ℕ)) (D : List (List ℕ × ℤ × ℤ)) (T : ℝ)
    (z : Fin N → ℝ) : (D.map fun t => coefT t T * mono t.1 (mellinZeroExtend g z)).sum =
      ((faceD K gl D).map fun t => coefT t T * mono t.1 z).sum := by
  induction D with
  | nil => simp [faceD]
  | cons t D ih =>
    have h1 := eval_monomial_face hg t.1 ((coefT t T : ℝ) : ℂ) z
    have h2 : eval (fun k => (mellinZeroExtend g z k : ℂ)) (monomial
        (Finsupp.equivFunOnFinite.symm (exF K t.1)) ((coefT t T : ℝ) : ℂ)) =
          ((coefT t T * mono t.1 (mellinZeroExtend g z) : ℝ) : ℂ) := by
      rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, mono]
      push_cast
      rfl
    rw [h2] at h1
    rw [List.map_cons, List.sum_cons, ih]
    simp only [faceD, List.filter_cons]
    split_ifs at h1 ⊢ with h3
    · rw [← Complex.ofReal_mul, Complex.ofReal_inj] at h1
      rw [h1]
      simp [coefT]
    · rw [Complex.ofReal_eq_zero.1 h1, zero_add]

/-! ### Members of a class -/

/-- **The conditions on a face**: the variables `gl` are lines, the exponents of the two
polynomials on the face are `A`, up to their order, the coefficients are positive for `t > 0`, and
the first polynomial does not vanish on the face. All exponents become members of `E'` when the
powers off the face are added. -/
structure Tab.Member (τ : Tab) (P : Prob) (k N : ℕ) (A E' : List (List ℕ)) (gl : List ℕ) :
    Prop where
  length : gl.length = N
  nodup : gl.Nodup
  lt : ∀ c ∈ gl, c < (P.sec k).N
  perm : A.Perm ((faceD ((P.sec k).N + (P.sec k).M) gl τ.all).map Prod.fst)
  pos : ∀ t ∈ faceD ((P.sec k).N + (P.sec k).M) gl τ.all, 0 ≤ t.2.1 ∧ 0 ≤ t.2.2 ∧
    1 ≤ t.2.1 + t.2.2
  ne_nil : ∃ p ∈ τ.U, (offL ((P.sec k).N + (P.sec k).M) gl p.1).all (· == 0) = true
  merged : ∀ t ∈ τ.all, gl.map (fun c => t.1.getD c 0) ++
    [(offL ((P.sec k).N + (P.sec k).M) gl t.1).sum] ∈ E'

/-- The face as an embedding. -/
theorem exists_face {N K M : ℕ} (hMK : M ≤ K) {gl : List ℕ} (h1 : gl.length = N) (h2 : gl.Nodup)
    (h3 : ∀ c ∈ gl, c < M) : ∃ g : Fin N ↪ Fin K, gl = List.ofFn (fun i => (g i : ℕ)) ∧
      ∀ i, (g i : ℕ) < M := by
  subst h1
  refine ⟨⟨fun i => ⟨gl.get i, (h3 _ (gl.get_mem i)).trans_le hMK⟩, fun i j hij =>
    (List.nodup_iff_injective_get.1 h2) (Fin.mk.inj_iff.1 hij)⟩, ?_, fun i => h3 _ (gl.get_mem i)⟩
  exact (List.ofFn_get gl).symm

theorem coefT_pos {p : List ℕ × ℤ × ℤ} (h : 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ 1 ≤ p.2.1 + p.2.2) {T : ℝ}
    (hT : 0 < T) : 0 < coefT p T := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : (0 : ℝ) ≤ p.2.1 := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ p.2.2 := by exact_mod_cast h2
  rw [coefT]
  rcases h1.eq_or_lt with h5 | h5
  · have h6 : (0 : ℝ) < p.2.2 := by exact_mod_cast (by omega : (0 : ℤ) < p.2.2)
    positivity
  · have h6 : (0 : ℝ) < p.2.1 := by exact_mod_cast h5
    positivity

/-- **The order of the pole of a label with numerators**, from the tables `T₁` for the positive
labels and `Q` for the total power of the numerators. -/
theorem Prob.isBigO_val (hF : ∀ d t : ℝ, Irr d → 0 < t → P.Fine d t k)
    (hτ : τ.fullOk P k = true) {N : ℕ} {F : FacetFamily N} (hL : F.Lp = P.L + 1)
    (hone : ∀ t ∈ F.G, t.2 = 1) (hnd : (F.G.map Prod.fst).Nodup) {E' : List (List ℕ)}
    {T₁ : List ℤ → Option (ℕ × ℕ)} {Q : (Fin (N + 1) → ℕ) → List ℤ → Option ℕ} {w : List ℤ → ℤ}
    (hT : ∀ v p k, T₁ v = some (p, k) →
      stepOk N F.U (FacetFamily.isDeg N F.Lp) (F.G.map Prod.fst) T₁ v p k = true)
    (hQ : ∀ r v p, Q r v = some p → numOk F.U w (Fin.castSucc : Fin N → _) E' T₁ Q r v p)
    (hw : LossOk F.U w (Fin.castSucc : Fin N → _) E') {gl : List ℕ}
    (hm : τ.Member P k N (F.G.map Prod.fst) E' gl)
    {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : ∀ b : Fin ((P.sec k).N + (P.sec k).M), (b : ℕ) ∈ gl → 1 ≤ n b)
    (hoff : ∀ b : Fin ((P.sec k).N + (P.sec k).M), (b : ℕ) ∉ gl → n b ≤ 0)
    {m : Fin (N + 1) → ℤ}
    (hm1 : ∀ i : Fin N, ∀ b : Fin ((P.sec k).N + (P.sec k).M), (b : ℕ) = gl.getD i 0 →
      m i.castSucc = n b)
    (hm2 : m (Fin.last N) = -(∑ c, JetParams.negPart n c : ℕ)) {p : ℕ}
    (h : Q (JetParams.negPart m) (full F.U w (JetParams.negPart m)
      (fun i : Fin N => m i.castSucc) 0) = some p)
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (fun x : ℝ × ℝ => P.val x.1 x.2 k n) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p := by
  obtain ⟨g, hg, hgM⟩ := exists_face (Nat.le_add_right _ (P.sec k).M) hm.length hm.nodup hm.lt
  have hgl (b : Fin ((P.sec k).N + (P.sec k).M)) :
      (b : ℕ) ∈ gl ↔ b ∈ range g := by
    rw [hg, List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, Fin.ext hi⟩, fun ⟨i, hi⟩ => ⟨i, congrArg Fin.val hi⟩⟩
  -- the family in the order of the face
  set G' : NPoly := (faceD ((P.sec k).N + (P.sec k).M) gl τ.all).map fun t => (t.1, 1) with hG'
  have hperm : F.G.Perm G' := by
    have h1 := hm.perm.map fun a => (a, 1)
    rw [List.map_map, List.map_map] at h1
    refine (List.Perm.of_eq ?_).trans h1
    conv_lhs => rw [← List.map_id F.G]
    exact List.map_congr_left fun t ht => Prod.ext rfl (hone t ht)
  let F' := F.reorder G' hperm
  have hMass : MassOk ((P.sec k).N + (P.sec k).M) F' gl τ.all :=
    ⟨rfl, hm.perm.nodup_iff.1 hnd, hm.pos⟩
  let T₀ : {T : ℝ // 0 < T} := ⟨t₀, ht₀⟩
  let J := massJet hMass T₀ g hg
  -- the tables
  have hT' : ∀ v p k, T₁ v = some (p, k) →
      stepOk N F'.U (FacetFamily.isDeg N F'.Lp) (F'.G.map Prod.fst) T₁ v p k = true :=
    fun v p k hv => (stepOk_perm (hperm.map Prod.fst) _ _ _ _).symm.trans (hT v p k hv)
  have hE : Merged g J.E E' := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    refine ⟨_, hm.merged t ht, fun i => ?_, ?_⟩
    · have h1 : (i : ℕ) < gl.length := by rw [hm.length]; exact i.2
      simp only [exF, Fin.val_castSucc]
      rw [List.getD_append _ _ _ _ (by simpa using h1),
        List.getD_eq_getElem _ _ (by simpa using h1), List.getElem_map]
      congr 1
      simp [hg]
    · simp only [exF, Fin.val_last]
      rw [List.getD_append_right _ _ _ _ (by simp [hm.length]), offL_eq hg]
      simp only [List.length_map, hm.length, Nat.sub_self, List.getD_cons_zero, List.sum_ofFn]
      rfl
  have hn' : ∀ i, 1 ≤ n (g i) := fun i => hn _ ((hgl _).2 ⟨i, rfl⟩)
  have hoff' : ∀ b ∉ range g, n b ≤ 0 := fun b hb => hoff b fun h => hb ((hgl b).1 h)
  have hmm : m = mergeLab g n := by
    funext c
    refine Fin.lastCases ?_ (fun i => ?_) c
    · rw [mergeLab, Fin.snoc_last, hm2]
    · rw [mergeLab, Fin.snoc_castSucc, hm1 i (g i)]
      simp [hg]
  have h1 := J.isBigO_jetJ hT' (numOk_quot hE hQ) (lossOk_quot hE hw) hn'
    (quotQ_label hn' (hmm ▸ h))
  -- back to the two real variables
  have hmax (s : ℝ) : 0 < max s (t₀ / 2) := lt_max_of_lt_right (by linarith)
  let φ : ℝ × ℝ → ℂ × {T : ℝ // 0 < T} := fun x => (x.1, ⟨max x.2 (t₀ / 2), hmax x.2⟩)
  have hφ : Tendsto φ (l ×ˢ 𝓝 t₀) (dimMass T₀) := by
    refine Tendsto.prodMk ?_ ?_
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, tendsto_fst.eventually hi⟩
      have h2 := (Complex.continuous_ofReal.tendsto 4).comp
        ((tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 t₀) l).mono_right hl)
      rwa [Complex.ofReal_ofNat] at h2
    · rw [tendsto_subtype_rng]
      have h2 : Continuous fun s : ℝ => max s (t₀ / 2) := by fun_prop
      have h3 := (h2.tendsto t₀).comp
        (tendsto_snd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 t₀) (𝓝 t₀))
      rwa [max_eq_left (by linarith)] at h3
  refine (h1.comp_tendsto hφ).congr' ?_ (.of_forall fun x => rfl)
  have hd : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 t₀) (𝓝 4) := tendsto_fst.mono_right hl
  have hs : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 t₀) (𝓝 t₀) := tendsto_snd
  filter_upwards [hs.eventually (lt_mem_nhds (show t₀ / 2 < t₀ by linarith)),
    tendsto_fst.eventually hi, hd.eventually (lt_mem_nhds (show (0 : ℝ) < 4 by norm_num))]
    with x hx1 hx2 hx3
  have hx0 : 0 < x.2 := lt_trans (by linarith) hx1
  have hx4 : max x.2 (t₀ / 2) = x.2 := max_eq_left hx1.le
  have hfine := hF x.1 x.2 hx2 hx0
  have hU : ∀ z ∈ orth (Fin N), 0 < eval (mellinZeroExtend g z)
      ((P.sec k).form P.L x.2).polyU := fun z hz => by
    have h2 := sum_face hg (τ.U.map fun p => (p.1, p.2, 0)) x.2 z
    rw [Tab.eval_polyU hτ]
    refine lt_of_lt_of_eq ?_ (h2.symm.trans ?_)
    · refine List.sum_pos _ (fun y hy => ?_) ?_
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        refine mul_pos (coefT_pos (hm.pos q ?_) hx0) (Sector.mono_pos _ (mem_orth.1 hz))
        rw [Tab.all, faceD, List.filter_append, List.map_append]
        exact List.mem_append_left _ hq
      · obtain ⟨q, hq, hq'⟩ := hm.ne_nil
        have h3 : (q.1, q.2, (0 : ℤ)) ∈ (τ.U.map fun p => (p.1, p.2, (0 : ℤ))).filter fun t =>
            (offL ((P.sec k).N + (P.sec k).M) gl t.1).all (· == 0) :=
          List.mem_filter.2 ⟨List.mem_map.2 ⟨q, hq, rfl⟩, hq'⟩
        simpa [faceD] using List.ne_nil_of_mem h3
    · rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
      simp [coefT]
  have hΦ : ∀ z ∈ orth (Fin N), 0 ≤ eval (mellinZeroExtend g z)
      (((P.sec k).form P.L x.2).phi (P.sq x.2)) := fun z hz => by
    rw [Tab.eval_phi hτ, sum_face hg]
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    refine (mul_pos (coefT_pos (hm.pos q ?_) hx0) (Sector.mono_pos _ (mem_orth.1 hz))).le
    rw [Tab.all, faceD, List.filter_append, List.map_append]
    exact List.mem_append_right _ hq
  symm
  refine GaussForm.val_eq_jetJ J (g := (P.sec k).lines) ?_ hfine.1 hfine.2
    (GaussForm.face_of_signs hU hΦ) hL ?_ hx3 hx2 rfl ?_ hn' hoff'
  · rintro _ ⟨i, rfl⟩
    exact ⟨⟨g i, hgM i⟩, Fin.ext rfl⟩
  · rw [Tab.total_eq hτ]
    exact Tab.degree_le hτ x.2
  · rw [Tab.total_eq hτ]
    change polyT _ _ (max x.2 (t₀ / 2)) = _
    rw [hx4]

end QED.DimReg.GaussCert
end
