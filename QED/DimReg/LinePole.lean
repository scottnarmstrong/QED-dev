/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetRank
public import QED.DimReg.GaussCert.Pole
public import QED.DimReg.GaussFace
public import QED.DimReg.GaussLines
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith

/-!
# The order of the poles of lines on the mass shell

The constants of the lines are affine functions `a + b t` of a parameter `t`, with `b ≥ 0`. For all
`t > τ` the lines are on the mass shell and the coefficients of the second polynomial have the
right signs. Then the exponents of this polynomial do not depend on `t`, and the family of rows is
the same for all `t`.

* `coeff_pos_iff`: the exponents of the second polynomial do not depend on `t`;
* `isBigO_val_affine`: **the value of a label is `O((d - 4) ^ (-L))`**, where `L` is the number of
  the loop momenta, for `d → 4` and locally uniformly in `t`. The label is positive on the lines
  `g` and nonpositive on all other variables.
-/

@[expose] public section

open Filter Topology Asymptotics Matrix Finset
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.LineCont QED.DimReg.LineCont.FacetPole

namespace QED.DimReg.LineCone

variable {L N : ℕ} {u : Fin N → Fin (L + 1) → ℝ} {a b : Fin N → ℝ}

theorem coeff_affine (u : Fin N → Fin (L + 1) → ℝ) (a b : Fin N → ℝ) (t : ℝ)
    (q : Fin (L + 1) → Fin N) : coeff u (fun i => a i + b i * t) q =
      coeff u a q + (∑ j, b (q j) * minor u (q ∘ j.succAbove) ^ 2) * t := by
  simp only [coeff, add_mul, sum_add_distrib, sum_mul]
  rw [add_sub_right_comm]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- **The sign of a coefficient does not depend on the parameter.** -/
theorem coeff_pos_iff (hb : ∀ i, 0 ≤ b i) {τ : ℝ} {q : Fin (L + 1) → Fin N}
    (h : ∀ t, τ < t → 0 ≤ coeff u (fun i => a i + b i * t) q) {s t : ℝ} (hs : τ < s)
    (ht : τ < t) : 0 < coeff u (fun i => a i + b i * s) q ↔
      0 < coeff u (fun i => a i + b i * t) q := by
  have key {s t : ℝ} (ht : τ < t) (h1 : 0 < coeff u (fun i => a i + b i * s) q) :
      0 < coeff u (fun i => a i + b i * t) q := by
    have hB : 0 ≤ ∑ j, b (q j) * minor u (q ∘ j.succAbove) ^ 2 :=
      sum_nonneg fun j _ => mul_nonneg (hb _) (sq_nonneg _)
    have h2 := h ((τ + t) / 2) (by linarith)
    have h3 := h t ht
    rw [coeff_affine] at h1 h2 h3 ⊢
    generalize coeff u a q = A at h1 h2 h3 ⊢
    generalize ∑ j, b (q j) * minor u (q ∘ j.succAbove) ^ 2 = B at h1 h2 h3 hB ⊢
    rcases hB.eq_or_lt with rfl | hB
    · simpa using h1
    · have := mul_lt_mul_of_pos_left (show (τ + t) / 2 < t by linarith) hB
      linarith
  exact ⟨key ht, key hs⟩

open Classical in
theorem expCoeff_affine (u : Fin N → Fin (L + 1) → ℝ) (a b : Fin N → ℝ) (t : ℝ) (e : List ℕ) :
    expCoeff u (fun i => a i + b i * t) e = expCoeff u a e +
      (∑ q : Fin (L + 1) → Fin N, if expL q = e then
        ∑ j, b (q j) * minor u (q ∘ j.succAbove) ^ 2 else 0) / (L + 1).factorial * t := by
  have h (q : Fin (L + 1) → Fin N) :
      (if expL q = e then coeff u (fun i => a i + b i * t) q else 0) =
        (if expL q = e then coeff u a q else 0) + (if expL q = e then
          ∑ j, b (q j) * minor u (q ∘ j.succAbove) ^ 2 else 0) * t := by
    split
    · exact coeff_affine u a b t q
    · simp
  simp only [expCoeff, h, sum_add_distrib, ← sum_mul]
  ring

end QED.DimReg.LineCone

namespace QED.DimReg.GaussForm

open MvPolynomial QED.DimReg.F3cJet QED.DimReg.PolyJet QED.DimReg.LineCone
open QED.DimReg.LineCont.JetBound QED.DimReg.Sector QED.DimReg.DilVal
open QED.DimReg.ThreeLoop (mellinZeroExtend)

variable {L K N M : ℕ}

/-! ### The degree of the two polynomials -/

theorem isHomogeneous_det {n : ℕ} {A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin K) ℝ)}
    (h : ∀ i j, (A i j).IsHomogeneous 1) : A.det.IsHomogeneous n := by
  rw [det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have h1 := IsHomogeneous.prod univ (fun i => A (σ i) i) (fun _ => 1) fun i _ => h _ _
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2 <;> rw [h2]
  · simpa using h1
  · simpa using h1.neg

theorem isHomogeneous_polyQ (E : GaussForm L K) (i j) : (E.polyQ i j).IsHomogeneous 1 := by
  rw [polyQ, Matrix.sum_apply]
  refine IsHomogeneous.sum _ _ _ fun h _ => ?_
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]
  exact isHomogeneous_C_mul_X _ _

/-- The degree of the sum of the two polynomials is at most `L + 1`. -/
theorem degree_total_le (E : GaussForm L K) (s : ℝ) :
    ∀ β ∈ (total E.polyU (E.phi s)).support, ∑ b, β b ≤ L + 1 := by
  have hU : E.polyU.IsHomogeneous L := isHomogeneous_det fun i j => E.isHomogeneous_polyQ _ _
  have hV : E.polyV.IsHomogeneous (L + 1) := isHomogeneous_det fun i j => E.isHomogeneous_polyQ _ _
  have hΦ : (E.phi s).IsHomogeneous (L + 1) :=
    (hU.mul (IsHomogeneous.sum _ _ _ fun h _ => isHomogeneous_C_mul_X _ _)).add
      (by simpa using (isHomogeneous_C (Fin K) s).mul hV)
  intro β hβ
  have h1 : β ∈ (E.polyU + E.phi s).support := support_map_subset _ _ hβ
  have h2 := le_totalDegree h1
  rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h2
  exact h2.trans ((totalDegree_add _ _).trans
    (max_le (hU.totalDegree_le.trans L.le_succ) hΦ.totalDegree_le))

/-! ### Constants that are affine in a parameter -/

/-- The form with the constants `a + b t`. -/
def affineForm (B : Fin K → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (a b : Fin K → ℝ) (t : ℝ) :
    GaussForm L K := ⟨B, fun h => a h + b h * t⟩

variable {B : Fin K → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} {a b : Fin K → ℝ}

theorem total_affine (B : Fin K → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (a b : Fin K → ℝ)
    (s t : ℝ) : total (affineForm B a b t).polyU ((affineForm B a b t).phi s) =
      total (affineForm B a b 0).polyU ((affineForm B a b 0).phi s) + C (t : ℂ) *
        MvPolynomial.map Complex.ofRealHom ((affineForm B a b 0).polyU * ∑ h, C (b h) * X h) := by
  have hU : (affineForm B a b t).polyU = (affineForm B a b 0).polyU := rfl
  have hV : (affineForm B a b t).polyV = (affineForm B a b 0).polyV := rfl
  have h1 : (affineForm B a b t).phi s = (affineForm B a b 0).phi s +
      C t * ((affineForm B a b 0).polyU * ∑ h, C (b h) * X h) := by
    have h2 : ∑ h, C ((affineForm B a b t).m h) * (X h : MvPolynomial (Fin K) ℝ) =
        ∑ h, C ((affineForm B a b 0).m h) * X h + C t * ∑ h, C (b h) * X h := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun h _ => ?_
      change C (a h + b h * t) * X h = C (a h + b h * 0) * X h + C t * (C (b h) * X h)
      rw [mul_zero, add_zero, C_add, C_mul]
      ring
    rw [phi, phi, h2, hU, hV]
    ring
  rw [total, total, h1, hU]
  simp only [map_add, map_mul, map_C, Complex.ofRealHom_eq_coe]
  ring

theorem support_total_affine (B : Fin K → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (a b : Fin K → ℝ) (s t : ℝ) {β : Fin K →₀ ℕ}
    (h : β ∈ (total (affineForm B a b t).polyU ((affineForm B a b t).phi s)).support) :
    β ∈ (total (affineForm B a b 0).polyU ((affineForm B a b 0).phi s)).support ∨
      β ∈ (MvPolynomial.map Complex.ofRealHom
        ((affineForm B a b 0).polyU * ∑ h, C (b h) * X h)).support := by
  classical
  rw [total_affine] at h
  refine (mem_union.1 (support_add h)).imp_right fun h => ?_
  rw [mem_support_iff, coeff_C_mul] at h
  exact mem_support_iff.2 (right_ne_zero_of_mul h)

/-- The data for the numerators, for constants that are affine in a bounded parameter. -/
noncomputable def affineJet {F : FacetFamily N} {Ω : Type*} {l : Filter Ω}
    (A : WeightFamily.Params F l) (B : Fin K → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (a b : Fin K → ℝ) (s : ℝ) (g : Fin N ↪ Fin K) (T : Ω → ℝ)
    (hT : (fun x => (T x : ℂ)) =O[l] fun _ => (1 : ℂ))
    (hf : ∀ x z, eval (mellinZeroExtend g z) (affineForm B a b (T x)).polyU +
      eval (mellinZeroExtend g z) ((affineForm B a b (T x)).phi s) = (A.fam x).g z) :
    JetParams A K where
  g := g
  P x := total (affineForm B a b (T x)).polyU ((affineForm B a b (T x)).phi s)
  face x z := by rw [eval_total, hf]
  bdd := by
    have h1 : Bdd l fun x => (C (T x : ℂ) : MvPolynomial (Fin K) ℂ) := fun α => by
      classical
      simp only [coeff_C]
      split
      · exact hT
      · exact isBigO_zero _ l
    rw [funext fun x => total_affine B a b s (T x)]
    exact (bdd_const _).add (h1.mul (bdd_const _))
  E := ((total (affineForm B a b 0).polyU ((affineForm B a b 0).phi s)).support.toList ++
    (MvPolynomial.map Complex.ofRealHom
      ((affineForm B a b 0).polyU * ∑ h, C (b h) * X h)).support.toList).map
        fun β : Fin K →₀ ℕ => List.ofFn fun i => β i
  exps x β hβ := by
    refine ⟨List.ofFn fun i => β i, List.mem_map.2 ⟨β, ?_, rfl⟩, funext fun i => ?_⟩
    · rw [List.mem_append, mem_toList, mem_toList]
      exact support_total_affine B a b s (T x) hβ
    · simp [exF, List.getD_eq_getElem?_getD]

/-! ### The bound -/

/-- **The labels of a face as integrals of a family.** `g₀` are all lines, and the labels `n` are
positive on the lines `g` and at most `0` on the other variables. The lines `g` span the loop
momenta, and no photons split off. For `d → 4` along dimensions that are not rational, and for the
parameter `t` near `t₀`, the values are those of the family of the lines `g`. Its coefficients, and
the polynomial in all variables, are affine in `t`. -/
theorem exists_jet_affine {g₀ : Fin M ↪ Fin K} {g : Fin N ↪ Fin K}
    (hg : Set.range g ⊆ Set.range g₀) {u : Fin N → Fin (L + 1) → ℝ}
    (hB : ∀ i, B (g i) = vecMulVec (u i) (u i)) (hb : ∀ i, 0 ≤ b (g i)) {τ t₀ : ℝ} (ht₀ : τ < t₀)
    (ho : ∀ t, τ < t → OnShell u fun i => a (g i) + b (g i) * t)
    (hs : ∀ t, τ < t → Signs u fun i => a (g i) + b (g i) * t)
    (h0 : ∃ b, IsBase (loopPart u) b)
    (hn : NonSplit (loopPart u) (IsHeavy u fun i => a (g i) + b (g i) * t₀) (IsElectron u))
    (hl : ∀ t, τ < t → (affineForm B a b t).Lines g₀ (-1))
    (hv : ∀ d t : ℝ, Irr d → τ < t → (affineForm B a b t).Valued g₀ d (-1))
    {l : Filter ℝ} (hl4 : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    ∃ (A : WeightFamily.Params (lineFamily ((ho t₀ ht₀).kinds (hs t₀ ht₀)) h0 (ho t₀ ht₀).loop hn)
        (l ×ˢ 𝓝 t₀)) (J : JetParams A K), J.g = g ∧ (∀ x, A.y x = x.1) ∧
      (∀ e : List ℕ, ∃ α β : ℝ, ∀ᶠ x in l ×ˢ 𝓝 t₀, A.c x e = α + β * x.2) ∧
      (∃ P₀ P₁ : MvPolynomial (Fin K) ℂ, ∀ᶠ x in l ×ˢ 𝓝 t₀, J.P x = P₀ + C (x.2 : ℂ) * P₁) ∧
      (∀ x, ∃ t, τ < t ∧
        J.P x = total (affineForm B a b t).polyU ((affineForm B a b t).phi (-1))) ∧
      ∀ n : Fin K → ℤ, (∀ i, 1 ≤ n (g i)) → (∀ b ∉ Set.range g, n b ≤ 0) →
        (fun x : ℝ × ℝ => (affineForm B a b x.2).val g₀ x.1 (-1) n) =ᶠ[l ×ˢ 𝓝 t₀] J.jetJ n := by
  classical
  have hK := (ho t₀ ht₀).kinds (hs t₀ ht₀)
  set F := lineFamily hK h0 (ho t₀ ht₀).loop hn with hF
  let α : List ℕ → ℝ := expCoeff u fun i => a (g i)
  let β : List ℕ → ℝ := fun e => (∑ q : Fin (L + 1) → Fin N, if expL q = e then
    ∑ j, b (g (q j)) * minor u (q ∘ j.succAbove) ^ 2 else 0) / (L + 1).factorial
  have hc (t : ℝ) (e : List ℕ) :
      expCoeff u (fun i => a (g i) + b (g i) * t) e = α e + β e * t :=
    expCoeff_affine u (fun i => a (g i)) (fun i => b (g i)) t e
  -- the exponents do not depend on the parameter
  have hPhi (t : ℝ) (ht : τ < t) : (fun q => 0 < coeff u (fun i => a (g i) + b (g i) * t) q) =
      fun q => 0 < coeff u (fun i => a (g i) + b (g i) * t₀) q := funext fun q => propext
    (coeff_pos_iff (a := fun i => a (g i)) (b := fun i => b (g i)) hb
      (fun t ht => (ho t ht).coeff_nonneg (hs t ht) q) ht ht₀)
  have hpos (t : ℝ) (ht : τ < t) : ∀ e ∈ F.G, 0 < α e.1 + β e.1 * t := fun e he => by
    rw [← hc]
    refine (ho t ht).expCoeff_pos (hs t ht) ?_
    rw [hPhi t ht]
    exact he
  obtain ⟨δ, C', hδ, hC, h5⟩ := GaussCert.exists_bounds F.coeff_pos (hpos t₀ ht₀)
  -- the parameters
  let T : ℝ × ℝ → ℝ := fun x => max x.2 ((τ + t₀) / 2)
  have hT (x : ℝ × ℝ) : τ < T x := lt_max_of_lt_right (by linarith)
  have hd : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 t₀) (𝓝 4) := tendsto_fst.mono_right hl4
  have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (l ×ˢ 𝓝 t₀) (𝓝 t₀) := tendsto_snd
  have hT1 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 t₀, T x = x.2 := by
    filter_upwards [hsnd.eventually (lt_mem_nhds (show (τ + t₀) / 2 < t₀ by linarith))] with x hx
    exact max_eq_left hx.le
  have h6 : ∀ᶠ x : ℝ × ℝ in l ×ˢ 𝓝 t₀, ∀ e ∈ F.G, δ * e.2 ≤ α e.1 + β e.1 * T x ∧
      α e.1 + β e.1 * T x ≤ C' * e.2 := by
    filter_upwards [hsnd.eventually h5, hT1] with x hx hx'
    rwa [hx']
  let A : WeightFamily.Params F (l ×ˢ 𝓝 t₀) :=
    { c := fun x e => α e + β e * T x
      pos := fun x => hpos _ (hT x)
      y := fun x => (x.1 : ℂ)
      tendsto := by
        have := (Complex.continuous_ofReal.tendsto 4).comp hd
        rwa [Complex.ofReal_ofNat] at this
      irr := tendsto_fst.eventually hi
      δ := δ
      C := C'
      δ_pos := hδ
      C_pos := hC
      lower := h6.mono fun x hx e he => (hx e he).1
      upper := h6.mono fun x hx e he => (hx e he).2 }
  have hTO : (fun x => (T x : ℂ)) =O[l ×ˢ 𝓝 t₀] fun _ => (1 : ℂ) := by
    have h7 : Tendsto (fun x : ℝ × ℝ => ((x.2 : ℝ) : ℂ)) (l ×ˢ 𝓝 t₀) (𝓝 (t₀ : ℂ)) :=
      (Complex.continuous_ofReal.tendsto t₀).comp hsnd
    exact (h7.isBigO_one ℂ).congr' (hT1.mono fun x hx => by beta_reduce; rw [hx]) .rfl
  -- the two polynomials on the lines `g`
  have hU (t : ℝ) (z : Fin N → ℝ) : eval (mellinZeroExtend g z) (affineForm B a b t).polyU =
      (∑ i, z i • vecMulVec (loopPart u i) (loopPart u i)).det := by
    rw [eval_polyU, loopBlock_Q_extend (E := affineForm B a b t) hB]
  have hΦ (t : ℝ) (ht : τ < t) (z : Fin N → ℝ) :
      eval (mellinZeroExtend g z) ((affineForm B a b t).phi (-1)) =
        wEval (fun e => α e + β e * t) (toN (termsPhi fun q =>
          0 < coeff u (fun i => a (g i) + b (g i) * t₀) q)) z := by
    rw [← hPhi t ht, ← funext (hc t), (ho t ht).eval_termsPhi (hs t ht), eval_phi, hU, eval_polyV,
      Q_extend]
    have h7 : ∑ h, (affineForm B a b t).m h * mellinZeroExtend g z h =
        ∑ i, z i * (a (g i) + b (g i) * t) := by
      exact (sum_congr rfl fun h _ => mul_comm _ _).trans
        (sum_extend_mul (g := g) z (affineForm B a b t).m)
    have h8 : ∑ i, z i • (affineForm B a b t).B (g i) = ∑ i, z i • vecMulVec (u i) (u i) :=
      sum_congr rfl fun i _ => by rw [show (affineForm B a b t).B (g i) = _ from hB i]
    rw [h7, h8]
    ring
  let J := affineJet A B a b (-1) g T hTO fun x z => by
    rw [hΦ _ (hT x), hU, ← eval_termsU (m := fun i => a (g i) + b (g i) * T x), funext (hc (T x))]
    simp only [wEval, ← List.sum_append, ← List.map_append]
    rfl
  refine ⟨A, J, rfl, fun x => rfl, fun e => ⟨α e, β e, ?_⟩,
    ⟨total (affineForm B a b 0).polyU ((affineForm B a b 0).phi (-1)),
      MvPolynomial.map Complex.ofRealHom ((affineForm B a b 0).polyU * ∑ h, C (b h) * X h), ?_⟩,
    fun x => ⟨T x, hT x, rfl⟩, fun n hn1 hoff => ?_⟩
  · filter_upwards [hT1] with x hx
    change α e + β e * T x = _
    rw [hx]
  · filter_upwards [hT1] with x hx
    change total (affineForm B a b (T x)).polyU ((affineForm B a b (T x)).phi (-1)) = _
    rw [hx, total_affine]
  filter_upwards [hT1, tendsto_fst.eventually hi,
    hd.eventually (lt_mem_nhds (show (0 : ℝ) < 4 by norm_num))] with x hx1 hx2 hx3
  have hx : τ < x.2 := hx1 ▸ hT x
  refine val_eq_jetJ J hg (hl x.2 hx) (hv x.1 x.2 hx2 hx) (face_of_signs (fun z hz => ?_)
    fun z hz => ?_) rfl (degree_total_le _ _) hx3 hx2 rfl ?_ hn1 hoff
  · change 0 < eval (mellinZeroExtend g z) (affineForm B a b x.2).polyU
    rw [eval_polyU]
    exact det_loopBlock_pos (E := affineForm B a b x.2) hB h0 (mem_orth.1 hz)
  · change 0 ≤ eval (mellinZeroExtend g z) ((affineForm B a b x.2).phi (-1))
    rw [hΦ _ hx, wEval]
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (mul_pos (hpos x.2 hx e (List.mem_append_right _ he))
      (Sector.mono_pos _ (mem_orth.1 hz))).le
  · change total (affineForm B a b (T x)).polyU ((affineForm B a b (T x)).phi (-1)) = _
    rw [hx1]

/-- The rows of a family of lines whose slacks vanish have at most the rank `L`. -/
theorem lineFamily_rank {v : Fin N → Fin L → ℝ} {Hv El : Fin N → Prop}
    {Phi : (Fin (L + 1) → Fin N) → Prop} (hK : Kinds v Hv El Phi) (h0 : ∃ b, IsBase v b)
    (hlp : ∀ i, v i ≠ 0) (hn : NonSplit v Hv El) (n : Fin N → ℤ) (j : ℕ)
    (hn' : ∀ i, 1 ≤ n i) (h7 : ∀ w ∈ (lineFamily hK h0 hlp hn).U, 0 ≤ slack4 N w n j)
    (h8 : ∀ w ∈ (lineFamily hK h0 hlp hn).U,
      FacetFamily.isDeg N (lineFamily hK h0 hlp hn).Lp w = true → 1 ≤ slack4 N w n j) :
    Module.finrank ℝ (Submodule.span ℝ (zeroRows (lineFamily hK h0 hlp hn).U n j)) ≤ L := by
  refine lineFamily_finrank_le hK h0 hlp hn hn' h7 ?_
  have h9 := h8 (rowL (fun _ => -1) (L + 1)) (mem_allRows.2 ⟨_, _,
    ⟨fun i => by norm_num, by omega, by omega⟩, good_total h0, rfl⟩) (by
      simp only [FacetFamily.isDeg, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        rowL_getD, rowL_getD_last]
      exact ⟨fun _ _ => trivial, by simp [lineFamily]⟩)
  simp only [slack4, rowL_getD, rowL_getD_last, neg_mul, one_mul, sum_neg_distrib] at h9
  omega

/-- **The order of the pole of a label.** `g₀` are all lines, and the label `n` is positive on the
lines `g` and at most `0` on the other variables. The lines `g` span the loop momenta, and no
photons split off. Then the value is `O((d - 4) ^ (-L))` for `d → 4` along dimensions that are not
rational, locally uniformly in the parameter. -/
theorem isBigO_val_affine {g₀ : Fin M ↪ Fin K} {g : Fin N ↪ Fin K}
    (hg : Set.range g ⊆ Set.range g₀) {u : Fin N → Fin (L + 1) → ℝ}
    (hB : ∀ i, B (g i) = vecMulVec (u i) (u i)) (hb : ∀ i, 0 ≤ b (g i)) {τ t₀ : ℝ} (ht₀ : τ < t₀)
    (ho : ∀ t, τ < t → OnShell u fun i => a (g i) + b (g i) * t)
    (hs : ∀ t, τ < t → Signs u fun i => a (g i) + b (g i) * t)
    (h0 : ∃ b, IsBase (loopPart u) b)
    (hn : NonSplit (loopPart u) (IsHeavy u fun i => a (g i) + b (g i) * t₀) (IsElectron u))
    (hl : ∀ t, τ < t → (affineForm B a b t).Lines g₀ (-1))
    (hv : ∀ d t : ℝ, Irr d → τ < t → (affineForm B a b t).Valued g₀ d (-1))
    {n : Fin K → ℤ} (hn1 : ∀ i, 1 ≤ n (g i)) (hoff : ∀ b ∉ Set.range g, n b ≤ 0)
    {l : Filter ℝ} (hl4 : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) :
    (fun x : ℝ × ℝ => (affineForm B a b x.2).val g₀ x.1 (-1) n) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ L := by
  obtain ⟨A, J, hJ, hy, -, -, -, h⟩ :=
    exists_jet_affine hg hB hb ht₀ ho hs h0 hn hl hv hl4 hi
  refine (J.isBigO_jetJ_of_bound (fun m j hm => A.isBigO_normJ_of_rank
    (lineFamily_rank _ _ _ _) hm j) (n := n) (by rwa [hJ])).congr' (h n hn1 hoff).symm ?_
  exact .of_forall fun x => by beta_reduce; rw [hy]

end QED.DimReg.GaussForm

end
