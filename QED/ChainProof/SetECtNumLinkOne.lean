/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtNumLinkProj

/-!
# The one-loop skeleton: from the projected integrand to `seCtOne`

For an open-line graph with one loop whose line is the one-loop vertex with no, one or two
`fermionCt` insertions, the projected integrand is `linkOneK Q ℓ` times the numerator `seCtOne` of
`QED/ThreeLoopE/SetECtNumDefs.lean` at the photon momentum `k = -ℓ` (`link_one_zero`,
`link_one_insert`, `link_one_two`). The vertex weights `w` are `1` for `gauge` and `δ₁` for
`gaugeCt`.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.ChainProof.SetECtLine

namespace QED.ChainProof.SetECtNumLink

open QED.TwoLoop.Insertion (photonScalar)
open QED.ChainProof.SetEEnum (seIns1 seIns)

/-- The Pauli–Villars photon factor times `k²`, at the momentum `m k`; this is `1/m²` for
`m_γ = 0` and `Λ → ∞`. -/
noncomputable def linkPhot (Q : Params) (k : Fin 4 → ℝ) : ℂ :=
  dotV (cx k) (cx k) * photonScalar Q.mγ Q.Λ 0 (Q.m • k)

/-- The factor of the one-loop graphs. -/
noncomputable def linkOneK (Q : Params) (ℓ : Fin 4 → ℝ) : ℂ :=
  (Q.e : ℂ) ^ 3 * ((2 * Real.pi) ^ 4 * (Q.m : ℂ) ^ 2)⁻¹ * linkPhot Q ℓ

/-- A `gauge` vertex with weight `1`, or a `gaugeCt` vertex with weight `δ₁`. -/
def IsWeight (Q : Params) (k : Wick.VertexKind) (w : ℂ) : Prop :=
  (k = .gauge ∧ w = 1) ∨ (k = .gaugeCt ∧ w = Q.δ₁)

theorem vtxD_of_isWeight {Q : Params} {k : Wick.VertexKind} {w : ℂ} (h : IsWeight Q k w)
    (ν : Fin 4) (c : ℝ) (κ : Fin 4 → ℝ) (a : Fin 3) :
    vtxD Q k ν c κ a = (I * Q.e) • TrivSqZeroExt.inl (w • gamma ν) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [one_smul, ← TrivSqZeroExt.inl_smul]
    rfl
  · rw [← TrivSqZeroExt.inl_smul, smul_smul]
    simp only [vtxD]
    push_cast
    congr 2
    ring

theorem cx_neg_mom (ℓ : Fin 4 → ℝ) : sdUnitRestMomentum - cx (-ℓ) = cx (restU + ℓ) := by
  rw [← cx_restU]
  funext μ
  simp [cx]

theorem dotV_cx_neg (k : Fin 4 → ℝ) : dotV (cx (-k)) (cx (-k)) = dotV (cx k) (cx k) := by
  simp [dotV, cx]

theorem photonScalar_neg (mγ Λ ε : ℝ) (k : Fin 4 → ℝ) :
    photonScalar mγ Λ ε (-k) = photonScalar mγ Λ ε k := by
  simp [photonScalar, Minkowski.dot]

/-! ### The one-loop line -/

/-- The vertices of the one-loop line. -/
noncomputable def oneVert (w : Fin 3 → ℂ) (r : Fin 1 → Fin 4) (μ : Fin 4) (i : Fin 3) : SeCtDual :=
  TrivSqZeroExt.inl (w i • gamma (if i = 1 then μ else r 0))

theorem seCtLine_one (w : Fin 3 → ℂ) (S : Fin 2 → SeCtDual) (r : Fin 1 → Fin 4) (μ : Fin 4) :
    seCtLine seCtOrd1 0 w S r μ =
      oneVert w r μ 2 * S 1 * oneVert w r μ 1 * S 0 * oneVert w r μ 0 := by
  simp only [seCtLine, List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl

/-- The coefficient of a propagator in units of `m`. -/
noncomputable def propB (Q : Params) : ℂ := (1 / I) * (Q.m : ℂ)⁻¹

theorem propB_mul {Q : Params} (hm : Q.m ≠ 0) : propB Q * (-I * Q.m) = -1 := by
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hI : I ≠ 0 := I_ne_zero
  unfold propB
  field_simp

/-- The merging of insertions on the one-loop line. -/
theorem dualProd_one_insert (l : Fin 2) (α b x : ℂ) (hb : b * x = -1) (G : Fin 4 → SeCtDual)
    (g : Fin 3 → SeCtDual) (E : Fin 3 → SeCtDual) (P : Fin 2 → SeCtDual) (X : SeCtDual)
    (hG : ∀ i, G ((seIns1 l).succAbove i) = α • g i) (hX : G (seIns1 l) = x • X)
    (hE : ∀ i, E i = b • P (l.predAbove i)) :
    dualProd 3 G E = (α ^ 3 * b ^ 2) •
      (g 2 * (if l = 1 then -(P 1 * X * P 1) else P 1) * g 1 *
        (if l = 0 then -(P 0 * X * P 0) else P 0) * g 0) := by
  have h0 := hG 0; have h1 := hG 1; have h2 := hG 2
  have e0 := hE 0; have e1 := hE 1; have e2 := hE 2
  have hs : α ^ 3 * b ^ 3 * x = -(α ^ 3 * b ^ 2) := by linear_combination α ^ 3 * b ^ 2 * hb
  fin_cases l
  · change G 0 = _ at h0; change G 2 = _ at h1; change G 3 = _ at h2; change G 1 = _ at hX
    change E 0 = b • P 0 at e0; change E 1 = b • P 0 at e1; change E 2 = b • P 1 at e2
    change G 3 * E 2 * G 2 * E 1 * G 1 * E 0 * G 0 =
      (α ^ 3 * b ^ 2) • (g 2 * P 1 * g 1 * -(P 0 * X * P 0) * g 0)
    rw [h0, h1, h2, hX, e0, e1, e2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, neg_mul, mul_neg, smul_neg]
    rw [← neg_smul, ← hs]
    congr 1; ring
  · change G 0 = _ at h0; change G 1 = _ at h1; change G 3 = _ at h2; change G 2 = _ at hX
    change E 0 = b • P 0 at e0; change E 1 = b • P 1 at e1; change E 2 = b • P 1 at e2
    change G 3 * E 2 * G 2 * E 1 * G 1 * E 0 * G 0 =
      (α ^ 3 * b ^ 2) • (g 2 * -(P 1 * X * P 1) * g 1 * P 0 * g 0)
    rw [h0, h1, h2, hX, e0, e1, e2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, neg_mul, mul_neg, smul_neg]
    rw [← neg_smul, ← hs]
    congr 1; ring

/-- The factors of the one-loop graphs combine to `linkOneK`. -/
theorem oneK_eq (Q : Params) (hm : Q.m ≠ 0) (ℓ : Fin 4 → ℝ) (hk : dotV (cx ℓ) (cx ℓ) ≠ 0)
    (T : ℂ) :
    (((2 * Real.pi) ^ (4 * 1) : ℝ) : ℂ)⁻¹ * ((1 / I) * photonScalar Q.mγ Q.Λ 0 (Q.m • ℓ)) *
        ((I * Q.e) ^ 3 * propB Q ^ 2) * T =
      linkOneK Q ℓ * ((dotV (cx (-ℓ)) (cx (-ℓ)))⁻¹ * T) := by
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : I ≠ 0 := I_ne_zero
  rw [dotV_cx_neg]
  unfold linkOneK linkPhot propB
  push_cast
  field_simp

variable {n : ℕ} {κ : Fin (n + 1) → Wick.VertexKind}

/-- The routing data of a one-loop graph: the loop momentum `ℓ` runs along the electron line. -/
structure OneRoute {C : Contraction 1 1 κ} (O : OpenData C 1) (row : Line C → Fin 1 → ℤ)
    (ext : Line C → Fin 2 → ℤ) (side : Fin n → Bool) : Prop where
  hside : ∀ i, ext (.inl (O.line i)) = if side i then ![0, 1] else ![1, 0]
  hphot : ext (.inr (O.phot 0)) = ![0, 0]
  hrow : ∀ i, row (.inl (O.line i)) 0 = 1
  hrow' : row (.inr (O.phot 0)) 0 = 1 ∨ row (.inr (O.phot 0)) 0 = -1

/-- The one-loop form of `OpenData.linkProj_eq_seCtTrace`. -/
theorem link_one {C : Contraction 1 1 κ} {O : OpenData C 1} {row : Line C → Fin 1 → ℤ}
    {ext : Line C → Fin 2 → ℤ} {side : Fin n → Bool} (R : OneRoute O row ext side) (Q : Params)
    (hm : Q.m ≠ 0) (hε : Q.ε = 0) (ℓ : Fin 4 → ℝ) (hk : dotV (cx ℓ) (cx ℓ) ≠ 0)
    (hD : dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0) (w : Fin 3 → ℂ) (ν : Fin 2 → ℕ)
    (h : ∀ a μ r, O.dualLine Q (fun i => OpenData.coef (side i)) (fun _ => restU + ℓ) a μ r =
      ((I * Q.e) ^ 3 * propB Q ^ 2) • seCtLine seCtOrd1 0 w
        (fun i => seCtSlot Q.δ₂ Q.δm (seCtCoeff 0 i) (cx (restU + ℓ)) a (ν i)) r μ) :
    linkProj Q.m (linkIntegrand Q C row ext fun _ => Q.m • ℓ) =
      linkOneK Q ℓ * seCtOne w ν Q.δ₂ Q.δm (cx (-ℓ)) := by
  have hb := O.linkProj_eq_seCtTrace Q hm hε row ext (fun _ => ℓ) side (fun _ => restU + ℓ)
    (fun _ => row (.inr (O.phot 0)) 0 • ℓ) R.hside
    (fun c => by obtain rfl := Subsingleton.elim c 0; exact R.hphot)
    (fun i => by rw [Fin.sum_univ_one, R.hrow, one_smul])
    (fun c => by obtain rfl := Subsingleton.elim c 0; rw [Fin.sum_univ_one]) (fun _ => hD)
    seCtOrd1 0 w _ _ h
  have hph : photonScalar Q.mγ Q.Λ 0 (Q.m • row (.inr (O.phot 0)) 0 • ℓ) =
      photonScalar Q.mγ Q.Λ 0 (Q.m • ℓ) := by
    rcases R.hrow' with h | h
    · rw [h, one_smul]
    · rw [h, neg_one_smul, smul_neg, photonScalar_neg]
  rw [hb, Fin.prod_univ_one, hph, oneK_eq Q hm ℓ hk]
  simp only [seCtOne, cx_neg_mom]

theorem coef_eq (j : Fin 1) (i : Fin 2) :
    ((OpenData.coef (decide (i = 1)) : ℝ) : ℂ) = seCtCoeff j i := by
  obtain rfl := Subsingleton.elim j 0
  fin_cases i <;> simp [OpenData.coef, seCtCoeff]

/-- **No insertion.** -/
theorem link_one_zero {κ : Fin 3 → Wick.VertexKind} {C : Contraction 1 1 κ} {O : OpenData C 1}
    {row : Line C → Fin 1 → ℤ} {ext : Line C → Fin 2 → ℤ}
    (R : OneRoute O row ext fun i => decide (i = 1)) (hx : ∀ i, O.ord i = O.x0.1 ↔ i = 1)
    (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (ℓ : Fin 4 → ℝ) (hk : dotV (cx ℓ) (cx ℓ) ≠ 0)
    (hD : dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0) (w : Fin 3 → ℂ)
    (hw : ∀ i, IsWeight Q (κ (O.ord i)) (w i)) :
    linkProj Q.m (linkIntegrand Q C row ext fun _ => Q.m • ℓ) =
      linkOneK Q ℓ * seCtOne w 0 Q.δ₂ Q.δm (cx (-ℓ)) := by
  refine link_one R Q hm hε ℓ hk hD w 0 fun a μ r => ?_
  have hG : ∀ i c q, vtxD Q (κ (O.ord i)) (O.lab μ r (O.ord i)) c q a =
      (I * Q.e) • oneVert w r μ i := fun i c q => by
    rw [vtxD_of_isWeight (hw i), OpenData.lab, oneVert]
    simp only [hx, Subsingleton.elim (O.tag _) 0]
  rw [seCtLine_one]
  unfold OpenData.dualLine
  simp only [hG, coef_eq 0]
  change (I * Q.e) • oneVert w r μ 2 * (propB Q • seCtProp (seCtCoeff 0 1) _ a) *
    (I * Q.e) • oneVert w r μ 1 * (propB Q • seCtProp (seCtCoeff 0 0) _ a) *
      (I * Q.e) • oneVert w r μ 0 = _ • (_ * seCtProp (seCtCoeff 0 1) _ a * _ *
        seCtProp (seCtCoeff 0 0) _ a * _)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- **One insertion on the line `l`.** -/
theorem link_one_insert {κ : Fin 4 → Wick.VertexKind} {C : Contraction 1 1 κ} {O : OpenData C 1}
    {row : Line C → Fin 1 → ℤ} {ext : Line C → Fin 2 → ℤ} (l : Fin 2)
    (R : OneRoute O row ext fun i => decide (l.predAbove i = 1))
    (hx : ∀ i, O.ord ((seIns1 l).succAbove i) = O.x0.1 ↔ i = 1)
    (hct : κ (O.ord (seIns1 l)) = .fermionCt)
    (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (ℓ : Fin 4 → ℝ) (hk : dotV (cx ℓ) (cx ℓ) ≠ 0)
    (hD : dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0) (w : Fin 3 → ℂ)
    (hw : ∀ i, IsWeight Q (κ (O.ord ((seIns1 l).succAbove i))) (w i)) :
    linkProj Q.m (linkIntegrand Q C row ext fun _ => Q.m • ℓ) =
      linkOneK Q ℓ * seCtOne w (Pi.single l 1) Q.δ₂ Q.δm (cx (-ℓ)) := by
  refine link_one R Q hm hε ℓ hk hD w _ fun a μ r => ?_
  have hG : ∀ i c q, vtxD Q (κ (O.ord ((seIns1 l).succAbove i)))
      (O.lab μ r (O.ord ((seIns1 l).succAbove i))) c q a =
      (I * Q.e) • oneVert w r μ i := fun i c q => by
    rw [vtxD_of_isWeight (hw i), OpenData.lab, oneVert]
    simp only [hx, Subsingleton.elim (O.tag _) 0]
  have hX : ∀ ν, vtxD Q (κ (O.ord (seIns1 l))) ν
      (OpenData.prev (-1 / 2) (fun i => OpenData.coef (decide (l.predAbove i = 1))) (seIns1 l))
      (OpenData.prev restU (fun _ : Fin 3 => restU + ℓ) (seIns1 l)) a =
      (-I * Q.m) • seCtIns Q.δ₂ Q.δm (seCtCoeff 0 l) (cx (restU + ℓ)) a := fun ν => by
    rw [hct, mul_smul, ← coef_eq 0]
    fin_cases l <;> rfl
  rw [seCtLine_one]
  refine (dualProd_one_insert l (I * Q.e) (propB Q) (-I * Q.m) (propB_mul hm) _ (oneVert w r μ) _
    (fun i => seCtProp (seCtCoeff 0 i) (cx (restU + ℓ)) a) _ (fun i => hG i _ _) (hX _)
    fun i => by rw [← coef_eq 0]; rfl).trans ?_
  congr 1
  fin_cases l <;> simp [seCtSlot]

/-- **Two insertions**, `ν 0` of them on the incoming line. -/
theorem link_one_two {κ : Fin 5 → Wick.VertexKind} {C : Contraction 1 1 κ} {O : OpenData C 1}
    {row : Line C → Fin 1 → ℤ} {ext : Line C → Fin 2 → ℤ} (s : Fin 3)
    (R : OneRoute O row ext fun i => decide ((![3, 2, 1] s : Fin 5) ≤ i.castSucc))
    (hx : ∀ i, O.ord (SetEEnum.sePosFF s i) = O.x0.1 ↔ i = 1)
    (hκ : ∀ i, κ (O.ord i) = SetEEnum.seKFF s i)
    (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (ℓ : Fin 4 → ℝ) (hk : dotV (cx ℓ) (cx ℓ) ≠ 0)
    (hD : dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0) :
    linkProj Q.m (linkIntegrand Q C row ext fun _ => Q.m • ℓ) =
      linkOneK Q ℓ * seCtOneFF s Q.δ₂ Q.δm (cx (-ℓ)) := by
  refine link_one R Q hm hε ℓ hk hD 1 _ fun a μ r => ?_
  generalize restU + ℓ = p
  have hG : ∀ i c q, vtxD Q (κ (O.ord (SetEEnum.sePosFF s i)))
      (O.lab μ r (O.ord (SetEEnum.sePosFF s i))) c q a = (I * Q.e) • oneVert 1 r μ i :=
    fun i c q => by
      rw [vtxD_of_isWeight (w := 1) (.inl ⟨by rw [hκ, seKFF_pos], rfl⟩), OpenData.lab, oneVert]
      simp only [hx, Subsingleton.elim (O.tag _) 0, Pi.one_apply]
  have hX : ∀ i ν c, κ (O.ord i) = .fermionCt → vtxD Q (κ (O.ord i)) ν c p a =
      (-I * Q.m) • seCtIns Q.δ₂ Q.δm c (cx p) a := fun i ν c h => by
    rw [h, mul_smul]; rfl
  have c0 : ((OpenData.coef false : ℝ) : ℂ) = seCtCoeff (0 : Fin 1) 0 := coef_eq 0 0
  have c1 : ((OpenData.coef true : ℝ) : ℂ) = seCtCoeff (0 : Fin 1) 1 := coef_eq 0 1
  have hb := propB_mul hm
  have hs : (I * Q.e) ^ 3 * propB Q ^ 4 * (-I * Q.m) ^ 2 = (I * Q.e) ^ 3 * propB Q ^ 2 := by
    linear_combination (I * Q.e) ^ 3 * propB Q ^ 2 * (propB Q * (-I * Q.m) - 1) * hb
  have g0 := hG 0; have g1 := hG 1; have g2 := hG 2
  rw [seCtLine_one]
  unfold OpenData.dualLine
  fin_cases s
  · have x1 := fun ν c => hX 1 ν c (hκ 1)
    have x2 := fun ν c => hX 2 ν c (hκ 2)
    change ∀ c q, vtxD Q (κ (O.ord 0)) (O.lab μ r (O.ord 0)) c q a = _ at g0
    change ∀ c q, vtxD Q (κ (O.ord 3)) (O.lab μ r (O.ord 3)) c q a = _ at g1
    change ∀ c q, vtxD Q (κ (O.ord 4)) (O.lab μ r (O.ord 4)) c q a = _ at g2
    change vtxD Q (κ (O.ord 4)) (O.lab μ r (O.ord 4)) _ _ a *
        (propB Q • seCtProp (OpenData.coef true) (cx p) a) *
      vtxD Q (κ (O.ord 3)) (O.lab μ r (O.ord 3)) _ _ a *
        (propB Q • seCtProp (OpenData.coef false) (cx p) a) *
      vtxD Q (κ (O.ord 2)) (O.lab μ r (O.ord 2)) (OpenData.coef false) p a *
        (propB Q • seCtProp (OpenData.coef false) (cx p) a) *
      vtxD Q (κ (O.ord 1)) (O.lab μ r (O.ord 1)) (OpenData.coef false) p a *
        (propB Q • seCtProp (OpenData.coef false) (cx p) a) *
      vtxD Q (κ (O.ord 0)) (O.lab μ r (O.ord 0)) _ _ a =
      _ • (_ * seCtSlot _ _ (seCtCoeff 0 1) _ a 0 * _ * seCtSlot _ _ (seCtCoeff 0 0) _ a 2 * _)
    rw [g0, g1, g2, x1, x2, c0, c1, ← hs]
    simp only [seCtSlot, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, neg_mul, mul_neg,
      neg_neg]
    congr 1; ring
  · have x1 := fun ν c => hX 1 ν c (hκ 1)
    have x2 := fun ν c => hX 3 ν c (hκ 3)
    change ∀ c q, vtxD Q (κ (O.ord 0)) (O.lab μ r (O.ord 0)) c q a = _ at g0
    change ∀ c q, vtxD Q (κ (O.ord 2)) (O.lab μ r (O.ord 2)) c q a = _ at g1
    change ∀ c q, vtxD Q (κ (O.ord 4)) (O.lab μ r (O.ord 4)) c q a = _ at g2
    change vtxD Q (κ (O.ord 4)) (O.lab μ r (O.ord 4)) _ _ a *
        (propB Q • seCtProp (OpenData.coef true) (cx p) a) *
      vtxD Q (κ (O.ord 3)) (O.lab μ r (O.ord 3)) (OpenData.coef true) p a *
        (propB Q • seCtProp (OpenData.coef true) (cx p) a) *
      vtxD Q (κ (O.ord 2)) (O.lab μ r (O.ord 2)) _ _ a *
        (propB Q • seCtProp (OpenData.coef false) (cx p) a) *
      vtxD Q (κ (O.ord 1)) (O.lab μ r (O.ord 1)) (OpenData.coef false) p a *
        (propB Q • seCtProp (OpenData.coef false) (cx p) a) *
      vtxD Q (κ (O.ord 0)) (O.lab μ r (O.ord 0)) _ _ a =
      _ • (_ * seCtSlot _ _ (seCtCoeff 0 1) _ a 1 * _ * seCtSlot _ _ (seCtCoeff 0 0) _ a 1 * _)
    rw [g0, g1, g2, x1, x2, c0, c1, ← hs]
    simp only [seCtSlot, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, neg_mul, mul_neg,
      neg_neg]
    congr 1; ring
  · have x1 := fun ν c => hX 2 ν c (hκ 2)
    have x2 := fun ν c => hX 3 ν c (hκ 3)
    change ∀ c q, vtxD Q (κ (O.ord 0)) (O.lab μ r (O.ord 0)) c q a = _ at g0
    change ∀ c q, vtxD Q (κ (O.ord 1)) (O.lab μ r (O.ord 1)) c q a = _ at g1
    change ∀ c q, vtxD Q (κ (O.ord 4)) (O.lab μ r (O.ord 4)) c q a = _ at g2
    change vtxD Q (κ (O.ord 4)) (O.lab μ r (O.ord 4)) _ _ a *
        (propB Q • seCtProp (OpenData.coef true) (cx p) a) *
      vtxD Q (κ (O.ord 3)) (O.lab μ r (O.ord 3)) (OpenData.coef true) p a *
        (propB Q • seCtProp (OpenData.coef true) (cx p) a) *
      vtxD Q (κ (O.ord 2)) (O.lab μ r (O.ord 2)) (OpenData.coef true) p a *
        (propB Q • seCtProp (OpenData.coef true) (cx p) a) *
      vtxD Q (κ (O.ord 1)) (O.lab μ r (O.ord 1)) _ _ a *
        (propB Q • seCtProp (OpenData.coef false) (cx p) a) *
      vtxD Q (κ (O.ord 0)) (O.lab μ r (O.ord 0)) _ _ a =
      _ • (_ * seCtSlot _ _ (seCtCoeff 0 1) _ a 2 * _ * seCtSlot _ _ (seCtCoeff 0 0) _ a 0 * _)
    rw [g0, g1, g2, x1, x2, c0, c1, ← hs]
    simp only [seCtSlot, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, neg_mul, mul_neg,
      neg_neg]
    congr 1; ring

end QED.ChainProof.SetECtNumLink

end
