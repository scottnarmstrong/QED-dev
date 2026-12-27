/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Readings
public import QED.FourLoop.Groups.ShareBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence and uniqueness of a share when level one is itself a share

`Shares/Readings.lean` proves that every pair of proper selections has exactly one share, for
counterterms renormalized on shell through order `e⁴`. The proof uses only that the electron
counterterms of the levels `0` and `1` are the same for the electron and its Pauli–Villars partners
(`PowerCounting.Uniform (flavors P) D 2`). This file states the result with this weaker assumption.
It then also holds if the level-`1` counterterms are replaced by a part of them, for example by the
share of the second-order vacuum polarization. The steps are those of `Shares/Readings.lean`.
-/

@[expose] public section
namespace QED.FourLoop.Shares.Weak
noncomputable section
open scoped Classical
open MeasureTheory Filter Topology Matrix Complex
open QED.Graded QED.GradedProof QED.GradedProof.GEx2
open QED.WickModel (Params Contraction IsOnePI fermionSign)
open QED.Numerical.Level QED.OrderNine QED.PowerCounting QED.PowerCounting.Plane
open QED.PowerCounting.Source (spinPair spin_action self_admits act_one act_empty mul_curve OnShell
  temporal temporal_eq)
open QED.PowerCounting.RealForm QED.PowerCounting.Frame
open QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.GradedProof.SE2Real QED.ChainProof.SetANestedAt QED.Dirac QED.OneLoop
open Minkowski (dot dot_eq)
open scoped ComplexConjugate Matrix.Norms.Operator

variable {P : Params} {D : Ct} {p : Vec} {S : Selection 1 0} {V : Selection 1 1}

/-! ### The passage to the limit with the weaker assumption -/

theorem ninth_of {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
    {g : Grading κ} (hU : Uniform (flavors P) D 2) (hc : IsOnePI C) (hn : 0 < nf)
    (hg : gradedOrder κ g ≤ 9) : Shared (flavors P) D g C :=
  sufficient (flavors P) D hU hc (.inl ⟨hn,by omega⟩)

theorem passage_of {N : ℕ} {κ : Fin N → Wick.VertexKind} {B : Contraction 1 0 κ}
    (hp : Regulated P) (hU : Uniform (flavors P) D 2)
    (hc : IsOnePI B) {g : Grading κ} (hg : gradedOrder κ g ≤ 9)
    (h : -(P.m + collar P)^2 < dot p p) (a b : Fin 4) :
    Passage (L:=n B) (fun ε =>
      VertexReduction.density {P with ε} (flavors P) D B g ![p] ![p] ![] ![a] ![b] ![])
      (density0 P D B g ![p] ![p] ![] ![a] ![b] ![]) :=
  chosen_passage _ _ _ hp (.of_one hc (by decide))
    (ninth_of hU hc (by decide) hg) (self_clear hp hc ((size_le g).trans hg) h)

theorem selected_of {p' p : Vec} {M : RealMat} {A B : Mat}
    (hp : Regulated P) (hU : Uniform (flavors P) D 2) (Sel : Plane.Selector)
    {K : ℕ} (hk : K ≤ 9)
    (hs : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    (h : IsSpinLift M A B) (hr : Network.VertexRegion P p' p) (μ : Idx) :
    A * vertex0 P D Sel K (M *ᵥ p') (M *ᵥ p) μ * B = vecAct M (vertex0 P D Sel K p' p) μ := by
  refine Plane.sandwich Sel h (chosen_sum Sel ?_) μ
  intro N κ C g hg hc
  have hi := hs C g hg hc
  exact Plane.contraction hp hi (ninth_of hU hi (by decide) (hg.le.trans hk)) h hr

theorem family_of {p' p : Vec} (hp : Regulated P) (hU : Uniform (flavors P) D 2)
    (Sel : Plane.Selector) {K : ℕ} (hk : K ≤ 9)
    (hh : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    (hs : Nearby P.m (interval P 9) p' p) :
    IsFamilyVertexLimit P (flavors P) D Sel K p' p (vertex0 P D Sel K p' p) := by
  intro μ i j
  unfold familyVertex vertex0
  simp only [Matrix.of_apply]
  refine Tendsto.const_mul _ (selected_pass Sel ?_)
  intro N κ C g hg hc
  have hi := hh C g hg hc
  exact (chosen_passage _ _ _ hp (.of_one hi (by decide))
    (ninth_of hU hi (by decide) (hg.le.trans hk))
    (small_transfer hp hi ((size_le g).trans (hg.le.trans hk)) (by decide) hs)).limit

theorem vertex_of {p' p : Vec} (hp : Regulated P) (hU : Uniform (flavors P) D 2)
    (Sel : Plane.Selector) {k : ℕ} (hk : k ≤ 9)
    (hs : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = k → Sel C g → IsOnePI C)
    (hr : Network.VertexRegion P p' p) (μ : Idx) :
    sharp (vertex0 P D Sel k p' p μ) = vertex0 P D Sel k p' p μ := by
  have hx : Fixed (chosenEntries P D Sel k
      (fun _ => p') (fun _ => p) (fun _ => p'-p)) := by
    apply RealForm.selected
    intro N κ C g hg hc
    have hi := hs C g hg hc
    exact conjugate hp (.of_one hi (by decide)) (ninth_of hU hi (by decide) (hg.le.trans hk))
      (Plane.vertex_admits hp hi hr)
  refine Matrix.ext fun i j => ?_
  have he := hx (embed (i,j,μ))
  unfold transform RealForm.mirror at he
  rw [← embed.sum_comp] at he
  simp only [Fintype.sum_prod_type,embed_action] at he
  exact (vertex_sum (vertex0 P D Sel k p' p) μ i j).symm.trans he

/-! ### The readings -/

theorem self_tendsto (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hs : Irreducible S)
    (h : -(P.m+collar P)^2 < dot p p) (i j : Fin 4) :
    Tendsto (fun ε => selfEnergySelPart {P with ε} (flavors P) D S electron 3 p i j)
      (𝓝[>] 0) (𝓝 (selfAt P D S p i j)) := by
  refine Tendsto.const_mul (1 / I) (selected_pass (P:=P) (D:=D) S
    (K:=6) (po:=![p]) (pi:=![p]) (q:=![]) (a:=![i]) (b:=![j]) (μ:=![]) ?_)
  intro N κ C g hg hc
  exact (passage_of hp hU (hs C g hc) (g:=g) (by omega) h i j).limit

theorem spin_selected (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hs : Irreducible S)
    {M : RealMat} {A B : Mat} (h : IsSpinLift M A B) (hr : -(P.m+collar P)^2 < dot p p) :
    Covariant M A B (chosenEntries P D S 6 ![p] ![p] ![])
      (chosenEntries P D S 6 ![M *ᵥ p] ![M *ᵥ p] ![]) := by
  refine chosen_sum _ ?_
  intro N κ C g hg hc
  have hi := hs C g hc
  have hn := (size_le g).trans (show gradedOrder κ g ≤ 9 by omega)
  have ht := self_admits hp hi hn (p:=M *ᵥ p) (by rwa [spin_orth h p p])
  have hh := self_admits hp hi hn hr
  simpa only [act_one,act_empty] using
    Plane.along hp (.of_one hi (by decide)) (ninth_of hU hi (by decide) (g:=g) (by omega))
      h hh (by rw [act_one,act_empty]; exact ht)

theorem self_spin (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hs : Irreducible S)
    {M : RealMat} {A B : Mat} (h : IsSpinLift M A B) (hr : -(P.m+collar P)^2 < dot p p) :
    A * selfAt P D S (M *ᵥ p) * B = selfAt P D S p := by
  have he : selfAt P D S (M *ᵥ p) = B * selfAt P D S p * A := by
    refine Matrix.ext fun i j => ?_
    rw [Frame.expand]
    have hv := spin_selected hp hU hs h hr (spinPair (i,j))
    rw [← spinPair.sum_comp] at hv
    simp only [Fintype.sum_prod_type,spin_action] at hv
    exact hv
  rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,h.mul_eq_one,Matrix.one_mul,
    Matrix.mul_assoc,h.mul_eq_one,Matrix.mul_one]

theorem self_covariant (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hs : Irreducible S) :
    SE2.SECov (P.m+collar P) (selfAt P D S) := by
  intro a ha p hr
  rw [← reflectMatrix_mulVec]
  exact self_spin hp hU hs (isSpinLift_reflect ha) hr

theorem vary (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hs : Irreducible S) {v : ℝ → Vec}
    (h : -(P.m+collar P)^2 < dot (v 0) (v 0)) (hv : Curve v) (i j : Fin 4) :
    Varies (fun t => selfAt P D S (v t) i j) (selfVar P D S v i j) := by
  unfold selfAt selfVar
  simp only [Matrix.of_apply]
  refine Varies.scale _ (vary_selected S ?_)
  intro N κ C g hg hc
  have hi := hs C g hc
  exact vary0 hp (.of_one hi (by decide)) (ninth_of hU hi (by decide) (g:=g) (by omega))
    (self_clear hp hi ((size_le g).trans (by omega)) h) hv.self_path _ _ _

/-- The two-function form on the collar. -/
theorem self_form (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hs : Irreducible S)
    (hr : -(P.m+collar P)^2 < dot p p) :
    selfAt P D S p = form P.m (coeffA (selfAt P D S)) (coeffB P.m (selfAt P D S)) p := by
  have h0 : -(P.m+collar P)^2 < dot ((0:ℝ) • SE2.nullVec) ((0:ℝ) • SE2.nullVec) := by
    simpa [dot_eq] using neg_neg_of_pos (sq_pos_of_pos (add_pos hp.hm (collar_pos hp)))
  obtain ⟨u,v,h⟩ := SE2.exists_seMat_of_cov (self_covariant hp hU hs) fun i j => by
    have ht := (vary hp hU hs h0 (mul_curve SE2.nullVec) i j).analytic.continuousAt
    simpa only [zero_smul] using ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hm : (P.m : ℂ) ≠ 0 := by exact_mod_cast hp.hm.ne'
  have hf (x : Vec) (hx : -(P.m+collar P)^2 < dot x x) :
      selfAt P D S x = form P.m u (fun t => v t / P.m) x := by
    rw [h x hx,SE2.seMat,form,div_mul_cancel₀ _ hm]
  obtain ⟨ha,hb⟩ := read_coeffs hp.hm (hf (PowerCounting.axis (dot p p)) (by rwa [axis_sq]))
  rw [hf p hr]
  simp only [form,ha,hb]

theorem self_fixed (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hs : Irreducible S)
    (hr : -(P.m + collar P)^2 < dot p p) : sharp (selfAt P D S p) = selfAt P D S p := by
  have hx : Fixed (chosenEntries P D S 6 ![p] ![p] ![]) := by
    apply RealForm.selected
    intro N κ C g hg hc
    have hi := hs C g hc
    exact conjugate hp (.of_one hi (by decide)) (ninth_of hU hi (by decide) (g:=g) (by omega) )
      (self_admits hp hi ((size_le g).trans (by omega)) hr)
  refine Matrix.ext fun i j => ?_
  rw [expand_sharp]
  have he := hx (spinPair (i,j))
  unfold transform RealForm.mirror at he
  rw [← spinPair.sum_comp] at he
  simp only [Fintype.sum_prod_type,spin_action] at he
  exact he

theorem shell_real (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hs : Irreducible S) {z : ℝ}
    (hz : -(P.m+collar P)^2 < -z^2) : conj (shellAt P D S z) = shellAt P D S z := by
  have hh := self_fixed hp hU hs (p:=PowerCounting.axis (-z^2)) (by rwa [axis_sq])
  obtain ⟨ha,hb⟩ := coeffs (m:=P.m) hh
  simp only [shellAt,PowerCounting.scalar,shellFun,map_add,map_mul,ha,hb,conj_ofReal]

theorem shell_differentiable (hp : Regulated P) (hU : Uniform (flavors P) D 2)
    (hs : Irreducible S) : DifferentiableAt ℝ (shellAt P D S) (-P.m) :=
  (mass_derivative (vary hp hU hs (axis_inside hp) (curve_shell P.m))).2.differentiableAt

theorem value_eq (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hs : Irreducible S) :
    (valueAt P D S : ℂ) = shellAt P D S (-P.m) :=
  Complex.ext rfl (imaginary_zero (shell_real hp hU hs (shell_inside hp))).symm

theorem slope_has (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hs : Irreducible S) :
    HasDerivAt (shellAt P D S) (slopeAt P D S : ℂ) (-P.m) := by
  have h := (shell_differentiable hp hU hs).hasDerivAt
  have hc : conj (deriv (shellAt P D S) (-P.m)) = deriv (shellAt P D S) (-P.m) := by
    apply h.star.unique
    apply h.congr_of_eventuallyEq
    have hx : ∀ᶠ z : ℝ in 𝓝 (-P.m), -(P.m+collar P)^2 < -z^2 :=
      continuousAt_const.eventually_lt (continuousAt_id.pow 2).neg (shell_inside hp)
    exact hx.mono fun z hz => shell_real hp hU hs hz
  have he : (slopeAt P D S : ℂ) = deriv (shellAt P D S) (-P.m) :=
    Complex.ext rfl (imaginary_zero hc).symm
  rwa [he]

theorem self_reading (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hs : Irreducible S) :
    SelfReading P (flavors P) D S electron (valueAt P D S) (slopeAt P D S) := by
  refine ⟨collar P,collar_pos hp,coeffA (selfAt P D S),coeffB P.m (selfAt P D S),?_,?_,
    slope_has hp hU hs⟩
  · intro q hq i j
    have h := self_tendsto hp hU hs hq i j
    rwa [self_form hp hU hs hq] at h
  · rw [value_eq hp hU hs]
    simp only [shellAt,PowerCounting.scalar,shellFun,neg_sq]
    rfl

theorem charge_shape (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hv : Irreducible V) :
    OnShell P.m (vertexAt P D V) (temporal P.m (vertexAt P D V)) := by
  have hc (M : RealMat) (A B : Mat) (h : IsSpinLift M A B)
      (p : Vec) (ho : dot p p = -P.m^2) (_ : 0 < p 0) (_ : 0 < (M *ᵥ p) 0) (μ : Idx) :
      A * vertexAt P D V (M *ᵥ p) μ * B = vecAct M (vertexAt P D V p) μ :=
    selected_of hp hU V (K:=7) (by decide)
      (fun C g _ hx => hv C g hx) h (Network.spacelike hp ho ho (by simp [dot_eq])) μ
  obtain ⟨z,hz⟩ := V5Zero.Dirac.exists_sandwich_eq_of_cov hp.hm (vertexAt P D V) hc
  have hx : OnShell P.m (vertexAt P D V) z := by
    intro p ho ht μ
    rw [sameSpin_iff hp.hm ho ho]
    simp only [smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact hz p ho ht μ
  rwa [temporal_eq hp.hm hx]

theorem charge_eq (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hv : Irreducible V) :
    (chargeAt P D V : ℂ) = temporal P.m (vertexAt P D V) := by
  have hh : sharp (vertexAt P D V (restVec P.m) 0) = vertexAt P D V (restVec P.m) 0 :=
    vertex_of hp hU V (k:=7) (by decide) (fun C g _ h => hv C g h)
      (Network.spacelike hp (rest_dot _) (rest_dot _) (by simp [dot_eq])) _
  refine Complex.ext rfl (imaginary_zero ?_).symm
  simp only [temporal,map_div₀,← trace_sharp,sharp_mul,hh,
    massProj,sharp_sub,sharp_smul,sharp_slash,sharp_one,map_mul,map_pow,
    conj_ofReal,show conj (8:ℂ) = 8 by exact map_ofNat _ _]

theorem charge_reading (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hv : Irreducible V) :
    ChargeReading P (flavors P) D V electron (chargeAt P D V) := by
  intro p ho ht μ u w hu hw
  have hs := (sameSpin_iff hp.hm ho ho).mp (charge_shape hp hU hv p ho ht μ) u w hu hw
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul] at hs
  rw [charge_eq hp hU hv]
  refine Eq.mp ?_ (?_ : Tendsto (fun ε => w ⬝ᵥ (familyVertex {P with ε}
    (flavors P) D V 7 p p μ *ᵥ u)) (𝓝[>] 0) (𝓝 (w ⬝ᵥ (vertexAt P D V p μ *ᵥ u))))
  · rw [hs]
    rfl
  simp only [Matrix.mulVec,dotProduct]
  exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ =>
    ((family_of hp hU V (K:=7) (by decide) (fun C g _ h => hv C g h)
      (.same (interval_pos hp (by decide)) ho ht) μ i j).mul_const (u j))).const_mul (w i)

/-- **Every pair of proper selections has exactly one share**, at every set of admissible regulators
and for all counterterms whose levels `0` and `1` agree for the electron and its Pauli–Villars
partners. -/
theorem share_exists_unique (hp : Regulated P) (hU : Uniform (flavors P) D 2) (hs : Proper S)
    (hv : Proper V) : ∃! s : ℝ × ℝ × ℝ, Share P (flavors P) D S V s := by
  have hc : Uniform (flavors P) (cleared D 2) 2 := fun x j hj => by
    simpa [cleared,replaceAt,Counterterms.withLevel,hj.ne] using hU x j hj
  exact exists_unique hs hv hp.he hp.hm (self_reading hp hc hs.irreducible)
    (charge_reading hp hc hv.irreducible)

end
end QED.FourLoop.Shares.Weak
end
