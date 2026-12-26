/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Conditions
public import QED.FourLoop.PowerCounting.SharpReading
public import QED.FourLoop.PowerCounting.DiskMass
public import QED.FourLoop.Roster.SourceForm
public import QED.FourLoop.Roster.SourceCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every selection of irreducible graphs has real on-shell readings

At fixed admissible regulators and counterterms renormalized through order `e⁴`, the prescription
limit of any selection of one-particle irreducible self-energy graphs of order `e⁶` exists on the
collar of the mass shell, has the covariant form, is differentiable at the shell, and has a real
value and slope there. The vertex graphs of order `e⁷` have a real charge at zero transfer. So a
share, in the sense of `Share`, exists and is unique for every pair of proper selections.
-/

@[expose] public section
namespace QED.FourLoop.Shares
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

/-- The prescription limit of a selected self-energy of order `e⁶`. -/
def selfAt (P : Params) (D : Ct) (S : Selection 1 0) (p : Vec) : M4 :=
  Matrix.of fun i j => (1/I) * selected0 P D 1 0 S 6 ![p] ![p] ![] ![i] ![j] ![]

/-- Its first variation along a curve of momenta. -/
def selfVar (P : Params) (D : Ct) (S : Selection 1 0) (v : ℝ → Vec) : M4 :=
  Matrix.of fun i j => (1/I) * selectedD P D 1 0 S 6
    (fun t => ![v t]) (fun t => ![v t]) (fun _ => ![]) ![i] ![j] ![]

/-- The prescription limit of a selected vertex of order `e⁷` at zero transfer. -/
def vertexAt (P : Params) (D : Ct) (V : Selection 1 1) (p : Vec) : OrderNine.Vertex :=
  vertex0 P D V 7 p p

/-- Only irreducible graphs are selected. -/
def Irreducible {nf na : ℕ} (Sel : Selection nf na) : Prop :=
  ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
    Sel C g → IsOnePI C

theorem self_tendsto (hp : Regulated P) (hd : lower P D) (hs : Irreducible S)
    (h : -(P.m+collar P)^2 < dot p p) (i j : Fin 4) :
    Tendsto (fun ε => selfEnergySelPart {P with ε} (flavors P) D S electron 3 p i j)
      (𝓝[>] 0) (𝓝 (selfAt P D S p i j)) := by
  refine Tendsto.const_mul (1 / I) (selected_pass (P:=P) (D:=D) S
    (K:=6) (po:=![p]) (pi:=![p]) (q:=![]) (a:=![i]) (b:=![j]) (μ:=![]) ?_)
  intro N κ C g hg hc
  exact (self_passage hp hd (hs C g hc) (g:=g) (by omega) h i j).limit

theorem spin_selected (hp : Regulated P) (hd : lower P D) (hs : Irreducible S)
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
    Plane.along hp (.of_one hi (by decide)) (ninth hd hi (by decide) (g:=g) (by omega) _)
      h hh (by rw [act_one,act_empty]; exact ht)

theorem self_spin (hp : Regulated P) (hd : lower P D) (hs : Irreducible S)
    {M : RealMat} {A B : Mat} (h : IsSpinLift M A B) (hr : -(P.m+collar P)^2 < dot p p) :
    A * selfAt P D S (M *ᵥ p) * B = selfAt P D S p := by
  have he : selfAt P D S (M *ᵥ p) = B * selfAt P D S p * A := by
    refine Matrix.ext fun i j => ?_
    rw [Frame.expand]
    have hv := spin_selected hp hd hs h hr (spinPair (i,j))
    rw [← spinPair.sum_comp] at hv
    simp only [Fintype.sum_prod_type,spin_action] at hv
    exact hv
  rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,h.mul_eq_one,Matrix.one_mul,
    Matrix.mul_assoc,h.mul_eq_one,Matrix.mul_one]

theorem self_covariant (hp : Regulated P) (hd : lower P D) (hs : Irreducible S) :
    SE2.SECov (P.m+collar P) (selfAt P D S) := by
  intro a ha p hr
  rw [← reflectMatrix_mulVec]
  exact self_spin hp hd hs (isSpinLift_reflect ha) hr

theorem vary (hp : Regulated P) (hd : lower P D) (hs : Irreducible S) {v : ℝ → Vec}
    (h : -(P.m+collar P)^2 < dot (v 0) (v 0)) (hv : Curve v) (i j : Fin 4) :
    Varies (fun t => selfAt P D S (v t) i j) (selfVar P D S v i j) := by
  unfold selfAt selfVar
  simp only [Matrix.of_apply]
  refine Varies.scale _ (vary_selected S ?_)
  intro N κ C g hg hc
  have hi := hs C g hc
  exact vary0 hp (.of_one hi (by decide)) (ninth hd hi (by decide) (g:=g) (by omega) _)
    (self_clear hp hi ((size_le g).trans (by omega)) h) hv.self_path _ _ _

/-- The two-function form on the collar. -/
theorem self_form (hp : Regulated P) (hd : lower P D) (hs : Irreducible S)
    (hr : -(P.m+collar P)^2 < dot p p) :
    selfAt P D S p = form P.m (coeffA (selfAt P D S)) (coeffB P.m (selfAt P D S)) p := by
  have h0 : -(P.m+collar P)^2 < dot ((0:ℝ) • SE2.nullVec) ((0:ℝ) • SE2.nullVec) := by
    simpa [dot_eq] using neg_neg_of_pos (sq_pos_of_pos (add_pos hp.hm (collar_pos hp)))
  obtain ⟨u,v,h⟩ := SE2.exists_seMat_of_cov (self_covariant hp hd hs) fun i j => by
    have ht := (vary hp hd hs h0 (mul_curve SE2.nullVec) i j).analytic.continuousAt
    simpa only [zero_smul] using ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hm : (P.m : ℂ) ≠ 0 := by exact_mod_cast hp.hm.ne'
  have hf (x : Vec) (hx : -(P.m+collar P)^2 < dot x x) :
      selfAt P D S x = form P.m u (fun t => v t / P.m) x := by
    rw [h x hx,SE2.seMat,form,div_mul_cancel₀ _ hm]
  obtain ⟨ha,hb⟩ := read_coeffs hp.hm (hf (PowerCounting.axis (dot p p)) (by rwa [axis_sq]))
  rw [hf p hr]
  simp only [form,ha,hb]

theorem self_fixed (hp : Regulated P) (hd : lower P D) (hs : Irreducible S)
    (hr : -(P.m + collar P)^2 < dot p p) : sharp (selfAt P D S p) = selfAt P D S p := by
  have hx : Fixed (chosenEntries P D S 6 ![p] ![p] ![]) := by
    apply RealForm.selected
    intro N κ C g hg hc
    have hi := hs C g hc
    exact conjugate hp (.of_one hi (by decide)) (ninth hd hi (by decide) (g:=g) (by omega) _)
      (self_admits hp hi ((size_le g).trans (by omega)) hr)
  refine Matrix.ext fun i j => ?_
  rw [expand_sharp]
  have he := hx (spinPair (i,j))
  unfold transform RealForm.mirror at he
  rw [← spinPair.sum_comp] at he
  simp only [Fintype.sum_prod_type,spin_action] at he
  exact he

/-- The scalar function `z ↦ A(-z²) z + B(-z²) m` of a selected self-energy. -/
def shellAt (P : Params) (D : Ct) (S : Selection 1 0) : ℝ → ℂ :=
  PowerCounting.scalar P.m (selfAt P D S)

theorem shell_real (hp : Regulated P) (hd : lower P D) (hs : Irreducible S) {z : ℝ}
    (hz : -(P.m+collar P)^2 < -z^2) : conj (shellAt P D S z) = shellAt P D S z := by
  have hh := self_fixed hp hd hs (p:=PowerCounting.axis (-z^2)) (by rwa [axis_sq])
  obtain ⟨ha,hb⟩ := coeffs (m:=P.m) hh
  simp only [shellAt,PowerCounting.scalar,shellFun,map_add,map_mul,ha,hb,conj_ofReal]

theorem shell_inside (hp : Regulated P) : -(P.m+collar P)^2 < -(-P.m)^2 := by
  rw [neg_sq]
  nlinarith [hp.hm,collar_pos hp]

theorem shell_differentiable (hp : Regulated P) (hd : lower P D) (hs : Irreducible S) :
    DifferentiableAt ℝ (shellAt P D S) (-P.m) :=
  (mass_derivative (vary hp hd hs (axis_inside hp) (curve_shell P.m))).2.differentiableAt

/-- Value and slope of a selected self-energy at the shell. -/
def valueAt (P : Params) (D : Ct) (S : Selection 1 0) : ℝ := (shellAt P D S (-P.m)).re
def slopeAt (P : Params) (D : Ct) (S : Selection 1 0) : ℝ := (deriv (shellAt P D S) (-P.m)).re

theorem value_eq (hp : Regulated P) (hd : lower P D) (hs : Irreducible S) :
    (valueAt P D S : ℂ) = shellAt P D S (-P.m) :=
  Complex.ext rfl (imaginary_zero (shell_real hp hd hs (shell_inside hp))).symm

theorem slope_has (hp : Regulated P) (hd : lower P D) (hs : Irreducible S) :
    HasDerivAt (shellAt P D S) (slopeAt P D S : ℂ) (-P.m) := by
  have h := (shell_differentiable hp hd hs).hasDerivAt
  have hc : conj (deriv (shellAt P D S) (-P.m)) = deriv (shellAt P D S) (-P.m) := by
    apply h.star.unique
    apply h.congr_of_eventuallyEq
    have hx : ∀ᶠ z : ℝ in 𝓝 (-P.m), -(P.m+collar P)^2 < -z^2 :=
      continuousAt_const.eventually_lt (continuousAt_id.pow 2).neg (shell_inside hp)
    exact hx.mono fun z hz => shell_real hp hd hs hz
  have he : (slopeAt P D S : ℂ) = deriv (shellAt P D S) (-P.m) :=
    Complex.ext rfl (imaginary_zero hc).symm
  rwa [he]

theorem self_reading (hp : Regulated P) (hd : lower P D) (hs : Irreducible S) :
    SelfReading P (flavors P) D S electron (valueAt P D S) (slopeAt P D S) := by
  refine ⟨collar P,collar_pos hp,coeffA (selfAt P D S),coeffB P.m (selfAt P D S),?_,?_,
    slope_has hp hd hs⟩
  · intro q hq i j
    have h := self_tendsto hp hd hs hq i j
    rwa [self_form hp hd hs hq] at h
  · rw [value_eq hp hd hs]
    simp only [shellAt,PowerCounting.scalar,shellFun,neg_sq]
    rfl

/-- The charge of a selected vertex. -/
def chargeAt (P : Params) (D : Ct) (V : Selection 1 1) : ℝ := (temporal P.m (vertexAt P D V)).re

theorem charge_shape (hp : Regulated P) (hd : lower P D) (hv : Irreducible V) :
    OnShell P.m (vertexAt P D V) (temporal P.m (vertexAt P D V)) := by
  have hc (M : RealMat) (A B : Mat) (h : IsSpinLift M A B)
      (p : Vec) (ho : dot p p = -P.m^2) (_ : 0 < p 0) (_ : 0 < (M *ᵥ p) 0) (μ : Idx) :
      A * vertexAt P D V (M *ᵥ p) μ * B = vecAct M (vertexAt P D V p) μ :=
    Plane.selected hp hd V (K:=7) (by decide)
      (fun C g _ hx => hv C g hx) h (Network.spacelike hp ho ho (by simp [dot_eq])) μ
  obtain ⟨z,hz⟩ := V5Zero.Dirac.exists_sandwich_eq_of_cov hp.hm (vertexAt P D V) hc
  have hx : OnShell P.m (vertexAt P D V) z := by
    intro p ho ht μ
    rw [sameSpin_iff hp.hm ho ho]
    simp only [smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact hz p ho ht μ
  rwa [temporal_eq hp.hm hx]

theorem charge_eq (hp : Regulated P) (hd : lower P D) (hv : Irreducible V) :
    (chargeAt P D V : ℂ) = temporal P.m (vertexAt P D V) := by
  have hh : sharp (vertexAt P D V (restVec P.m) 0) = vertexAt P D V (restVec P.m) 0 :=
    vertex_fixed hp hd V (k:=7) (by decide) (fun C g _ h => hv C g h)
      (Network.spacelike hp (rest_dot _) (rest_dot _) (by simp [dot_eq])) _
  refine Complex.ext rfl (imaginary_zero ?_).symm
  simp only [temporal,map_div₀,← trace_sharp,sharp_mul,hh,
    massProj,sharp_sub,sharp_smul,sharp_slash,sharp_one,map_mul,map_pow,
    conj_ofReal,show conj (8:ℂ) = 8 by exact map_ofNat _ _]

theorem charge_reading (hp : Regulated P) (hd : lower P D) (hv : Irreducible V) :
    ChargeReading P (flavors P) D V electron (chargeAt P D V) := by
  intro p ho ht μ u w hu hw
  have hs := (sameSpin_iff hp.hm ho ho).mp (charge_shape hp hd hv p ho ht μ) u w hu hw
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul] at hs
  rw [charge_eq hp hd hv]
  refine Eq.mp ?_ (?_ : Tendsto (fun ε => w ⬝ᵥ (familyVertex {P with ε}
    (flavors P) D V 7 p p μ *ᵥ u)) (𝓝[>] 0) (𝓝 (w ⬝ᵥ (vertexAt P D V p μ *ᵥ u))))
  · rw [hs]
    rfl
  simp only [Matrix.mulVec,dotProduct]
  exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ =>
    ((family_pass hp hd V (K:=7) (by decide) (fun C g _ h => hv C g h)
      (.same (interval_pos hp (by decide)) ho ht) μ i j).mul_const (u j))).const_mul (w i)

/-- **Every pair of proper selections has exactly one share**, at every set of admissible regulators
and counterterms renormalized through order `e⁴`. -/
theorem share_exists_unique (hp : Regulated P) (hd : lower P D) (hs : Proper S) (hv : Proper V) :
    ∃! s : ℝ × ℝ × ℝ, Share P (flavors P) D S V s :=
  exists_unique hs hv hp.he hp.hm
    (self_reading hp (clear_lower hd) hs.irreducible)
    (charge_reading hp (clear_lower hd) hv.irreducible)

/-- The share in terms of the readings at vanishing level two. -/
theorem share_equations (hp : Regulated P) (hd : lower P D) (hs : Proper S) (hv : Proper V)
    (x : ℝ × ℝ × ℝ) :
    Share P (flavors P) D S V x ↔
      (P.e^6 * x.2.1 = slopeAt P (cleared D 2) S ∧
        P.e^6 * x.2.2 * P.m = valueAt P (cleared D 2) S + slopeAt P (cleared D 2) S * P.m) ∧
        chargeAt P (cleared D 2) V + P.e^7 * x.1 = 0 :=
  share_iff (Φ:=flavors P) hs hv hp.hm
    (self_reading hp (clear_lower hd) hs.irreducible)
    (charge_reading hp (clear_lower hd) hv.irreducible) x

end
end QED.FourLoop.Shares
end
