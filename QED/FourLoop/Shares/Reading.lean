/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Euclid
public import QED.FourLoop.Shares.Links
public import QED.FourLoop.Shares.Shell
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# From contour integrals at rest to the on-shell readings

If a selected self-energy at rest is the contour integral of the dressed one-loop integrand with a
tame insertion function `q`, then its on-shell value and slope are the shell functionals of
`R(K) = K q(K)`; the vertex family with the same photon line has minus the slope as its charge.
-/

@[expose] public section
open QED.WickModel QED.OrderNine
namespace QED.FourLoop.Shares
open QED.ChainPilot QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil
open Mixed (Id Duo)
open Complex QED.Dirac QED.ChainProof.RepsIntBB QED.PowerCounting MeasureTheory Filter Topology
open QED.PowerCounting.Source (temporal)
noncomputable section

variable {P : Params} {D : Ct} {S : Selection 1 0} {V : Selection 1 1} {w : ℝ}

theorem rest_slash (w : ℝ) : restOf (slash (still w)) = -w := by
  have h : slash (still w) = (-(w:ℂ)) • gamma 0 := QED.GradedProof.V5Zero.Dirac.slash_restVec w
  rw [h,rest_smul]
  have : restOf (gamma 0) = 1 := by
    simp [restOf,one_lit,Matrix.trace,Fin.sum_univ_four,gamma]
    norm_num
  rw [this,mul_one]

theorem rest_one : restOf 1 = 1 := by
  simp [restOf,one_lit,Matrix.trace,Fin.sum_univ_four,gamma]
  norm_num

theorem still_dot (w : ℝ) : Minkowski.dot (still w) (still w) = -w^2 := by
  simp [Minkowski.dot_eq,still]
  ring

theorem inside_rest (hp : Regulated P) (hw : |w| < P.m) :
    -(P.m+collar P)^2 < Minkowski.dot (still w) (still w) := by
  rw [still_dot]
  have h := sq_lt_sq' (abs_lt.mp hw).1 (abs_lt.mp hw).2
  nlinarith [collar_pos hp,hp.hm]

/-- The shell function is the rest matrix element. -/
theorem shell_rest (hp : Regulated P) (hd : lower P D) (hs : Irreducible S) (hw : |w| < P.m) :
    shellAt P D S (-w) = restOf (selfAt P D S (still w)) := by
  rw [self_form hp hd hs (inside_rest hp hw),PowerCounting.form,rest_add,rest_smul,rest_smul,
    rest_slash,rest_one,still_dot]
  simp only [shellAt,PowerCounting.scalar,QED.GradedProof.GEx2.shellFun,neg_sq]
  push_cast
  ring

/-! ### The matrix element of an integral -/

theorem rest_expand (X : Mat4) : restOf X = ∑ i, ∑ j, X i j * ((1+gamma 0 : Mat4) j i/4) := by
  simp only [restOf,Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_div,mul_div_assoc]

theorem rest_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : Id → Id → Ω → ℂ}
    (h : ∀ i j, Integrable (F i j) μ) :
    restOf (Matrix.of fun i j => ∫ x, F i j x ∂μ) =
      ∫ x, restOf (Matrix.of fun i j => F i j x) ∂μ := by
  simp only [rest_expand,Matrix.of_apply]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (h i j).mul_const _]
  exact Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm

theorem along_eq (x : E 1) : along x = mk (zeta*x 0 0) (Fin.tail (x 0)) := by
  simp only [along,zero,Detour.point,bent,PowerCounting.move,times,spaces,Pi.zero_apply,ofReal_zero,
    add_zero]

theorem along_dot (x : E 1) :
    dotC (along x) (along x) = virt (zeta*x 0 0) (Fin.tail (x 0)) := by
  rw [along_eq,dotC_mk,virt,sq3]

theorem along_time (x : E 1) : along x 0 = zeta*x 0 0 := by rw [along_eq]; rfl

theorem one_loop (F : Vec → ℂ) : ∫ x : E 1, F (x 0) = ∫ x : Vec, F x :=
  (volume_preserving_funUnique (Fin 1) Vec).integral_comp' F

/-- The photon line of a family: transverse, with insertion function `q`. -/
def Dressed (M : CVec → Duo → ℂ) (q : ℂ → ℂ) : Prop :=
  ∀ (x : E 1) (b : Duo), M (along x) b = -I*q (dotC (along x) (along x))*lowT (along x) b

/-- The dressed one-loop integral of a self-energy. -/
def SelfForm (P : Params) (D : Ct) (S : Selection 1 0) (M : CVec → Duo → ℂ) : Prop :=
  ∀ w : ℝ, |w| < P.m → ∀ i j, Integrable (fun x : E 1 => selfBody P (still w) M i j (along x)) ∧
    selfAt P D S (still w) i j = (1/I)*(zeta*∫ x : E 1, selfBody P (still w) M i j (along x))

/-- The dressed one-loop integral of a vertex. -/
def VertexForm (P : Params) (D : Ct) (V : Selection 1 1) (M : CVec → Duo → ℂ) : Prop :=
  ∀ w : ℝ, |w| < P.m → ∀ i j, Integrable (fun x : E 1 => vertexBody P (still w) M i j 0 (along x)) ∧
    vertexAt P D V (still w) 0 i j =
      (1/I)*(zeta*∫ x : E 1, vertexBody P (still w) M i j 0 (along x))

variable {M : CVec → Duo → ℂ} {q : ℂ → ℂ} {R : ℝ → ℝ} {c : ℝ}

theorem norm_one : Mixed.norm 1 = (((2*Real.pi)^4 : ℝ) : ℂ)⁻¹ := by
  simp [Mixed.norm]

section
variable (hp : Regulated P) (hq : Tame q) (hM : Dressed M q)
  (hR : ∀ K : ℝ, 0 < K → (K:ℂ)*q K = ((c*R K:ℝ):ℂ)) {z : ℝ} (h1 : -P.m < z) (h2 : z < -(P.m/2))
include hp hq hM hR h1 h2

theorem self_at_rest (h : SelfForm P D S M) : restOf (selfAt P D S (still (-z))) =
    ((P.e^2/(8*Real.pi^2)*c*radial R P.m z:ℝ):ℂ) := by
  have hw : |(-z)| < P.m := by
    rw [abs_neg]
    exact abs_lt.mpr ⟨h1,by linarith [hp.hm]⟩
  have hs : selfAt P D S (still (-z)) = (1/I*zeta) •
      Matrix.of fun i j => ∫ x : E 1, selfBody P (still (-z)) M i j (along x) := by
    ext i j
    rw [(h _ hw i j).2,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,mul_assoc]
  rw [hs,rest_smul,rest_integral fun i j => (h _ hw i j).1]
  have he (x : E 1) : restOf (Matrix.of fun i j => selfBody P (still (-z)) M i j (along x)) =
      Mixed.norm 1*P.e^2*selfRest q P.m (-z) (zeta*x 0 0) (Fin.tail (x 0)) := by
    rw [self_rest (hM x),closed_line,along_dot,along_time,selfRest,topAt,eden,div_eq_mul_inv]
    have hi : (I*P.e)^2*(1/I)*(-I) = P.e^2 := by
      field_simp
      rw [I_sq]
      ring
    linear_combination Mixed.norm 1*(q (virt (zeta*x 0 0) (Fin.tail (x 0)))*
      ((-3*P.m*virt (zeta*x 0 0) (Fin.tail (x 0))+virt (zeta*x 0 0) (Fin.tail (x 0))*(-z:ℝ)+
        3*virt (zeta*x 0 0) (Fin.tail (x 0))*(zeta*x 0 0)-2*(-z:ℝ)*(zeta*x 0 0)^2)*
      (virt (zeta*x 0 0) (Fin.tail (x 0))+P.m^2-(-z:ℝ)^2-2*(-z:ℝ)*(zeta*x 0 0))⁻¹))*hi
  simp only [he]
  rw [integral_const_mul,one_loop fun x => selfRest q P.m (-z) (zeta*x 0) (Fin.tail x)]
  have hr := (self_rotates hq hw).euclid.2
  rw [self_value hq hp.hm h1 h2 hR] at hr
  have hI := I_ne_zero
  calc _ = 1/I*(Mixed.norm 1*P.e^2)*
        (zeta*∫ x : Vec, selfRest q P.m (-z) (zeta*x 0) (Fin.tail x)) := by ring
    _ = _ := by
      rw [hr,norm_one]
      push_cast
      field_simp
      ring

theorem vertex_at_rest (h : VertexForm P D V M) : restOf (vertexAt P D V (still (-z)) 0) =
    ((-(P.e^3/(8*Real.pi^2)*c*radialD R P.m z):ℝ):ℂ) := by
  have hw : |(-z)| < P.m := by
    rw [abs_neg]
    exact abs_lt.mpr ⟨h1,by linarith [hp.hm]⟩
  have hs : vertexAt P D V (still (-z)) 0 = (1/I*zeta) •
      Matrix.of fun i j => ∫ x : E 1, vertexBody P (still (-z)) M i j 0 (along x) := by
    ext i j
    rw [(h _ hw i j).2,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,mul_assoc]
  rw [hs,rest_smul,rest_integral fun i j => (h _ hw i j).1]
  have he (x : E 1) : restOf (Matrix.of fun i j => vertexBody P (still (-z)) M i j 0 (along x)) =
      Mixed.norm 1*P.e^3*vertRest q P.m (-z) (zeta*x 0 0) (Fin.tail (x 0)) := by
    rw [vertex_rest (hM x),closed_vertex,along_dot,along_time,vertRest,topAt,eden]
    have hi : (I*P.e)^3*(1/I)^2*(-I) = P.e^3 := by
      field_simp
      rw [I_sq]
      ring
    generalize virt (zeta*x 0 0) (Fin.tail (x 0)) = K
    generalize K+P.m^2-(-z:ℝ)^2-2*(-z:ℝ)*(zeta*x 0 0) = d
    linear_combination Mixed.norm 1*(q K*((K-2*(zeta*x 0 0)^2)/d+
      (-3*P.m*K+K*(-z:ℝ)+3*K*(zeta*x 0 0)-2*(-z:ℝ)*(zeta*x 0 0)^2)*
        (2*(-z:ℝ)+2*(zeta*x 0 0))/d^2))*hi
  simp only [he]
  rw [integral_const_mul,one_loop fun x => vertRest q P.m (-z) (zeta*x 0) (Fin.tail x)]
  have hr := (vert_rotates hq hw).euclid.2
  rw [vert_value hq hp.hm h1 h2 hR] at hr
  have hI := I_ne_zero
  calc _ = 1/I*(Mixed.norm 1*P.e^3)*
        (zeta*∫ x : Vec, vertRest q P.m (-z) (zeta*x 0) (Fin.tail x)) := by ring
    _ = _ := by
      rw [hr,norm_one]
      push_cast
      field_simp
      ring

end

/-! ### The readings -/

theorem region_rest (hp : Regulated P) {w : ℝ} (hw : |w| ≤ P.m) :
    Network.VertexRegion P (still w) (still w) := by
  have hr := radius_pos hp
  have h := sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2
  have h1 : -(P.m+lightRadius P)^2 < Minkowski.dot (still w) (still w) := by
    rw [still_dot]
    nlinarith [hp.hm]
  refine ⟨h1,h1,?_⟩
  rw [sub_self]
  have : Minkowski.dot (0:Vec) 0 = 0 := by simp [Minkowski.dot_eq]
  rw [this]
  exact neg_neg_of_pos (by positivity)

theorem temporal_rest (hp : Regulated P) (F : Vec → OrderNine.Vertex) :
    temporal P.m F = restOf (F (still P.m) 0) := by
  have hm : (P.m:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.hm.ne'
  have h : massProj P.m (restVec P.m) = (P.m:ℂ) • (1+gamma 0) := by
    rw [massProj,show slash (restVec P.m) = (-(P.m:ℂ)) • gamma 0 from
      QED.GradedProof.V5Zero.Dirac.slash_restVec P.m,smul_add,neg_smul,sub_neg_eq_add]
  have hs : ((1:Mat4)+gamma 0)*(1+gamma 0) = (2:ℂ) • (1+gamma 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [one_lit,Matrix.mul_apply,Fin.sum_univ_four,gamma] <;> norm_num
  rw [temporal,h,Matrix.trace_mul_comm,← Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,hs]
  change _ = restOf (F (restVec P.m) 0)
  simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm,restOf]
  field_simp
  ring

theorem right_near (hm : 0 < P.m) : Set.Ioo (-P.m) (-(P.m/2)) ∈ 𝓝[>] (-P.m) :=
  Ioo_mem_nhdsGT (by linarith)

section
variable (hp : Regulated P) (hd : lower P D) (hq : Tame q) (hM : Dressed M q)
  (hR : ∀ K : ℝ, 0 < K → (K:ℂ)*q K = ((c*R K:ℝ):ℂ)) (hi : IntegrableOn R (Set.Ioi 0))
include hp hd hq hM hR hi

/-- **Value and slope of the dressed self-energy at the shell.** -/
theorem self_readings (hs : Irreducible S) (h : SelfForm P D S M) :
    valueAt P D S = P.e^2/(8*Real.pi^2)*c*radial R P.m (-P.m) ∧
    slopeAt P D S = P.e^2/(8*Real.pi^2)*c*radialD R P.m (-P.m) := by
  have he : ∀ z ∈ Set.Ioo (-P.m) (-(P.m/2)),
      shellAt P D S z = ((P.e^2/(8*Real.pi^2)*c*radial R P.m z:ℝ):ℂ) := by
    intro z hz
    have hw : |(-z)| < P.m := by
      rw [abs_neg]
      exact abs_lt.mpr ⟨hz.1,by linarith [hz.2,hp.hm]⟩
    have := shell_rest hp hd hs hw
    rw [neg_neg] at this
    rw [this,self_at_rest hp hq hM hR hz.1 hz.2 h]
  have hv : shellAt P D S (-P.m) = ((P.e^2/(8*Real.pi^2)*c*radial R P.m (-P.m):ℝ):ℂ) := by
    refine tendsto_nhds_unique (((slope_has hp hd hs).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds) (Tendsto.congr' ?_ ((continuous_ofReal.tendsto _).comp
        ((radial_limit hi hp.hm).const_mul (P.e^2/(8*Real.pi^2)*c))))
    filter_upwards [right_near hp.hm] with z hz using (he z hz).symm
  refine ⟨?_,?_⟩
  · rw [valueAt,hv,ofReal_re]
  have hr := (((radial_right hi hp.hm).const_mul (P.e^2/(8*Real.pi^2)*c)).ofReal_comp)
  have hs' := (slope_has hp hd hs).hasDerivWithinAt (s:=Set.Ici (-P.m))
  have hx : (shellAt P D S) =ᶠ[𝓝[≥] (-P.m)]
      fun z => ((P.e^2/(8*Real.pi^2)*c*radial R P.m z:ℝ):ℂ) := by
    filter_upwards [Ico_mem_nhdsGE (show -P.m < -(P.m/2) by linarith [hp.hm])] with z hz
    rcases hz.1.eq_or_lt with e | e
    · rw [← e,hv]
    · exact he z ⟨e,hz.2⟩
  have hu := (uniqueDiffWithinAt_Ici (-P.m)).eq_deriv _ hs'
    (hr.congr_of_eventuallyEq hx hv)
  exact_mod_cast hu

/-- **The charge of the dressed vertex is minus `e` times the slope kernel.** -/
theorem vertex_reading (hv : Irreducible V) (h : VertexForm P D V M) :
    chargeAt P D V = -(P.e^3/(8*Real.pi^2)*c*radialD R P.m (-P.m)) := by
  have hc : Tendsto (fun z : ℝ => restOf (vertexAt P D V (still (-z)) 0)) (𝓝[>] (-P.m))
      (𝓝 (restOf (vertexAt P D V (still P.m) 0))) := by
    simp only [rest_expand]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => Tendsto.mul_const _ ?_
    have hr := region_rest hp (w:=P.m) (abs_of_pos hp.hm).le
    have hj := (Joint.pair hp hd V (K:=7) (by decide) (fun C g _ hh => hv C g hh)
      (x:=fun _ => still P.m) hr 0 i j).continuousAt
    have hl : Continuous fun z : ℝ => (fun _ : Fin 2 => still (-z)) := by
      refine continuous_pi fun _ => continuous_pi fun k => ?_
      fin_cases k <;> simp [still] <;> fun_prop
    have hl' := hl.tendsto (-P.m)
    simp only [neg_neg] at hl'
    exact (hj.tendsto.comp hl').mono_left nhdsWithin_le_nhds
  have hu := tendsto_nhds_unique hc (Tendsto.congr' ?_ ((continuous_ofReal.tendsto _).comp
    ((radialD_limit hi hp.hm).const_mul (P.e^3/(8*Real.pi^2)*c)).neg))
  · rw [chargeAt,temporal_rest hp,hu,ofReal_re]
  · filter_upwards [right_near hp.hm] with z hz
    exact (vertex_at_rest hp hq hM hR hz.1 hz.2 h).symm

end

end
end QED.FourLoop.Shares
end
