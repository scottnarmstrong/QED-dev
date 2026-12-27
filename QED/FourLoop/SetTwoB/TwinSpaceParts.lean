/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpacePartsBase
public import QED.FourLoop.SetTwoB.TwinSpaceGraph
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One integration by parts in the first line of the self-energy graph

At fixed values of the other three parameters the two integrands differ by a total derivative in
the parameter of the first line. The boundary term vanishes at the origin because of its powers of
the parameter. At infinity it has a limit, since its derivative is integrable, and the limit is
zero, since its quotient by the parameter is integrable as well.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Parts
variable {a x b y t : ℝ} {q : Fin 3 → ℝ}

/-! ### A total derivative on the half line -/

/-- A total derivative has integral zero if the function vanishes at the origin and its quotient
by the variable is integrable. -/
theorem total {f f' : ℝ → ℂ} (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (f' t) t)
    (hi : IntegrableOn f' (Ioi 0)) (hq : IntegrableOn (fun t => ((t⁻¹ : ℝ) : ℂ) * f t) (Ioi 0))
    (h₀ : f 0 = 0) : ∫ t in Ioi (0 : ℝ), f' t = 0 := by
  have hl := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hd t (Ioi_subset_Ici_self ht)) hi
  set L := limUnder atTop f
  have hL : L = 0 := by
    by_contra hL
    have hp : 0 < ‖L‖ := norm_pos_iff.mpr hL
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hl.norm.eventually (lt_mem_nhds (half_lt_self hp)))
    refine not_integrableOn_Ioi_inv (a := max N 0) ?_
    refine Integrable.mono' ((hq.mono_set (Ioi_subset_Ioi (le_max_right N 0))).norm.const_mul
      (2 / ‖L‖)) measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := (le_max_right N 0).trans_lt ht
    have h := (hN t ((le_max_left N 0).trans ht.le)).le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht₀)]
    calc t⁻¹ = 2 / ‖L‖ * (t⁻¹ * (‖L‖ / 2)) := by field_simp
      _ ≤ _ := by gcongr
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl, hL, h₀, sub_zero]

/-! ### Separation of the first parameter -/

/-- The first parameter and the other three. -/
def join (z : ℝ × (Fin 3 → ℝ)) : Fin 4 → ℝ := Fin.cons z.1 z.2

theorem slices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin 4 → ℝ) → E}
    (hf : IntegrableOn f (orthant 4)) :
    (∀ᵐ q ∂volume.restrict (orthant 3), IntegrableOn (fun t => f (join (t, q))) (Ioi 0)) ∧
      ∫ w in orthant 4, f w = ∫ q in orthant 3, ∫ t in Ioi (0 : ℝ), f (join (t, q)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
  have hj : (e : ℝ × (Fin 3 → ℝ) → Fin 4 → ℝ) = join := by
    funext z
    simp [e, join, Fin.insertNthEquiv]
  have hs : e ⁻¹' orthant 4 = Ioi 0 ×ˢ orthant 3 := by
    ext z
    rw [hj]
    change (∀ i, 0 < (Fin.cons z.1 z.2 : Fin 4 → ℝ) i) ↔ 0 < z.1 ∧ ∀ i, 0 < z.2 i
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hi := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hf
  have hv := he.setIntegral_preimage_emb e.measurableEmbedding f (orthant 4)
  rw [hs, hj] at hi hv
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  rw [← Measure.prod_restrict] at hv
  exact ⟨hi.prod_left_ae, hv.symm.trans (integral_prod_symm _ hi)⟩

/-! ### One slice -/

/-- The five parameters as functions of the first one. -/
def path (q : Fin 3 → ℝ) (t : ℝ) : Fin 5 → ℝ := wide (join (t, q))

theorem path_eq (q : Fin 3 → ℝ) (t : ℝ) : path q t = ![t, q 0, 0, q 1, q 2] := rfl

theorem path_moves (q : Fin 3 → ℝ) (t : ℝ) : Moves (fun s => coefficient (path q s)) t := by
  have h := hasDerivAt_id' t
  intro i
  fin_cases i
  · exact (h.add_const (q 0)).add_const (q 1)
  · exact hasDerivAt_const t (0 + q 0 + q 2)
  · exact hasDerivAt_const t (q 0)
  · exact h.add_const (q 0)
  · exact hasDerivAt_const t (0 + q 0)

theorem path_det (hq : q ∈ orthant 3) (ht : 0 ≤ t) : det₂ (coefficient (path q t)) ≠ 0 := by
  have h₀ : 0 < q 0 := hq 0
  have h₁ : 0 < q 1 := hq 1
  have h₂ : 0 < q 2 := hq 2
  have h : det₂ (coefficient (path q t)) =
      t * q 0 + t * q 2 + q 0 * q 2 + q 1 * q 0 + q 1 * q 2 := by
    simp only [det₂, coefficient, path_eq, Matrix.cons_val, Fin.isValue]
    ring
  rw [h]
  positivity

/-- A Gaussian moment along the path. -/
def val (q : Fin 3 → ℝ) (l : List (Fin 5)) (t : ℝ) : ℂ := (value l (coefficient (path q t)) : ℝ)

theorem gaussian_val (hg : GaussMoment) (hq : q ∈ orthant 3) (ht : 0 ≤ t) {l : List (Fin 5)}
    (hl : l.length ≤ 3) : gaussian l (path q t) = val q l t :=
  hg (path q t) ht (hq 0).le le_rfl (hq 1) (hq 2) l hl

theorem gaussian_perm {l l' : List (Fin 5)} (h : l.Perm l') (p : Fin 5 → ℝ) :
    gaussian l p = gaussian l' p := by
  have hm (v : Letters) : mono l v = mono l' v := (h.map v).prod_eq
  simp only [gaussian, hm]

theorem val_perm (hg : GaussMoment) (hq : q ∈ orthant 3) (ht : 0 ≤ t) {l l' : List (Fin 5)}
    (h : l.Perm l') (hl : l.length ≤ 3) : val q l t = val q l' t := by
  rw [← gaussian_val hg hq ht hl, ← gaussian_val hg hq ht (h.length_eq ▸ hl), gaussian_perm h]

theorem val_one (hq : q ∈ orthant 3) (ht : 0 ≤ t) (i : Fin 5) :
    HasDerivAt (val q [i]) (-(val q [0, i] t + val q [3, i] t)) t := by
  have h := (one_deriv (path_moves q t) (path_det hq ht) i).ofReal_comp
  refine h.congr_deriv ?_
  push_cast
  rfl

theorem val_two (hq : q ∈ orthant 3) (ht : 0 ≤ t) (i j : Fin 5) :
    HasDerivAt (val q [i, j]) (-(val q [0, i, j] t + val q [3, i, j] t)) t := by
  have h := (two_deriv (path_moves q t) (path_det hq ht) i j).ofReal_comp
  refine h.congr_deriv ?_
  push_cast
  rfl

/-- The numerator over the third power of the first line. -/
def first (q : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  1 / 3 * val q [0, 4] t - 1 / 6 * val q [2, 3] t + 1 / 3 * val q [2] t + 1 / 6 * val q [3, 4] t

/-- The numerator over the squares of the first line and the common line. -/
def second (q : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  1 / 3 * val q [0, 4] t - 1 / 3 * val q [1, 3] t + 2 / 3 * val q [1] t - 1 / 6 * val q [2, 3] t +
    1 / 6 * val q [2, 4] t + 1 / 3 * val q [2] t + 1 / 6 * val q [3, 4] t + 1 / 6 * val q [4, 4] t

/-- The boundary term. -/
def edge (q : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ 3 / 6 * first q t + (t : ℂ) ^ 2 / 2 * (q 0 * second q t)

/-- The two integrands differ by the derivative of the boundary term. -/
theorem edge_deriv (hg : GaussMoment) (hq : q ∈ orthant 3) (ht : 0 ≤ t) :
    HasDerivAt (edge q) (lift selfTerms (path q t) - lift selfRaw (path q t)) t := by
  have o := val_one hq ht
  have w := val_two hq ht
  have h₁ := ((((w 0 4).const_mul (1 / 3)).sub ((w 2 3).const_mul (1 / 6))).add
    ((o 2).const_mul (1 / 3))).add ((w 3 4).const_mul (1 / 6))
  have h₂ := (((((((w 0 4).const_mul (1 / 3)).sub ((w 1 3).const_mul (1 / 3))).add
    ((o 1).const_mul (2 / 3))).sub ((w 2 3).const_mul (1 / 6))).add
    ((w 2 4).const_mul (1 / 6))).add ((o 2).const_mul (1 / 3))).add
    ((w 3 4).const_mul (1 / 6)) |>.add ((w 4 4).const_mul (1 / 6))
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h := (((hc.pow 3).div_const 6).mul h₁).add
    (((hc.pow 2).div_const 2).mul (h₂.const_mul (q 0 : ℂ)))
  refine HasDerivAt.congr_deriv (f := edge q) h ?_
  have p₁ : val q [3, 0, 4] t = val q [0, 3, 4] t := val_perm hg hq ht (by decide) (by decide)
  have p₂ : val q [3, 2, 3] t = val q [2, 3, 3] t := val_perm hg hq ht (by decide) (by decide)
  have p₃ : val q [3, 2] t = val q [2, 3] t := val_perm hg hq ht (by decide) (by decide)
  have p₄ : val q [3, 1, 3] t = val q [1, 3, 3] t := val_perm hg hq ht (by decide) (by decide)
  have p₅ : val q [3, 1] t = val q [1, 3] t := val_perm hg hq ht (by decide) (by decide)
  have p₆ : val q [3, 2, 4] t = val q [2, 3, 4] t := val_perm hg hq ht (by decide) (by decide)
  have e {l : List (Fin 5)} (hl : l.length ≤ 3) := gaussian_val hg hq ht hl
  have s₀ : path q t 0 = t := rfl
  have s₁ : path q t 1 = q 0 := rfl
  simp only [lift, selfTerms, selfRaw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    load, slot, s₀, s₁]
  rw [e (l := [0, 0]) (by decide), e (l := [0, 2]) (by decide), e (l := [0, 3, 3]) (by decide),
    e (l := [0, 3, 4]) (by decide), e (l := [0, 3]) (by decide), e (l := [0, 4]) (by decide),
    e (l := [0]) (by decide), e (l := [2, 3, 3]) (by decide), e (l := [2, 3]) (by decide),
    e (l := [2]) (by decide), e (l := [3, 3, 3]) (by decide), e (l := [3, 3]) (by decide),
    e (l := [3, 4]) (by decide), e (l := [0, 0, 4]) (by decide), e (l := [0, 2, 3]) (by decide),
    e (l := [3, 3, 4]) (by decide), e (l := [0, 1, 3]) (by decide), e (l := [0, 1]) (by decide),
    e (l := [0, 2, 4]) (by decide), e (l := [0, 4, 4]) (by decide),
    e (l := [1, 3, 3]) (by decide), e (l := [1, 3]) (by decide), e (l := [2, 3, 4]) (by decide),
    e (l := [3, 4, 4]) (by decide), e (l := [1]) (by decide), e (l := [2, 4]) (by decide),
    e (l := [4, 4]) (by decide)]
  simp only [p₁, p₂, p₃, p₄, p₅, p₆, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  norm_num [Nat.factorial]
  ring

/-- The photon factors do not depend on the first parameter. -/
def light (a x b y : ℝ) (q : Fin 3 → ℝ) : ℂ := (drop a x (q 1) * drop b y (q 2) : ℝ)

/-- Integrability of all monomials of a list of terms on one slice. -/
def Fine (G : List Term) (a x b y : ℝ) (q : Fin 3 → ℝ) : Prop :=
  ∀ T ∈ G, ∀ r ∈ T.rows, IntegrableOn (fun t : ℝ =>
    (load T (path q t) : ℂ) * gaussian r.2 (path q t) * light a x b y q) (Ioi 0)

theorem Fine.lift_int {G : List Term} (h : Fine G a x b y q) :
    IntegrableOn (fun t => lift G (path q t) * light a x b y q) (Ioi 0) := by
  simp only [lift_mul]
  exact (terms_integral G _ h).1

/-- The quotient of the boundary term by the parameter is integrable. -/
theorem edge_int (hg : GaussMoment) (hq : q ∈ orthant 3) (hr : Fine selfRaw a x b y q)
    (hs : Fine selfTerms a x b y q) :
    IntegrableOn (fun t => ((t⁻¹ : ℝ) : ℂ) * (edge q t * light a x b y q)) (Ioi 0) := by
  have s₀ (t : ℝ) : path q t 0 = t := rfl
  have s₁ (t : ℝ) : path q t 1 = q 0 := rfl
  let T : Term := selfRaw[0]
  let U : Term := selfTerms[1]
  have k (l : List (Fin 5)) (hl : l.length ≤ 3) (hm : ∃ r ∈ T.rows, r.2 = l) :
      IntegrableOn (fun t : ℝ => (t : ℂ) ^ 2 / 2 * val q l t * light a x b y q) (Ioi 0) := by
    obtain ⟨r, hr', rfl⟩ := hm
    refine (hr T (by simp [T, selfRaw]) r hr').congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [gaussian_val hg hq (le_of_lt ht) hl, T, selfRaw, List.getElem_cons_zero, load, slot,
      s₀, s₁]
    norm_num [Nat.factorial]
  have m (l : List (Fin 5)) (hl : l.length ≤ 3) (hm : ∃ r ∈ U.rows, r.2 = l) :
      IntegrableOn (fun t : ℝ => (t : ℂ) * q 0 * val q l t * light a x b y q) (Ioi 0) := by
    obtain ⟨r, hr', rfl⟩ := hm
    refine (hs U (by simp [U, selfTerms]) r hr').congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [gaussian_val hg hq (le_of_lt ht) hl, U, selfTerms, List.getElem_cons_succ,
      List.getElem_cons_zero, load, slot, s₀, s₁]
    norm_num [Nat.factorial]
  have k₁ := ((k [0, 4] (by decide) (by decide)).const_mul (1 / 9)).sub
    ((k [2, 3] (by decide) (by decide)).const_mul (1 / 18))
  have k₂ := ((k [2] (by decide) (by decide)).const_mul (1 / 9)).add
    ((k [3, 4] (by decide) (by decide)).const_mul (1 / 18))
  have m₁ := ((m [0, 4] (by decide) (by decide)).const_mul (1 / 6)).sub
    ((m [1, 3] (by decide) (by decide)).const_mul (1 / 6))
  have m₂ := ((m [1] (by decide) (by decide)).const_mul (1 / 3)).sub
    ((m [2, 3] (by decide) (by decide)).const_mul (1 / 12))
  have m₃ := ((m [2, 4] (by decide) (by decide)).const_mul (1 / 12)).add
    ((m [2] (by decide) (by decide)).const_mul (1 / 6))
  have m₄ := ((m [3, 4] (by decide) (by decide)).const_mul (1 / 12)).add
    ((m [4, 4] (by decide) (by decide)).const_mul (1 / 12))
  refine IntegrableOn.congr_fun ((k₁.add k₂).add ((m₁.add m₂).add (m₃.add m₄))) (fun t ht => ?_)
    measurableSet_Ioi
  have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  simp only [Pi.add_apply, Pi.sub_apply, edge, first, second]
  push_cast
  field_simp
  ring

/-- The integration by parts on one slice. -/
theorem slice (hg : GaussMoment) (hq : q ∈ orthant 3) (hr : Fine selfRaw a x b y q)
    (hs : Fine selfTerms a x b y q) :
    ∫ t in Ioi (0 : ℝ), lift selfRaw (path q t) * light a x b y q =
      ∫ t in Ioi (0 : ℝ), lift selfTerms (path q t) * light a x b y q := by
  have hi := hs.lift_int.sub hr.lift_int
  have h := total (f := fun t => edge q t * light a x b y q)
    (f' := fun t => lift selfTerms (path q t) * light a x b y q -
      lift selfRaw (path q t) * light a x b y q)
    (fun t ht => ((edge_deriv hg hq ht).mul_const _).congr_deriv (sub_mul _ _ _))
    hi (edge_int hg hq hr hs) (by simp [edge])
  rw [integral_sub hs.lift_int hr.lift_int] at h
  exact (sub_eq_zero.mp h).symm
end Parts

open Parts in
/-- **One integration by parts in the first line of the self-energy graph**, given the Gaussian
moments and the absolute convergence of the monomials. -/
theorem selfParts (hg : GaussMoment) (hp : ParamFinite) : SelfParts := by
  intro a x b y ha hx hb hy
  have h := (hp a x b y ha hx hb hy).1
  have fine (G : List Term) (hG : G ⊆ ladderTerms ++ selfTerms ++ selfRaw) :
      (∀ᵐ q ∂volume.restrict (orthant 3), Fine G a x b y q) ∧
        ∫ w in orthant 4, lift G (wide w) * pairDrop a x b y (wide w) =
          ∫ q in orthant 3, ∫ t in Ioi (0 : ℝ), lift G (path q t) * light a x b y q := by
    refine ⟨?_, ?_⟩
    · refine (ae_ball_iff (List.finite_toSet G).countable).mpr fun T hT => ?_
      refine (ae_ball_iff (List.finite_toSet T.rows).countable).mpr fun r hr => ?_
      exact (slices (h T (hG hT) r hr)).1
    · refine (slices ?_).2
      simp only [lift_mul]
      exact (terms_integral G _ fun T hT => h T (hG hT)).1
  have hr := fine selfRaw (List.subset_append_right _ _)
  have hs := fine selfTerms fun T hT =>
    List.mem_append_left _ (List.mem_append_right _ hT)
  rw [hr.2, hs.2]
  refine integral_congr_ae ?_
  filter_upwards [hr.1, hs.1, ae_restrict_mem (orthant_measurable 3)] with q h₁ h₂ hq
  exact slice hg hq h₁ h₂
end
end QED.ChainPilot.Twin.Space
end
