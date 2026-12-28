/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.NearCone
public import QED.FourLoop.PowerCounting.CutVertex
public import QED.FourLoop.PowerCounting.PlaneRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A heavy lepton on its mass shell, with lighter leptons on the closed loops

The external lepton `Φ.openLine` has mass `M`, which may be much larger than the electron mass. The
open line has the threshold `M`, a closed loop has the threshold `P.m` of the electron, and a photon
line has the threshold `min mγ Λ`. If every partial sum of the external momenta lies below the sum
of the thresholds of the lines that it crosses, the energies can be shifted without meeting a mass
shell (`clear_of_cuts`). A cut that separates the two ends of the open line crosses the open line
and one more line, so its thresholds add up to at least `M + r`, with `r = lightRadius P`. This
gives the self-energy for `p² > -(M + r)²` (`Admissible.self_clear`) and the vertex on the mass
shell (`Admissible.vertex_clear`).
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.Graded QED.TwoLoop.Routing QED.TwoLoop.Bridge
open QED.PowerCounting QED.PowerCounting.Network
open QED.Minkowski (dot dot_eq)
open scoped Classical

namespace QED.LeptonFamilies

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} {P : Params} {Φ : Lepton.Flavors F}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec}

/-! ### Cuts with a threshold on every line -/

/-- The sum of the thresholds of the lines that cross the cut `S`. -/
def cutMass (t : Line C → ℝ) (S : Finset (Fin N)) : ℝ :=
  capacity Line.ends t Finset.univ S

theorem cut_energy (t : Line C → ℝ) (S : Finset (Fin N)) (y : Line C → Space) :
    energy (cutMass t S) (∑ i, sign Line.ends S i • y i) ≤
      capacity Line.ends (fun i => energy (t i) (y i)) Finset.univ S := by
  apply (energy_sum _ (fun i : Line C => |sign Line.ends S i| * t i)
    (fun i => sign Line.ends S i • y i)).trans
  exact Finset.sum_le_sum fun i _ => le_of_eq
    (energy_scale (cases_sign Line.ends S i) _ _)

theorem cut_uniform {t : Line C → ℝ} (h : ∀ S : Finset (Fin N), outward C po pi q S = 0 ∨
      -(cutMass t S) ^ 2 < dot (outward C po pi q S) (outward C po pi q S)) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ S : Finset (Fin N),
      |outward C po pi q S 0| ≤ s * energy (cutMass t S) (Fin.tail (outward C po pi q S)) := by
  have hall (S : Finset (Fin N)) : ∀ᶠ s in 𝓝[<] (1 : ℝ),
      |outward C po pi q S 0| ≤ s * energy (cutMass t S) (Fin.tail (outward C po pi q S)) := by
    rcases h S with hz | hs
    · rw [hz]
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)] with s hs
      simpa using mul_nonneg hs.le (energy_nonneg (cutMass t S) (Fin.tail (0 : Vec)))
    · let z := energy (cutMass t S) (Fin.tail (outward C po pi q S))
      have hh : |outward C po pi q S 0| < 1 * z := by simpa [z] using energy_strict _ hs
      have ht : Tendsto (fun s => s * z) (𝓝[<] (1 : ℝ)) (𝓝 (1 * z)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const z
      exact (ht.eventually (lt_mem_nhds hh)).mono fun _ hx => le_of_lt hx
  have hlt : ∀ᶠ s in 𝓝[<] (1 : ℝ), s < 1 := self_mem_nhdsWithin
  exact ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
    (hlt.and (eventually_all.mpr hall))).exists

/-- **Cut criterion.** The external momenta can be routed below the thresholds `t`. -/
theorem clear_of_cuts {t : Line C → ℝ} (ht : ∀ i, 0 < t i)
    (hl : ∀ i M, Carried P Φ i M → t i ^ 2 ≤ M ^ 2) (hc : External C)
    (hm : ∑ i, po i = ∑ i, pi i + ∑ i, q i)
    (h : ∀ S : Finset (Fin N), outward C po pi q S = 0 ∨
      -(cutMass t S) ^ 2 < dot (outward C po pi q S) (outward C po pi q S)) :
    ∃ θ, LineClear P Φ po pi q C θ := by
  obtain ⟨s, hs, hs1, hu⟩ := cut_uniform h
  let w (v : Spaces (n C)) (i : Line C) := s * energy (t i) (spaceAt C po pi q v i)
  let b (_ : Spaces (n C)) (v : Fin N) := -externalMomentum C po pi q v 0
  have hf (v : Spaces (n C)) : feasible Line.ends (b v) (w v) Finset.univ := by
    intro S
    have hv := cut_energy t S (spaceAt C po pi q v)
    rw [spatial_sum hc hm] at hv
    have hz : (∑ x ∈ S, b v x) = outward C po pi q S 0 := by
      simp [b, outward, Finset.sum_apply]
    rw [hz]
    refine (le_abs_self _).trans ((hu S).trans ((mul_le_mul_of_nonneg_left hv hs.le).trans ?_))
    unfold capacity
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => le_of_eq (mul_left_comm _ _ _)
  have hw (i : Line C) : Continuous (fun v => w v i) :=
    continuous_const.mul ((continuous_energy _).comp (continuous_spaceAt C po pi q i))
  have h₀ (v : Spaces (n C)) : ∑ x, b v x = 0 := by
    simpa [b, Finset.sum_apply] using congrFun (total_mom hc hm) 0
  obtain ⟨f, hc', hk, hb⟩ := solve (b := b) (w := w) Line.ends Finset.univ hw
    (fun _ _ => mul_nonneg hs.le (energy_nonneg _ _)) (fun _ => continuous_const) h₀ hf
  obtain ⟨θ, hθ, he⟩ := realize hc hm hc' hb
  refine ⟨θ, hθ, fun i => ?_⟩
  obtain ⟨δ, hδ⟩ := gap_of_ratio (q := extPart C po pi q i) (a := coefficients C i)
    (θ := θ) (ht i) hs hs1 (fun v => by rw [he]; exact hk v i)
  exact ⟨_, δ, hδ, hl i⟩

/-! ### The thresholds of the lines -/

/-- The lightest mass on a line: the open lepton, the electron on a closed loop, or a photon. -/
def lineMass (P : Params) (Φ : Lepton.Flavors F) (i : Line C) : ℝ :=
  Sum.elim (fun f => if cycleOf f = none then Φ.mass Φ.openLine else P.m)
    (fun _ => min P.mγ P.Λ) i

variable [Fintype F] [DecidableEq F] {rep : F → F}

theorem Admissible.radius_le (hA : Admissible P Φ rep) (i : Line C) :
    lightRadius P ≤ lineMass P Φ i := by
  rcases i with f | u
  · refine (min_le_left _ _).trans ?_
    simp only [lineMass, Sum.elim_inl]
    split_ifs
    · exact hA.lightest _
    · exact le_rfl
  · exact min_le_right _ _

theorem Admissible.lineMass_pos (hA : Admissible P Φ rep) (i : Line C) : 0 < lineMass P Φ i :=
  hA.lightRadius_pos.trans_le (hA.radius_le i)

theorem Admissible.lineMass_le (hA : Admissible P Φ rep) {i : Line C} {M : ℝ}
    (h : Carried P Φ i M) : lineMass P Φ i ^ 2 ≤ M ^ 2 := by
  refine pow_le_pow_left₀ (hA.lineMass_pos i).le ?_ _
  rcases i with f | u
  · obtain ⟨x, hx, rfl⟩ := h
    simp only [lineMass, Sum.elim_inl]
    split_ifs with hf
    · rw [hx hf]
    · exact hA.lightest x
  · rcases (show M = P.mγ ∨ M = P.Λ from h) with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

/-! ### Cuts of an irreducible graph -/

variable {S : Finset (Fin N)}

/-- A cut of an irreducible graph crosses at least two lines. -/
theorem Admissible.second_line (hA : Admissible P Φ rep) (hc : IsOnePI C) {e : Line C}
    (he : sign Line.ends S e ≠ 0) :
    lineMass P Φ e + lightRadius P ≤ cutMass (lineMass P Φ : Line C → ℝ) S := by
  have hb : bit S e.ends.1 ≠ bit S e.ends.2 := fun h => he (sub_eq_zero.mpr h.symm)
  obtain ⟨f, hf⟩ := detour hc e e.ends.1 e.ends.2
  obtain ⟨i, hi, hs⟩ := path_crosses hf hb
  have hn : e ≠ i := Ne.symm hi
  have hl := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {e, i}) (f :=
    fun j => |sign Line.ends S j| * lineMass P Φ j) (fun j _ _ =>
      mul_nonneg (abs_nonneg _) (hA.lineMass_pos j).le)
  rw [Finset.sum_pair hn, abs_eq he (cases_sign _ _ _), abs_eq hs (cases_sign _ _ _),
    one_mul, one_mul] at hl
  exact (add_le_add le_rfl (hA.radius_le _)).trans hl

theorem Admissible.pair_cut (hA : Admissible P Φ rep) (hc : IsOnePI C) {x y : Fin N}
    (h : bit S x ≠ bit S y) : 2 * lightRadius P ≤ cutMass (lineMass P Φ : Line C → ℝ) S := by
  obtain ⟨f, hf⟩ := path (hc.2.1 x y)
  obtain ⟨i, _, hi⟩ := path_crosses hf h
  rw [two_mul]
  exact (add_le_add (hA.radius_le i) le_rfl).trans (hA.second_line hc hi)

variable {B : Contraction 1 na κ}

/-- The photon lines and the closed loops. -/
def offLine (B : Contraction 1 na κ) : Set (Line B) :=
  {i | ∀ f : FermionLine B, i = .inl f → cycleOf f ≠ none}

/-- The open line joins its two ends, without the closed loops. -/
theorem along_line (e : Ends B) :
    Relation.ReflTransGen (Joined B (offLine B)) e.target.1 e.source.1 := by
  let p : SpinEnds B → Prop := Sum.elim (fun _ => True) (fun t =>
    tag B (.inr t) = none ∧ Relation.ReflTransGen (Joined B (offLine B)) e.target.1 t.1)
  have forward' (a : SpinEnds B) (h : p a) : p (B.1.1 a) := by
    rcases a with i | t
    · rw [Subsingleton.elim i 0, e.leave]
      refine ⟨?_, Relation.ReflTransGen.refl⟩
      rw [← e.leave, tag_around, tag_open]
    cases he : B.1.1 (.inr t) with
    | inl j => trivial
    | inr s =>
      let f : FermionLine B := ⟨t, by simp [he]⟩
      have eq : f.tail = s := Sum.inr.inj ((sigma f).symm.trans he)
      refine ⟨by rw [← he, tag_around]; exact h.1,
        Relation.ReflTransGen.tail h.2 ⟨.inl f, ?_, .inr ?_⟩⟩
      · intro hf
        exact hf f rfl h.1
      · change (f.tail.1, t.1) = (s.1, t.1)
        rw [eq]
  have hpow (i : ℕ) : p ((B.1.1 ^ i) (.inl 0)) := by
    induction i with
    | zero => exact True.intro
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact forward' _ ih
  have hs : B.1.1.SameCycle (.inl 0) (.inr e.source) := by
    rw [← e.enter]
    exact (Equiv.Perm.SameCycle.refl _ _).apply_left
  obtain ⟨i, hi⟩ := hs.exists_nat_pow_eq
  have h := hpow i
  rw [hi] at h
  exact h.2

/-- A cut that separates the ends of the open line crosses the open line and one more line. -/
theorem Admissible.spin_cut (hA : Admissible P Φ rep) (hc : IsOnePI B) (e : Ends B)
    (h : bit S e.source.1 ≠ bit S e.target.1) :
    Φ.mass Φ.openLine + lightRadius P ≤ cutMass (lineMass P Φ : Line B → ℝ) S := by
  obtain ⟨f, hf⟩ := path (reverse_walk (along_line e))
  obtain ⟨i, hi, hs⟩ := path_crosses hf h
  have hx : ∃ f : FermionLine B, i = .inl f ∧ cycleOf f = none := by
    simpa [offLine] using hi
  obtain ⟨f, rfl, hf⟩ := hx
  have hl := hA.second_line hc hs
  simpa only [lineMass, Sum.elim_inl, ite_eq_left hf] using hl

/-! ### The self-energy and the vertex -/

theorem self_out {B : Contraction 1 0 κ} (e : Ends B) (p : Vec) (S : Finset (Fin N)) :
    outward B ![p] ![p] ![] S =
      (if e.target.1 ∈ S then p else 0) - if e.source.1 ∈ S then p else 0 := by
  have hin (v : Fin N) : (∃ s : Wick.FermionVertex κ, s.1 = v ∧ B.1.1 (.inr s) = .inl 0) ↔
      e.source.1 = v := by
    refine ⟨fun ⟨s, hs, h⟩ => ?_, fun h => ⟨_, h, e.enter⟩⟩
    rwa [Sum.inr.inj (B.1.1.injective (e.enter.trans h.symm))]
  have hout (v : Fin N) : (∃ s : Wick.FermionVertex κ, s.1 = v ∧ B.1.1 (.inl 0) = .inr s) ↔
      e.target.1 = v := by
    refine ⟨fun ⟨s, hs, h⟩ => ?_, fun h => ⟨_, h, e.leave⟩⟩
    rwa [Sum.inr.inj (e.leave.symm.trans h)]
  simp only [outward, externalMomentum, hin, hout, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero,
    Matrix.cons_val_fin_one, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  abel

theorem Admissible.self_clear (hA : Admissible P Φ rep) {B : Contraction 1 0 κ} (hc : IsOnePI B)
    {p : Vec} (h : -(Φ.mass Φ.openLine + lightRadius P) ^ 2 < dot p p) :
    ∃ θ, LineClear P Φ ![p] ![p] ![] B θ := by
  obtain ⟨e⟩ := endpoints hc.1
  refine clear_of_cuts hA.lineMass_pos (fun _ _ => hA.lineMass_le) (.of_one hc (by decide))
    (by simp) fun S => ?_
  rw [self_out e]
  have hm := add_pos (hA.mass_pos Φ.openLine) hA.lightRadius_pos
  have hs (hb : bit S e.source.1 ≠ bit S e.target.1) := stronger hm (hA.spin_cut hc e hb) h
  by_cases hi : e.source.1 ∈ S <;> by_cases ho : e.target.1 ∈ S <;>
    simp only [hi, ho, ite_true, ite_false, sub_zero, zero_sub, sub_self, neg_dot, true_or]
  all_goals exact .inr (hs (by simp [bit, hi, ho]))

/-- The region of the external momenta for the vertex of the open lepton. -/
def VertexCone (P : Params) (Φ : Lepton.Flavors F) (p' p : Vec) : Prop :=
  -(Φ.mass Φ.openLine + lightRadius P) ^ 2 < dot p' p' ∧
  -(Φ.mass Φ.openLine + lightRadius P) ^ 2 < dot p p ∧
  -(2 * lightRadius P) ^ 2 < dot (p' - p) (p' - p)

theorem Admissible.vertex_clear (hA : Admissible P Φ rep) {B : Contraction 1 1 κ} (hc : IsOnePI B)
    {p' p : Vec} (h : VertexCone P Φ p' p) :
    ∃ θ, LineClear P Φ (fun _ => p') (fun _ => p) (fun _ => p' - p) B θ := by
  obtain ⟨e⟩ := endpoints hc.1
  obtain ⟨z, hz⟩ := photon_end hc.1
  refine clear_of_cuts hA.lineMass_pos (fun _ _ => hA.lineMass_le) (.of_one hc (by decide))
    (by simp) fun S => ?_
  rw [vertex_out e hz]
  have hr := hA.lightRadius_pos
  have hm := add_pos (hA.mass_pos Φ.openLine) hr
  have hs (hb : bit S e.source.1 ≠ bit S e.target.1) :=
    And.intro (stronger hm (hA.spin_cut hc e hb) h.1) (stronger hm (hA.spin_cut hc e hb) h.2.1)
  have ht (hb : bit S e.source.1 ≠ bit S z.1) :=
    stronger (by linarith only [hr]) (hA.pair_cut hc hb) h.2.2
  by_cases hi : e.source.1 ∈ S <;> by_cases ho : e.target.1 ∈ S <;> by_cases hq : z.1 ∈ S <;>
    simp only [hi, ho, hq, ite_true, ite_false, zero_add, add_zero, sub_zero, zero_sub,
      add_sub_cancel, show (p' - p) - p' = -p by abel, sub_self, neg_zero,
      neg_neg, neg_dot, true_or]
  all_goals first
    | exact .inr (hs (by simp [bit, hi, ho])).1
    | exact .inr (hs (by simp [bit, hi, ho])).2
    | exact .inr (ht (by simp [bit, hi, hq]))
    | exact .inr (by rw [← neg_dot, neg_sub]; exact ht (by simp [bit, hi, hq]))

theorem Admissible.vertex_shell (hA : Admissible P Φ rep) {p' p : Vec}
    (ho : dot p' p' = -Φ.mass Φ.openLine ^ 2) (hi : dot p p = -Φ.mass Φ.openLine ^ 2)
    (hs : 0 ≤ dot (p' - p) (p' - p)) : VertexCone P Φ p' p := by
  have hr := hA.lightRadius_pos
  have hm := hA.mass_pos Φ.openLine
  have ht : -(Φ.mass Φ.openLine + lightRadius P) ^ 2 < -Φ.mass Φ.openLine ^ 2 := by nlinarith
  refine ⟨by rwa [ho], by rwa [hi], lt_of_lt_of_le ?_ hs⟩
  nlinarith

end

end QED.LeptonFamilies

end
