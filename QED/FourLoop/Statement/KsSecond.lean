/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsFirst
public import QED.ChainProof.SetASpecUStar

/-!
# The two-loop polarization as a single spectral insertion

The weights receive their actual limiting values at zero. Every term
keeps its full dependence on positive prescription.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
open QED.Graded QED.GradedProof.RPi4 QED.OrderNine QED.ChainPilot.Dispersion
namespace QED.ChainPilot.KS
noncomputable section


open QED.ChainPilot.Dispersion (Pair)
open QED.ChainProof.SetANestedAt

variable {P : Params} {D : Ct}

def densityOf {m : ℝ} {q : SAOuterTerm} (h : q.Good m) : Density m (volume.restrict (simplexSet q.n)) where
  M t := Real.sqrt (q.A t)
  x := q.ξ
  w ε := if ε = 0 then q.w₀ else q.w ε
  mass := h.2.1.sqrt
  arg := h.2.2.1
  lo := .of_forall fun t => (le_abs_self _).trans (Real.abs_le_sqrt (h.2.2.2.1 t))
  mem := h.2.2.2.2.1
  majorant := by
    obtain ⟨a,ha,hb⟩ := h.2.2.2.2.2.1
    exact ⟨a,ha,fun ε he ht => by simp only [he.ne',↓reduceIte];exact hb ε he ht⟩
  lim := by
    filter_upwards [h.2.2.2.2.2.2] with t ht
    simp only [↓reduceIte]
    exact ht.congr' (ev_pos_le_one.mono fun ε he => by simp [he.1.ne'])

theorem realize_term {m : ℝ} {q : SAOuterTerm} (h : q.Good m) :
    ∃ W : Pair m 1, ∀ ε, 0 < ε → ∀ k u v, q.val ε k u v = W.tensor ε k u v := by
  let _ : IsFiniteMeasure (volume.restrict (simplexSet q.n)) :=
    isFiniteMeasure_restrict.mpr (isCompact_simplexSet q.n).measure_lt_top.ne
  let d := densityOf h
  let F := power (d.val q.r) q.j
  have hf {ε : ℝ} (he : 0 < ε) (k : Vec) :
      F ε (Minkowski.dot k k) = saSpecScalar q.j q.r q.A q.ξ (q.w ε) ε k := by
    simp only [F,power,d,Density.val,Density.line,densityOf,he.ne',↓reduceIte]
    rfl
  have hd := h.1
  cases hq : q.t
  · simp only [hq,Bool.false_eq_true,↓reduceIte] at hd
    refine ⟨⟨F,_,Series.atom d q.r (by omega),Series.zero⟩,fun ε hε k u v => ?_⟩
    simp only [Pair.tensor_apply,hf hε,SAOuterTerm.val,hq,saTens]
    ring
  · simp only [hq,↓reduceIte] at hd
    have hg : Series m (2*1-1) F := Series.atom d q.r (by omega)
    refine ⟨⟨_,_,Series.zero,hg.neg⟩,fun ε hε k u v => ?_⟩
    simp only [Pair.tensor_apply,hf hε,SAOuterTerm.val,hq,saTens,ofReal_mul]
    ring

theorem realize_list {m : ℝ} {L : List (ℂ × SAOuterTerm)} (h : ∀ q ∈ L, q.2.Good m) :
    ∃ W : Pair m 1, ∀ ε, 0 < ε → ∀ k u v, saOuterTensor L ε k u v = W.tensor ε k u v := by
  induction L with
  | nil =>
    refine ⟨Pair.zero m 1,fun ε _ k u v => ?_⟩
    simp [saOuterTensor,Pair.tensor_apply,Pair.zero]
  | cons q qs ih =>
    obtain ⟨U,hu⟩ := realize_term (h q List.mem_cons_self)
    obtain ⟨V,hv⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    refine ⟨(U.times q.1).add V,fun ε he k u v => ?_⟩
    rw [Pair.add_tensor,Pair.scale_tensor,← hu ε he,← hv ε he]
    simp [saOuterTensor]

theorem Physical.spectrum (h : Physical P) (hd : OrderNine.lower P D) :
    HasSpectrum P 1 (vp P D 2) := by
  have hm : ∀ g, P.m ≤ (flavors P).mass g :=
    le_leptonFlavors_mass P noHeavy h.h₁ h.h₂ (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0)
  obtain ⟨L,hL,hV⟩ := setASpecU_vacuumPolarizationPart_two P (flavors P) D leptonRep P.m
    h.hm hm h.hγ h.hΛ leptonRep_idem
    (leptonFlavors_blockPV₁ P noHeavy h.ha fun j => j.elim0)
    (leptonFlavors_blockPV₂ P noHeavy h.hb fun j => j.elim0)
    (hD_of_renormalized _ _ _ hd)
  obtain ⟨W,hw⟩ := realize_list hL
  refine ⟨W,?_⟩
  intro ε he ht k
  funext u v
  rw [vp,hV ε he ht,hw ε he]
  simp [Dispersion.gap]
  rfl
end
end QED.ChainPilot.KS
end
