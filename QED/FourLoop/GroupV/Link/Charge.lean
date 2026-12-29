/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.SideOrders
public import QED.FourLoop.GroupV.Link.EntryMoment

/-!
# The charge of a graph
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.SetCLink (RepC)
open QED.ChainProof.SetECtNumLink (OpenData)
open QED.ChainProof.SetECtProj (projLines shiftPt)
open QED.ThreeLoopD.SetDTrace (sdRestSpinSum)
open QED.ThreeLoopE.SetETrace (SeSpinMatrix)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.OpenCatalogue.Routing
open MeasureTheory Filter Topology
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The rest trace is a finite linear combination of matrix entries. -/
private theorem selfTrace_entries (A : SeSpinMatrix) :
    restTrace A = ∑ i : Fin 4, ∑ j : Fin 4, (sdRestSpinSum i j / 4) * A j i := by
  simp only [restTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Scalar multiplication passes through the rest trace. -/
private theorem selfTrace_smul (c : ℂ) (A : SeSpinMatrix) :
    restTrace (c • A) = c * restTrace A := by
  unfold restTrace
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Entrywise convergence gives convergence of the rest trace. -/
private theorem selfTrace_tendsto {f : Filter ℝ} {Y : ℝ → SeSpinMatrix} {A : SeSpinMatrix}
    (hY : ∀ i j, Tendsto (fun ε => Y ε i j) f (𝓝 (A i j))) :
    Tendsto (fun ε => restTrace (Y ε)) f (𝓝 (restTrace A)) := by
  simp only [selfTrace_entries]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hY j i).const_mul _

/-- The rest trace commutes with entrywise integration. -/
private theorem selfTrace_integral {L : ℕ} (A : (Fin L → Momentum) → SeSpinMatrix)
    (hA : ∀ i j, Integrable (fun y => A y i j)) :
    restTrace (Matrix.of fun i j => ∫ y, A y i j) = ∫ y, restTrace (A y) := by
  have hint (i : Fin 4) : Integrable (fun y => ∑ j, (sdRestSpinSum i j / 4) * A y j i) :=
    integrable_finsetSum _ fun j _ => (hA j i).const_mul _
  have hsum (i : Fin 4) : (∫ y, ∑ j, (sdRestSpinSum i j / 4) * A y j i) =
      ∑ j, (sdRestSpinSum i j / 4) * ∫ y, A y j i := by
    rw [integral_finsetSum _ (fun j _ => (hA j i).const_mul _)]
    simp_rw [integral_const_mul]
  simp only [selfTrace_entries, Matrix.of_apply]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp_rw [hsum]

/-- The undifferentiated temporal matrix on the shifted contour at rest. -/
private def contourMatrix {m L : ℕ} {R : RepC (m + 1)} (h : Standard R.rep)
    (P : Params) (D : Ct) (d : Fin L ≃ PhotonLine R.rep) (O : OpenData R.rep L)
    (b : Fin L → ℝ) (y : Fin L → Momentum) : SeSpinMatrix :=
  let S := projLines O P (row d) (h.side O)
  let U := Levels.localParams P (flavors P) D R.grad
  Matrix.of fun i j => S.ratF 0 (Motion.poly O P U S 0 0 i j) 0 0 (shiftPt Complex.I b y)

/-- Removing the prescription and taking the temporal trace gives a contour integral. -/
private theorem temporal_contour {m L : ℕ} {R : RepC (m + 1)} (h : Standard R.rep)
    (P : Params) (D : Ct) (d : Fin L ≃ PhotonLine R.rep) (O : OpenData R.rep L)
    (ho : O.phot = d) (hL : 0 < L) {b : Fin L → ℝ} (hb : Safe P b) :
    Tendsto (chargeTrace P.m (entryVertex P D ⟨m + 1, R.kinds, R.rep, R.grad⟩)) (𝓝[>] 0)
      (𝓝 (((1 / Complex.I) * Complex.I ^ L) * ∫ y, restTrace (contourMatrix h P D d O b y))) := by
  have hQ : Index.physical P (flavors P) = P := by cases P; rfl
  have hmotion := h.motion P (flavors P) D d O R.grad
  rw [hQ] at hmotion
  let p := restMomentum P.m
  let c := (1 / Complex.I) * Complex.I ^ L
  have hgap : (Motion.shifted O P (row d) (h.side O) p p).Gap b := by
    rw [Motion.atRest]
    exact h.open_gap d O P (h.side O) ho hb
  have hpower := h.power d O P (h.side O) ho hL
  have hentry (i j : Fin 4) :
      Integrable (fun y => contourMatrix h P D d O b y i j) ∧
      Tendsto (fun ε => onEntry P (flavors P) D R.rep R.grad ε p p 0 i j) (𝓝[>] 0)
        (𝓝 (Complex.I ^ L * ∫ y, contourMatrix h P D d O b y i j)) := by
    rw [hmotion]
    simpa only [p, Motion.atRest, contourMatrix, Matrix.of_apply] using
      Motion.entry (Levels.localParams P (flavors P) D R.grad) (h.route O) hpower p p hgap 0 i j
  let A : SeSpinMatrix := c • Matrix.of fun i j => ∫ y, contourMatrix h P D d O b y i j
  have hlimit (i j : Fin 4) :
      Tendsto (fun ε => entryVertex P D ⟨m + 1, R.kinds, R.rep, R.grad⟩ ε p p 0 i j)
        (𝓝[>] 0) (𝓝 (A i j)) := by
    rw [vertexEntry_eq]
    simpa only [A, c, Pi.smul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        mul_assoc] using
      (hentry i j).2.const_mul (1 / Complex.I)
  have htrace := selfTrace_tendsto hlimit
  dsimp only [A] at htrace
  rw [selfTrace_smul, selfTrace_integral _ (fun i j => (hentry i j).1)] at htrace
  exact htrace

/-- At zero transfer the matrix jet identifies the contour matrix with the decorated word. -/
private theorem contourMatrix_reflect {m : ℕ} {R : RepC (m + 1)} {h : Standard R.rep}
    {u : PlacedWord} {r : Contacts} (X : MatchedLayout R h u r) (P : Params) (D : Ct)
    (hP : Physical P) (hL : u.photonCount ≤ 4) (y : Reference.PhotonMomenta u.w) :
    contourMatrix h P D (MatchedLayout.photons X) (MatchedLayout.data X)
      (fun _ => -(P.m * contourShift P)) (fun j => -y ((MatchedLayout.number X).symm j)) =
    photonWeightLoops P (MatchedLayout.loops X P y) •
      (lineMatrix u (P.m * 1) (shiftedMomenta u.w (P.m * contourShift P) y) (vertexFactor P D r)
          (physicalLine P D r 0) 0 0).fst := by
  have hvalue := (MatchedLayout.rational_matrix_jet X P D hP hL y 0 0).1
  rw [MatchedLayout.expandedMatrix_eq X P D y 0 0] at hvalue
  simpa only [contourMatrix, mul_zero, Complex.ofReal_zero, TrivSqZeroExt.fst_smul] using hvalue

/-- Reflection and relabeling identify the traced integrands with all contour factors. -/
private theorem charge_integrand_reflect {m : ℕ} {R : RepC (m + 1)} {h : Standard R.rep}
    {u : PlacedWord} {r : Contacts} (X : MatchedLayout R h u r) (P : Params) (D : Ct)
    (hP : Physical P) (hL : u.photonCount ≤ 4) (y : Reference.PhotonMomenta u.w) :
    (1 / Complex.I) * Complex.I ^ u.photonCount *
      restTrace (contourMatrix h P D (MatchedLayout.photons X) (MatchedLayout.data X)
        (fun _ => -(P.m * contourShift P)) (fun j => -y ((MatchedLayout.number X).symm j))) =
    physicalIntegrand P D .charge 1 u r y := by
  rw [contourMatrix_reflect X P D hP hL y, selfTrace_smul, photonWeight_reflect X]
  unfold physicalIntegrand physicalKernel projection restTrace
  simp only [show Projection.charge ≠ Projection.pauli from by decide, ite_false, div_eq_mul_inv]
  ring

/-- The charge of a graph is the momentum integral of its word; from the statements it depends on.
-/
theorem isChargeOf_entry_of : PhysicalValueEq → IsChargeOfEntry := by
  intro hF P D hP n hnlo hnhi u r hu e he hcode
  have hn : IsOrderFor .charge n := ⟨hnlo, hnhi⟩
  have hnear : IsNearShell P .charge 1 := by
    refine ⟨?_, fun _ => rfl⟩
    rw [sub_self, abs_zero]
    exact half_pos (contourShift_bounds P hP).1
  have hphysical := hF P D hP .charge n hn 1 hnear u r hu
  obtain ⟨m, R, hR, rfl⟩ := vertex_rep he
  have h := standard_of_entry (Nat.zero_lt_succ (2 * n)) R hR
  obtain ⟨hr, hlast⟩ := decs_shape hu.2.2.2
  obtain ⟨hproper, p, hprobe, hplen⟩ := member_shape (show IsEntry .pauli n u r from hu)
  obtain ⟨M⟩ := wordMatch_of_code R h u r hproper hr hcode
  let π : ↥u.photons ≃ Fin u.photonCount := u.photons.equivFin
  have hpos : 0 < u.photonCount := hu.1
  have horder : u.photonCount ≤ 4 := hu.2.1.trans (hnhi.trans (by decide))
  obtain ⟨tag, htag⟩ := h.numbering_exists (π.symm.trans (WordMatch.photon M)) hpos
  let X : MatchedLayout R h u r := MatchedLayout.mk M hr hlast p hprobe hplen π tag htag
  let b : Fin u.photonCount → ℝ := fun _ => -(P.m * contourShift P)
  let g (y : Fin u.photonCount → Momentum) :=
    restTrace (contourMatrix h P D (MatchedLayout.photons X) (MatchedLayout.data X) b y)
  have hlimit := temporal_contour h P D (MatchedLayout.photons X) (MatchedLayout.data X)
    rfl hpos (safe_beta P hP u.photonCount horder)
  have hvalue := reflected_integral measurePreserving_neg_reindex u π ((1 / Complex.I) * Complex.I
      ^ u.photonCount) g
    hphysical.1 (charge_integrand_reflect X P D hP horder)
  rw [← hphysical.2, physicalValue, ← hvalue]
  exact hlimit

end

end QED.FourLoop.GroupV.Link
