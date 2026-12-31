module

public import QED.FourLoop.MuonTau.ReduceIIc.RawLimit
public import QED.FourLoop.SetTwo.UniformExchange

/-! The folded spectral integral of the raw vertex, including its soft quotient. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params IsOnePI)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.OrderNine QED.Graded
open QED.ChainPilot.Marked QED.ChainPilot.Marked.Coil QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Photon
open QED.ChainPilot.Marked.Coil.Panel.Ports
open QED.ChainPilot.Mixed (Ends)
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.ChainPilot.Same.Folded (mass)
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open Complex MeasureTheory Filter Topology
open QFT.Corner (square J both)
open QFT.Fold.Extension
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB QED.ChainProof.SetCPauli
open QED.FourLoop.MuonTau

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n} {E : Ct}
variable {p' p : Vec}

/-- The folded resolvent at a spectral coordinate is a pole with the extracted weight. -/
theorem chainSample_eq (P : Params) (H : Fin n → HeavyLepton) (q : ℂ) (v : ℝ × ℝ) (hv : v.1 ∈ J) :
    QFT.Fold.Extension.sample (chainProfile P H) q v = (chainWeight P H v : ℂ) * pole q (mass v.1) := by
  have hn := ofReal_ne_zero.mpr hv.1.ne'
  rw [pole_eq q hv, chainWeight, QFT.Fold.Extension.sample, QFT.Fold.Extension.response, ofReal_div, ofReal_pow]
  field_simp

/-- The two transverse factors use the same Photon.momentum, and multiply to the scalar square. -/
theorem chainBody (P : Params) (H : Fin n → HeavyLepton) (E : Ct) (p' p : Vec) (t : Ends)
    (i : Fin 17) (x : Coil.E (shapesIIc i).s) :
    Panel.body P E p' p t (shapesIIc i) (chainVP P H) x =
      Panel.body P E p' p t (shapesIIc i) (plain P) x *
        one (chainProfile P H) (scale P (Photon.momentum P p' p (shapesIIc i) x)) ^ 2 := by
  obtain ⟨j,hj⟩ := common i
  have he (k : Fin 2) := feed_eq (S := shapesIIc i) P p' p x k (hj k)
  unfold Panel.body Photon.momentum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Fin.prod_univ_two, he, chainVP, plain]
  ring

/-- Absolute spectral integrability for a complete outer panel. -/
theorem chainPanelIntegral (hp : Physical P H) (he : lower P E) (hb : band P p' p) (t : Ends)
    (i : Fin 17) :
    Integrable (fun v => (chainWeight P H v : ℂ) * lineValue P E p' p t (shapesIIc i) (mass v.1)) square ∧
    zeta ^ (shapesIIc i).s * (∫ x, Panel.body P E p' p t (shapesIIc i) (chainVP P H) x) =
      ∫ v, (chainWeight P H v : ℂ) * lineValue P E p' p t (shapesIIc i) (mass v.1) ∂square := by
  let S := shapesIIc i
  let q := fun x => scale P (Photon.momentum P p' p S x)
  let f := fun w : Coil.E S.s × (ℝ × ℝ) =>
    Panel.body P E p' p t S (plain P) w.1 * QFT.Fold.Extension.sample (chainProfile P H) (q w.1) w.2
  have hi := plain_int hp.electronPhysical.toRegulated he hb t i
  have hm : Measurable (fun w : Coil.E S.s × (ℝ × ℝ) => QFT.Fold.Extension.sample (chainProfile P H) (q w.1) w.2) := by
    have hq : Measurable q := (scale_cont P p' p i).measurable
    have hw := QFT.Fold.weight_meas hp.toFermions.chainProfile_suitable
    unfold QFT.Fold.Extension.sample QFT.Fold.Extension.response frac
    fun_prop
  have hq (x : Coil.E S.s) : q x ∈ region := location hp.electronPhysical he p' p i x
  have hj : Integrable f (volume.prod square) := by
    refine (hi.norm.mul_prod (hp.toFermions.chainWeight_integrable.abs.const_mul 5)).mono'
      (hi.aestronglyMeasurable.comp_fst.mul hm.aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae both] with v hv
    rw [norm_mul, chainSample_eq P H _ _ hv.1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (pole_bound (hq v.1) hv.1) (abs_nonneg _)).trans_eq (mul_comm _ _))
      (norm_nonneg _)
  have hrow (x : Coil.E S.s) : (∫ v, f (x,v) ∂square) = Panel.body P E p' p t S (chainVP P H) x := by
    rw [chainBody]
    change (∫ v, Panel.body P E p' p t S (plain P) x * QFT.Fold.Extension.sample (chainProfile P H) (q x) v ∂square) = _
    rw [integral_const_mul, (spectral hp.toFermions.chainProfile_suitable (hq x)).2]
  have hcol : (fun v => zeta ^ S.s * ∫ x, f (x,v)) =ᵐ[square]
      fun v => (chainWeight P H v : ℂ) * lineValue P E p' p t S (mass v.1) := by
    filter_upwards [both] with v hv
    have heq (x : Coil.E S.s) : f (x,v) = (chainWeight P H v : ℂ) * density P E p' p t S (mass v.1) x := by
      unfold f density ratio q
      rw [chainSample_eq P H _ _ hv.1, mul_left_comm]
    simp only [heq, integral_const_mul, lineValue]
    exact mul_left_comm _ _ _
  refine ⟨(hj.integral_prod_right.const_mul _).congr hcol, ?_⟩
  rw [← integral_congr_ae hcol, integral_const_mul]
  refine congrArg (_ * ·) ?_
  rw [← integral_integral_swap (f := fun x v => f (x,v)) hj]
  exact integral_congr_ae (.of_forall fun x => (hrow x).symm)

/-- The folded vertex is the weighted integral of the existing sampled mass response. -/
def chainWeighted (P : Params) (H : Fin n → HeavyLepton) (E : Ct) (p' p : Vec) (t : Ends) (v : ℝ × ℝ) :=
  (chainWeight P H v : ℂ) * sampled P E p' p (mass v.1) t.2.2 t.1 t.2.1

def chainResult (P : Params) (H : Fin n → HeavyLepton) (E : Ct) (p' p : Vec) : Vertex :=
  fun μ => Matrix.of fun i j => ∫ v, chainWeighted P H E p' p (i,j,μ) v ∂square

theorem rawSpectral (hp : Physical P H) (hd : Lower P H D) (he : lower P E) (hb : band P p' p) :
    (∀ t, Integrable (chainWeighted P H E p' p t) square) ∧
    Approaches (fun ε => familyVertex {P with ε} (leptonFlavors P H) D
      (fun C g => IsOnePI C ∧ IsSetIIc C g) 9 p' p) (chainResult P H E p' p) := by
  have hh := chainPanelIntegral hp he hb
  have hpoint (t : Ends) (v : ℝ × ℝ) : chainWeighted P H E p' p t v =
      (1 / I) * ∑ i, (chainWeight P H v : ℂ) * lineValue P E p' p t (shapesIIc i) (mass v.1) := by
    simp only [chainWeighted, sampled, Matrix.of_apply, ← Finset.mul_sum]
    ring
  refine ⟨fun t => ?_, ?_⟩
  · rw [show chainWeighted P H E p' p t = _ from funext (hpoint t)]
    exact (integrable_finsetSum Finset.univ (fun i _ => (hh t i).1)).const_mul (1/I)
  have heq : chainResult P H E p' p = assembledBody shapesIIc P E p' p (chainVP P H) := by
    funext μ
    ext i j
    simp only [chainResult, assembledBody, Matrix.of_apply, hpoint, integral_const_mul,
      integral_finsetSum _ (fun k _ => (hh (i,j,μ) k).1), ← (hh (i,j,μ) _).2]
  rw [heq]
  exact (rawPanels hp hd he hb).2

end QED.FourLoop.MuonTau

end

end
