module

public import QED.FourLoop.MuonTau.ReduceIIc.MarkedSum
public import QED.FourLoop.MuonTau.ReduceIIc.Contour
public import QED.FourLoop.SetTwo.CoilResult

/-! Continuation of the factored full-theory integrand to the marked contour. -/

@[expose] public section

noncomputable section

open QED.WickModel QED.Graded QED.OrderNine
open QED.ChainPilot.Mixed (Piece Ends Duo)
open Complex Filter Topology MeasureTheory
open QED.ChainProof.RepsIntBB QED.PowerCounting QED.PowerCounting.Frame
open QED.PowerCounting.Detour
open QED.TwoLoop QED.TwoLoop.Routing QED.TwoLoop.Relabel
open QED.TwoLoop.JointIntegralInvariance QED.ChainProof.SetCLink QED.ChainProof.SetANest
open QED.ChainPilot.Marked
open QED.FourLoop.MuonTau (Fermions Physical Lower)

namespace QED.ChainPilot.Marked.Coil

variable {F : Type} [Fintype F] [DecidableEq F]
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {g : Grading κ}
variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F}

/-- The continued inner tensor as a sum over the actual closed-loop palette. -/
def insertRead (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (A : Piece)
    (k : CVec) (q : Fin A.d → CVec) (a : Duo) :=
  (-1 : ℂ) ^ A.n * (1 / I) * Mixed.norm A.d *
    ∑ f : Fin A.n → F, (∏ i, (Φ.coeff (f i) : ℂ)) *
      ∑ s, cell (atMass P Φ (pieceFlavour Φ A f)) (atTerms D (pieceFlavour Φ A f)) A k q a
        (fun _ => .inl 0) s

/-- The same open tensor with the independent full-theory inner factors. -/
def fullRead (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (H : Host)
    (p' p : Vec) (t : Ends) (w : CLoops H.l) :=
  ∑ d, body P (atTerms D Φ.openLine) H p' p w t d *
    ∏ i, I * insertRead P Φ D (H.A i) (carry H p' p w i) (pickLoop H w i) (d.2 i)

variable {p' p : Vec} {b : Times H.l}

omit [Fintype F] [DecidableEq F] in
/-- The clearance for an inner factor is uniform over its physical and regulator masses. -/
theorem Fits.allowedRead (h : Fits P H p' p b) (hp : Regulated P)
    (hmass : ∀ f, P.m ≤ Φ.mass f) (x : PowerCounting.Loops H.l) (i : Fin H.r) (f : F) :
    Allowed (atMass P Φ f) (H.A i) (carry H p' p (point b x) i) (pickLoop H (point b x) i) := by
  constructor
  · intro j u
    have ht : P.m ≤ (flavors (atMass P Φ f)).mass u := by
      rcases u with u | ⟨u,_⟩
      · fin_cases u
        · exact hmass f
        · exact hp.h₁.le
        · exact hp.h₂.le
      · exact u.elim0
    have he := off hp.hm (h.electrons (.inr ⟨i,j⟩)) ht x
    rw [pF, Mixed.Piece.map_electron, part_at] at he
    exact he
  · intro j
    have ht := h.wire hp x (.inr ⟨i,j⟩)
    rw [pG, map_photon, part_at] at ht
    exact ht

omit [DecidableEq F] in
/-- The finite signed inner sum continues to the same sum of its rational factors. -/
theorem liftRead (h : Fits P H p' p b) (hp : Regulated P) (hmass : ∀ f, P.m ≤ Φ.mass f)
    (D : Counterterms F) (x : PowerCounting.Loops H.l) (i : Fin H.r) (a : Duo) :
    Continues (fun z => innerRead {P with ε := 1 * prescriptionAt z} Φ D (H.A i)
      (feed H p' p (path b x z) i) (pickLoop H (path b x z) i) a)
      (insertRead P Φ D (H.A i) (carry H p' p (point b x) i) (pickLoop H (point b x) i) a) := by
  simp only [feed_real]
  refine Continues.mul (Continues.const _) (Continues.sum _ fun f _ => ?_)
  refine Continues.mul (Continues.const _) (Continues.sum _ fun s _ => ?_)
  exact lift_cell (h.allowedRead hp hmass x i (pieceFlavour Φ (H.A i) f))
    (atTerms D (pieceFlavour Φ (H.A i) f)) a (fun _ => .inl 0) s

omit [DecidableEq F] in
/-- The ordinary marked contour test, now with all internal flavours. -/
theorem fullRead_test (h : Fits P H p' p b) (hp : Regulated P)
    (hmass : ∀ f, P.m ≤ Φ.mass f) (hm : Φ.mass Φ.openLine = P.m) (t : Ends) :
    Test (fun ε => rawRead {P with ε} Φ D H p' p t) b (fullRead P Φ D H p' p t ∘ point b) := by
  intro x
  unfold Function.comp fullRead body rawRead onHost
  have he (ε : ℝ) : atMass {P with ε} Φ Φ.openLine = {P with ε} := by simp [atMass, hm]
  simp only [he]
  refine Continues.sum _ fun d _ => Continues.mul (Continues.mul
    (Continues.const _) (Continues.sum _ fun y _ => chain_lift (atTerms D Φ.openLine) h hp x t d y)) ?_
  exact Continues.prod _ fun i _ => (Continues.const I).mul (liftRead h hp hmass D x i (d.2 i))

open OrderNine.Campaign

/-- Each marked graph has an absolutely convergent complex contour value at the fixed regulators. -/
theorem graphRead {e : Entry N} (h : Routed e H) (hs : Fits P H p' p b) (hp : Regulated P)
    (hmass : ∀ f, P.m ≤ Φ.mass f) (hm : Φ.mass Φ.openLine = P.m) {rep : F → F}
    (hB : LeptonFamilies.Blocks Φ rep) (hd : LeptonFamilies.Blocked Φ D e.row.grad rep e.row.rep)
    (t : Ends) : Integrable (fullRead P Φ D H p' p t ∘ point b) ∧
    Tendsto (fun ε => (e.sign : ℂ) * Graded.contractionValue {P with ε} Φ D e.row.rep e.row.grad
      (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2))
      (𝓝[>] 0) (𝓝 (zeta ^ H.l * ∫ x, fullRead P Φ D H p' p t (point b x))) := by
  obtain ⟨X,hv,hw,hc,hi⟩ := h
  have he (ε : ℝ) (x : PowerCounting.Loops H.l) := hv.integrandRead {P with ε} Φ D p' p x t hw
  rw [← e.actual]
  exact QED.FourLoop.MuonTau.routedFlavours hp hmass hB hd (.of_one e.irreducible (by decide))
    hv.loops (tags t) hi.unit (hv.mom p' p)
    (lineMomentum₂_of_routing (hv.mom p' p) (hv.conserved hc p' p) _ _ (hv.map p' p))
    (hs.on_graph hv) he (fullRead_test hs hp hmass hm t)

end QED.ChainPilot.Marked.Coil

end

end
