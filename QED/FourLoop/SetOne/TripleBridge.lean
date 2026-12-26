/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleReduce
public import QED.FourLoop.SetOne.ChainBlock

/-!
# All three fixed-regulator statements from one routing formula

The hypothesis proved in TripleRoute concerns finite-prescription Wick amplitudes.
It contains no limiting, covariance or Pauli assumptions.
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
namespace QED.ChainPilot.Spectral
noncomputable section

open QED.ChainPilot.Words QED.OrderNine

variable {n d : ℕ} {P : Params} {w : Word} {S : Shape n d}

def coef (P : Params) (u v : Index) (a : Assign) :=
  kap P.e * (1/I)^3 * strand (fun i j => (Minkowski.metric i j:ℂ)) u v a

def raw (P : Params) (S : Shape n d) (p' p : Vec) (μ i j : Index)
    (ℓ : Fin (n+1) → Vec) : ℂ :=
  ∑ u, ∑ v, ∑ a : Assign, kap P.e * spinor P p' p (ℓ 0) μ i j u v *
    strand (prop P P.ε (ℓ 0)) u v a * (1/I)^3 *
    bubbles P (a ∘ S.bubble) ℓ * counter P (a ∘ S.ct) (ℓ 0)

theorem strand_eq (P : Params) (k : Vec) (u v : Index) (a : Assign) :
    strand (prop P P.ε k) u v a =
      strand (fun i j => (Minkowski.metric i j:ℂ)) u v a * photonScalar P.mγ P.Λ P.ε k ^ 4 := by
  simp only [prop,strand,photonPropagator_eq_metric_mul]
  ring

theorem product_eq (hp : Energy.Regular P) (h : Fits S w) (a : Assign) (k : Vec) :
    (∏ i, insertions P w P.ε k i (a i).1 (a i).2) =
      (1/I)^3 * (done P (a ∘ S.bubble) k * counter P (a ∘ S.ct) k) := by
  simp only [insertions,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [perm S (fun i => closed P P.ε k (w i) (a i).1 (a i).2)]
  simp only [closed,h.1,h.2,ite_true,ite_false,done,counter,Function.comp_apply,
    HCBB.piEps_eq_bbT hp.hm hp.hm₁ hp.hm₂ hp.pv₁ hp.pv₂ hp.he]

theorem bridge (hp : Energy.Regular P) (h : Fits S w) (p' p : Vec) (μ i j : Index) :
    Reduces (raw P S p' p μ i j) (fun k => line P w p' p P.ε k μ i j) := by
  have h1 : raw P S p' p μ i j =
      fun ℓ => ∑ u, ∑ v, ∑ a, coef P u v a *
        (outerPart P p' p (ℓ 0) μ i j u v (a ∘ S.ct) * bubbles P (a ∘ S.bubble) ℓ) := by
    funext ℓ
    unfold raw
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [strand_eq,coef,outerPart]
    ring
  have h2 : (fun k => line P w p' p P.ε k μ i j) =
      fun k => ∑ u, ∑ v, ∑ a, coef P u v a *
        (outerPart P p' p k μ i j u v (a ∘ S.ct) * done P (a ∘ S.bubble) k) := by
    funext k
    unfold line
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [strand_eq,coef,outerPart,product_eq hp h]
    unfold spinor
    ring
  rw [h1,h2]
  exact Reduces.sum fun u => Reduces.sum fun v => Reduces.sum fun a =>
    (components P hp p' p μ i j u v (a ∘ S.bubble) (a ∘ S.ct) S.size).mul (coef P u v a)

def routed (P : Params) (S : Shape n d) (p' p : Vec) (ε : ℝ) : VM :=
  fun μ => Matrix.of fun i j =>
    (1/I) * TwoLoop.jointEnergyFirstIntegral (n+1) (raw {P with ε} S p' p μ i j)

theorem to_singly (hp : ChainAdmissible P) (h : Fits S w) (p' p : Vec) {ε : ℝ} (he : 0 < ε) :
    routed P S p' p ε = singly P w p' p ε := by
  have hi : Energy.Regular {P with ε} := ⟨hp.hm,hp.hM₁,hp.hM₂,hp.hPV₁,hp.hPV₂,he⟩
  funext μ
  ext i j
  exact congrArg ((1/I)*·) (bridge hi h p' p μ i j).value

theorem Results.congr {f g : Vec → Vec → ℝ → VM} {R : ℝ → ℝ} (hf : Results P f R)
    (h : ∀ p' p, IsPairQ P.m p' p → ∀ ε, 0 < ε → f p' p ε = g p' p ε) :
    Results P g R := by
  have hh {p' p} (hs : IsPairQ P.m p' p) (V) :
      Approaches (f p' p) V ↔ Approaches (g p' p) V := by
    have he (μ i j) : (fun ε => f p' p ε μ i j) =ᶠ[𝓝[>] (0:ℝ)] (fun ε => g p' p ε μ i j) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [h p' p hs ε hε]
    exact ⟨fun h μ i j => (h μ i j).congr' (he μ i j), fun h μ i j => (h μ i j).congr' (he μ i j).symm⟩
  exact ⟨fun p' p hs => (hf.exists_limit p' p hs).imp fun _ hv => (hh hs _).mp hv,
    fun L S T h p' p hs h0 h1 V W hv hw => hf.covariance L S T h p' p hs h0 h1 V W
      ((hh hs _).mpr hv) ((hh (isPairQ_map h hs h0 h1) _).mpr hw),
    fun p' p hs V hv => hf.pauli _ _ hs V ((hh hs _).mpr hv)⟩

theorem routed_results (hp : ChainAdmissible P) (h : Fits S w) :
    Results P (routed P S) (Kernels.kernel P w) :=
  (effective hp w).congr fun p' p _ _ he =>
    (to_integrated hp w he p' p).symm.trans (to_singly hp h p' p he).symm

/-- The routing interface used by TripleRoute at positive prescription. -/
def WickRoute : Prop := ∀ r : Row Eight.table, ∃ n d, ∃ S : Shape n d,
  Fits S (key Eight.table r ∘ Fin.rev) ∧
  ∀ P : Params, ChainAdmissible P → ∀ p' p, IsPairQ P.m p' p → ∀ ε, 0 < ε →
    row Eight.table r P p' p ε = routed P S p' p ε

theorem laws_of_route (hr : WickRoute) : TripleLaws := by
  intro P hp
  have ok (r : Row Eight.table) :
      Results P (row Eight.table r P) (Kernels.kernel P (key Eight.table r)) := by
    obtain ⟨n,d,S,h,he⟩ := hr r
    have hx (w : Word) : Kernels.kernel P w = Kernels.kernel P (w ∘ Fin.rev) := by
      funext s
      simp only [Kernels.kernel,Fin.prod_univ_three,Function.comp_apply]
      change _ = Kernels.piece P (w 2) s * Kernels.piece P (w 1) s *
        Kernels.piece P (w 0) s * _
      ring
    rw [hx]
    exact (routed_results hp h).congr fun p' p hs ε hε => (he P hp p' p hs ε hε).symm
  refine ⟨fun r => (ok r).exists_limit,fun r => (ok r).covariance,?_⟩
  intro r
  filter_upwards [self_mem_nhdsWithin] with Q (hQ : 0 < Q) V hv
  have h := (ok r).pauli _ _ (isPairQ_canonical' hp.hm hQ) V hv
  rw [qsq,dot_boostMomentum_sub_restMomentum hp.hm hQ.le] at h
  exact h

theorem interval_of_route (hr : WickRoute) :
    ∃ A : ℝ, Block triple A ∧ 0.0008768658588899899 < A ∧ A < 0.0008768658588899911 :=
  eight_conditional (laws_of_route hr)

end
end QED.ChainPilot.Spectral
end
