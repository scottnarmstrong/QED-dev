module

public import QED.FourLoop.MuonTau.ReduceIa.Words

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex MeasureTheory Matrix
open QED.WickModel QED.OneLoop QED.Dirac QED.ChainProof QED.ChainProof.HCBB2
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.Insertion
open QED.ChainPilot.Spectral QED.ChainPilot.Spectral.Path
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.ChainProof.HCLimit (piEps)
open QED.GradedProof.X2 (hmParams)

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
  (hp : Physical P H)

/-- The explicit spin-one tensor at an insertion site, with one independent scalar per letter. -/
def wordTensor (δ : ℝ) (l : Fin 3) (ε : ℝ) (k : Vec) : QED.ChainPilot.Spectral.Tensor :=
  vpT (wordA hp δ l ε (Minkowski.dot k k)) (wordE hp l ε (Minkowski.dot k k)) k

include hp in
/-- Counterterm fields and the positive prescription do not affect the fermion-block hypotheses. -/
theorem fermions_hmParams (ε : ℝ) : Fermions { hmParams P D with ε } H :=
  ⟨hp.he, hp.hm, hp.heavy, hp.electron, hp.pairs⟩

/-- The full integrated bubble is the sum of the original block tensors. -/
theorem wordTensor_closed (D : Terms n) (l : Fin 3) {ε : ℝ} (hε : 0 < ε) (k : Vec)
    (x y : Index) :
    wordTensor hp (hmParams P D).δ₃ l ε k x y =
      (1/I) * (if l = 0 then ∑ b : Option (Fin n),
        piEps (blockParams { hmParams P D with ε } H b) k (x,y)
        else photonCtFactor (hmParams P D).δ₃ k x y) := by
  by_cases hl : l = 0
  · simp only [wordTensor, wordA, wordE, hl, ite_true, sumPolar, sumRemainder, Finset.mul_sum]
    have hbb (b : Option (Fin n)) :
        piEps (blockParams { hmParams P D with ε } H b) k (x,y) =
          HCBB.bbT (blockShell P H b) ε k x y := by
      have hb := block_regular (fermions_hmParams (D := D) hp ε) hε b
      rw [HCBB.piEps_eq_bbT hb.hm hb.hm₁ hb.hm₂ hb.pv₁ hb.pv₂ hb.he]
      cases b <;> rfl
    simp_rw [hbb, HCBB.bbT, vpT, HCBB.bbA, HCBB.bbB, ← polar_at (blockShell_admissible hp _) hε,
      ← remainder_at (blockShell_admissible hp _) hε]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hI := Complex.I_ne_zero
    field_simp
  · simp only [wordTensor, wordA, wordE, hl, ite_false, photonCtFactor, vpT,
      ofReal_mul, zero_mul, add_zero]
    have hI := Complex.I_ne_zero
    field_simp

/-- The tensor product at all three sites accounts for the complete bubble and local counterterm
products in the nested expression. -/
theorem wordTensor_product {k d : ℕ} {S : Shape k d} {w : Word} (h : Fits S w)
    (D : Terms n) {ε : ℝ} (hε : 0 < ε) (a : Assign) (q : Vec) :
    (∏ i, wordTensor hp (hmParams P D).δ₃ (w i) ε q (a i).1 (a i).2) =
      (1/I)^3 * (flavorDone { hmParams P D with ε } H (a ∘ S.bubble) q *
        counter { hmParams P D with ε } (a ∘ S.ct) q) := by
  simp only [wordTensor_closed hp D _ hε, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [perm S (fun i => if w i = 0 then ∑ b : Option (Fin n),
    piEps (blockParams { hmParams P D with ε } H b) q ((a i).1, (a i).2)
    else photonCtFactor (hmParams P D).δ₃ q (a i).1 (a i).2)]
  simp only [h.1, h.2, ite_true, ite_false, flavorDone, counter, Function.comp_apply, Prod.eta]

/-- Transverse contraction of the three independent insertions. -/
theorem wordTensor_photon (δ : ℝ) (w : Word) (ε : ℝ) (k : Vec) (u v : Index) :
    boundTensor (prop P ε k) (fun i => wordTensor hp δ (w i) ε k) u v =
      photon P (wordMetric hp δ w) (wordLong hp δ w) ε k u v := by
  rw [bound_eq, wordTensor, wordTensor, wordTensor, triple_merge]
  simp only [photon, wordMetric, wordLong]
  ring

/-- The tensors are even in the routed photon momentum. -/
theorem wordTensor_even (δ : ℝ) (w : Word) (ε : ℝ) (k : Vec) :
    boundTensor (prop P ε (-k)) (fun i => wordTensor hp δ (w i) ε (-k)) =
      boundTensor (prop P ε k) (fun i => wordTensor hp δ (w i) ε k) := by
  have ht : (fun i => wordTensor hp δ (w i) ε (-k)) = fun i => wordTensor hp δ (w i) ε k := by
    funext i x y
    simp only [wordTensor, QED.TwoLoop.CountertermMirror.dot_neg_neg, vpT_neg]
  have hd : prop P ε (-k) = prop P ε k := by
    funext u v
    exact photonPropagator_neg' ..
  rw [ht, hd]

/-- The one-loop outer integrand before the transverse contraction. -/
def wordLine (δ : ℝ) (w : Word) (p' p : Vec) (ε : ℝ) (k : Vec) (μ i j : Index) : ℂ :=
  ∑ u, ∑ v, ∑ a : Assign,
    kap P.e * ((gamma v * electronPropagator P.m ε (p'-k) * gamma μ *
      electronPropagator P.m ε (p-k) * gamma u) i j) * strand (prop P ε k) u v a *
      ∏ r, wordTensor hp δ (w r) ε k (a r).1 (a r).2

theorem wordLine_entry (δ : ℝ) (w : Word) (p' p k : Vec) (ε : ℝ) (μ i j : Index) :
    wordLine hp δ w p' p ε k μ i j =
      entry P (wordMetric hp δ w) (wordLong hp δ w) p' p ε (-k) μ i j := by
  have he : photon P (wordMetric hp δ w) (wordLong hp δ w) ε (-k) =
      boundTensor (prop P ε k) (fun i => wordTensor hp δ (w i) ε k) :=
    (funext fun u => funext fun v => (wordTensor_photon hp δ w ε (-k) u v).symm).trans
      (wordTensor_even hp δ w ε k)
  unfold entry
  rw [he]
  simp only [QED.TwoLoop.Insertion.vertexChain, wordLine, kap, boundTensor, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun a _ => ?_
  ring

end QED.FourLoop.MuonTau
end
end
