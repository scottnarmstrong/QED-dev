module

public import QED.FourLoop.MuonTau.ReduceIa.Spectral
public import QED.FourLoop.MuonTau.ReduceIa.Joint

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex MeasureTheory Filter Topology
open QED.WickModel QED.ChainProof QED.ChainProof.HCValue
open QED.ChainPilot.Spectral QED.ChainPilot.Spectral.Path
open QED.TwoLoop.UnitVPLink (photonD)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.GradedProof.X2 (hmParams)
open scoped Real

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} (hp : Physical P H)

def wordA (δ : ℝ) (l : Fin 3) : Scalar :=
  if l = 0 then sumPolar hp else fun _ _ => -(δ:ℂ)/2

def wordE (l : Fin 3) : Scalar :=
  if l = 0 then fun ε s => (1/I * ε) * sumRemainder hp ε s else fun _ _ => 0

theorem built_wordA (δ : ℝ) (l : Fin 3) : Built P.m 1 (wordA hp δ l) := by
  unfold wordA
  split
  · exact built_sumPolar hp
  · exact Built.const _

theorem built_wordE (l : Fin 3) : Built P.m 1 (wordE hp l) := by
  unfold wordE
  split
  · refine Built.scale (c := fun ε : ℝ => 1/I * ε) ?_ (built_sumRemainder hp)
    exact (show Continuous (fun ε : ℝ => 1/I * ε) by fun_prop).continuousWithinAt
  · exact Built.const _

theorem wordE_zero (l : Fin 3) (s : ℝ) : wordE hp l 0 s = 0 := by
  unfold wordE
  split <;> simp

/-- The real spacelike scalar associated with one letter of the chain. -/
def letter (P : Params) (H : Fin n → HeavyLepton) (δ : ℝ) (l : Fin 3) (s : ℝ) : ℝ :=
  if l = 0 then ∑ b : Option (Fin n), piSpec (blockParams P H b) s else -δ / 2

theorem wordA_zero (δ : ℝ) (l : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    wordA hp δ l 0 s = (letter P H δ l s : ℂ) := by
  by_cases he : l = 0
  · rw [wordA, letter, ite_eq_left he, ite_eq_left he, sumPolar_zero hp hs]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have hmass := mass_ne_zero_of_admissible (blockShell_admissible hp b)
    exact vacuumPolarizationLoop_eq_piSpec (by cases b <;> exact hmass) hs
  · simp [wordA, letter, he]

/-- The scalar of the longitudinal tensor after three insertions. -/
def wordLong (δ : ℝ) (w : Word) : Scalar := fun ε s =>
  mergeA (s:ℂ)
    (mergeA s (wordA hp δ (w 0) ε s) (wordE hp (w 0) ε s)
      (wordA hp δ (w 1) ε s) (wordE hp (w 1) ε s))
    (wordE hp (w 0) ε s * wordE hp (w 1) ε s)
    (wordA hp δ (w 2) ε s) (wordE hp (w 2) ε s)

/-- The scalar of the metric tensor after three insertions. -/
def wordMetric (δ : ℝ) (w : Word) : Scalar := fun ε s =>
  (s:ℂ) * wordLong hp δ w ε s + wordE hp (w 0) ε s * wordE hp (w 1) ε s * wordE hp (w 2) ε s

theorem wordLong_exp (δ : ℝ) (w : Word) : Expansion P.m 2 (wordLong hp δ w) := by
  have a (i : Fin 3) := built_wordA hp δ (w i)
  have b (i : Fin 3) := built_wordE hp (w i)
  have h2 := Expansion.atom (le_refl 2) (((a 0).mul (a 1)).mul (a 2))
  have h1 := Expansion.atom (by decide : 1 ≤ 2)
    (((((a 0).mul (a 1)).mul (b 2)).add (((a 0).mul (b 1)).mul (a 2))).add
      (((b 0).mul (a 1)).mul (a 2)))
  have h0 := Expansion.const (n:=2)
    (((((a 0).mul (b 1)).mul (b 2)).add (((b 0).mul (a 1)).mul (b 2))).add
      (((b 0).mul (b 1)).mul (a 2)))
  convert (h2.add h1).add h0 using 1
  funext ε s
  unfold wordLong mergeA power
  ring

theorem wordMetric_exp (δ : ℝ) (w : Word) : Expansion P.m 3 (wordMetric hp δ w) :=
  (wordLong_exp hp δ w).shift.add (Expansion.const
    (((built_wordE hp (w 0)).mul (built_wordE hp (w 1))).mul (built_wordE hp (w 2))))

/-- Spacelike photon kernel for one routed word. -/
def wordKernel (P : Params) (H : Fin n → HeavyLepton) (δ : ℝ) (w : Word) (s : ℝ) : ℝ :=
  (∏ i, letter P H δ (w i) s) * s ^ 3 * photonD P.mγ P.Λ s ^ 4

theorem word_space (δ : ℝ) (w : Word) : Spacelike P (wordMetric hp δ w) (wordKernel P H δ w) := by
  intro s hs
  simp only [wordKernel, Fin.prod_univ_three, wordMetric, wordLong, mergeA,
    wordE_zero, wordA_zero hp _ _ hs.le, ofReal_mul, ofReal_pow]
  ring

/-- The one-row result for the scalar with the full finite flavour sum. -/
theorem word_results (δ : ℝ) (w : Word) :
    Results P (integrated P (wordMetric hp δ w) (wordLong hp δ w)) (wordKernel P H δ w) := by
  have h := results (blockShell_admissible hp none) (wordMetric_exp hp δ w)
    (wordLong_exp hp δ w) (word_space hp δ w)
  exact ⟨h.exists_limit, h.covariance, h.pauli⟩

end QED.FourLoop.MuonTau
end
end
