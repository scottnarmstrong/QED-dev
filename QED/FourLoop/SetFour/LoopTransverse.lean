/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopHosts
import QED.TotalProof.LblLoopMoment
import Mathlib.Tactic.FinCases

/-!
# Group IV(b): convergence and Ward identities of the two-loop tensor

* `integrable_chord`, `integrable_mass`: the integral of each graph converges absolutely;
* `integral_restRing_chord`, `integral_restRing_mass`: the loop without derivative vanishes at zero
  momentum of the external photon;
* `transverse_innerTensor`, `transverse_massTensor`: the tensors are transverse in the three photons
  between the loop and the open line. The antisymmetric part in the indices of the external photon
  and of the derivative is not needed;
* `measurable_innerTensor`, `measurable_massTensor`.

The reorderings of the sums over the graphs are finite checks on lists of words.
-/

@[expose] public section

open Filter Topology Matrix MeasureTheory
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### The two measures -/

/-- The weight of the inner photon. -/
noncomputable def weightC (φ : ℝ → ℝ) (l : E4) : ℂ := (φ (sqE l) : ℂ)

theorem weightC_neg (φ : ℝ → ℝ) (l : E4) : weightC φ (-l) = weightC φ l := by
  simp [weightC, sqE]

/-- The integral of a word with an inner photon converges absolutely. -/
theorem wordOk_chord {φ : ℝ → ℝ} (hφ : Damped φ) {w : List Letter} (hw : IsChord w) :
    WordOk volume (weightC φ) w := fun U V k₁ k₃ => integrable_chord_word hφ U V k₁ k₃ hw

private theorem mass_map {f : E4 × E4 → ℂ} (hf : Continuous f) :
    (Integrable f ((volume : Measure E4).prod (Measure.dirac 0)) ↔
      Integrable fun L : E4 => f (L, 0)) ∧
    ∫ x, f x ∂((volume : Measure E4).prod (Measure.dirac 0)) = ∫ L : E4, f (L, 0) := by
  have hm : AEMeasurable (fun L : E4 => (L, (0 : E4))) volume := by fun_prop
  rw [mass_measure]
  exact ⟨integrable_map_measure hf.aestronglyMeasurable hm,
    integral_map hm hf.aestronglyMeasurable⟩

/-- The integral of a word without inner photon converges absolutely. -/
theorem wordOk_mass {w : List Letter} (hw : 4 ≤ w.length) :
    WordOk (Measure.dirac 0) (fun _ => 1) w := fun U V k₁ k₃ => by
  simp only [one_mul]
  exact (mass_map (continuous_val continuous_const continuous_const continuous_id U V w)).1.mpr
    (integrable_mass_word U V k₁ k₃ hw)

private theorem mass_wordInt (U : Mat) (V : Letter → Mat) (k₁ k₃ : E4) (w : List Letter) :
    wordInt (Measure.dirac 0) (fun _ => 1) U V k₁ k₃ w = ∫ L : E4, val U V k₁ k₃ w (L, 0) := by
  simp only [wordInt, one_mul]
  exact (mass_map (continuous_val continuous_const continuous_const continuous_id U V w)).2

instance : (Measure.dirac (0 : E4)).IsNegInvariant :=
  ⟨by rw [Measure.neg_def, Measure.map_dirac' measurable_neg, neg_zero]⟩

/-! ### Convergence of each graph -/

/-- **The integral of each graph with an inner photon converges absolutely.** -/
theorem integrable_chord {φ : ℝ → ℝ} (hφ : Damped φ) (i : Fin 6) (c : Fin 10) (k₁ k₃ : E4)
    (d : Fin 8 → Fin 4) (u ρ : Fin 4) : Integrable fun x : E4 × E4 =>
      (φ (sqE x.2) : ℂ) * softRing (chordB i c) ![k₁, k₃ - k₁, x.1, x.2] d u ρ := by
  simp only [softRing_chord]
  exact (sum_int (ν := volume) (ψ := weightC φ) (val (gammaE u) (vertC d ρ) k₁ k₃) _ fun w hw =>
    wordOk_chord hφ (isChord_soft i c w hw) _ _ _ _).1

/-- **The integral of each graph with a mass insertion converges absolutely.** -/
theorem integrable_mass (i : Fin 6) (v : Fin 4) (k₁ k₃ : E4) (d : Fin 6 → Fin 4) (u ρ : Fin 4) :
    Integrable fun L : E4 => softRing (massB i v) ![k₁, k₃ - k₁, L] d u ρ := by
  simp only [softRing_mass]
  have h := length_soft_mass i v
  generalize softWords (wordM i v) = Z at h
  induction Z with
  | nil => simp
  | cons w Z ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (integrable_mass_word _ _ _ _ (h w List.mem_cons_self)).add
      (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

/-- The integral of each graph without derivative converges absolutely. -/
theorem integrable_restRing_chord {φ : ℝ → ℝ} (hφ : Damped φ) (i : Fin 6) (c : Fin 10)
    (k₁ k₃ : E4) (d : Fin 8 → Fin 4) (u : Fin 4) : Integrable fun x : E4 × E4 =>
      (φ (sqE x.2) : ℂ) * restRing (chordB i c) ![k₁, k₃ - k₁, x.1, x.2] d u := by
  simp only [fun x => restRing_chord i c k₁ k₃ x d u 0]
  exact wordOk_chord hφ (isChord_rest i c) _ _ _ _

/-- The integral of each graph with a mass insertion and without derivative converges absolutely. -/
theorem integrable_restRing_mass (i : Fin 6) (v : Fin 4) (k₁ k₃ : E4) (d : Fin 6 → Fin 4)
    (u : Fin 4) : Integrable fun L : E4 => restRing (massB i v) ![k₁, k₃ - k₁, L] d u := by
  simp only [fun L => restRing_mass i v k₁ k₃ L d u 0]
  exact integrable_mass_word _ _ _ _ (List.length_ofFn ..).ge

/-! ### Tables -/

/-- The words of the 60 graphs with an inner photon. -/
def tableC : List (List Letter) :=
  (List.finRange 6).flatMap fun i => (List.finRange 10).map (wordC i)

/-- The words of the 24 graphs with a mass insertion. -/
def tableM : List (List Letter) :=
  (List.finRange 6).flatMap fun i => (List.finRange 4).map (wordM i)

/-- The words of a list without the letter `p`, each once. -/
def without (p : Letter) (T : List (List Letter)) : List (List Letter) :=
  (T.map fun w => w.erase p).dedup

/-- The closed words of a list, opened at the photon `0`. -/
def closed (T : List (List Letter)) : List (List Letter) :=
  (T.filter fun w => w.head? = some 0).map List.tail

private theorem chord_places : ∀ p ∈ ([0, 1] : List Letter), (tableC.flatMap softWords).Perm
    ((without p (tableC.flatMap softWords)).flatMap (ins p)) ∧
      ∀ w ∈ without p (tableC.flatMap softWords), IsChord w := by decide +kernel

private theorem mass_places : ∀ p ∈ ([0, 1] : List Letter), (tableM.flatMap softWords).Perm
    ((without p (tableM.flatMap softWords)).flatMap (ins p)) ∧
      ∀ w ∈ without p (tableM.flatMap softWords), 4 ≤ w.length := by decide +kernel

private theorem chord_pairs : (tableC.flatMap softWords).Perm
    ((without 2 tableC).flatMap (pairs 5 2)) := by decide +kernel

private theorem mass_pairs : (tableM.flatMap softWords).Perm
    ((without 2 tableM).flatMap (pairs 5 2)) := by decide +kernel

private theorem chord_two : ((without 2 tableC).flatMap (ins 2)).Perm tableC := by decide +kernel

private theorem mass_two : ((without 2 tableM).flatMap (ins 2)).Perm tableM := by decide +kernel

private theorem chord_rot : tableC.Perm ((closed tableC).flatMap rotations) := by decide +kernel

private theorem mass_rot : tableM.Perm ((closed tableM).flatMap rotations) := by decide +kernel

private theorem chord_ok_all : (∀ w ∈ tableC.flatMap softWords, IsChord w ∧ w.Nodup ∧
    0 ∈ w ∧ 1 ∈ w ∧ 2 ∈ w) ∧ (∀ w ∈ tableC, IsChord w) ∧
      (∀ w ∈ (without 2 tableC).flatMap (ins 5), IsChord w) ∧ (∀ b ∈ without 2 tableC, 2 ∉ b) ∧
        ∀ b ∈ closed tableC, b.Perm [1, 2, 3, 4] := by decide +kernel

private theorem mass_ok_all : (∀ w ∈ tableM.flatMap softWords, 4 ≤ w.length ∧ w.Nodup ∧
    0 ∈ w ∧ 1 ∈ w ∧ 2 ∈ w) ∧ (∀ w ∈ tableM, 4 ≤ w.length) ∧
      (∀ w ∈ (without 2 tableM).flatMap (ins 5), 4 ≤ w.length) ∧ (∀ b ∈ without 2 tableM, 2 ∉ b) ∧
        ∀ b ∈ closed tableM, b.Perm [1, 2, 6] := by decide +kernel

private theorem sum_table {m n : ℕ} (word : Fin m → Fin n → List Letter) (f : List Letter → ℂ) :
    ∑ i, ∑ c, f (word i c) =
      (((List.finRange m).flatMap fun i => (List.finRange n).map (word i)).map f).sum := by
  rw [Fin.sum_univ_def]
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append,
      Fin.sum_univ_def, List.map_map]
    rfl

private theorem sum_flatten (T : List (List Letter)) (g : List Letter → List (List Letter))
    (f : List Letter → ℂ) :
    (T.map fun w => ((g w).map f).sum).sum = ((T.flatMap g).map f).sum := by
  induction T with
  | nil => rfl
  | cons w T ih => rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append,
      List.sum_append]

/-! ### The tensors as sums of words -/

/-- The vertices for the indices of the tensor and the index `ν` of the inner photon. -/
noncomputable def vert (a : Fin 3 → Fin 4) (ρ : Fin 4) (N M : Mat) : Letter → Mat :=
  ![gammaE (a 0), gammaE (a 1), gammaE (a 2), N, N, gammaE ρ, M]

private theorem vertC_append (a : Fin 3 → Fin 4) (ν ρ : Fin 4) :
    vertC (Fin.append ![a 0, a 1, a 2, ν] ![a 0, a 1, a 2, ν]) ρ = vert a ρ (gammaE ν) 1 := rfl

private theorem vertM_append (a : Fin 3 → Fin 4) (ρ : Fin 4) :
    vertM (Fin.append a a) ρ = vert a ρ 1 1 := rfl

/-- The 60 graphs with an inner photon as a sum over words. -/
theorem chordRing_words (k₁ k₃ : E4) (x : E4 × E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    chordRing k₁ k₃ x.1 x.2 a u ρ = ∑ ν, ((tableC.flatMap softWords).map fun w =>
      val (gammaE u) (vert a ρ (gammaE ν) 1) k₁ k₃ w x).sum := by
  unfold chordRing
  simp only [softRing_chord, vertC_append]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [sum_table wordC fun w' => ((softWords w').map fun w =>
    val (gammaE u) (vert a ρ (gammaE ν) 1) k₁ k₃ w x).sum]
  exact sum_flatten tableC softWords _

/-- The 24 graphs with a mass insertion as a sum over words. -/
theorem massRing_words (k₁ k₃ L : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    massRing k₁ k₃ L a u ρ = ((tableM.flatMap softWords).map fun w =>
      val (gammaE u) (vert a ρ 1 1) k₁ k₃ w (L, 0)).sum := by
  unfold massRing
  simp only [softRing_mass, vertM_append]
  rw [sum_table wordM fun w' => ((softWords w').map fun w =>
    val (gammaE u) (vert a ρ 1 1) k₁ k₃ w (L, 0)).sum]
  exact sum_flatten tableM softWords _

private theorem sum_nu {φ : ℝ → ℝ} (hφ : Damped φ) (T : List (List Letter))
    (hT : ∀ w ∈ T, IsChord w) (U : Mat) (V : Fin 4 → Letter → Mat) (k₁ k₃ : E4) :
    ∫ x : E4 × E4, (φ (sqE x.2) : ℂ) * ∑ ν, (T.map fun w => val U (V ν) k₁ k₃ w x).sum =
      ∑ ν, (T.map (wordInt volume (weightC φ) U (V ν) k₁ k₃)).sum := by
  have h (ν : Fin 4) := sum_int (ν := volume) (ψ := weightC φ) (val U (V ν) k₁ k₃) T fun w hw =>
    wordOk_chord hφ (hT w hw) _ _ _ _
  simp only [Finset.mul_sum]
  exact (integral_finsetSum _ fun ν _ => (h ν).1).trans (Finset.sum_congr rfl fun ν _ => (h ν).2)

/-- The two-loop tensor as a sum of integrals of words. -/
theorem innerTensor_words {φ : ℝ → ℝ} (hφ : Damped φ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : innerTensor φ k₁ k₃ a u ρ = ((4 * Real.pi ^ 4 : ℝ) : ℂ)⁻¹ *
      ∑ ν, ((tableC.flatMap softWords).map
        (wordInt volume (weightC φ) (gammaE u) (vert a ρ (gammaE ν) 1) k₁ k₃)).sum := by
  unfold innerTensor
  simp only [chordRing_words]
  rw [sum_nu hφ _ (fun w hw => (chord_ok_all.1 w hw).1) _ fun ν => vert a ρ (gammaE ν) 1]

private theorem sum_mass (T : List (List Letter)) (hT : ∀ w ∈ T, 4 ≤ w.length) (U : Mat)
    (V : Letter → Mat) (k₁ k₃ : E4) : ∫ L : E4, (T.map fun w => val U V k₁ k₃ w (L, 0)).sum =
      (T.map (wordInt (Measure.dirac 0) (fun _ => 1) U V k₁ k₃)).sum := by
  have h := (sum_int (ν := Measure.dirac 0) (ψ := fun _ => 1) (val U V k₁ k₃) T fun w hw =>
    wordOk_mass (hT w hw) _ _ _ _).2
  refine Eq.trans ?_ h
  simp only [one_mul]
  have hc : Continuous fun x => (T.map fun w => val U V k₁ k₃ w x).sum := by
    clear h hT
    induction T with
    | nil => simpa using continuous_const
    | cons w T ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (continuous_val continuous_const continuous_const continuous_id U V w).add ih
  exact (mass_map hc).2.symm

/-- The tensor with one mass insertion as a sum of integrals of words. -/
theorem massTensor_words (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    massTensor k₁ k₃ a u ρ = ((Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ((tableM.flatMap softWords).map
      (wordInt (Measure.dirac 0) (fun _ => 1) (gammaE u) (vert a ρ 1 1) k₁ k₃)).sum := by
  unfold massTensor
  simp only [massRing_words]
  rw [sum_mass _ fun w hw => (mass_ok_all.1 w hw).1]

/-! ### The loop without derivative -/

private theorem closed_chord (k₁ k₃ : E4) : ∀ b ∈ closed tableC, ∀ l,
    ((0 :: b).map (flow k₁ k₃ l)).sum = 0 := fun b hb l => by
  rw [List.map_cons, List.sum_cons, ((chord_ok_all.2.2.2.2 b hb).map _).sum_eq]
  simp [flow]

private theorem closed_mass (k₁ k₃ : E4) : ∀ b ∈ closed tableM, ∀ l,
    ((0 :: b).map (flow k₁ k₃ l)).sum = 0 := fun b hb l => by
  rw [List.map_cons, List.sum_cons, ((mass_ok_all.2.2.2.2 b hb).map _).sum_eq]
  simp [flow]

private theorem rest_chord {φ : ℝ → ℝ} (hφ : Damped φ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4)
    (N : Mat) (u ρ : Fin 4) :
    (tableC.map (wordInt volume (weightC φ) (gammaE u) (vert a ρ N 1) k₁ k₃)).sum = 0 :=
  sum_rotations_eq_zero (weightC_neg φ) rfl u k₁ k₃ chord_rot
    (fun w hw => wordOk_chord hφ (chord_ok_all.2.1 w hw)) (closed_chord k₁ k₃)

private theorem rest_mass (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    (tableM.map (wordInt (Measure.dirac 0) (fun _ => 1) (gammaE u) (vert a ρ 1 1) k₁ k₃)).sum =
      0 :=
  sum_rotations_eq_zero (fun _ => rfl) rfl u k₁ k₃ mass_rot
    (fun w hw => wordOk_mass (mass_ok_all.2.1 w hw)) (closed_mass k₁ k₃)

/-- **The loop with an inner photon and without derivative vanishes** at zero momentum of the
external photon. -/
theorem integral_restRing_chord {φ : ℝ → ℝ} (hφ : Damped φ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4)
    (u : Fin 4) : ∫ x : E4 × E4, (φ (sqE x.2) : ℂ) * ∑ i : Fin 6, ∑ c : Fin 10, ∑ ν : Fin 4,
      restRing (chordB i c) ![k₁, k₃ - k₁, x.1, x.2]
        (Fin.append ![a 0, a 1, a 2, ν] ![a 0, a 1, a 2, ν]) u = 0 := by
  have e (x : E4 × E4) : ∑ i : Fin 6, ∑ c : Fin 10, ∑ ν : Fin 4,
      restRing (chordB i c) ![k₁, k₃ - k₁, x.1, x.2]
        (Fin.append ![a 0, a 1, a 2, ν] ![a 0, a 1, a 2, ν]) u =
      ∑ ν, (tableC.map fun w => val (gammaE u) (vert a 0 (gammaE ν) 1) k₁ k₃ w x).sum := by
    simp only [fun i c d => restRing_chord i c k₁ k₃ x d u 0, vertC_append]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => sum_table wordC fun w =>
      val (gammaE u) (vert a 0 (gammaE ν) 1) k₁ k₃ w x
  simp only [e]
  rw [sum_nu hφ _ chord_ok_all.2.1 _ fun ν => vert a 0 (gammaE ν) 1]
  exact Finset.sum_eq_zero fun ν _ => rest_chord hφ k₁ k₃ a _ u 0

/-- **The loop with a mass insertion and without derivative vanishes** at zero momentum of the
external photon. -/
theorem integral_restRing_mass (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u : Fin 4) :
    ∫ L : E4, ∑ i : Fin 6, ∑ v : Fin 4,
      restRing (massB i v) ![k₁, k₃ - k₁, L] (Fin.append a a) u = 0 := by
  have e (L : E4) : ∑ i : Fin 6, ∑ v : Fin 4,
      restRing (massB i v) ![k₁, k₃ - k₁, L] (Fin.append a a) u =
        (tableM.map fun w => val (gammaE u) (vert a 0 1 1) k₁ k₃ w (L, 0)).sum := by
    simp only [fun i v d => restRing_mass i v k₁ k₃ L d u 0, vertM_append]
    exact sum_table wordM fun w => val (gammaE u) (vert a 0 1 1) k₁ k₃ w (L, 0)
  simp only [e]
  rw [sum_mass _ mass_ok_all.2.1]
  exact rest_mass k₁ k₃ a u 0

/-! ### Transversality -/

/-- A word is linear in the vertex of a letter which it contains once. -/
theorem val_linear (U : Mat) (V : Letter → Mat) (k₁ k₃ : E4) {w : List Letter}
    (hw : w.Nodup) {p : Letter} (hp : p ∈ w) (c : Fin 4 → ℂ) (x : E4 × E4) :
    ∑ μ, c μ * val U (Function.update V p (gammaE μ)) k₁ k₃ w x =
      val U (Function.update V p (slashE c)) k₁ k₃ w x := by
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hp
  have hn : p ∉ w₁ ∧ p ∉ w₂ := by
    rw [List.nodup_append, List.nodup_cons] at hw
    exact ⟨fun h => hw.2.2 p h p List.mem_cons_self rfl, hw.2.1.1⟩
  have hs (M : Mat) {v : List Letter} (hv : p ∉ v) :
      v.map (site (Function.update V p M) k₁ k₃ x.2) = v.map (site V k₁ k₃ x.2) :=
    List.map_congr_left fun s hs => by
      have : s ≠ p := fun h => hv (h ▸ hs)
      simp only [site, Function.update_of_ne this]
  have ht (M : Mat) : total ((p :: w₂).map (site (Function.update V p M) k₁ k₃ x.2)) =
      total ((p :: w₂).map (site V k₁ k₃ x.2)) := by
    rw [List.map_cons, List.map_cons, total_cons, total_cons, hs M hn.2]
    rfl
  have e (M : Mat) : val U (Function.update V p M) k₁ k₃ (w₁ ++ p :: w₂) x =
      trace (U * (run (x.1 + total ((p :: w₂).map (site V k₁ k₃ x.2)))
        (w₁.map (site V k₁ k₃ x.2)) * M * run x.1 (w₂.map (site V k₁ k₃ x.2)))) := by
    have h1 := ht M
    rw [List.map_cons] at h1
    rw [val, List.map_append, List.map_cons, run_append, h1, hs M hn.1, hs M hn.2]
    simp [site]
  simp only [e, slashE, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum,
    trace_smul, smul_eq_mul]

private theorem wordInt_linear {ν : Measure E4} {ψ : E4 → ℂ} (U : Mat) (V : Letter → Mat)
    (k₁ k₃ : E4) {T : List (List Letter)} (hT : ∀ w ∈ T, WordOk ν ψ w ∧ w.Nodup) {p : Letter}
    (hp : ∀ w ∈ T, p ∈ w) (c : Fin 4 → ℂ) :
    ∑ μ, c μ * (T.map (wordInt ν ψ U (Function.update V p (gammaE μ)) k₁ k₃)).sum =
      (T.map (wordInt ν ψ U (Function.update V p (slashE c)) k₁ k₃)).sum := by
  induction T with
  | nil => simp
  | cons w T ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [ih (fun w hw => hT w (List.mem_cons_of_mem _ hw))
      fun w hw => hp w (List.mem_cons_of_mem _ hw)]
    congr 1
    obtain ⟨h1, h2⟩ := hT w List.mem_cons_self
    simp only [wordInt, ← val_linear U V k₁ k₃ h2 (hp w List.mem_cons_self) c, Finset.mul_sum]
    rw [integral_finsetSum _ fun μ _ => by
      simpa only [mul_left_comm] using
        (h1 U (Function.update V p (gammaE μ)) k₁ k₃).const_mul (c μ)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _)

private theorem vert_update (a : Fin 3 → Fin 4) (ρ : Fin 4) (N M : Mat) (μ : Fin 4) :
    vert (Function.update a 0 μ) ρ N M = Function.update (vert a ρ N M) 0 (gammaE μ) ∧
    vert (Function.update a 1 μ) ρ N M = Function.update (vert a ρ N M) 1 (gammaE μ) ∧
    vert (Function.update a 2 μ) ρ N M = Function.update (vert a ρ N M) 2 (gammaE μ) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext s <;> fin_cases s <;> rfl

private theorem castE_neg (k : E4) (μ : Fin 4) : (k μ : ℂ) = -castE (-k) μ := by simp [castE]

private theorem places_chord {φ : ℝ → ℝ} (hφ : Damped φ) (k₁ k₃ k : E4) (V : Letter → Mat)
    {p : Letter} (hp : p ∈ ([0, 1] : List Letter)) (hf : ∀ l, flow k₁ k₃ l p = -k) (U : Mat) :
    ((tableC.flatMap softWords).map (wordInt volume (weightC φ) U
      (Function.update V p (slashE (castE k))) k₁ k₃)).sum = 0 :=
  sum_places_eq_zero (Function.update_self ..) hf (chord_places p hp).1
    (fun w hw => wordOk_chord hφ (chord_ok_all.1 w hw).1)
    fun w hw => wordOk_chord hφ ((chord_places p hp).2 w hw)

private theorem places_mass (k₁ k₃ k : E4) (V : Letter → Mat)
    {p : Letter} (hp : p ∈ ([0, 1] : List Letter)) (hf : ∀ l, flow k₁ k₃ l p = -k) (U : Mat) :
    ((tableM.flatMap softWords).map (wordInt (Measure.dirac 0) (fun _ => 1) U
      (Function.update V p (slashE (castE k))) k₁ k₃)).sum = 0 :=
  sum_places_eq_zero (Function.update_self ..) hf (mass_places p hp).1
    (fun w hw => wordOk_mass (mass_ok_all.1 w hw).1)
    fun w hw => wordOk_mass ((mass_places p hp).2 w hw)

private theorem last_chord {φ : ℝ → ℝ} (hφ : Damped φ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (N : Mat)
    (u ρ : Fin 4) : ((tableC.flatMap softWords).map (wordInt volume (weightC φ) (gammaE u)
      (Function.update (vert a ρ N 1) 2 (slashE (castE (-k₃)))) k₁ k₃)).sum = 0 := by
  refine sum_pairs_eq_zero (ρ := ρ) (Function.update_self ..) (neg_neg k₃).symm rfl chord_pairs
    (fun w hw => wordOk_chord hφ (chord_ok_all.1 w hw).1) chord_ok_all.2.2.2.1
    (fun w hw => wordOk_chord hφ (chord_ok_all.2.2.1 w hw))
    (fun w hw => wordOk_chord hφ (chord_ok_all.2.1 w (chord_two.mem_iff.mp hw))) ?_
  rw [(chord_two.map _).sum_eq, Function.update_idem, ← (vert_update a ρ N 1 ρ).2.2]
  exact rest_chord hφ k₁ k₃ _ N u ρ

private theorem last_mass (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ((tableM.flatMap softWords).map (wordInt (Measure.dirac 0) (fun _ => 1) (gammaE u)
      (Function.update (vert a ρ 1 1) 2 (slashE (castE (-k₃)))) k₁ k₃)).sum = 0 := by
  refine sum_pairs_eq_zero (ρ := ρ) (Function.update_self ..) (neg_neg k₃).symm rfl mass_pairs
    (fun w hw => wordOk_mass (mass_ok_all.1 w hw).1) mass_ok_all.2.2.2.1
    (fun w hw => wordOk_mass (mass_ok_all.2.2.1 w hw))
    (fun w hw => wordOk_mass (mass_ok_all.2.1 w (mass_two.mem_iff.mp hw))) ?_
  rw [(mass_two.map _).sum_eq, Function.update_idem, ← (vert_update a ρ 1 1 ρ).2.2]
  exact rest_mass k₁ k₃ _ u ρ

private theorem contract_chord {φ : ℝ → ℝ} (hφ : Damped φ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) {q : Fin 3} {p : Letter} (hp : ∀ w ∈ tableC.flatMap softWords, p ∈ w)
    (hq : ∀ N μ, vert (Function.update a q μ) ρ N 1 = Function.update (vert a ρ N 1) p (gammaE μ))
    (c : Fin 4 → ℂ) (h : ∀ N, ((tableC.flatMap softWords).map (wordInt volume (weightC φ) (gammaE u)
      (Function.update (vert a ρ N 1) p (slashE c)) k₁ k₃)).sum = 0) :
    ∑ μ, c μ * innerTensor φ k₁ k₃ (Function.update a q μ) u ρ = 0 := by
  simp only [innerTensor_words hφ, hq, mul_left_comm (c _), ← Finset.mul_sum]
  simp only [Finset.mul_sum (Finset.univ : Finset (Fin 4)) _ (c _)]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun ν _ => ?_, mul_zero]
  rw [wordInt_linear _ _ _ _ (fun w hw => ⟨wordOk_chord hφ (chord_ok_all.1 w hw).1,
    (chord_ok_all.1 w hw).2.1⟩) hp]
  exact h _

private theorem contract_mass (k₁ k₃ : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) {q : Fin 3} {p : Letter} (hp : ∀ w ∈ tableM.flatMap softWords, p ∈ w)
    (hq : ∀ N μ, vert (Function.update a q μ) ρ N 1 = Function.update (vert a ρ N 1) p (gammaE μ))
    (c : Fin 4 → ℂ) (h : ((tableM.flatMap softWords).map (wordInt (Measure.dirac 0) (fun _ => 1)
      (gammaE u) (Function.update (vert a ρ 1 1) p (slashE c)) k₁ k₃)).sum = 0) :
    ∑ μ, c μ * massTensor k₁ k₃ (Function.update a q μ) u ρ = 0 := by
  simp only [massTensor_words, hq, mul_left_comm (c _), ← Finset.mul_sum]
  rw [wordInt_linear _ _ _ _ (fun w hw => ⟨wordOk_mass (mass_ok_all.1 w hw).1,
    (mass_ok_all.1 w hw).2.1⟩) hp, h, mul_zero]

/-- **The two-loop tensor is transverse in the three photons** between the loop and the open line,
for every damped propagator of the inner photon. -/
theorem transverse_innerTensor {φ : ℝ → ℝ} (hφ : Damped φ) (k₁ k₃ : E4) :
    IsTransverse k₁ k₃ (innerTensor φ k₁ k₃) where
  first a u ρ := contract_chord hφ k₁ k₃ a u ρ (fun w hw => (chord_ok_all.1 w hw).2.2.1)
    (fun N μ => (vert_update a ρ N 1 μ).1) (castE k₁)
    fun _ => places_chord hφ k₁ k₃ k₁ _ (by decide) (fun _ => rfl) _
  middle a u ρ := contract_chord hφ k₁ k₃ a u ρ (fun w hw => (chord_ok_all.1 w hw).2.2.2.1)
    (fun N μ => (vert_update a ρ N 1 μ).2.1) (castE (k₃ - k₁))
    fun _ => places_chord hφ k₁ k₃ (k₃ - k₁) _ (by decide) (fun _ => rfl) _
  last a u ρ := by
    simp only [castE_neg k₃, neg_mul, Finset.sum_neg_distrib, neg_eq_zero]
    exact contract_chord hφ k₁ k₃ a u ρ (fun w hw => (chord_ok_all.1 w hw).2.2.2.2)
      (fun N μ => (vert_update a ρ N 1 μ).2.2) (castE (-k₃)) fun N => last_chord hφ k₁ k₃ a N u ρ

/-- **The tensor with one mass insertion is transverse in the three photons** between the loop and
the open line. -/
theorem transverse_massTensor (k₁ k₃ : E4) : IsTransverse k₁ k₃ (massTensor k₁ k₃) where
  first a u ρ := contract_mass k₁ k₃ a u ρ (fun w hw => (mass_ok_all.1 w hw).2.2.1)
    (fun N μ => (vert_update a ρ N 1 μ).1) (castE k₁)
    (places_mass k₁ k₃ k₁ _ (by decide) (fun _ => rfl) _)
  middle a u ρ := contract_mass k₁ k₃ a u ρ (fun w hw => (mass_ok_all.1 w hw).2.2.2.1)
    (fun N μ => (vert_update a ρ N 1 μ).2.1) (castE (k₃ - k₁))
    (places_mass k₁ k₃ (k₃ - k₁) _ (by decide) (fun _ => rfl) _)
  last a u ρ := by
    simp only [castE_neg k₃, neg_mul, Finset.sum_neg_distrib, neg_eq_zero]
    exact contract_mass k₁ k₃ a u ρ (fun w hw => (mass_ok_all.1 w hw).2.2.2.2)
      (fun N μ => (vert_update a ρ N 1 μ).2.2) (castE (-k₃)) (last_mass k₁ k₃ a u ρ)

/-! ### Measurability -/

private theorem continuous_list {T : Type*} [TopologicalSpace T] {α : Type*} (f : α → T → ℂ)
    (Z : List α) (h : ∀ z, Continuous (f z)) : Continuous fun t => (Z.map fun z => f z t).sum := by
  induction Z with
  | nil => simpa using continuous_const
  | cons z Z ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h z).add ih

theorem measurable_innerTensor {φ : ℝ → ℝ} (hφ : Measurable φ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Measurable fun k : E4 × E4 => innerTensor φ k.1 k.2 a u ρ := by
  have hc : Continuous fun y : (E4 × E4) × (E4 × E4) =>
      chordRing y.1.1 y.1.2 y.2.1 y.2.2 a u ρ := by
    simp only [fun y : (E4 × E4) × (E4 × E4) => chordRing_words y.1.1 y.1.2 y.2 a u ρ]
    exact continuous_finsetSum _ fun ν _ => continuous_list _ _ fun w =>
      continuous_val (by fun_prop) (by fun_prop) (by fun_prop) _ _ w
  have hm : Measurable fun y : (E4 × E4) × (E4 × E4) =>
      (φ (sqE y.2.2) : ℂ) * chordRing y.1.1 y.1.2 y.2.1 y.2.2 a u ρ :=
    (Complex.measurable_ofReal.comp (hφ.comp (lblLoop_continuous_sqE.measurable.comp
      (by fun_prop)))).mul hc.measurable
  exact (hm.stronglyMeasurable.integral_prod_right (ν := volume)).measurable.const_mul _

theorem measurable_massTensor (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Measurable fun k : E4 × E4 => massTensor k.1 k.2 a u ρ := by
  have hc : Continuous fun y : (E4 × E4) × E4 => massRing y.1.1 y.1.2 y.2 a u ρ := by
    simp only [massRing_words]
    exact continuous_list _ _ fun w =>
      continuous_val (by fun_prop) (by fun_prop) (by fun_prop) _ _ w
  exact (hc.stronglyMeasurable.integral_prod_right (ν := volume)).measurable.const_mul _

end QED.FourLoop.LoopB

end
