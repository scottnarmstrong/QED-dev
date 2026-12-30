/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.OpenOrigin
public import QED.Textbook.OpenLevels
public import QED.GradedProof.X1FVertexZero

/-! # Assembly of the zero-transfer Ward identity on open fermion paths -/

@[expose] public section

open Filter Topology Complex Set
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.LeptonFamilies
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

open QED.Textbook.Insertion (ordinaryPart fullOrdinaryPart countertermPart weightedSum
  integratedInsertions CountertermBookkeeping OrdinaryInsertion ContactInsertion Unshifted)

/-- The ordinary marked contribution to the rest-frame vertex, summed over
open paths and closed loops and including the tree vertex. -/
def restOrdinary (P : Params) (D : Ct) (K : ℕ) (t : ℝ) (a b : Fin 4) : ℂ :=
  (1 / I) * ∑ c : Bool,
    fullOrdinaryPart P (electronFlavors P) D K c ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t]
      ![] ![a] ![b] ![] 0

/-- The full vertex at zero transfer splits into ordinary marked contributions and
the terms with each possible level of the marked vertex counterterm. This is
the partition of contractions by the vertex to which the external photon attaches. -/
def OpenVertexPartition (P : Params) (D : Ct) (j : ℕ) : Prop :=
  ∀ a b : Fin 4, ∀ᶠ t : ℝ in 𝓝 0,
    vertexLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec t) 0 a b =
      (1 / I) * ∑ c : Bool,
        (ordinaryPart P (electronFlavors P) D (2*j+1) c ![V5Zero.Dirac.restVec t]
          ![V5Zero.Dirac.restVec t] ![] ![a]
          ![b] ![] 0 +
         ∑ k ∈ Finset.range j, countertermPart P (electronFlavors P) D (2*j+1) k c
            ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0)

/-- The integrated line and contact derivatives, summed on every fermion path and loop,
are the real rest-energy derivative of the self-energy times the charge. -/
def OpenIntegratedWard (P : Params) (D : Ct) (j : ℕ) : Prop :=
  ∀ a b : Fin 4, ∀ᶠ t : ℝ in 𝓝 0,
    (1 / I) * ∑ c : Bool,
      (weightedSum 1 0 (2*j) (fun C _ => IsOnePI C)
        (fun C g => integratedInsertions P (electronFlavors P) D C g
          ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0 c false) +
       weightedSum 1 0 (2*j) (fun C _ => IsOnePI C)
        (fun C g => integratedInsertions P (electronFlavors P) D C g
          ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0 c true)) =
      (P.e : ℂ) * selfDerivative P D j (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec 1) a b

/-- The ordinary marked contribution of charge order one is the tree vertex
at zero transfer. -/
def OpenTree (P : Params) (D : Ct) : Prop :=
  ∀ a b : Fin 4, ∀ᶠ t : ℝ in 𝓝 0, restOrdinary P D 1 t a b = (P.e : ℂ) * Dirac.gamma 0 a b

private theorem difference_of_sums {j : ℕ} (hj : 0 < j)
    (z₁ z₂ A : ℕ → ℂ) (hlow : ∀ k < j-1, z₁ k = z₂ k) :
    (∑ k ∈ Finset.range j, z₁ k * A k) =
      (∑ k ∈ Finset.range j, z₂ k * A k) +
        (z₁ (j-1) - z₂ (j-1)) * A (j-1) := by
  have he : j = j-1+1 := by omega
  conv_lhs => rw [he, Finset.sum_range_succ]
  conv_rhs => rw [he, Finset.sum_range_succ]
  rw [show j - 1 + 1 - 1 = j - 1 by omega]
  have h : (∑ k ∈ Finset.range (j-1), z₁ k * A k) =
      ∑ k ∈ Finset.range (j-1), z₂ k * A k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hlow k (Finset.mem_range.mp hk)]
  rw [h]
  ring

private theorem sum_assembly (j : ℕ) (O : Bool → ℂ) (A : ℕ → Bool → ℂ)
    (z : ℕ → ℂ) :
    (1 / I) * (∑ c : Bool, (O c + ∑ k ∈ Finset.range j, z k * A k c)) =
      (1 / I) * (∑ c : Bool, O c) +
        ∑ k ∈ Finset.range j, z k * ((1 / I) * ∑ c : Bool, A k c) := by
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum, mul_left_comm]

/-- After graph insertion and the full-vertex partition, the Ward relation follows
from the equality of lower counterterms. Only the difference of the two top-level
counterterms survives, multiplied by the ordinary tree vertex. -/
theorem openWard_near_origin_of_insertions {P : Params} {D : Ct} {j : ℕ}
    (hp : Regulated P) (hj : 0 < j) (hb : BlockedBelow D leptonRep j)
    (hlow : ∀ f k, k < j-1 → D.d₁ f k = D.d₂ f k)
    (hpart : OpenVertexPartition P D j) (hder : OpenIntegratedWard P D j)
    (htree : OpenTree P D)
    (hbook : ∀ a b : Fin 4, ∀ᶠ t : ℝ in 𝓝 0, ∀ k < j, ∀ c : Bool,
      countertermPart P (electronFlavors P) D (2*j+1) k c ![V5Zero.Dirac.restVec t]
        ![V5Zero.Dirac.restVec t] ![] ![a]
        ![b] ![] 0 =
        ((P.e ^ (2*(k+1)) * D.d₁ QED.OrderNine.electron k : ℝ) : ℂ) *
          fullOrdinaryPart P (electronFlavors P) D (2*j+1-2*(k+1)) c
            ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0)
    (hordinary : ∀ a b : Fin 4, ∀ᶠ t : ℝ in 𝓝 0, ∀ c : Bool,
      ordinaryPart P (electronFlavors P) D (2*j+1) c ![V5Zero.Dirac.restVec t]
        ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0 =
        weightedSum 1 0 (2*j) (fun C _ => IsOnePI C) (fun C g =>
          integratedInsertions P (electronFlavors P) D C g ![V5Zero.Dirac.restVec t]
            ![V5Zero.Dirac.restVec t] ![] ![a]
            ![b] ![] 0 c false))
    (hcontact : ∀ a b : Fin 4, ∀ᶠ t : ℝ in 𝓝 0, ∀ c : Bool,
      weightedSum 1 0 (2*j) (fun C _ => IsOnePI C) (fun C g =>
        integratedInsertions P (electronFlavors P) D C g ![V5Zero.Dirac.restVec t]
          ![V5Zero.Dirac.restVec t] ![] ![a]
          ![b] ![] 0 c true) =
        ∑ k ∈ Finset.range j, ((P.e ^ (2*(k+1)) * D.d₂ QED.OrderNine.electron k : ℝ) : ℂ) *
          fullOrdinaryPart P (electronFlavors P) D (2*j+1-2*(k+1)) c
            ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0) :
    OpenWardNearOrigin P D j := by
  intro a b
  have hr := (admissible_one hp).lightRadius_pos
  have h0 : (0 : ℝ) ∈ Ioo (-(P.m + lightRadius P)) (P.m + lightRadius P) :=
    ⟨by linarith [hp.hm], by linarith [hp.hm]⟩
  filter_upwards [hpart a b, hder a b, htree a b, hordinary a b, hcontact a b, hbook a b,
    isOpen_Ioo.mem_nhds h0] with t hv hd ht ho hc hbk hregion
  let A (k : ℕ) := restOrdinary P D (2*j+1-2*(k+1)) t a b
  let z₁ (k : ℕ) := ((P.e ^ (2*(k+1)) * D.d₁ QED.OrderNine.electron k : ℝ) : ℂ)
  let z₂ (k : ℕ) := ((P.e ^ (2*(k+1)) * D.d₂ QED.OrderNine.electron k : ℝ) : ℂ)
  let B := (1 / I) * ∑ c : Bool,
    ordinaryPart P (electronFlavors P) D (2*j+1) c ![V5Zero.Dirac.restVec t]
      ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0
  have hb' (k : ℕ) (hk : k ∈ Finset.range j) (c : Bool) :
      countertermPart P (electronFlavors P) D (2*j+1) k c ![V5Zero.Dirac.restVec t]
        ![V5Zero.Dirac.restVec t] ![] ![a]
        ![b] ![] 0 =
        z₁ k * fullOrdinaryPart P (electronFlavors P) D (2*j+1-2*(k+1)) c
          ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0 := by
    exact hbk k (Finset.mem_range.mp hk) c
  have hsum (z : ℕ → ℂ) :
      (1 / I) * (∑ c : Bool, (ordinaryPart P (electronFlavors P) D (2*j+1) c
        ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0 +
        ∑ k ∈ Finset.range j, z k * fullOrdinaryPart P (electronFlavors P) D (2*j+1-2*(k+1)) c
          ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0)) = B +
            ∑ k ∈ Finset.range j, z k * A k :=
    sum_assembly j _ _ z
  have hV : vertexLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec t)
    (V5Zero.Dirac.restVec t) 0 a b =
      B + ∑ k ∈ Finset.range j, z₁ k * A k := by
    rw [hv, ← hsum z₁]
    apply congrArg ((1 / I) * ·)
    apply Finset.sum_congr rfl
    intro c _
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => hb' k hk c)
  have hS : (P.e : ℂ) * deriv (fun s => selfLimit P (electronFlavors P) D j
    (V5Zero.Dirac.restVec s) a b) t =
      B + ∑ k ∈ Finset.range j, z₂ k * A k := by
    rw [rest_self_derivative hp hb hregion, ← hd, ← hsum z₂]
    apply congrArg ((1 / I) * ·)
    apply Finset.sum_congr rfl
    intro c _
    rw [← ho c, hc c]
  have hdiff := difference_of_sums hj z₁ z₂ A (fun k hk => by
    simp only [z₁, z₂, hlow QED.OrderNine.electron k hk])
  have htop : A (j-1) = (P.e : ℂ) * Dirac.gamma 0 a b := by
    unfold A
    rw [show 2*j+1-2*(j-1+1) = 1 by omega]
    exact ht
  rw [hV, hdiff, ← add_assoc, ← hS, htop]
  congr 1
  dsimp [z₁, z₂]
  rw [show j-1+1 = j by omega]
  push_cast
  rw [pow_succ]
  ring

end

end QED.GradedProof.Bridge

end
