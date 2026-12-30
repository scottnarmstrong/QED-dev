/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.OpenAssembly

/-! # The vertex partition and the Ward identity from insertion correspondences -/

@[expose] public section

open Filter Topology Complex Set
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.LeptonFamilies
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

open QED.Textbook.Insertion (ordinaryPart fullOrdinaryPart countertermPart weightedSum
  integratedInsertions CountertermBookkeeping OrdinaryInsertion ContactInsertion Unshifted
  markedKind ProbePartition)

private theorem singleton_degree {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 1 κ} {g : Grading κ} {c : Bool}
    (hN : N ≤ 1) (hm : markedKind C .gauge c) : gradedOrder κ g = 1 := by
  obtain ⟨t, _, _, _, ht, _⟩ := hm
  have hn : N = 1 := by have := t.1.isLt; omega
  subst N
  have hκ : κ = fun _ => Wick.VertexKind.gauge := by
    funext i
    rw [Subsingleton.elim i t.1]
    exact ht
  subst κ
  simp [gradedOrder, Wick.VertexKind.order, CtVertex]

private theorem ordinary_eq_full {P : Params} {D : Ct} {K : ℕ} {t : ℝ}
    (hK : 1 < K) (c : Bool) (a b : Fin 4) :
    fullOrdinaryPart P (electronFlavors P) D K c ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t]
      ![] ![a] ![b] ![] 0 =
      ordinaryPart P (electronFlavors P) D K c ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t]
        ![] ![a] ![b] ![] 0 := by
  unfold fullOrdinaryPart ordinaryPart weightedSum
  apply Finset.sum_congr rfl
  intro N _
  apply congrArg (fun x : ℂ => (N.factorial : ℂ)⁻¹ * x)
  apply Finset.sum_congr rfl
  intro κ _
  apply Finset.sum_congr rfl
  intro g hg
  have hg' := (Finset.mem_filter.mp hg).2
  apply Finset.sum_congr
  · ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    by_contra! hn
    have := singleton_degree (g := g) hn h.2
    omega
  · intro C _
    rfl

private theorem singleton_vec {α : Type*} (p : α) : (fun _ : Fin 1 => p) = ![p] := by
  funext i
  fin_cases i
  rfl

private theorem snoc_singleton {α : Type*} (p : α) :
    (Fin.snoc ![] p : Fin 1 → α) = ![p] := by
  funext i
  fin_cases i
  rfl

private theorem snoc_zero_vec : (Fin.snoc ![] 0 : Fin 1 → Vec) = 0 := by
  funext i
  fin_cases i
  rfl

private theorem vertexLimit_eq_part (P : Params) (D : Ct) (j : ℕ) (t : ℝ) (a b : Fin 4) :
    vertexLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec t) 0 a b =
      (1 / I) * limitPart P (electronFlavors P) D 1 1 (2*j+1) ![V5Zero.Dirac.restVec t]
        ![V5Zero.Dirac.restVec t]
        (Fin.snoc ![] 0)
        ![a] ![b] (Fin.snoc ![] 0) := by
  unfold vertexLimit
  simp only [Matrix.of_apply, sub_self, singleton_vec, snoc_singleton]

private theorem rest_vertex_unshifted {P : Params} (hp : Regulated P) (K : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0, Unshifted P (electronFlavors P) 1 1 K ![V5Zero.Dirac.restVec t]
      ![V5Zero.Dirac.restVec t]
      (Fin.snoc ![] 0) := by
  filter_upwards [rest_unshifted_legs hp 1 K] with t h
  rwa [singleton_vec, ← snoc_zero_vec] at h

private theorem tree_vertex_limit {P : Params} {D : Ct} {t : ℝ}
    (hA : Admissible P (electronFlavors P) leptonRep) (hc : VertexCone P (electronFlavors P)
      (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec t))
    (a b : Fin 4) :
    vertexLimit P (electronFlavors P) D 0 (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec t) 0 a b =
      (P.e : ℂ) *
      Dirac.gamma 0 a b := by
  have hb : BlockedBelow D leptonRep 0 := fun _ _ hk => by omega
  have ht := vertexLimit_tendsto hA hb hc 0 a b
  have he : (electronFlavors P).openLine = QED.OrderNine.electron := rfl
  rw [he] at ht
  have hconst : Tendsto (fun ε : ℝ => vertexPart {P with ε} (electronFlavors P) D
      QED.OrderNine.electron 0 (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec t) 0 a b)
      (𝓝[>] 0) (𝓝 ((P.e : ℂ) * Dirac.gamma 0 a b)) := by
    have h (ε : ℝ) := X1F.vertexPart_zero_apply {P with ε} (electronFlavors P) D
      QED.OrderNine.electron (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec t) 0 a b
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun ε => (h ε).symm)
  exact tendsto_nhds_unique ht hconst

private theorem tree_partition_at {P : Params} {D : Ct} {t : ℝ}
    (hA : Admissible P (electronFlavors P) leptonRep)
    (ht : Unshifted P (electronFlavors P) 1 1 1 ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t]
      (Fin.snoc ![] 0))
    (hpart : ProbePartition (nf := 1) (na := 0) (F := Fields)) (a b : Fin 4) :
    restOrdinary P D 1 t a b = vertexLimit P (electronFlavors P) D 0 (V5Zero.Dirac.restVec t)
      (V5Zero.Dirac.restVec t)
      0 a b := by
  have hb : BlockedBelow D leptonRep 0 := fun _ _ hk => by omega
  have h := hpart P (electronFlavors P) D leptonRep 1 ![V5Zero.Dirac.restVec t]
    ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0
    hA.toBlocks hb ht (by simp)
  have h' : limitPart P (electronFlavors P) D 1 1 1 ![V5Zero.Dirac.restVec t]
    ![V5Zero.Dirac.restVec t] (Fin.snoc ![] 0)
    ![a] ![b]
      (Fin.snoc ![] 0) =
    fullOrdinaryPart P (electronFlavors P) D 1 true ![V5Zero.Dirac.restVec t]
      ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0 +
      fullOrdinaryPart P (electronFlavors P) D 1 false ![V5Zero.Dirac.restVec t]
        ![V5Zero.Dirac.restVec t] ![] ![a]
        ![b] ![] 0 := by
    simpa only [Nat.sub_self, Nat.zero_div, Finset.range_zero, Finset.sum_empty, add_zero] using h
  calc
    _ = (1/I) * (fullOrdinaryPart P (electronFlavors P) D 1 true ![V5Zero.Dirac.restVec t]
      ![V5Zero.Dirac.restVec t]
      ![] ![a] ![b] ![] 0 +
        fullOrdinaryPart P (electronFlavors P) D 1 false ![V5Zero.Dirac.restVec t]
          ![V5Zero.Dirac.restVec t] ![] ![a]
          ![b] ![] 0) := by
      unfold restOrdinary
      rw [Fintype.sum_bool]
    _ = (1/I) * limitPart P (electronFlavors P) D 1 1 1 ![V5Zero.Dirac.restVec t]
      ![V5Zero.Dirac.restVec t]
        (Fin.snoc ![] 0) ![a] ![b] (Fin.snoc ![] 0) := congrArg ((1/I) * ·) h'.symm
    _ = _ := (vertexLimit_eq_part P D 0 t a b).symm

private theorem vertex_cone_interval {P : Params} (hp : Regulated P) {t : ℝ}
    (ht : t ∈ Ioo (-(P.m + lightRadius P)) (P.m + lightRadius P)) :
    VertexCone P (electronFlavors P) (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec t) := by
  have hr := (admissible_one hp).lightRadius_pos
  have hd : -(P.m + lightRadius P)^2 < -(t^2) := by
    have h₁ := ht.1
    have h₂ := ht.2
    nlinarith [mul_pos (show 0 < P.m+lightRadius P+t by linarith)
      (show 0 < P.m+lightRadius P-t by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · rw [V5Zero.Dirac.dot_restVec]; exact hd
  · rw [V5Zero.Dirac.dot_restVec]; exact hd
  · rw [sub_self]
    simp [Minkowski.dot_eq]
    positivity

/-- The order-one ordinary marked sum equals the physical tree vertex near zero
momentum, using the graph partition and the frozen tree vertex theorem. -/
theorem openTree_of_partition {P : Params} {D : Ct} (hp : Regulated P)
    (hpart : ProbePartition (nf := 1) (na := 0) (F := Fields)) : OpenTree P D := by
  intro a b
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hr := hA.lightRadius_pos
  have hzero : (0 : ℝ) ∈ Ioo (-(P.m + lightRadius P)) (P.m + lightRadius P) :=
    ⟨by linarith [hp.hm], by linarith [hp.hm]⟩
  filter_upwards [rest_vertex_unshifted hp 1, isOpen_Ioo.mem_nhds hzero] with t ht ht'
  exact (tree_partition_at hA ht hpart a b).trans
    (tree_vertex_limit hA (vertex_cone_interval hp ht') a b)

/-- The graph partition for the last external photon specializes at every positive
electron order to the decomposition of the full rest-frame vertex into its marked
ordinary and counterterm contributions. -/
theorem openPartition_of_probe {P : Params} {D : Ct} {j : ℕ}
    (hp : Regulated P) (hj : 0 < j) (hb : BlockedBelow D leptonRep j)
    (hpart : ProbePartition (nf := 1) (na := 0) (F := Fields)) :
    OpenVertexPartition P D j := by
  intro a b
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  filter_upwards [rest_vertex_unshifted hp (2*j+1)] with t ht
  have h := hpart P (electronFlavors P) D leptonRep (2*j+1) ![V5Zero.Dirac.restVec t]
    ![V5Zero.Dirac.restVec t] ![]
    ![a] ![b] ![] 0
    hA.toBlocks (by simpa only [show (2*j+1)/2=j by omega] using hb) ht (by simp)
  rw [vertexLimit_eq_part, h]
  simp only [Nat.add_sub_cancel, show 2*j/2=j by omega, Fintype.sum_bool,
    ordinary_eq_full (by omega : 1 < 2*j+1)]
  rw [Finset.sum_add_distrib]
  ring

/-- The marked sum and coefficient identities, at fixed order near zero momentum,
give the electron Ward relation once the integrated path derivative has been
established. The hypotheses are precisely the graph correspondences and partition. -/
theorem openWard_of_correspondence {P : Params} {D : Ct} {j : ℕ}
    (hp : Regulated P) (hj : 0 < j) (hb : BlockedBelow D leptonRep j)
    (hlow : ∀ f k, k < j-1 → D.d₁ f k = D.d₂ f k)
    (hOrd : OrdinaryInsertion (nf := 1) (na := 0) (F := Fields))
    (hCt : ContactInsertion (nf := 1) (na := 0) (F := Fields))
    (hBook : CountertermBookkeeping (nf := 1) (na := 0) (F := Fields))
    (hPart : ProbePartition (nf := 1) (na := 0) (F := Fields))
    (hder : OpenIntegratedWard P D j) : OpenWardNearOrigin P D j := by
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have htree := openTree_of_partition (D := D) hp hPart
  apply openWard_near_origin_of_insertions hp hj hb hlow
    (openPartition_of_probe hp hj hb hPart) hder htree
  · intro a b
    have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ k : Fin j,
        Unshifted P (electronFlavors P) 1 1 (2*j+1-2*(k.val+1)) ![V5Zero.Dirac.restVec t]
          ![V5Zero.Dirac.restVec t]
          (Fin.snoc ![] 0) :=
      eventually_all.mpr fun k => rest_vertex_unshifted hp _
    filter_upwards [rest_vertex_unshifted hp (2*j+1), he] with t ht ht'
    intro k hk c
    have hK : 2*j+1-2*(k+1)+2*(k+1) = 2*j+1 := by omega
    have hs (f : Fields) : D.d₁ f k = D.d₁ (electronFlavors P).openLine k := by
      have h := (hb f k hk).1
      rwa [rep_eq] at h
    have hh := hBook P (electronFlavors P) D leptonRep (2*j+1-2*(k+1)) k c
      ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t] ![] ![a] ![b] ![] 0 hA.toBlocks
      (by rw [hK]; simpa only [show (2*j+1)/2=j by omega] using hb)
      (by rwa [hK]) (ht' ⟨k,hk⟩) hs
    rwa [hK] at hh
  · intro a b
    filter_upwards [rest_unshifted hp (2*j)] with t ht
    intro c
    exact hOrd P (electronFlavors P) D leptonRep (2*j) c ![V5Zero.Dirac.restVec t]
      ![V5Zero.Dirac.restVec t] ![] ![a]
      ![b] ![] 0
      (by decide) hA.toBlocks (by simpa only [show (2*j+1)/2=j by omega] using hb) ht (by simp)
  · intro a b
    filter_upwards [rest_unshifted hp (2*j)] with t ht
    intro c
    have hs (f : Fields) (k : ℕ) (hk : 2*(k+1) ≤ 2*j) :
        D.d₂ f k = D.d₂ (electronFlavors P).openLine k := by
      have h := (hb f k (by omega)).2.1
      rwa [rep_eq] at h
    have h := hCt P (electronFlavors P) D leptonRep (2*j) c ![V5Zero.Dirac.restVec t]
      ![V5Zero.Dirac.restVec t] ![]
      ![a] ![b] ![] 0
      (by decide) hA.toBlocks (by simpa only [show (2*j+1)/2=j by omega] using hb) hs ht (by simp)
    have he : (electronFlavors P).openLine = QED.OrderNine.electron := rfl
    simpa only [show 2*j/2=j by omega, he] using h

end

end QED.GradedProof.Bridge

end
