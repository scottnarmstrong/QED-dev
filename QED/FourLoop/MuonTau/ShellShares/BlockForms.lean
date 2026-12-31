module

public import QED.FourLoop.MuonTau.ShellShares.NineBlocks
public import QED.FourLoop.MuonTau.ShellShares.TwoLoopInsertion
public import QED.FourLoop.MuonTau.ShellShares.DressedReading

/-! Replace the independent inner block integrals in the nine hosts and read
the resulting transverse dressed photon lines. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Complex Filter Topology
open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open LeptonFamilies (own reach VertexCone)
open OrderNine (Ct lower)
open ChainPilot ChainPilot.Marked ChainPilot.Marked.Coil
open Mixed (Ends Duo Piece)
open Panel (low high)
open PowerCounting (lightRadius zeta)
open ChainProof.RepsIntBB (dotC)
open Numerical.Level (cleared)
open Shares
open Minkowski (dot dot_eq)

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
variable {E : Option (Fin n) → Ct}

/-- The device that evaluates the fourth-order polarization of each block. -/
def deviceA (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct) : Device :=
  fun A k a => ∑ b, Tube.Second.value (own P H b) (E b) 0 A k a

/-- The device for the sum of the second-order polarizations. -/
def deviceC (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct) : Device :=
  fun A k a => ∑ b, Tube.oneLoop (own P H b) (E b) A k a

/-- The single fourth-order insertion on the electron photon. -/
def dressedLineA (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct) := once P (high (deviceA P H E))

/-- The two independently summed second-order insertions. -/
def dressedLineC (P : Params) (H : Fin n → HeavyLepton) (E : Option (Fin n) → Ct) := twice P (low (deviceC P H E))

theorem dressedLineA_dressed (hp : Physical P H) (he : ∀ b, lower (own P H b) (E b))
    {f : Option (Fin n) → ℂ → ℂ}
    (hf : ∀ b, Panel.Ports.Single.Valid (own P H b) (f b)) :
    Dressed (dressedLineA P H E) (continuedTwoLoop P H f) := by
  intro x a
  have hW (b : Duo) : high (deviceA P H E) (along x) b =
      I * (∑ j, f j (dotC (along x) (along x))) * Tube.tensor (along x) b := by
    unfold high deviceA
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => link_second (hp.own_physical j) (he j) (hf j) x b
  rw [dressedLineA, once_eq hW, continuedTwoLoop]
  have hlight (b : Option (Fin n)) : light (own P H b) (dotC (along x) (along x)) =
      light P (dotC (along x) (along x)) := by cases b <;> rfl
  simp only [insertA, hlight, ← Finset.sum_mul]
  field_simp
  rw [I_sq]
  ring

theorem dressedLineC_dressed (hp : Physical P H) (he : ∀ b, lower (own P H b) (E b)) :
    Dressed (dressedLineC P H E) (continuedChain P H) := by
  intro x a
  have hW (b : Duo) : low (deviceC P H E) (along x) b =
      I * continuedP P H (dotC (along x) (along x)) * Tube.tensor (along x) b := by
    unfold low deviceC continuedP
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => link_first (hp.own_physical j) (he j) x b
  rw [dressedLineC, twice_eq hW, continuedChain]
  field_simp
  rw [I_sq]
  ring

/-- Fubini substitution for a host with a single fourth-order element. -/
private theorem replaceA {B : Host} {p : Momentum} {t : Ends} (h : BlockReady P H E B p t)
    (hf : ∀ x : Coil.E B.s, ∀ i, ∀ j : Option (Fin n),
      Good (own P H j) (E j) (Tube.Second.value (own P H j) (E j) 0) (B.A i) (Straight.mark B p p x i)) :
    Integrable (Straight.placed P (E none) B p p t (deviceA P H E)) ∧
      blockValue P H E p t B = zeta ^ B.s * ∫ x, Straight.placed P (E none) B p p t (deviceA P H E) x :=
  blockFull_replace h.split h.tidy h.count t (U₀ := fun b => Tube.Second.value (own P H b) (E b) 0)
    (fun _ _ _ => rfl) (.of_forall hf) h.int

/-- Fubini substitution for a host with two second-order elements. -/
private theorem replaceC {B : Host} {p : Momentum} {t : Ends} (h : BlockReady P H E B p t)
    (hf : ∀ x : Coil.E B.s, ∀ i, ∀ j : Option (Fin n),
      Good (own P H j) (E j) (Tube.oneLoop (own P H j) (E j)) (B.A i) (Straight.mark B p p x i)) :
    Integrable (Straight.placed P (E none) B p p t (deviceC P H E)) ∧
      blockValue P H E p t B = zeta ^ B.s * ∫ x, Straight.placed P (E none) B p p t (deviceC P H E) x :=
  blockFull_replace h.split h.tidy h.count t (U₀ := fun b => Tube.oneLoop (own P H b) (E b))
    (fun _ _ _ => rfl) (.of_forall hf) h.int

variable (hp : Physical P H) (hd : Lower P H D) (he : ∀ b, lower (own P H b) (E b))
include hp

private theorem rest_reach {w : ℝ} (hw : |w| < P.m) :
    -(reach P (leptonFlavors P H)) ^ 2 < dot (still w) (still w) := by
  have hr := hp.share_admissible.lightRadius_pos
  have hm := hp.hm
  rw [still_dot]
  change -(P.m + lightRadius P) ^ 2 < -w ^ 2
  nlinarith [sq_lt_sq' (abs_lt.mp hw).1 (abs_lt.mp hw).2]

private theorem rest_cone {w : ℝ} (hw : |w| < P.m) : VertexCone P (leptonFlavors P H) (still w) (still w) := by
  have hr := rest_reach hp hw
  have hpos := hp.share_admissible.lightRadius_pos
  exact ⟨hr, hr, by rw [sub_self]; simp [Minkowski.dot_eq]; positivity⟩

include hd he

/-- The selected self-energy of A is the one-loop host with a transverse
fourth-order marked line. -/
theorem blockSelfA_form (w : ℝ) (hw : |w| < P.m) (i j : Fin 4) :
    Integrable (fun x : Coil.E 1 => selfBody P (still w) (dressedLineA P H E) i j (along x)) ∧
    selectedSelf P (leptonFlavors P H) (cleared D 2) selfA (still w) i j =
      (1 / I) * (zeta * ∫ x : Coil.E 1, selfBody P (still w) (dressedLineA P H E) i j (along x)) := by
  have hs : |still w 0| < P.m := hw
  have h (k : Fin 9) := replaceA (selfA_block_ready hp hd he hs (i,j,0) k) fun x l b => by
    have hf : Straight.mark (selfOne (Mixed.second k)) (still w) (still w) x l = along x := by
      obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact feed_row (still w) _ x _ rfl
    rw [hf]
    exact second_good (hp.own_physical b).toRegulated (he b) _ x
  have hx := selfA_block_sum hp hd he hs (rest_reach hp hw) (i,j,0)
  simp only [dressedLineA, ← self_placed (P := P) (D := E none) (i,j,0)]
  refine ⟨integrable_finsetSum _ fun k _ => (h k).1, ?_⟩
  rw [integral_finsetSum _ fun k _ => (h k).1]
  refine hx.trans (congrArg _ ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (h k).2.trans (congrArg (· * _) (pow_one _))

/-- The zero-transfer A vertex evaluated on the same marked line. -/
theorem blockVertexA_form (w : ℝ) (hw : |w| < P.m) (i j : Fin 4) :
    Integrable (fun x : Coil.E 1 => vertexBody P (still w) (dressedLineA P H E) i j 0 (along x)) ∧
    selectedVertex P (leptonFlavors P H) (cleared D 2) vertexA (still w) (still w) 0 i j =
      (1 / I) * (zeta * ∫ x : Coil.E 1, vertexBody P (still w) (dressedLineA P H E) i j 0 (along x)) := by
  have hs : |still w 0| < P.m := hw
  have h (k : Fin 9) := replaceA (vertexA_block_ready hp hd he hs (i,j,0) k) fun x l b => by
    have hf : Straight.mark (vertexOne (Mixed.second k)) (still w) (still w) x l = along x := by
      obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact feed_row (still w) _ x _ rfl
    rw [hf]
    exact second_good (hp.own_physical b).toRegulated (he b) _ x
  have hx := vertexA_block_sum hp hd he hs (rest_cone hp hw) (i,j,0)
  simp only [dressedLineA, ← vertex_placed (P := P) (D := E none) (i,j,0)]
  refine ⟨integrable_finsetSum _ fun k _ => (h k).1, ?_⟩
  rw [integral_finsetSum _ fun k _ => (h k).1]
  refine hx.trans (congrArg _ ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (h k).2.trans (congrArg (· * _) (pow_one _))

/-- The selected self-energy of C is the host with two independently summed
second-order elements on its single photon. -/
theorem blockSelfC_form (w : ℝ) (hw : |w| < P.m) (i j : Fin 4) :
    Integrable (fun x : Coil.E 1 => selfBody P (still w) (dressedLineC P H E) i j (along x)) ∧
    selectedSelf P (leptonFlavors P H) (cleared D 2) selfC (still w) i j =
      (1 / I) * (zeta * ∫ x : Coil.E 1, selfBody P (still w) (dressedLineC P H E) i j (along x)) := by
  have hs : |still w 0| < P.m := hw
  have h (k l : Fin 3) := replaceC (selfC_block_ready hp hd he hs (i,j,0) k l) fun x a b => by
    have hf : Straight.mark (selfTwo (Mixed.first k) (Mixed.first l)) (still w) (still w) x a = along x := by
      revert a
      exact Fin.forall_fin_two.mpr ⟨feed_row (still w) _ x _ rfl,feed_row (still w) _ x _ rfl⟩
    rw [hf]
    clear hf
    revert a
    exact Fin.forall_fin_two.mpr ⟨first_good (D := E b) (hp.own_physical b).toRegulated k x,
      first_good (D := E b) (hp.own_physical b).toRegulated l x⟩
  have hx := selfC_block_sum hp hd he hs (rest_reach hp hw) (i,j,0)
  simp only [dressedLineC, ← self_placed_two (P := P) (D := E none) (i,j,0)]
  refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (h k l).1, ?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (h k l).1]
  refine hx.trans (congrArg _ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (h k l).1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => (h k l).2.trans (congrArg (· * _) (pow_one _))

/-- The zero-transfer C vertex evaluated on the same doubly marked photon. -/
theorem blockVertexC_form (w : ℝ) (hw : |w| < P.m) (i j : Fin 4) :
    Integrable (fun x : Coil.E 1 => vertexBody P (still w) (dressedLineC P H E) i j 0 (along x)) ∧
    selectedVertex P (leptonFlavors P H) (cleared D 2) vertexC (still w) (still w) 0 i j =
      (1 / I) * (zeta * ∫ x : Coil.E 1, vertexBody P (still w) (dressedLineC P H E) i j 0 (along x)) := by
  have hs : |still w 0| < P.m := hw
  have h (k l : Fin 3) := replaceC (vertexC_block_ready hp hd he hs (i,j,0) k l) fun x a b => by
    have hf : Straight.mark (vertexTwo (Mixed.first k) (Mixed.first l)) (still w) (still w) x a = along x := by
      revert a
      exact Fin.forall_fin_two.mpr ⟨feed_row (still w) _ x _ rfl,feed_row (still w) _ x _ rfl⟩
    rw [hf]
    clear hf
    revert a
    exact Fin.forall_fin_two.mpr ⟨first_good (D := E b) (hp.own_physical b).toRegulated k x,
      first_good (D := E b) (hp.own_physical b).toRegulated l x⟩
  have hx := vertexC_block_sum hp hd he hs (rest_cone hp hw) (i,j,0)
  simp only [dressedLineC, ← vertex_placed_two (P := P) (D := E none) (i,j,0)]
  refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (h k l).1, ?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (h k l).1]
  refine hx.trans (congrArg _ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (h k l).1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => (h k l).2.trans (congrArg (· * _) (pow_one _))

end
end QED.FourLoop.MuonTau

end
