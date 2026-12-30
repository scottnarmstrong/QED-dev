/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.PhotonContour
public import QED.FourLoop.SetOneC.PolarizationValueLoops

@[expose] public section

open Complex Matrix
open QED.WickModel QED.OrderNine
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open QED.ChainProof.RepsIntBB
open QED.FourLoop.DressedLoop.PolarizationValue
open QED.FourLoop.QuenchedLoop.Rows
open scoped Classical

namespace QED.Textbook

noncomputable section

variable {t G d s : ℕ} {P : Params} {D : Ct}

/-- The position of the second external photon in a word (the word length if it is absent). -/
def probePosition : Word t G → ℕ
  | [] => 0
  | a :: w => if a.port = some (.inl 1) then 0 else probePosition w + 1

private theorem marked_ofFn (L R : Step t G → Mat) (w : Word t G) :
    (List.ofFn (fun i : Fin w.length =>
      if i.val < probePosition w then L (w.get i) else R (w.get i))).prod =
      markedProduct L R w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a.port = some (.inl 1)
    · rw [probePosition, ite_eq_left h, markedProduct, ite_eq_left h]
      simp only [Nat.not_lt_zero, ↓reduceIte]
      have he : (List.ofFn fun i : Fin (a::w).length => R ((a::w).get i)) =
          (a::w).map R := by
        exact List.ofFn_getElem_eq_map _ _
      rw [he, List.map_cons, List.prod_cons]
    · rw [probePosition, markedProduct, ite_eq_right h, ite_eq_right h, List.ofFn_succ]
      simp only [List.prod_cons, Fin.val_zero, Nat.zero_lt_succ, ite_true,
        List.get_cons_zero, Fin.val_succ, Nat.succ_lt_succ_iff]
      congr 1

private theorem slot_chain {n s : ℕ} (hn : 0 < n) (M : Slot n s → Mat) :
    (∑ a : Indices n s, ∏ i, M i (a i) (a (nextSlot i))) =
      (∑ b : Fin s × Fin 2 → Idx, ∏ j, M (.inr j) (b j) (b (j.1, advance j.2))) *
        ((List.ofFn fun i : Fin n => M (.inl i)).prod).trace := by
  obtain ⟨w, hw, h⟩ : ∃ w : Word 1 0, ∃ _ : w.length = n,
      ∀ i : Fin w.length, (w.get i).offset 0 = i.val :=
    ⟨List.ofFn fun i : Fin n => ⟨none, ![(i.val : ℤ)]⟩, by simp, fun i => by simp⟩
  subst n
  let K : Step 1 0 → Mat := fun e =>
    if h : (e.offset 0).toNat < w.length then M (.inl ⟨_, h⟩) else 0
  have hK (i : Fin w.length) : M (.inl i) = K (w.get i) := by
    have he : ((w.get i).offset 0).toNat = i.val := by rw [h]; rfl
    simp only [K, he, i.isLt, ↓reduceDIte]
  rw [slot_sum w hn M K (fun j => M (.inr j)) hK (fun _ => rfl)]
  congr 2
  have he : (w.map K) = List.ofFn (fun i : Fin w.length => K (w.get i)) := by
    exact (List.ofFn_getElem_eq_map _ _).symm
  rw [he]
  simp only [hK]

/-- The factors which do not depend on the momentum circulating in the marked fermion loop:
internal photon lines, photon counterterms, and the other closed fermion loops. -/
def contourFixed (P : Params) (D : Ct) (B : Env t G d s) (r : Loops t) (u : Paint s)
    (y : Gauge G) : ℂ :=
  photonLines P D 0 B (fun a => bend 0 (realize r a)) y *
    ∑ b : Fin s × Fin 2 → Idx, ∏ j,
      (Polarization.insertion P D (u (.inr j.1)) y (bend 0 (realize r (B.second j)))
        (some (B.bubble j)) *
        prop P 0 (u (.inr j.1)) (bend 0 (realize r (B.second j))))
          (b j) (b (j.1, advance j.2))

/-- The trace integrand for a fixed choice of flavours and photon indices, including the other
lines of the graph. -/
def contourPaint (P : Params) (D : Ct) (B : Env t G d s) (w : Word t G) (z : ℝ)
    (u : Paint s) (y : Lor G) (x : Loops (t+1)) : ℂ :=
  contourFixed P D B (Fin.tail x) u y.1 *
    (markedProduct (contourLink P D (Fin.tail x) (slide (x 0) (-z)) u y.1)
      (contourLink P D (Fin.tail x) (x 0) u y.1) w).trace

/-- The sum of the fixed-index trace integrands over all flavours and internal photon indices. -/
def contourTotal (P : Params) (D : Ct) (B : Env t G d s) (w : Word t G) (z : ℝ)
    (x : Loops (t+1)) : ℂ :=
  ∑ u : Paint s, coefficient P u * ∑ y : Lor G, contourPaint P D B w z u y x

/-- The graph integrand on the fixed contour equals the trace with the real external momentum
routed along the prefix of the marked word. -/
theorem contourTotal_eq (B : Env t G d s) {w : Word t G} (hw : 0 < w.length) (z : ℝ)
    (x : Loops (t+1)) :
    onContour P D B w (before (probePosition w)) (z • dir) (fun _ => 2) x =
      contourTotal P D B w z x := by
  unfold onContour QED.FourLoop.DressedLoop.PolarizationValue.integrand contourTotal contourPaint
  refine Finset.sum_congr rfl fun u _ => congrArg (_ * ·) ?_
  let e : PinnedAt G (fun _ => 2) ≃ Lor G :=
    ⟨fun y => ⟨y.1, y.2⟩, fun y => ⟨y.1, y.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  let p (i : Slot w.length s) := bend (slotShift (before (probePosition w)) i • (z • dir))
    (Polarization.atSpin B w x i)
  let q (a : Row t) := bend 0 (atWire x a)
  let M (i : Slot w.length s) := packetAt P D 0 B w p u y.1 i
  have hc (a : Indices w.length s) : (∑ b, component P D 0 B w p q u y.1 a b) =
      photonLines P D 0 B q y.1 * ∏ i, M i (a i) (a (nextSlot i)) := by
    simp only [QED.FourLoop.DressedLoop.PolarizationValue.component, photonLines, M,
      packetAt, Matrix.mul_apply]
    rw [Fintype.prod_sum, Finset.mul_sum]
  change (∑ a, ∑ b, component P D 0 B w p q u y.1 a b) = _
  simp only [hc, ← Finset.mul_sum]
  rw [slot_chain hw, ← mul_assoc, contourFixed]
  congr 1
  rw [← marked_ofFn]
  congr 3
  funext i
  by_cases h : i.val < probePosition w
  · have hp : p (.inl i) = bend 0 (slide (x 0 + atWire x (w.get i).offset) (-z)) := by
      change bend (before (probePosition w) i • (z • dir)) _ = _
      rw [before, ite_eq_left h, neg_one_zsmul, bend_slide]
      have h0 : cv (0 : Vec) = 0 := by funext i; simp [cv]
      simp [bend, Plane.point, h0, Polarization.atSpin]
    rw [ite_eq_left h]
    dsimp only [M, packetAt, contourLink]
    rw [hp, slide_shift]
    rfl
  · simp [h, M, packetAt, p, slotShift, before, Polarization.atSpin, contourLink, rule]
    rfl

end

end QED.Textbook

end
