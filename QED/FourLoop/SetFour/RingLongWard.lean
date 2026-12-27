/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingLongTrace
public import QED.FourLoop.SetFour.LinkSplit
public import QED.GradedProof.VP2VPin
import QED.ChainProof.SetDWardLine

/-!
# The longitudinal photon on the three places of the closed loop

`onPhoton_long`: the light-by-light diagram `i` with a photon function proportional to `k_a k_b` on
the photon `j` is a scalar factor times a flavour sum of traces with the slash of the momentum of
this photon at its vertex.

The Ward identity of one electron line, `S(x - k) k̸ S(x) = S(x - k) - S(x) + i ε (..)`, turns the
trace into a difference of two triangles and a remainder with the explicit factor `ε`. For a fixed
order `a, b` of the two other photons there are three places for the photon `j`: `ward_last`,
`ward_middle`, `ward_first`. The four triangles are `triangle 0, .., triangle 3`; in the sum of the
three places only the first and the last remain.
-/

@[expose] public section

open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Ends light)
open QED.OrderNine QED.TwoLoop
open Complex QED.Dirac
open QED.OneLoop (electronPropagator)
open QED.GradedProof.VP2 (tr3 IsOddG isOddG_gamma)
open QED.TwoLoop.Bridge (propDenom gamma5)
open QED.WickModel (Params)

namespace QED.FourLoop.Ring

/-! ### The Ward identity in a trace -/

section Trace

variable (M : ℝ) {ε : ℝ} (A U V : Matrix (Fin 4) (Fin 4) ℂ) (y z x k : Momentum)

/-- The propagator with a slash, on the way down: `S(x - k) k̸ S(x)`. -/
theorem ward_line (hε : 0 < ε) :
    electronPropagator M ε (x - k) * slash k * electronPropagator M ε x =
      electronPropagator M ε (x - k) - electronPropagator M ε x +
        ((ε : ℂ) * I * (propDenom M ε (x - k) * propDenom M ε x)⁻¹) • slash k := by
  have h := QED.ChainProof.SetDNest.electronPropagator_ward M ε hε (-k) x
  have hs : slash (-k) = -slash k := by
    simp [slash, Minkowski.lower, Finset.sum_neg_distrib]
  rw [hs, neg_add_eq_sub] at h
  have h' := congrArg Neg.neg h
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, smul_neg] at h'
  rw [h']
  change _ = _ + ((ε : ℂ) * I * (propDenom M ε (x - k) * propDenom M ε x)⁻¹) • slash k
  change -(_ - _ + -(((ε : ℂ) * I * (propDenom M ε (x - k) * propDenom M ε x)⁻¹) • slash k)) = _
  abel

/-- The three propagators of a triangle. -/
noncomputable def triLine (M ε : ℝ) (y : Fin 3 → Momentum) (i : Fin 3) :
    Matrix (Fin 4) (Fin 4) ℂ := electronPropagator M ε (y i)

/-- The photon at the last vertex. -/
theorem ward_last (hε : 0 < ε) :
    loopWord ![A, U, V, slash k] (fun e => electronPropagator M ε (![y, z, x - k, x] e)) =
      tr3 ![A, U, V] (triLine M ε ![y, z, x - k]) - tr3 ![A, U, V] (triLine M ε ![y, z, x]) +
        (ε : ℂ) * I * ((propDenom M ε (x - k) * propDenom M ε x)⁻¹ *
          (A * electronPropagator M ε y * U * electronPropagator M ε z * V * slash k).trace) := by
  have h : loopWord ![A, U, V, slash k] (fun e => electronPropagator M ε (![y, z, x - k, x] e)) =
      (A * electronPropagator M ε y * U * electronPropagator M ε z * V *
        (electronPropagator M ε (x - k) * slash k * electronPropagator M ε x)).trace := by
    simp [loopWord, Matrix.mul_assoc]
  rw [h, ward_line M x k hε]
  simp only [tr3, triLine, Matrix.cons_val, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The photon at the middle vertex. -/
theorem ward_middle (hε : 0 < ε) :
    loopWord ![A, U, slash k, V] (fun e => electronPropagator M ε (![y, z - k, z, x] e)) =
      tr3 ![A, U, V] (triLine M ε ![y, z - k, x]) - tr3 ![A, U, V] (triLine M ε ![y, z, x]) +
        (ε : ℂ) * I * ((propDenom M ε (z - k) * propDenom M ε z)⁻¹ *
          (A * electronPropagator M ε y * U * slash k * V * electronPropagator M ε x).trace) := by
  have h : loopWord ![A, U, slash k, V] (fun e => electronPropagator M ε (![y, z - k, z, x] e)) =
      (A * electronPropagator M ε y * U *
        (electronPropagator M ε (z - k) * slash k * electronPropagator M ε z) *
          (V * electronPropagator M ε x)).trace := by
    simp [loopWord, Matrix.mul_assoc]
  rw [h, ward_line M z k hε]
  simp only [tr3, triLine, Matrix.cons_val, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  ring

/-- The photon at the first vertex. -/
theorem ward_first (hε : 0 < ε) :
    loopWord ![A, slash k, U, V] (fun e => electronPropagator M ε (![y - k, y, z, x] e)) =
      tr3 ![A, U, V] (triLine M ε ![y - k, z, x]) - tr3 ![A, U, V] (triLine M ε ![y, z, x]) +
        (ε : ℂ) * I * ((propDenom M ε (y - k) * propDenom M ε y)⁻¹ *
          (A * slash k * U * electronPropagator M ε z * V * electronPropagator M ε x).trace) := by
  have h : loopWord ![A, slash k, U, V] (fun e => electronPropagator M ε (![y - k, y, z, x] e)) =
      (A * (electronPropagator M ε (y - k) * slash k * electronPropagator M ε y) *
        (U * electronPropagator M ε z * V * electronPropagator M ε x)).trace := by
    simp [loopWord, Matrix.mul_assoc]
  rw [h, ward_line M y k hε]
  simp only [tr3, triLine, Matrix.cons_val, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  ring

end Trace

/-! ### The vertices -/

/-- The vertex matrix of a photon in the Feynman gauge. -/
noncomputable def upGamma (a : Id) : Matrix (Fin 4) (Fin 4) ℂ :=
  feedMatrix (fun a b => (Minkowski.metric a b : ℂ)) a

theorem isOddG_upGamma (a : Id) : IsOddG (upGamma a) := by
  have h (b : Id) : gamma5 * gamma b * gamma5 = -gamma b := isOddG_gamma b
  unfold IsOddG upGamma feedMatrix
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h, smul_neg,
    Finset.sum_neg_distrib]

variable (P : Params) (D : Ct) (k : Momentum) (a : Id)

/-- The scalar factor of the longitudinal photon: all of it, except one slash. -/
noncomputable def longScalar : ℂ :=
  I * Link.photC P P.ε (Minkowski.dot k k) ^ 2 * Link.transC P D P.ε (Minkowski.dot k k) *
    (Minkowski.lower k a : ℂ)

theorem feed_light :
    feedMatrix (light P k) a = ((1 / I) * Link.photC P P.ε (Minkowski.dot k k)) • upGamma a := by
  simp only [feedMatrix, upGamma, Link.light_eq, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun b _ => congrArg (· • _) (by ring)

theorem feed_long : feedMatrix (Link.longPhoton P D k) a = longScalar P D k a • slash k := by
  simp only [feedMatrix, Link.longPhoton, longScalar, slash, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun b _ => congrArg (· • _) (by ring)

/-! ### The scalar factor and the four triangles -/

section Diagram

variable (j : Fin 3) (p' p : Momentum) (t : Ends) (ℓ : Fin 3 → Momentum) (u : Fin 3 → Id)

/-- Everything except the closed loop: the open line, the photons, and the constants. The indices
`u` belong to the open line. -/
noncomputable def outer : ℂ :=
  Mixed.norm 3 * openWord P.e t u (openLine P p' p ℓ) * -(P.e : ℂ) ^ 4 *
    ∏ e, if e = j then longScalar P D (photonMomentum p' p ℓ e) (u e) else
      (1 / I) * Link.photC P P.ε
        (Minkowski.dot (photonMomentum p' p ℓ e) (photonMomentum p' p ℓ e))

/-- The vertex matrix of the photon `e` on the closed loop. -/
noncomputable def vertex (e : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  if e = j then slash (photonMomentum p' p ℓ e) else upGamma (u e)

theorem loopWord_smul (A X Y Z : Matrix (Fin 4) (Fin 4) ℂ) (x y z : ℂ)
    (B : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    loopWord ![A, x • X, y • Y, z • Z] B = x * y * z * loopWord ![A, X, Y, Z] B := by
  simp only [loopWord, Matrix.cons_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- **The diagram with a longitudinal photon.** -/
theorem onPhoton_long (i : Fin 6) :
    onPhoton P D i j (Link.longPhoton P D) p' p t ℓ = ∑ u : Fin 3 → Id, outer P D j p' p t ℓ u *
      ∑ f : Fields, ((flavors P).coeff f : ℂ) * loopWord
        ![gamma t.2.2, vertex j p' p ℓ u (source i 0), vertex j p' p ℓ u (source i 1),
          vertex j p' p ℓ u (source i 2)] (ringLine P i p' p ℓ ((flavors P).mass f)) := by
  unfold onPhoton
  rw [photonGraph_eq_trace]
  refine Finset.sum_congr rfl fun u _ => ?_
  set K := photonMomentum p' p ℓ
  let g : Fin 3 → ℂ := fun e => if e = j then longScalar P D (K e) (u e) else
    (1 / I) * Link.photC P P.ε (Minkowski.dot (K e) (K e))
  have hv (e : Fin 3) : feedMatrix (Function.update (fun _ => light P) j (Link.longPhoton P D) e
      (K e)) (u e) = g e • vertex j p' p ℓ u e := by
    by_cases h : e = j
    · subst h
      simp only [Function.update_self, g, vertex, ↓reduceIte]
      exact feed_long P D _ _
    · simp only [Function.update_of_ne h, g, vertex, h, ↓reduceIte]
      exact feed_light P _ _
  have hg : g (source i 0) * g (source i 1) * g (source i 2) = ∏ e, g e := by
    rw [← (order i).prod_comp, Fin.prod_univ_three]
    rfl
  simp only [hv, loopWord_smul, hg]
  rw [outer, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

/-- The momenta of the four triangles, with the order `a`, `b` of the two other photons. -/
noncomputable def triCorner (a b j : Fin 3) (n : Fin 4) : Fin 3 → Momentum :=
  let K := photonMomentum p' p ℓ
  let x := ℓ 2
  let q := p' - p
  ![![x - q, x - K j - K b, x - K j], ![x - q, x - K j - K b, x], ![x - q, x - K b, x],
    ![x - K b - K a, x - K b, x]] n

/-- The triangle `n`, summed over the flavours, with the factor `outer`. -/
noncomputable def triangle (a b j : Fin 3) (n : Fin 4) : ℂ :=
  outer P D j p' p t ℓ u * ∑ f : Fields, ((flavors P).coeff f : ℂ) *
    tr3 ![gamma t.2.2, upGamma (u a), upGamma (u b)]
      (triLine ((flavors P).mass f) P.ε (triCorner p' p ℓ a b j n))

/-- The remainder of the place `n` of the photon `j` for the mass `M`, without `i ε`. -/
noncomputable def leftover (a b j : Fin 3) (M ε : ℝ) (n : Fin 3) : ℂ :=
  let K := photonMomentum p' p ℓ
  let x := ℓ 2
  let q := p' - p
  let A := gamma t.2.2
  let S := electronPropagator M ε
  ![(propDenom M ε (x - K j) * propDenom M ε x)⁻¹ *
      (A * S (x - q) * upGamma (u a) * S (x - K j - K b) * upGamma (u b) * slash (K j)).trace,
    (propDenom M ε (x - K b - K j) * propDenom M ε (x - K b))⁻¹ *
      (A * S (x - q) * upGamma (u a) * slash (K j) * upGamma (u b) * S x).trace,
    (propDenom M ε (x - q) * propDenom M ε (x - K b - K a))⁻¹ *
      (A * slash (K j) * upGamma (u a) * S (x - K b) * upGamma (u b) * S x).trace] n

/-- The remainder of the place `n`, summed over the flavours, with the factor `outer`. -/
noncomputable def remainder (a b j : Fin 3) (n : Fin 3) : ℂ :=
  outer P D j p' p t ℓ u * ∑ f : Fields, ((flavors P).coeff f : ℂ) *
    leftover p' p t ℓ u a b j ((flavors P).mass f) P.ε n

/-- The three photons are different. -/
abbrev Distinct (a b j : Fin 3) : Prop := a ≠ b ∧ a ≠ j ∧ b ≠ j

theorem photon_sum : ∀ a b j, Distinct a b j →
    photonMomentum p' p ℓ b + photonMomentum p' p ℓ a + photonMomentum p' p ℓ j = p' - p := by
  have h : ∑ e, photonMomentum p' p ℓ e = p' - p := by
    simp only [Fin.sum_univ_three, photonMomentum, Matrix.cons_val]
    abel
  intro a b j hd
  rw [← h, Fin.sum_univ_three]
  revert hd
  fin_cases a <;> fin_cases b <;> fin_cases j <;> intro hd <;>
    first
    | exact absurd hd (by decide)
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; done)
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; abel)

variable {P} in
/-- **The three places of the longitudinal photon**, for a fixed order of the two others. -/
theorem onPhoton_ward (hε : 0 < P.ε) {a b j : Fin 3} (hd : Distinct a b j) (n : Fin 3) {i : Fin 6}
    (hi : source i = (![![a, b, j], ![a, j, b], ![j, a, b]] : Fin 3 → Fin 3 → Fin 3) n) :
    onPhoton P D i j (Link.longPhoton P D) p' p t ℓ = ∑ u : Fin 3 → Id,
      (triangle P D p' p t ℓ u a b j n.castSucc - triangle P D p' p t ℓ u a b j n.succ +
        P.ε * I * remainder P D p' p t ℓ u a b j n) := by
  rw [onPhoton_long]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hj : vertex j p' p ℓ u j = slash (photonMomentum p' p ℓ j) := by simp [vertex]
  have ha : vertex j p' p ℓ u a = upGamma (u a) := by simp [vertex, hd.2.1]
  have hb : vertex j p' p ℓ u b = upGamma (u b) := by simp [vertex, hd.2.2]
  have hq : ℓ 2 - (p' - p) =
      ℓ 2 - photonMomentum p' p ℓ b - photonMomentum p' p ℓ a - photonMomentum p' p ℓ j := by
    rw [← photon_sum p' p ℓ a b j hd]
    abel
  unfold triangle remainder
  rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm, ← mul_add]
  refine congrArg _ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun f _ => ?_)
  rw [← mul_sub, mul_left_comm, ← mul_add]
  refine congrArg _ ?_
  set K := photonMomentum p' p ℓ with hK
  set M := (flavors P).mass f
  have h1 : triCorner p' p ℓ a b j 1 = ![ℓ 2 - (p' - p), ℓ 2 - K b - K j, ℓ 2] := by
    rw [sub_right_comm]
    rfl
  fin_cases n
  · have hl : ringLine P i p' p ℓ M = fun e =>
        electronPropagator M P.ε (![ℓ 2 - (p' - p), ℓ 2 - K j - K b, ℓ 2 - K j, ℓ 2] e) := by
      unfold ringLine ringMomentum
      rw [hi]
      rfl
    rw [hl, hi]
    refine Eq.trans ?_ (ward_last M (gamma t.2.2) (upGamma (u a)) (upGamma (u b))
      (ℓ 2 - (p' - p)) (ℓ 2 - K j - K b) (ℓ 2) (K j) hε)
    rw [← hj, ← ha, ← hb]
    rfl
  · have hl : ringLine P i p' p ℓ M = fun e =>
        electronPropagator M P.ε (![ℓ 2 - (p' - p), ℓ 2 - K b - K j, ℓ 2 - K b, ℓ 2] e) := by
      unfold ringLine ringMomentum
      rw [hi]
      rfl
    have h := ward_middle M (gamma t.2.2) (upGamma (u a)) (upGamma (u b))
      (ℓ 2 - (p' - p)) (ℓ 2 - K b) (ℓ 2) (K j) hε
    rw [← h1] at h
    rw [hl, hi]
    refine Eq.trans ?_ h
    rw [← hj, ← ha, ← hb]
    rfl
  · have hl : ringLine P i p' p ℓ M = fun e => electronPropagator M P.ε
        (![ℓ 2 - K b - K a - K j, ℓ 2 - K b - K a, ℓ 2 - K b, ℓ 2] e) := by
      unfold ringLine ringMomentum
      rw [hi, ← hq]
      rfl
    have h := ward_first M (gamma t.2.2) (upGamma (u a)) (upGamma (u b))
      (ℓ 2 - K b - K a) (ℓ 2 - K b) (ℓ 2) (K j) hε
    rw [hl, hi]
    rw [← hq] at h ⊢
    refine Eq.trans ?_ h
    rw [← hj, ← ha, ← hb]
    rfl

end Diagram

end QED.FourLoop.Ring

end
