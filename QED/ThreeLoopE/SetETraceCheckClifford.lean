/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckWord
public import QED.Algebra.IBPCertSectorSound
import Mathlib.Tactic.LinearCombination

/-!
# Soundness of the Clifford arithmetic

With ring operations, `Kin.trace` is the trace of the combination of words, if the table of
scalar products is the one of the four basic vectors (`Kin.trace_eq`).
-/

public section

namespace QED.ThreeLoopE.SetETrace.Check

open QED.Dirac QED.Algebra.DiracTrace QED.Algebra.IBPCert.Sector

/-- The operations of a commutative ring. -/
@[expose] def ringOps (R : Type) [CommRing R] : Ops R :=
  ⟨fun a b => a + b, fun a => -a, fun a b => a * b, fun c => (c : R)⟩

/-- The matrix of an element whose first vector has number `n`. -/
@[expose] noncomputable def St.den (V : ℕ → Fin 4 → ℂ) :
    St ℂ → ℕ → Matrix (Fin 4) (Fin 4) ℂ
  | .z, _ => 0
  | .lf a, _ => a • 1
  | .nd A B, n => A.den V (n + 1) + slashV (V n) * B.den V (n + 1)

variable (V : ℕ → Fin 4 → ℂ)

theorem St.den_ndS (A B : St ℂ) (n : ℕ) : (ndS A B).den V n = (St.nd A B).den V n := by
  cases A <;> cases B <;> simp [ndS, St.den]

theorem St.den_addS (x y : St ℂ) (n : ℕ) :
    (addS (ringOps ℂ) x y).den V n = x.den V n + y.den V n := by
  induction x generalizing y n with
  | z => simp [addS, St.den]
  | lf a =>
    induction y generalizing n with
    | z => simp [addS, St.den]
    | lf b => simp [addS, St.den, ringOps, add_smul]
    | nd A B ihA _ =>
      change (St.nd (addS (ringOps ℂ) (.lf a) A) B).den V n = _
      simp only [St.den, ihA, add_assoc]
  | nd A B ihA ihB =>
    cases y with
    | z => simp [addS, St.den]
    | lf b =>
      change (St.nd (addS (ringOps ℂ) A (.lf b)) B).den V n = _
      simp only [St.den, ihA]
      abel
    | nd C D =>
      change (St.nd (addS (ringOps ℂ) A C) (addS (ringOps ℂ) B D)).den V n = _
      simp only [St.den, ihA, ihB, Matrix.mul_add]
      abel

theorem St.den_mapS (f : ℂ → ℂ) (c : ℂ) (hf : ∀ a, f a = c * a) (x : St ℂ) (n : ℕ) :
    (mapS f x).den V n = c • x.den V n := by
  induction x generalizing n with
  | z => simp [mapS, St.den]
  | lf a => simp [mapS, St.den, hf, mul_smul]
  | nd A B ihA ihB =>
    change (St.nd (mapS f A) (mapS f B)).den V n = _
    simp only [St.den, ihA, ihB, Matrix.mul_smul, smul_add]

theorem St.den_neg (x : St ℂ) (n : ℕ) :
    (mapS (ringOps ℂ).neg x).den V n = -x.den V n := by
  rw [St.den_mapS V _ (-1) (fun a => by simp [ringOps]), neg_one_smul]

theorem St.den_sclS (c : ℤ) (x : St ℂ) (n : ℕ) :
    (sclS (ringOps ℂ) c x).den V n = (c : ℂ) • x.den V n := by
  unfold sclS
  cases h : izero c
  · cases h1 : izero (Int.sub c 1)
    · cases h2 : izero (Int.add c 1)
      · exact St.den_mapS V _ c (fun a => rfl) x n
      · have := eq_zero_of_izero h2
        obtain rfl : c = -1 := by change c + 1 = 0 at this; omega
        simp [St.den_neg]
    · have := eq_zero_of_izero h1
      obtain rfl : c = 1 := by change c - 1 = 0 at this; omega
      simp
  · obtain rfl := eq_zero_of_izero h
    simp [St.den]

/-- The vector `Σ cᵢ V (n + i)`. -/
@[expose] noncomputable def vecC (V : ℕ → Fin 4 → ℂ) : ℕ → List ℤ → Fin 4 → ℂ
  | _, [] => 0
  | n, c :: cs => (c : ℂ) • V n + vecC V (n + 1) cs

/-- The second entries of a table row are the ones required by `mulV`. -/
@[expose] def RowOk (V : ℕ → Fin 4 → ℂ) : ℕ → List (ℤ × ℂ) → Prop
  | _, [] => True
  | n, e :: cs => e.2 = e.1 * dotV (V n) (V n) + 2 * dotV (V n) (vecC V (n + 1) (cs.map (·.1))) ∧
      RowOk V (n + 1) cs

theorem slashV_add (a b : Fin 4 → ℂ) : slashV (a + b) = slashV a + slashV b := by
  simp only [slashV, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]

theorem slashV_smul (c : ℂ) (a : Fin 4 → ℂ) : slashV (c • a) = c • slashV a := by
  simp only [slashV, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun ν _ => by ring

theorem slashV_zero : slashV 0 = 0 := by simp [slashV]

theorem dotV_comm (a b : Fin 4 → ℂ) : dotV a b = dotV b a := by
  simp only [dotV, Fin.sum_univ_four, Minkowski.metric]
  simp
  ring

theorem slashV_sq (a : Fin 4 → ℂ) : slashV a * slashV a = -(dotV a a) • 1 := by
  have h := slashV_mul_slashV_add a a
  have h2 := congrArg (fun M => (1 / 2 : ℂ) • M) h
  simp only [← two_smul ℂ (slashV a * slashV a), smul_smul] at h2
  norm_num at h2
  rw [h2]; simp

theorem St.den_mulV : ∀ (cs : List (ℤ × ℂ)) (n : ℕ), RowOk V n cs → ∀ x : St ℂ,
    (mulV (ringOps ℂ) cs x).den V n = slashV (vecC V n (cs.map (·.1))) * x.den V n
  | [], n, _, x => by
    change (St.z : St ℂ).den V n = _
    simp [St.den, vecC, slashV_zero]
  | (c, g) :: cs, n, h, x => by
    have ih := St.den_mulV cs (n + 1) h.2
    set w := vecC V (n + 1) (cs.map (·.1)) with hw
    have hg : g = c * dotV (V n) (V n) + 2 * dotV (V n) w := h.1
    have hv : slashV (vecC V n (((c, g) :: cs).map (·.1))) =
        (c : ℂ) • slashV (V n) + slashV w := by
      simp only [List.map_cons, vecC, slashV_add, slashV_smul, ← hw]
    rw [hv]
    cases x with
    | z => change (St.z : St ℂ).den V n = _; simp [St.den]
    | lf a =>
      change (ndS (mulV (ringOps ℂ) cs (.lf a)) (sclS (ringOps ℂ) c (.lf a))).den V n = _
      rw [St.den_ndS]
      simp only [St.den, ih, St.den_sclS, Matrix.mul_smul, Matrix.mul_one, smul_add]
      rw [smul_comm]
      abel
    | nd A B =>
      change (ndS (addS (ringOps ℂ) (mulV (ringOps ℂ) cs A)
          (mapS (fun b => (ringOps ℂ).neg ((ringOps ℂ).mul g b)) B))
        (addS (ringOps ℂ) (sclS (ringOps ℂ) c A)
          (mapS (ringOps ℂ).neg (mulV (ringOps ℂ) cs B)))).den V n = _
      rw [St.den_ndS]
      simp only [St.den, St.den_addS, ih, St.den_sclS, St.den_neg]
      rw [St.den_mapS V _ (-g) (fun a => by simp [ringOps])]
      have e1 : slashV w * slashV (V n) =
          -(slashV (V n) * slashV w) - (2 * dotV (V n) w) • 1 := by
        rw [eq_sub_iff_add_eq.2 (slashV_mul_slashV_add w (V n)), dotV_comm w]
        module
      have e2 : ((c : ℂ) • slashV (V n) + slashV w) * (slashV (V n) * B.den V (n + 1)) =
          (-g) • B.den V (n + 1) - slashV (V n) * (slashV w * B.den V (n + 1)) := by
        rw [← Matrix.mul_assoc, Matrix.add_mul, e1, Matrix.smul_mul, slashV_sq, hg]
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul,
          Matrix.one_mul, Matrix.mul_assoc]
        module
      rw [Matrix.mul_add ((c : ℂ) • slashV (V n) + slashV w), e2]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg]
      abel

/-- The table of the ten momenta is correct. -/
@[expose] def TabOk (v V : ℕ → Fin 4 → ℂ) (tab : List (List (ℤ × ℂ))) : Prop :=
  ∀ l < 10, RowOk V 0 (rGetL tab l) ∧ vecC V 0 ((rGetL tab l).map (·.1)) = v l

theorem St.den_evT {v : ℕ → Fin 4 → ℂ} {tab : List (List (ℤ × ℂ))} (h : TabOk v V tab)
    (σ : ℕ → Fin 4) (t : Trie) (ht : t.closed = true) :
    (evT (ringOps ℂ) tab t).den V 0 = t.den (matL v σ) := by
  induction t with
  | nil => rfl
  | cst c r ih =>
    change (addS (ringOps ℂ) (.lf (c : ℂ)) (evT (ringOps ℂ) tab r)).den V 0 = _
    rw [St.den_addS, ih ht]; rfl
  | br l ch s ihc ihs =>
    change (Nat.blt l 20 && (ch.closed && s.closed)) = true at ht
    simp only [Bool.and_eq_true] at ht
    change (addS (ringOps ℂ) (act (ringOps ℂ) tab l (evT (ringOps ℂ) tab ch))
      (evT (ringOps ℂ) tab s)).den V 0 = _
    rw [St.den_addS, ihs ht.2.2]
    have hl := blt_iff.1 ht.1
    change _ = matL v σ l * ch.den (matL v σ) + _
    congr 1
    rw [← ihc ht.2.1]
    unfold act
    cases h1 : Nat.blt l 10
    · have h1' : ¬ l < 10 := fun h => by simp [blt_iff.2 h] at h1
      obtain ⟨h2, h3⟩ := h (l - 10) (by omega)
      rw [Bool.cond_false, St.den_addS, St.den_neg,
        show Nat.sub l 10 = l - 10 from rfl, St.den_mulV V _ _ h2, h3]
      simp only [matL, h1', hl, ite_true, ite_false, Matrix.sub_mul, Matrix.one_mul]
      abel
    · have h1' := blt_iff.1 h1
      obtain ⟨h2, h3⟩ := h l h1'
      rw [Bool.cond_true, St.den_mulV V _ _ h2, h3]
      simp only [matL, h1', ite_true]

/-! ### Traces of the basis elements -/

/-- The ordered product of the vectors in a reversed list. -/
@[expose] noncomputable def basisP (l : List ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  slashProd (l.reverse.map V)

theorem trace_odd (l : List (Fin 4 → ℂ)) (h : Odd l.length) : (slashProd l).trace = 0 := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp at h
    | cons a l =>
      rw [trace_slashProd_cons, neg_eq_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk := k.isLt
      have hlen : (l.eraseIdx k).length = l.length - 1 := List.length_eraseIdx_of_lt hk
      simp only [List.length_cons] at h hn
      have ho : Odd (l.eraseIdx k).length := by
        rw [hlen]; obtain ⟨r, hr⟩ := h; exact ⟨r - 1, by omega⟩
      rw [ih _ (by omega) _ ho rfl, mul_zero]

theorem trace_two (a b : Fin 4 → ℂ) : (slashProd [a, b]).trace = -4 * dotV a b := by
  rw [trace_slashProd_cons]
  simp [slashProd]
  ring

theorem trace_four (a b c d : Fin 4 → ℂ) : (slashProd [a, b, c, d]).trace =
    4 * (dotV a b * dotV c d - dotV a c * dotV b d + dotV a d * dotV b c) := by
  rw [trace_slashProd_cons]
  simp only [List.length_cons, List.length_nil, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [trace_two]
  ring

theorem tw_eq (hV : ∀ n, 4 ≤ n → V n = 0) (g : ℕ → ℕ → ℂ)
    (hg : ∀ a b, a < b → g a b = 2 * dotV (V a) (V b)) (l : List ℕ) (hl : l.Pairwise (· > ·)) :
    tw (ringOps ℂ) g l = (basisP V l).trace := by
  unfold basisP
  match l, hl with
  | [], _ => simp [tw, ringOps, slashProd, Matrix.trace_one]
  | [a], _ => rw [trace_odd _ (by simp)]; simp [tw, ringOps]
  | [b, a], h =>
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at h
    change ((-2 : ℤ) : ℂ) * g a b = (slashProd [V a, V b]).trace
    rw [trace_two, hg a b h.1]; push_cast; ring
  | [c, b, a], _ => rw [trace_odd _ (by simp; decide)]; simp [tw, ringOps]
  | [d, c, b, a], h =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    change g a b * g c d + -(g a c * g b d) + g a d * g b c =
      (slashProd [V a, V b, V c, V d]).trace
    rw [trace_four, hg a b (by omega), hg c d (by omega), hg a c (by omega), hg b d (by omega),
      hg a d (by omega), hg b c (by omega)]
    ring
  | e :: d :: c :: b :: a :: l, h =>
    have he : 4 ≤ e := by
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h
      omega
    simp [tw, ringOps, slashProd_append, slashProd, hV e he, slashV_zero]

theorem trS_eq (hV : ∀ n, 4 ≤ n → V n = 0) (g : ℕ → ℕ → ℂ)
    (hg : ∀ a b, a < b → g a b = 2 * dotV (V a) (V b)) (x : St ℂ) (n : ℕ) (l : List ℕ)
    (hl : l.Pairwise (· > ·)) (hn : ∀ a ∈ l, a < n) :
    trS (ringOps ℂ) (tw (ringOps ℂ) g) x n l = (basisP V l * x.den V n).trace := by
  induction x generalizing n l with
  | z => simp [trS, St.den, ringOps]
  | lf a =>
    change a * tw (ringOps ℂ) g l = _
    rw [tw_eq V hV g hg l hl]
    simp [St.den]
  | nd A B ihA ihB =>
    change trS (ringOps ℂ) (tw (ringOps ℂ) g) A (n + 1) l +
      trS (ringOps ℂ) (tw (ringOps ℂ) g) B (n + 1) (n :: l) = _
    rw [ihA (n + 1) l hl fun a ha => (hn a ha).trans (Nat.lt_succ_self n),
      ihB (n + 1) (n :: l) (List.pairwise_cons.2 ⟨fun a ha => hn a ha, hl⟩)
        fun a ha => by
          rcases List.mem_cons.1 ha with rfl | ha
          · exact Nat.lt_succ_self _
          · exact (hn a ha).trans (Nat.lt_succ_self n)]
    simp [St.den, basisP, slashProd_append, slashProd, Matrix.mul_add, Matrix.mul_assoc]

/-- With ring operations, the trace functional gives the trace of the combination of words. -/
theorem Kin.trace_eq (K : Kin) (X : List ℂ) {v : ℕ → Fin 4 → ℂ} (hV : ∀ n, 4 ≤ n → V n = 0)
    (hg : ∀ a b, a < b → K.g (ringOps ℂ) X a b = 2 * dotV (V a) (V b))
    (ht : TabOk v V (K.tab (ringOps ℂ) X)) (σ : ℕ → Fin 4) (t : Trie) (hc : t.closed = true) :
    K.trace (ringOps ℂ) X t = (t.den (matL v σ)).trace := by
  unfold Kin.trace
  rw [trS_eq V hV _ hg _ 0 [] List.Pairwise.nil (by simp), St.den_evT V ht σ t hc]
  simp [basisP, slashProd]

end QED.ThreeLoopE.SetETrace.Check
