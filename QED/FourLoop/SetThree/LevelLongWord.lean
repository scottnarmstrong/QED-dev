/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardShell
public import QED.FourLoop.SetThree.ShareHalves
public import QED.FourLoop.SetThree.RotateRowsLimit

/-!
# The open lines of order `e⁴` and `e⁵` with one longitudinal photon

The integrand of a graph of `graphSelf` or `graphTwo` with the longitudinal function on one photon
and the regulated photon on the other is a product of propagators, of the slashed momentum of the
longitudinal photon at its two ends, and of the matrices of the other vertices.

* `ker_two`, `ker_one`: the integrand with a longitudinal photon, for a graph with two photons and
  with one photon, from the contraction of the word.
* `ker_plain`: the integrand of a graph with one regulated photon.
* `line_word`: the tactic that writes the word of an explicit graph as a product.
-/

@[expose] public section

open Complex Matrix MeasureTheory
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.ChainProof.SetECtLine (lineProd)
open QED.FourLoop.Rows QED.FourLoop.Link

namespace QED.FourLoop.SetThree.Ward

/-- The contraction of two vertices of a line with the momentum of a photon. -/
theorem slash_pair (k : Fin 4 → ℂ) (L M R : Mat) :
    ∑ a : Duo, (lowerC k a.1 * lowerC k a.2) • (L * (gamma a.2 * (M * (gamma a.1 * R)))) =
      L * (slashC k * (M * (slashC k * R))) := by
  have h (N : Mat) : ∑ μ, lowerC k μ • (gamma μ * N) = slashC k * N := by
    change _ = (∑ μ, lowerC k μ • gamma μ) * N
    simp only [Finset.sum_mul, smul_mul_assoc]
  rw [Fintype.sum_prod_type, ← h (M * (slashC k * R)), ← h R, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_smul_comm, smul_smul, mul_comm (lowerC k b)]

/-- The pair with `a` at the place `k` and `i` at the other place. -/
def at2 {α : Type*} (k : Fin 2) (a i : α) : Fin 2 → α := fun j => if j = k then a else i

theorem sum_at2 {M : Type*} [AddCommMonoid M] (k : Fin 2) (f : (Fin 2 → Duo) → M) :
    ∑ d, f d = ∑ i, ∑ a, f (at2 k a i) := by
  have h : ∑ d, f d = ∑ a, ∑ b, f ![a, b] := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (finTwoArrowEquiv Duo) _ _ fun d => congrArg f
      (funext fun j => by fin_cases j <;> rfl)
  have h0 (a b : Duo) : ![a, b] = at2 0 a b := funext fun j => by fin_cases j <;> rfl
  have h1 (a b : Duo) : ![a, b] = at2 1 b a := funext fun j => by fin_cases j <;> rfl
  fin_cases k
  · simp only [h, h0]
    exact Finset.sum_comm
  · simp only [h, h1]
    rfl

theorem sum_const {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Duo) → M) :
    ∑ d, f d = ∑ i, f fun _ => i :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) Duo) _ _ fun d => congrArg f
    (funext fun k => congrArg d (Fin.fin_one_eq_zero k))

section Kernels

variable {m : ℕ} {P : Params} {E : Ct} {g φ : ℝ → ℂ → ℂ} {p' p : Fin 4 → ℝ} {μ : Id}

/-- The sum over the indices of a photon that is contracted with its momentum. -/
theorem slash_word {W : Duo → Mat} {k : Fin 4 → ℂ} {c : ℂ} (L M R : Mat)
    (h : ∀ a, W a = c • (L * (gamma a.2 * (M * (gamma a.1 * R))))) :
    ∑ a, (lowerC k a.1 * lowerC k a.2) • W a = c • (L * (slashC k * (M * (slashC k * R)))) := by
  rw [← slash_pair k L M R, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [h, smul_comm]

/-- **Two photons**, the photon `k` longitudinal with the function `g`, the other with the metric
function `φ`. -/
theorem ker_two (s : Fin (m + 1) → Rows.Step 2) (k : Fin 2) {w : Fin 2 → Fin 4 → ℂ} {c : ℂ}
    (L M R : Duo → Mat) (h : ∀ i a, (⟨m, 2, s⟩ : LineGraph).wordC P E 0 p' p w μ (at2 k a i) =
      c • (L i * (gamma a.2 * (M i * (gamma a.1 * R i))))) :
    (⟨m, 2, s⟩ : LineGraph).ker P E
        (Function.update (fun _ => .scalar φ) k ⟨fun _ _ => 0, g⟩) 0 w p' p μ =
      (Mixed.norm 2 * g 0 (dotC (w k) (w k)) * φ 0 (dotC (w (1 - k)) (w (1 - k))) * c) •
        ∑ i, (Minkowski.metric i.1 i.2 : ℂ) •
          (L i * (slashC (w k) * (M i * (slashC (w k) * R i)))) := by
  have h1 (i a : Duo) : ∏ j : Fin 2, (Function.update (fun _ => PhotonFun.scalar φ) k
      ⟨fun _ _ => 0, g⟩ j).tensor 0 (w j) (at2 k a i j).1 (at2 k a i j).2 =
      (g 0 (dotC (w k) (w k)) * φ 0 (dotC (w (1 - k)) (w (1 - k))) *
        (Minkowski.metric i.1 i.2 : ℂ)) * (lowerC (w k) a.1 * lowerC (w k) a.2) := by
    rw [Fin.prod_univ_two]
    fin_cases k <;> simp [at2, PhotonFun.tensor, PhotonFun.scalar] <;> ring
  refine (congrArg (Mixed.norm 2 • ·) (sum_at2 k _)).trans ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := congrArg (((Mixed.norm 2 : ℂ) * (g 0 (dotC (w k) (w k)) *
    φ 0 (dotC (w (1 - k)) (w (1 - k))) * (Minkowski.metric i.1 i.2 : ℂ))) • ·)
    (slash_word (k := w k) (L i) (M i) (R i) (h i))
  simp only [Finset.smul_sum, smul_smul] at h2 ⊢
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (h2.trans ?_)
  · exact congrArg (· • _) ((congrArg (Mixed.norm 2 * ·) (h1 i a)).trans (by ring))
  · congr 1
    ring

/-- **One photon, longitudinal** with the function `g`. -/
theorem ker_one (s : Fin (m + 1) → Rows.Step 1) {w : Fin 1 → Fin 4 → ℂ} {c : ℂ}
    (L M R : Mat) (h : ∀ a, (⟨m, 1, s⟩ : LineGraph).wordC P E 0 p' p w μ (fun _ => a) =
      c • (L * (gamma a.2 * (M * (gamma a.1 * R))))) :
    (⟨m, 1, s⟩ : LineGraph).ker P E
        (Function.update (fun _ => .scalar φ) 0 ⟨fun _ _ => 0, g⟩) 0 w p' p μ =
      (Mixed.norm 1 * g 0 (dotC (w 0) (w 0)) * c) •
        (L * (slashC (w 0) * (M * (slashC (w 0) * R)))) := by
  have h1 (a : Duo) : ∏ j : Fin 1, (Function.update (fun _ => PhotonFun.scalar φ) 0
      ⟨fun _ _ => 0, g⟩ j).tensor 0 (w j) a.1 a.2 =
      g 0 (dotC (w 0) (w 0)) * (lowerC (w 0) a.1 * lowerC (w 0) a.2) := by
    simp [PhotonFun.tensor]
    ring
  have h2 := congrArg (((Mixed.norm 1 : ℂ) * g 0 (dotC (w 0) (w 0))) • ·)
    (slash_word (k := w 0) L M R h)
  refine (congrArg (Mixed.norm 1 • ·) (sum_const _)).trans ?_
  simp only [Finset.smul_sum, smul_smul] at h2 ⊢
  refine (Finset.sum_congr rfl fun a _ => ?_).trans h2
  exact congrArg (· • _) ((congrArg (Mixed.norm 1 * ·) (h1 a)).trans (by ring))

/-- **One photon with the metric function** `φ`. -/
theorem ker_plain (s : Fin (m + 1) → Rows.Step 1) {w : Fin 1 → Fin 4 → ℂ} {c : ℂ}
    (W : Duo → Mat) (h : ∀ a, (⟨m, 1, s⟩ : LineGraph).wordC P E 0 p' p w μ (fun _ => a) = c • W a) :
    (⟨m, 1, s⟩ : LineGraph).ker P E (fun _ => .scalar φ) 0 w p' p μ =
      (Mixed.norm 1 * φ 0 (dotC (w 0) (w 0)) * c) •
        ∑ i, (Minkowski.metric i.1 i.2 : ℂ) • W i := by
  have h1 (a : Duo) : ∏ j : Fin 1, (PhotonFun.scalar φ).tensor 0 (w j) a.1 a.2 =
      φ 0 (dotC (w 0) (w 0)) * (Minkowski.metric a.1 a.2 : ℂ) := by
    simp [PhotonFun.tensor, PhotonFun.scalar]
    ring
  refine (congrArg (Mixed.norm 1 • ·) (sum_const _)).trans ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h, smul_smul, smul_smul, smul_smul]
  exact congrArg (· • _) ((congrArg (fun z => Mixed.norm 1 * z * c) (h1 a)).trans (by ring))

end Kernels

/-! ### The word of an explicit graph -/

/-- The coefficients of the counterterms of level `n`, with their power of `e`. -/
noncomputable def ct₁ (P : Params) (D : Ct) (n : ℕ) : ℂ :=
  ((P.e ^ (2 * (n + 1)) * D.d₁ electron n : ℝ) : ℂ)

@[inherit_doc ct₁] noncomputable def ct₂ (P : Params) (D : Ct) (n : ℕ) : ℂ :=
  ((P.e ^ (2 * (n + 1)) * D.d₂ electron n : ℝ) : ℂ)

@[inherit_doc ct₁] noncomputable def ctₘ (P : Params) (D : Ct) (n : ℕ) : ℂ :=
  ((P.e ^ (2 * (n + 1)) * D.dm electron n : ℝ) : ℂ)

section Vertex

variable {c : ℕ} (P : Params) (D : Ct) (l : Option (Fin c × Fin 2) → Id) (κ : Fin 4 → ℂ)

theorem vertex_gauge (a : Option (Fin c × Fin 2)) :
    LineGraph.vertexC P D l κ (.gauge a) = (I * P.e) • gamma (l a) := rfl

theorem vertex_current (n : ℕ) (a : Option (Fin c × Fin 2)) :
    LineGraph.vertexC P D l κ (.current n a) = (ct₁ P D n * (I * P.e)) • gamma (l a) := by
  rw [LineGraph.vertexC, ct₁]
  congr 1
  push_cast
  ring

theorem vertex_kinetic (n : ℕ) : LineGraph.vertexC P D l κ (.kinetic n) =
    I • stepValue P.m (ct₂ P D n) (ctₘ P D n) κ := by
  rw [LineGraph.vertexC, stepValue, ct₂, ctₘ, smul_neg, neg_smul, ofReal_mul _ P.m]

end Vertex

/-- The word of a graph from a table of the momenta: for every line the side of the external photon
and the photons above it. -/
theorem wordC_tab {m c : ℕ} {s : Fin (m + 1) → Rows.Step c} (T : Fin m → Bool × (Fin c → Bool))
    (h : ∀ j, (⟨m, c, s⟩ : LineGraph).passed j none = (T j).1 ∧
      ∀ k, (⟨m, c, s⟩ : LineGraph).under j k = (T j).2 k) (P : Params) (D : Ct)
    (p' p : Fin 4 → ℝ) (w : Fin c → Fin 4 → ℂ) (μ : Id) (d : Fin c → Duo) :
    let q : Fin m → Fin 4 → ℂ := fun j =>
      cv (if (T j).1 then p' else p) + ∑ k, if (T j).2 k then w k else 0
    (⟨m, c, s⟩ : LineGraph).wordC P D 0 p' p w μ d = lineProd m
      (fun i => LineGraph.vertexC P D ((⟨m, c, s⟩ : LineGraph).index μ d)
        ((Fin.cons (cv p) q : Fin (m + 1) → Fin 4 → ℂ) i) (s i))
      fun j => (1 / I) • epC P.m 0 (q j) := by
  intro q
  have hq : (⟨m, c, s⟩ : LineGraph).momentumC p' p w = q := funext fun j => by
    simp only [LineGraph.momentumC, (h j).1, (h j).2, q]
  rw [LineGraph.wordC, LineGraph.incomingC, hq]

/-! The powers of `i` that occur. -/

theorem I_pow_2 : I ^ 2 = -1 := by
  rw [I_pow_eq_pow_mod]; simp
theorem I_pow_3 : I ^ 3 = -I := by
  rw [I_pow_eq_pow_mod]; simp
theorem I_pow_4 : I ^ 4 = 1 := by
  rw [I_pow_eq_pow_mod]; simp
theorem I_pow_5 : I ^ 5 = I := by
  rw [I_pow_eq_pow_mod]; simp
theorem I_pow_6 : I ^ 6 = -1 := by
  rw [I_pow_eq_pow_mod]; simp
theorem I_pow_7 : I ^ 7 = -I := by
  rw [I_pow_eq_pow_mod]; simp
theorem I_pow_8 : I ^ 8 = 1 := by
  rw [I_pow_eq_pow_mod]; simp
theorem I_pow_9 : I ^ 9 = I := by
  rw [I_pow_eq_pow_mod]; simp
theorem I_pow_10 : I ^ 10 = -1 := by
  rw [I_pow_eq_pow_mod]; simp
theorem I_pow_11 : I ^ 11 = -I := by
  rw [I_pow_eq_pow_mod]; simp
theorem I_pow_12 : I ^ 12 = 1 := by
  rw [I_pow_eq_pow_mod]; simp
theorem I_pow_13 : I ^ 13 = I := by
  rw [I_pow_eq_pow_mod]; simp
theorem I_pow_14 : I ^ 14 = -1 := by
  rw [I_pow_eq_pow_mod]; simp

/-- Proves an identity of scalars that uses `i ^ 2 = -1`. -/
macro "unit_ring" : tactic => `(tactic| (
  ring_nf
  try simp only [I_pow_2, I_pow_3, I_pow_4, I_pow_5, I_pow_6, I_pow_7, I_pow_8, I_pow_9, I_pow_10,
    I_pow_11, I_pow_12, I_pow_13, I_pow_14]
  try ring_nf))

theorem cons_two {n : ℕ} {α : Type*} (x : α) (q : Fin (n + 2) → α) :
    (Fin.cons x q : Fin (n + 3) → α) 2 = q 1 := rfl

/-- Writes the word of an explicit graph as a product. The argument is the table of `wordC_tab`. -/
macro "line_word " t:term : tactic => `(tactic| (
  rw [wordC_tab $t (by decide +kernel)]
  simp [lineProd, Fin.sum_univ_two, cons_two, vertex_gauge, vertex_current, vertex_kinetic,
    LineGraph.index, at2, smul_smul, mul_assoc, -Complex.coe_smul]
  try (match_scalars <;> unit_ring)))

end QED.FourLoop.SetThree.Ward

end
