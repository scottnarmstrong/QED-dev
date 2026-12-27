/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsTable
public import QED.GradedProof.X0AffPoly
public import QED.GradedProof.X0Entry
public import QED.TwoLoop.ClassIntegrableVP
public import QED.TwoLoop.ClassLimitVP

/-!
# Integrability of the open-line graphs with one photon

For `ε > 0` the integrand of an open-line graph with one photon is integrable in the energy-first
sense if the graph has few counterterms of the electron line (`LineGraph.OnePhoton`,
`LineGraph.integrable_onePhoton`). This contains the graphs of order `e⁷` with one photon and one or
two counterterms, for all values of the counterterms (`onePhoton_single`).

The integrands are finite sums of polynomials in the loop momentum times inverse denominators,
with a bound for the degree of the numerators and for the order of the decay (`Pole`). The
one-loop criterion allows numerators of degree at most four. With two insertions `K` in the
electron line the degree is six. An insertion between two propagators of the same momentum is the
sum of a term with one and of a term with two denominators, both with a numerator of degree one
(`mpole_insertion`), and this lowers the degree to four.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.TwoLoop QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo Ends light)
open QED.ChainProof.SetECtLine (lineProd)
open QED.GradedProof.X0
open QED.TwoLoop.Bridge (propDenom propDenom_ne_zero)
open Complex

namespace QED.FourLoop.Rows

/-! ### Polynomials times inverse denominators -/

/-- `F` is a finite sum of polynomials of degree at most `d` in the loop momentum times inverse
denominators, and every term decays like the power `-s` of the momentum. -/
inductive Pole (ε : ℝ) : ℕ → ℤ → (Momentum → ℂ) → Prop
  | term {ι : Type} [Fintype ι] (c : ι → ℝ) (hc : ∀ i, c i ≠ 0) (q : ι → Momentum) (M : ι → ℝ)
      {d : ℕ} {N : Momentum → ℂ} (hN : AffPoly d N) :
      Pole ε d (2 * Fintype.card ι - d) fun k => N k * ∏ i, (propDenom (M i) ε (c i • k + q i))⁻¹
  | add {d : ℕ} {s : ℤ} {F G : Momentum → ℂ} : Pole ε d s F → Pole ε d s G →
      Pole ε d s fun k => F k + G k
  | mono {d d' : ℕ} {s s' : ℤ} {F : Momentum → ℂ} : d ≤ d' → s' ≤ s → Pole ε d s F →
      Pole ε d' s' F

namespace Pole

variable {ε : ℝ} {d d' : ℕ} {s s' : ℤ} {F G : Momentum → ℂ}

theorem poly (h : AffPoly d F) : Pole ε d (-d) F := by
  have := term (ε := ε) (ι := Fin 0) (fun _ => 1) (fun i => i.elim0) (fun _ => 0) (fun _ => 0) h
  simpa using this

theorem const (z : ℂ) : Pole ε 0 0 fun _ => z := by simpa using poly (ε := ε) (AffPoly.const z)

theorem mul (hF : Pole ε d s F) (hG : Pole ε d' s' G) :
    Pole ε (d + d') (s + s') fun k => F k * G k := by
  induction hF with
  | @term ι _ c hc q M d N hN =>
    induction hG with
    | @term ι' _ c' hc' q' M' d' N' hN' =>
      have h := term (ε := ε) (Sum.elim c c') (by rintro (i | i) <;> simp [hc, hc'])
        (Sum.elim q q') (Sum.elim M M') (hN.mul hN')
      have e : (2 * Fintype.card (ι ⊕ ι') - (d + d' : ℕ) : ℤ) =
          2 * Fintype.card ι - d + (2 * Fintype.card ι' - d') := by
        rw [Fintype.card_sum]; push_cast; ring
      rw [e] at h
      refine (congrArg _ (funext fun k => ?_)).mp h
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
      ring
    | add _ _ ih ih' => simpa only [mul_add] using ih.add ih'
    | mono hd hs _ ih => exact ih.mono (by omega) (by omega)
  | add _ _ ih ih' => simpa only [add_mul] using ih.add ih'
  | mono hd hs _ ih => exact ih.mono (by omega) (by omega)

theorem const_mul (z : ℂ) (h : Pole ε d s F) : Pole ε d s fun k => z * F k := by
  simpa using (const z).mul h

theorem sum {ι : Type*} [Fintype ι] [Nonempty ι] {F : ι → Momentum → ℂ}
    (h : ∀ i, Pole ε d s (F i)) : Pole ε d s fun k => ∑ i, F i k := by
  have := Finset.sum_induction_nonempty F (Pole ε d s) (fun _ _ => Pole.add)
    Finset.univ_nonempty fun i _ => h i
  refine (congrArg _ (funext fun k => ?_)).mp this
  exact Finset.sum_apply k _ _

/-- **The one-loop criterion**: degree at most four and decay at least like the power `-5`. -/
theorem integrable (hε : 0 < ε) (h : Pole ε d s F) : d ≤ 4 → 5 ≤ s →
    jointEnergyFirstIntegrable 1 fun ℓ => F (ℓ 0) := by
  induction h with
  | term c hc q M hN =>
    exact fun h4 h5 => jointEnergyFirstIntegrable_oneLoop_affPoly' c hc q M hε h4 (by omega) hN
  | add _ _ ih ih' => exact fun h4 h5 =>
      QED.TwoLoop.ClassIntegrable.jointEnergyFirstIntegrable_add (ih h4 h5) (ih' h4 h5)
  | mono hd hs _ ih => exact fun h4 h5 => ih (by omega) (by omega)

end Pole

/-! ### Matrices -/

/-- All entries are in the class `Pole ε d s`. -/
def MPole (ε : ℝ) (d : ℕ) (s : ℤ) (A : Momentum → Matrix Id Id ℂ) : Prop :=
  ∀ i j, Pole ε d s fun k => A k i j

namespace MPole

variable {ε : ℝ} {d d' : ℕ} {s s' : ℤ} {A B : Momentum → Matrix Id Id ℂ}

theorem mul (hA : MPole ε d s A) (hB : MPole ε d' s' B) :
    MPole ε (d + d') (s + s') fun k => A k * B k := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Pole.sum fun l => (hA i l).mul (hB l j)

theorem add (hA : MPole ε d s A) (hB : MPole ε d s B) : MPole ε d s fun k => A k + B k :=
  fun i j => (hA i j).add (hB i j)

theorem const (V : Matrix Id Id ℂ) : MPole ε 0 0 fun _ => V := fun i j => Pole.const (V i j)

theorem mono (hd : d ≤ d') (hs : s' ≤ s) (hA : MPole ε d s A) : MPole ε d' s' A :=
  fun i j => (hA i j).mono hd hs

theorem smul {f : Momentum → ℂ} (hf : Pole ε d s f) (hA : MPole ε d' s' A) :
    MPole ε (d + d') (s + s') fun k => f k • A k := fun i j => hf.mul (hA i j)

theorem const_smul (z : ℂ) (hA : MPole ε d s A) : MPole ε d s fun k => z • A k :=
  fun i j => (hA i j).const_mul z

end MPole

variable {ε : ℝ}

/-- A combination of the momentum of a line and of the unit matrix has degree one. -/
theorem mpole_affine (x y : ℂ) (q : Momentum) :
    MPole ε 1 (-1) fun k => x • slash (k + q) + y • (1 : Matrix Id Id ℂ) := by
  intro i j
  have h := (AffPoly.comp_affine (electronNumerator_affine 0 i j) 1 q).const_mul (-x)
  have h' := h.add (AffPoly.const' 1 (y * (1 : Matrix Id Id ℂ) i j))
  refine (congrArg _ (funext fun k => ?_)).mp (Pole.poly (ε := ε) h')
  simp [QED.TwoLoop.Bridge.electronNumerator]

theorem pole_denom (M : ℝ) (q : Momentum) :
    Pole ε 0 2 fun k => (propDenom M ε (k + q))⁻¹ := by
  have := Pole.term (ε := ε) (ι := Fin 1) (fun _ => 1) (fun _ => one_ne_zero) (fun _ => q)
    (fun _ => M) (AffPoly.const 1)
  simpa using this

theorem propagator_form (m : ℝ) (p : Momentum) : electronPropagator m ε p =
    (propDenom m ε p)⁻¹ • ((-1 : ℂ) • slash p + (m : ℂ) • (1 : Matrix Id Id ℂ)) := by
  unfold electronPropagator propDenom
  congr 1
  module

theorem mpole_propagator (m : ℝ) (q : Momentum) :
    MPole ε 1 1 fun k => electronPropagator m ε (k + q) := by
  simp only [propagator_form]
  exact (MPole.smul (pole_denom m q) (mpole_affine (-1) m q)).mono (by norm_num) (by norm_num)

/-- **An insertion between two propagators of the same momentum**: one term with one and one with
two denominators. -/
theorem insertion_form (hε : ε ≠ 0) (δ δ' m : ℝ) (p : Momentum) :
    electronPropagator m ε p * fermionCtMatrix δ δ' m p * electronPropagator m ε p =
      (propDenom m ε p)⁻¹ • ((-δ : ℂ) • slash p + (2 * δ * m - δ' * m : ℂ) • 1) +
        ((propDenom m ε p)⁻¹ * (propDenom m ε p)⁻¹) •
          ((2 * m ^ 2 * δ - 2 * m ^ 2 * δ' - ε * I * δ : ℂ) • slash p +
            (2 * m ^ 3 * δ' - 2 * m ^ 3 * δ + ε * I * (2 * δ * m - δ' * m) : ℂ) • 1) := by
  have h0 : propDenom m ε p ≠ 0 := propDenom_ne_zero hε p
  have hs : slash p * slash p =
      ((m : ℂ) ^ 2 - ε * I - propDenom m ε p) • (1 : Matrix Id Id ℂ) := by
    rw [slash_mul_slash]
    congr 1
    unfold propDenom
    push_cast
    ring
  rw [propagator_form]
  unfold fermionCtMatrix
  generalize propDenom m ε p = z at h0 hs ⊢
  generalize slash p = S at hs ⊢
  have hs3 : S * S * S = ((m : ℂ) ^ 2 - ε * I - z) • S := by rw [hs, Matrix.smul_mul, one_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, smul_add,
    smul_smul, hs3]
  simp only [hs, smul_smul]
  have hz : z⁻¹ * z = 1 := inv_mul_cancel₀ h0
  push_cast
  match_scalars
  · field_simp
    ring
  · field_simp
    ring

theorem mpole_insertion (hε : ε ≠ 0) (δ δ' m : ℝ) (q : Momentum) :
    MPole ε 1 1 fun k => electronPropagator m ε (k + q) * fermionCtMatrix δ δ' m (k + q) *
      electronPropagator m ε (k + q) := by
  simp only [insertion_form hε]
  have h := pole_denom (ε := ε) m q
  exact ((MPole.smul h (mpole_affine _ _ q)).mono (by norm_num) (by norm_num)).add
    ((MPole.smul (h.mul h) (mpole_affine _ _ q)).mono (by norm_num) (by norm_num))

theorem mpole_ct (δ δ' m : ℝ) (q : Momentum) :
    MPole ε 1 (-1) fun k => fermionCtMatrix δ δ' m (k + q) := by
  unfold fermionCtMatrix
  exact mpole_affine _ _ q

theorem pole_light (P : Params) (hε : P.ε ≠ 0) (a b : Id) :
    Pole P.ε 0 4 fun k => light P k a b := by
  have h := (((pole_denom (ε := P.ε) P.mγ 0).mul (pole_denom P.Λ 0)).const_mul
    ((Minkowski.metric a b * (P.Λ ^ 2 - P.mγ ^ 2) : ℝ) : ℂ)).const_mul (1 / I)
  refine (congrArg _ (funext fun k => ?_)).mp h
  simp only [light, QED.TwoLoop.Bridge.photonPropagator_eq_mul _ _ hε, add_zero]

/-- The degree of an ordered product with propagators on the lines. -/
theorem mpole_lineProd : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ)
    (V : Fin (n + 1) → Momentum → Matrix Id Id ℂ) (S : Fin n → Momentum → Matrix Id Id ℂ),
    (∀ i, MPole ε (e i) (-(e i : ℤ)) (V i)) → (∀ i, MPole ε 1 1 (S i)) →
      MPole ε (n + ∑ i, e i) (n - ∑ i, e i) fun k => lineProd n (fun i => V i k) fun i => S i k
  | 0, e, V, S, hV, _ => by simpa [lineProd] using hV 0
  | n + 1, e, V, S, hV, hS => by
    have h := ((mpole_lineProd n (fun i => e i.succ) (fun i => V i.succ) (fun i => S i.succ)
      (fun i => hV _) fun i => hS _).mul (hS 0)).mul (hV 0)
    refine MPole.mono (le_of_eq ?_) (le_of_eq ?_) h
    · rw [Fin.sum_univ_succ (f := e)]; ring
    · rw [Fin.sum_univ_succ (f := e)]; push_cast; ring

/-! ### Graphs with one photon -/

/-- The number of counterterms in the electron line at the vertex `i`: one or zero. -/
def LineGraph.degree (x : LineGraph) (i : Fin (x.m + 1)) : ℕ :=
  if (x.step i).port = none then 1 else 0

/-- One photon, which is above every electron line, and few counterterms in the electron line. In
the last case one of them is between the first two or the next two of four propagators. -/
def LineGraph.OnePhoton (x : LineGraph) : Prop :=
  x.c = 1 ∧ (∀ j k, x.under j k = true) ∧
    ((x.m + ∑ i, x.degree i ≤ 4 ∧ ∑ i, x.degree i + 1 ≤ x.m) ∨
      (x.m = 4 ∧ ∑ i, x.degree i ≤ 2 ∧
        ∃ i, (i.val = 1 ∨ i.val = 2) ∧ (x.step i).port = none))

instance : DecidablePred LineGraph.OnePhoton := fun x => by
  unfold LineGraph.OnePhoton; infer_instance

section Line

variable {m : ℕ} (P : Params) (D : Ct) (l : Option (Fin 1 × Fin 2) → Id) {ε : ℝ}

private theorem mpole_vertex (s : Step 1) (q : Momentum) :
    MPole ε (if s.port = none then 1 else 0) (-((if s.port = none then 1 else 0 : ℕ) : ℤ))
      fun k => LineGraph.vertex P D l (k + q) s := by
  rcases s with a | ⟨n, a⟩ | n
  · simpa [Step.port, LineGraph.vertex] using MPole.const _
  · simpa [Step.port, LineGraph.vertex] using MPole.const _
  · simpa [Step.port, LineGraph.vertex] using (mpole_ct _ _ P.m q).const_smul (-I)

private theorem mpole_group (hε : P.ε ≠ 0) {s : Step 1} (hs : s.port = none) (q : Momentum) :
    MPole P.ε 1 1 fun k => (1 / I) • electronPropagator P.m P.ε (k + q) *
      LineGraph.vertex P D l (k + q) s * (1 / I) • electronPropagator P.m P.ε (k + q) := by
  rcases s with a | ⟨n, a⟩ | n
  · simp [Step.port] at hs
  · simp [Step.port] at hs
  · have := (mpole_insertion hε (P.e ^ (2 * (n + 1)) * D.d₂ electron n)
      (P.e ^ (2 * (n + 1)) * D.dm electron n) P.m q).const_smul (1 / I * (-I) * (1 / I))
    simpa only [LineGraph.vertex, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm,
      mul_left_comm, mul_assoc] using this

private theorem lineProd_four (G : Fin 5 → Matrix Id Id ℂ) (E : Fin 4 → Matrix Id Id ℂ) :
    lineProd 4 G E =
      G 4 * E 3 * G 3 * E 2 * G 2 * E 1 * G 1 * E 0 * G 0 := rfl

/-- The momentum of the line does not change at a counterterm of the electron line. -/
private theorem mpole_line (hε : P.ε ≠ 0) (st : Fin (m + 1) → Step 1) (p : Fin m → Momentum)
    (r : Momentum) (h0 : (st 0).port ≠ none)
    (hp : ∀ i j : Fin m, j.val = i.val + 1 → (st j.castSucc).port = none → p j = p i)
    (h : (m + ∑ i, (if (st i).port = none then 1 else 0) ≤ 4 ∧
        ∑ i, (if (st i).port = none then 1 else 0) + 1 ≤ m) ∨
      (m = 4 ∧ ∑ i, (if (st i).port = none then 1 else 0) ≤ 2 ∧
        ∃ i, (i.val = 1 ∨ i.val = 2) ∧ (st i).port = none)) :
    MPole P.ε 4 1 fun k => lineProd m
      (fun i => LineGraph.vertex P D l
        ((Fin.cons r fun j => k + p j : Fin (m + 1) → Momentum) i) (st i))
      fun j => (1 / I) • electronPropagator P.m P.ε (k + p j) := by
  have hV : ∀ i : Fin (m + 1), MPole P.ε (if (st i).port = none then 1 else 0)
      (-((if (st i).port = none then 1 else 0 : ℕ) : ℤ)) fun k => LineGraph.vertex P D l
        ((Fin.cons r fun j => k + p j : Fin (m + 1) → Momentum) i) (st i) := by
    refine Fin.cases ?_ fun j => ?_
    · rcases hs : st 0 with a | ⟨n, a⟩ | n
      · simpa [Step.port, LineGraph.vertex] using MPole.const _
      · simpa [Step.port, LineGraph.vertex] using MPole.const _
      · simp [hs, Step.port] at h0
    · simpa only [Fin.cons_succ] using mpole_vertex P D l (st j.succ) (p j)
  have hS : ∀ j : Fin m, MPole P.ε 1 1 fun k =>
      (1 / I) • electronPropagator P.m P.ε (k + p j) :=
    fun j => (mpole_propagator P.m (p j)).const_smul _
  rcases h with ⟨h1, h2⟩ | ⟨rfl, h2, i, hi, hn⟩
  · exact (mpole_lineProd m _ _ _ hV hS).mono h1 (by omega)
  · simp only [lineProd_four]
    rw [Fin.sum_univ_five] at h2
    have v0 := hV 0
    have v1 := hV 1
    have v2 := hV 2
    have v3 := hV 3
    have v4 := hV 4
    rcases hi with hi | hi
    · obtain rfl : i = 1 := Fin.ext hi
      have e : p 1 = p 0 := hp 0 1 rfl hn
      have g := mpole_group P D l hε hn (p 0)
      have := (((((v4.mul (hS 3)).mul v3).mul (hS 2)).mul v2).mul g).mul v0
      refine MPole.mono ?_ ?_ ((congrArg _ (funext fun k => ?_)).mp this)
      · simp only [hn, ite_true] at h2 ⊢; omega
      · simp only [hn, ite_true] at h2
        generalize (if (st 0).port = none then 1 else 0) = u₀ at h2 ⊢
        generalize (if (st 2).port = none then 1 else 0) = u₁ at h2 ⊢
        generalize (if (st 3).port = none then 1 else 0) = u₂ at h2 ⊢
        generalize (if (st 4).port = none then 1 else 0) = u₃ at h2 ⊢
        omega
      · rw [e]
        simp only [mul_assoc]
        rfl
    · obtain rfl : i = 2 := Fin.ext hi
      have e : p 2 = p 1 := hp 1 2 rfl hn
      have g := mpole_group P D l hε hn (p 1)
      have := (((((v4.mul (hS 3)).mul v3).mul g).mul v1).mul (hS 0)).mul v0
      refine MPole.mono ?_ ?_ ((congrArg _ (funext fun k => ?_)).mp this)
      · simp only [hn, ite_true] at h2 ⊢; omega
      · simp only [hn, ite_true] at h2
        generalize (if (st 0).port = none then 1 else 0) = u₀ at h2 ⊢
        generalize (if (st 1).port = none then 1 else 0) = u₁ at h2 ⊢
        generalize (if (st 3).port = none then 1 else 0) = u₂ at h2 ⊢
        generalize (if (st 4).port = none then 1 else 0) = u₃ at h2 ⊢
        omega
      · rw [e]
        simp only [mul_assoc]
        rfl

end Line

namespace LineGraph

variable (x : LineGraph)

/-- A counterterm of the electron line has no photon end. -/
theorem passed_eq {i j : Fin x.m} (h : j.val = i.val + 1) (hj : (x.step j.castSucc).port = none)
    (a : Option (Fin x.c × Fin 2)) : x.passed j a = x.passed i a := by
  rw [Bool.eq_iff_iff]
  simp only [passed, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, hp⟩
    refine ⟨t, ?_, hp⟩
    rcases Nat.lt_or_ge i.val t.val with hlt | hle
    · have : t = j.castSucc := Fin.ext (by simp; omega)
      rw [this, hj] at hp
      exact absurd hp (by simp)
    · exact hle
  · rintro ⟨t, ht, hp⟩
    exact ⟨t, by omega, hp⟩

/-- **The integrand of a graph with one photon is integrable for `ε > 0`.** -/
theorem integrable_onePhoton (hx : x.OnePhoton) (h0 : (x.step 0).port ≠ none) (P : Params)
    (hε : 0 < P.ε) (D : Ct) (p' p : Momentum) (t : Ends) :
    jointEnergyFirstIntegrable x.c fun ℓ =>
      x.integrand P D (fun _ => light P) p' p t.2.2 ℓ t.1 t.2.1 := by
  obtain ⟨hc, hu, h⟩ := hx
  have hm := fun i j hij hj a => x.passed_eq (i := i) (j := j) hij hj a
  obtain ⟨m, c, st⟩ := x
  simp only at hc h0
  subst hc
  have key : ∀ d : Fin 1 → Duo, MPole P.ε 4 1 fun k =>
      (⟨m, 1, st⟩ : LineGraph).word P D p' p (fun _ => k) t.2.2 d := by
    intro d
    let q : Fin m → Momentum := fun j =>
      if (⟨m, 1, st⟩ : LineGraph).passed j none then p' else p
    have e : ∀ (k : Momentum) (j : Fin m),
        (⟨m, 1, st⟩ : LineGraph).momentum p' p (fun _ => k) j = k + q j := by
      intro k j
      have : (⟨m, 1, st⟩ : LineGraph).under j 0 = true := hu j 0
      simp only [momentum, Fin.sum_univ_one, Fin.isValue, q]
      rw [ite_eq_left this, add_comm]
    have hq : ∀ i j : Fin m, j.val = i.val + 1 → (st j.castSucc).port = none → q j = q i :=
      fun i j hij hj => by simp only [q]; rw [hm i j hij hj]
    have := mpole_line P D ((⟨m, 1, st⟩ : LineGraph).index t.2.2 d) hε.ne' st q p h0 hq h
    refine (congrArg _ (funext fun k => ?_)).mp this
    unfold word incoming
    rw [show (⟨m, 1, st⟩ : LineGraph).momentum p' p (fun _ => k) = fun j => k + q j from
      funext (e k)]
  have hF : Pole P.ε 4 5 fun k => Mixed.norm 1 * ∑ d : Fin 1 → Duo,
      light P k (d 0).1 (d 0).2 *
        (⟨m, 1, st⟩ : LineGraph).word P D p' p (fun _ => k) t.2.2 d t.1 t.2.1 :=
    (Pole.sum fun d => ((pole_light P hε.ne' _ _).mul (key d t.1 t.2.1)).mono le_rfl
      (by norm_num)).const_mul _
  refine (congrArg _ (funext fun ℓ => ?_)).mp (hF.integrable hε le_rfl le_rfl)
  have hℓ : ℓ = fun _ => ℓ 0 := funext fun i => congrArg ℓ (Subsingleton.elim i 0)
  simp only [integrand, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Fin.prod_univ_one]
  rw [← hℓ]

end LineGraph

/-- The graphs of order `e⁷` with one photon satisfy the condition, also with a raised counterterm.
-/
theorem onePhoton_single : ∀ i : Fin 121, 104 ≤ i.val →
    ((graphThree i).OnePhoton ∧ ((graphThree i).step 0).port ≠ none) ∧
      ∀ j, ((graphThree i).raise j).OnePhoton ∧ (((graphThree i).raise j).step 0).port ≠ none := by
  decide +kernel

end QED.FourLoop.Rows

end
