/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphInsert

/-!
# The sum over the flavours of a loop of four lines as a sum of differences

The integrand of a loop with four lines decays with the power `4` only, so for one flavour the
integral over the loop momentum diverges logarithmically. Since the coefficients of the flavours
have the sum zero, the loop of the electron may be subtracted from the loop of each flavour, and the
difference is taken one line at a time:

* `ring_telescope`: the difference of two loops is the sum over the lines `s`, with the propagators
  of the one mass before `s`, the difference of the propagators at `s`, and those of the other mass
  after `s`;
* `sum_ringProd`: the sum over the flavours in this form;
* `propMat_sub`: the difference of two propagators is a multiple of the unit matrix over one
  denominator, plus a multiple of an electron numerator over two denominators. So it decays with the
  power `2`;
* `raw_difference`: the integrand of a graph whose loop has four gauge vertices, in this form;
* `powerCount_firstLines`, `powerCount_secondLines`: the power counting of the two kinds of terms,
  for a graph with five bases when the line `s` counts twice.
-/

@[expose] public section

open QED.WickModel QED.PowerCounting
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id light realize)
open QED.ChainPilot.Marked (Rule)
open QED.OrderNine QED.TwoLoop
open QED.ChainProof.SetECtProj
open QED.OneLoop (electronPropagator)
open Complex

namespace QED.FourLoop.Ring

/-- The lines before `s` from `S'`, the difference at `s`, the lines after `s` from `S`. -/
def mixed (S S' : Fin 4 → Mat) (s j : Fin 4) : Mat :=
  if j < s then S' j else if j = s then S j - S' j else S j

theorem ring_telescope (N S S' : Fin 4 → Mat) :
    ringProd N S = ringProd N S' + ∑ s, ringProd N (mixed S S' s) := by
  simp [ringProd, List.ofFn_succ, Fin.sum_univ_four, mixed, Fin.ext_iff]
  noncomm_ring

/-- **The sum over the flavours as a sum of differences.** -/
theorem sum_ringProd {F : Type*} [Fintype F] {c : F → ℂ} (hc : ∑ f, c f = 0) (N : Fin 4 → Mat)
    (S : F → Fin 4 → Mat) (f₀ : F) :
    ∑ f, c f * (ringProd N (S f)).trace =
      ∑ f, c f * ∑ s, (ringProd N (mixed (S f) (S f₀) s)).trace := by
  have h (f : F) : (ringProd N (S f)).trace = (ringProd N (S f₀)).trace +
      ∑ s, (ringProd N (mixed (S f) (S f₀) s)).trace := by
    rw [ring_telescope N (S f) (S f₀), Matrix.trace_add, Matrix.trace_sum]
  rw [Finset.sum_congr rfl fun f _ => congrArg (c f * ·) (h f)]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hc, zero_mul, zero_add]

/-- **The difference of two propagators** of the same momentum. -/
theorem propMat_sub {ε : ℝ} (hε : ε ≠ 0) (M m : ℝ) (k : Momentum) :
    propMat M ε k - propMat m ε k =
      ((1 / I) * ((M - m : ℝ) : ℂ) * (feyn M ε k)⁻¹) • (1 : Mat) +
        ((1 / I) * ((m ^ 2 - M ^ 2 : ℝ) : ℂ) * (feyn M ε k)⁻¹ * (feyn m ε k)⁻¹) •
          ((m : ℂ) • (1 : Mat) - Dirac.slash k) := by
  have hp (M : ℝ) : propMat M ε k =
      ((1 / I) * (feyn M ε k)⁻¹) • ((M : ℂ) • (1 : Mat) - Dirac.slash k) := by
    rw [propMat, electronPropagator, smul_smul]
    rfl
  have h1 := feyn_ne_zero (M := M) hε k
  have h2 := feyn_ne_zero (M := m) hε k
  have h3 : ((m ^ 2 - M ^ 2 : ℝ) : ℂ) = feyn m ε k - feyn M ε k := by
    simp only [feyn]
    push_cast
    ring
  rw [hp, hp, h3]
  generalize feyn M ε k = x at h1 ⊢
  generalize feyn m ε k = y at h2 ⊢
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The integrand of a graph whose loop has four gauge vertices**, with the sum over the flavours
as a sum of differences. -/
theorem raw_difference {P : Params} {m w l : ℕ} (hc : ∑ f, ((flavors P).coeff f : ℂ) = 0)
    (line : Fin (m + 1) → Rule (w + w)) (loop : Fin (3 + 1) → Rule (w + w))
    (hl : ∀ j, ∃ a, loop j = .gauge a) (probe : Fin (m + 1) ⊕ Fin (3 + 1))
    (k : Fin w → Mixed.Linear l) (q : Fin l) (D : Ct) (p' p : Momentum) (α β μ : Id)
    (ℓ : Fin l → Momentum) :
    let H := wordHost line loop probe k q
    let S := fun f j => propMat ((flavors P).mass f) P.ε (realize p' p ℓ (H.ring j))
    raw P D H p' p (α, β, μ) ℓ =
      Mixed.norm l * ∑ d : Fin (w + w) → Id,
        lineProd m
          (fun j => siteMat P D (.inl 0) μ d (incoming H p' p ℓ j) (line j))
          (fun j => propMat P.m P.ε (realize p' p ℓ (H.electron j))) α β *
        (-∑ f, ((flavors P).coeff f : ℂ) * ∑ s, (ringProd
          (fun j => siteMat P D (.inl 0) μ d (realize p' p ℓ (H.ring j)) (loop j))
          (mixed (S f) (S (.inl 0)) s)).trace) *
        ∏ j, light P (realize p' p ℓ (k j)) (d (j.castAdd w)) (d (j.natAdd w)) := by
  intro H S
  refine (raw_wordHost ..).trans ?_
  refine congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
  have hs (f : Fields) : (fun j => siteMat P D f μ d (realize p' p ℓ (H.ring j)) (loop j)) =
      fun j => siteMat P D (.inl 0) μ d (realize p' p ℓ (H.ring j)) (loop j) := by
    funext j
    obtain ⟨a, ha⟩ := hl j
    rw [ha]
    rfl
  change _ * (-∑ f, _ * (ringProd (fun j => siteMat P D f μ d (realize p' p ℓ (H.ring j)) (loop j))
    (S f)).trace) * _ = _
  simp only [hs]
  rw [sum_ringProd hc _ S (.inl 0)]

/-! ### Power counting of the differences -/

/-- The masses of the lines of the loop: `m` before `s`, `M` from `s` on. -/
def loopMass {n : ℕ} (s : Fin n) (m M : ℝ) (j : Fin n) : ℝ := if j < s then m else M

/-- The denominators of the first part of the difference at the line `s`. -/
noncomputable def firstLines (H : Host) (s : Fin (H.c + 1)) (m M μ Λ : ℝ) :
    ProjLines H.l (Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool) :=
  { hostLines H m M μ Λ with
    M := Sum.elim (fun _ => m) (Sum.elim (loopMass s m M) fun j => if j.2 then Λ else μ) }

/-- In the first part the line `s` has no numerator. -/
def firstDeg (H : Host) (s : Fin (H.c + 1)) : Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun j => if j = s then 0 else 1) fun _ => 0)

/-- The denominators of the second part: the line `s` has one with the mass `M` and one with the
mass `m`. -/
noncomputable def secondLines (H : Host) (s : Fin (H.c + 1)) (m M μ Λ : ℝ) :
    ProjLines H.l ((Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool) ⊕ Unit) :=
  let S := firstLines H s m M μ Λ
  let t := Sum.elim id fun _ : Unit => .inr (.inl s)
  ⟨S.row ∘ t, S.q ∘ t, S.c ∘ t, Sum.elim S.M fun _ => m⟩

theorem sum_firstDeg (H : Host) (s : Fin (H.c + 1)) (k : Fin (lineCount H)) :
    ∑ a with denLine H a = k, (2 - firstDeg H s a) = decaysAt H 1 s k := by
  have h (a) : 2 - firstDeg H s a = (2 - hostDeg H a) + if a = .inr (.inl s) then 1 else 0 := by
    rcases a with a | a | a
    · simp [firstDeg, hostDeg]
    · by_cases h : a = s <;> simp [firstDeg, hostDeg, h]
    · simp [firstDeg, hostDeg]
  simp only [h, Finset.sum_add_distrib, sum_hostDeg, decaysAt]
  congr 1
  rw [Finset.sum_ite_eq']
  simp [denLine, eq_comm]

theorem powerCount_firstLines {H : Host} {s : Fin (H.c + 1)}
    (h : Packed (lineRow H) (decaysAt H 1 s)) (m M μ Λ : ℝ) :
    (firstLines H s m M μ Λ).PowerCount (firstDeg H s) := by
  refine ProjLines.powerCount_of_bases _ _ ?_ (lineRow H) (denLine H) (fun _ => rfl)
    (h.mono fun k => (sum_firstDeg H s k).ge)
  rintro (j | j | j)
  · simp [firstDeg]
  · simp only [firstDeg, Sum.elim_inr, Sum.elim_inl]
    split_ifs <;> norm_num
  · simp [firstDeg]

theorem powerCount_secondLines {H : Host} {s : Fin (H.c + 1)}
    (h : Packed (lineRow H) (decaysAt H 1 s)) (m M μ Λ : ℝ) :
    (secondLines H s m M μ Λ).PowerCount (Sum.elim (hostDeg H) fun _ => 0) :=
  powerCount_hostLinesAt (h.mono fun k => by unfold decaysAt; split_ifs <;> omega) m M μ Λ

end QED.FourLoop.Ring

end
