/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomPiece
public import QED.ThreeLoopE.SetEF3jDomEval
import QED.ThreeLoopE.SetEF3jDomCheckY1
import QED.ThreeLoopE.SetEF3jDomCheckY2
import QED.ThreeLoopE.SetEF3jDomCheckY3
import QED.ThreeLoopE.SetEF3jDomCheckY4
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The forest sum of f3j is dominated near dimension four

The forest formula of f3j has twelve terms, the sets
`{1, P, A, P A} × {1, C} ∪ {1, A} × {D, C D}`. Here `A` (lines `2, 5`) and `P` (lines
`1, 2, 4, 5`) are the ultraviolet subtractions, with the on-shell mass in `A` for every `d`; `C`
(lines `0, 3`) and `D` (lines `0, 1, 3, 4`) are the soft subtractions, by the undamped lifts of
plain labels. The mass coefficient in `A` is taken with the non-mass shape `(d + 2) x - 4`
(`jShape_split`; `docs/campaign/SETE-MARGINS-D.md`, section 2).

* `jTerm S d α` is the term of the set `S`; the numerators are the computable operations of
  `QED.ThreeLoopE.SetEF3jDomPoly`, applied to the numerator of f3j, and the exponent is that of
  f3j without the shift of line `4` (if `A` or `D` is in `S`) and without the shift of line `3`
  (if `P` or `C` is in `S`). The term of the empty set is `jBare` (`jTerm_one`).
* `jSub_dominated`: the signed sum of the twelve terms is bounded, uniformly for complex `d` near
  `4`, by one function that is integrable over the positive orthant.
* `jSub_eq` is the regrouping into finite differences, with the exact power `U_S ^ (-d / 2)` of
  each term; `jForU_one`, `jForU_uv`, `jForU_soft`, `jForU_both` give the polynomials `U_S`.
* `measurable_jSub`, `continuousAt_jSub`: measurability in `α`, continuity in `d` at `4`.
* `jSub_dominated_reg`: the same function bounds the sum times any factor in `[0, 1]`.
-/

public section

open MeasureTheory Set
open QED.Algebra.IBPCert

namespace QED.ThreeLoopE.SetEF3j

/-! ### The twelve terms -/

/-- The twelve forest sets of f3j. -/
inductive JForest
  | one | P | A | PA | C | PC | AC | PAC | D | AD | CD | ACD
  deriving DecidableEq

namespace JForest

/-- Whether the set contains `P`. -/
@[expose] def hasP : JForest → Bool
  | P | PA | PC | PAC => true
  | _ => false

/-- Whether the set contains `A`. -/
@[expose] def hasA : JForest → Bool
  | A | PA | AC | PAC | AD | ACD => true
  | _ => false

/-- Whether the set contains `C`. -/
@[expose] def hasC : JForest → Bool
  | C | PC | AC | PAC | CD | ACD => true
  | _ => false

/-- Whether the set contains `D`. -/
@[expose] def hasD : JForest → Bool
  | D | AD | CD | ACD => true
  | _ => false

/-- The number of elements. -/
@[expose] def card (S : JForest) : ℕ :=
  S.hasP.toNat + S.hasA.toNat + S.hasC.toNat + S.hasD.toNat

/-- All the sets. -/
@[expose] def all : List JForest := [one, P, A, PA, C, PC, AC, PAC, D, AD, CD, ACD]

theorem mem_all (S : JForest) : S ∈ all := by cases S <;> decide

theorem nodup_all : all.Nodup := by decide

end JForest

/-- The numerator of the term of `S`, before its scalar factor: start from the numerator of f3j,
or from the soft term `jpD`, then apply `C`, then `P`, then `A`. -/
@[expose] def jNumer (S : JForest) : LinComb :=
  let n₀ := bif S.hasD then jpD else jpN
  let n₁ := bif S.hasC then jpC4 n₀ else n₀
  let n₂ := bif S.hasP then jpP n₁ else n₁
  bif S.hasA then jpA2 n₂ else n₂

/-- The scalar factor: `1 / 4` for `jpC4` and `1 / (2 (d + 2) (d - 1))` for `jpA2`. -/
@[expose] noncomputable def jScale (S : JForest) (d : ℂ) : ℂ :=
  (bif S.hasC then 1 / 4 else 1) * (bif S.hasA then 1 / (2 * ((d + 2) * (d - 1))) else 1)

/-- The factor of the shift of line `4`: it is absent when `A` or `D` is subtracted. -/
@[expose] def jParS (S : JForest) : ℝ := bif S.hasA || S.hasD then 0 else 1

/-- The factor of the shift of line `3`: it is absent when `P` or `C` is subtracted. -/
@[expose] def jParT (S : JForest) : ℝ := bif S.hasP || S.hasC then 0 else 1

/-- The first Symanzik polynomial of the term of `S`, as the product of its three blocks. It
differs from term to term: see `jForU_one`, `jForU_uv`, `jForU_soft`, `jForU_both`. -/
@[expose] noncomputable def jForU (S : JForest) (α : Fin 6 → ℝ) : ℝ :=
  jV α * jdW (jParS S) α * jdT (jParS S) (jParT S) α

/-- The exponent `F / U` of the term of `S`: `Σ b² / Z` over its three blocks. -/
@[expose] noncomputable def jForE (S : JForest) (α : Fin 6 → ℝ) : ℝ :=
  jdPhi (jParS S) (jParT S) α

/-- The term of the forest set `S`, without its sign:
`∏ αᵢ ^ (νᵢ - 1) · U_S ^ (-d / 2) · exp (-F_S / U_S) · N_S`, with the polynomial `U_S` of this
term and the exact power `-d / 2`, as in `jBare`. -/
@[expose] noncomputable def jTerm (S : JForest) (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (jNu i - 1)) * (jForU S α : ℂ) ^ (-d / 2) *
    (Real.exp (-jForE S α) : ℂ) *
    (-(d - 1) * (d - 2) * (jScale S d * jpEv d (jParS S) (jParT S) α (jNumer S)))

/-- **The subtracted integrand of f3j**: the signed sum of the twelve terms. -/
@[expose] noncomputable def jSub (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  (JForest.all.map fun S => (-1) ^ S.card * jTerm S d α).sum

/-! ### The polynomials `U` and the exponents of the terms -/

private theorem par_nonneg (S : JForest) : 0 ≤ jParS S ∧ 0 ≤ jParT S := by
  unfold jParS jParT
  constructor <;> cases _ || _ <;> simp

/-- For the empty set, `U` is that of f3j. -/
theorem jForU_one {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) : jForU .one α = jU α := by
  obtain ⟨eW, eT⟩ := jd_one α
  rw [jU_eq_blocks (jV_pos h).ne' (jW_pos h).ne', ← eW, ← eT]
  rfl

/-- For the terms with `P` or `C` and without `A` and `D`:
`U = U₂ (α₀ + α₃)`, with `U₂` the polynomial of the lines `1, 2, 4, 5`. -/
theorem jForU_uv {S : JForest} (hs : (S.hasA || S.hasD) = false)
    (ht : (S.hasP || S.hasC) = true) {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) :
    jForU S α = ((α 2 + α 5) * (α 1 + α 4) + α 2 * α 5) * (α 0 + α 3) := by
  have hV : α 2 + α 5 ≠ 0 := (add_pos (h 2) (h 5)).ne'
  simp only [jForU, jParS, jParT, hs, ht, Bool.cond_false, Bool.cond_true, jdT, jdC, jdW, jdB,
    jdDel, jV]
  field_simp; ring

/-- For the terms `A`, `D` and `A D`: `U = (α₂ + α₅) U₂'`, with `U₂'` the polynomial of the
lines `0, 1, 3, 4`. -/
theorem jForU_soft {S : JForest} (hs : (S.hasA || S.hasD) = true)
    (ht : (S.hasP || S.hasC) = false) {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) :
    jForU S α = (α 2 + α 5) * ((α 1 + α 4) * (α 0 + α 3) + α 1 * α 4) := by
  have hW : α 1 + α 4 ≠ 0 := (add_pos (h 1) (h 4)).ne'
  simp only [jForU, jParS, jParT, hs, ht, Bool.cond_false, Bool.cond_true, jdT, jdC, jdW, jdB,
    jV, zero_mul, add_zero, one_mul]
  field_simp; ring

/-- For the terms `P A`, `A C`, `P A C`, `C D` and `A C D`, `U` is the product of three
one-loop polynomials. -/
theorem jForU_both {S : JForest} (hs : (S.hasA || S.hasD) = true)
    (ht : (S.hasP || S.hasC) = true) (α : Fin 6 → ℝ) :
    jForU S α = (α 2 + α 5) * (α 1 + α 4) * (α 0 + α 3) := by
  simp only [jForU, jParS, jParT, hs, ht, Bool.cond_true, jdT, jdC, jdW, jdB, jV, zero_mul,
    add_zero]

/-- For the empty set, the exponent is that of f3j. -/
theorem jForE_one {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) : jForE .one α = jF α / jU α := by
  obtain ⟨eW, eT⟩ := jd_one α
  have qV := (jV_pos h).ne'; have qW := (jW_pos h).ne'; have qT := (jT_pos h).ne'
  have a5 : α 5 = jV α * (1 - jX α) := by unfold jX; field_simp; unfold jV; ring
  have aB : jdB 1 α = jW α * (1 - jY α) := by
    unfold jY; field_simp; rw [← eW, jdW]; ring
  have aC : jdC 1 1 α = jT α * (1 - jZ α) := by
    unfold jZ; field_simp; rw [← eT, jdT]; ring
  have a4 : α 4 = jdB 1 α - jV α * (1 - jX α) * jX α := by
    rw [← a5, jdB, jdDel, jX]; ring
  have a3 : α 3 = jdC 1 1 α - jdB 1 α * jY α := by rw [jdC, eW, jY]; ring
  have r (x y : ℝ) (hy : y ≠ 0) : (y * x) ^ 2 / y = y * x ^ 2 := by field_simp
  change jdPhi 1 1 α = _
  rw [jF_div_jU h, jdPhi, eW, eT, a3, a4, aC, aB]
  nth_rewrite 1 [a5]
  rw [r _ _ qV, r _ _ qW, r _ _ qT]
  linear_combination (-(1 - jX α * jY α * jZ α)) * a5

/-- The term of the empty set is the unsubtracted integrand. -/
theorem jTerm_one (d : ℂ) {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) :
    jTerm .one d α = jBare d α := by
  rw [jBare, jpEv_jpN h, jTerm, jForU_one h, jForE_one h]
  simp only [jScale, jParS, jParT, jNumer, JForest.hasA, JForest.hasC, JForest.hasD,
    JForest.hasP, Bool.or_false, Bool.cond_false, one_mul]

/-- The kernel is the power `-d / 2` of the product of the three blocks, times the exponential. -/
theorem jdKer_eq (d : ℂ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {α : Fin 6 → ℝ}
    (h : ∀ i, 0 < α i) : jdKer d s t α =
      ((jV α * jdW s α * jdT s t α : ℝ) : ℂ) ^ (-d / 2) * (Real.exp (-jdPhi s t α) : ℂ) := by
  have pV := jdV_pos h; have pW := jdW_pos h hs; have pT := jdT_pos h hs ht
  have pU := mul_pos (mul_pos pV pW) pT
  have hL : Real.log (jV α) + Real.log (jdW s α) + Real.log (jdT s t α) =
      Real.log (jV α * jdW s α * jdT s t α) := by
    rw [Real.log_mul (mul_pos pV pW).ne' pT.ne', Real.log_mul pV.ne' pW.ne']
  have h0 : ((jV α * jdW s α * jdT s t α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pU.ne'
  rw [jdKer, hL, Complex.cpow_def_of_ne_zero h0, ← Complex.ofReal_log pU.le, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem pre_eq (α : Fin 6 → ℝ) :
    (∏ i, (α i : ℂ) ^ (jNu i - 1)) = (jdPre α : ℂ) := by
  simp [Fin.prod_univ_succ, jNu, jdPre]; ring

private theorem jTerm_eq (S : JForest) (d : ℂ) {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) :
    jTerm S d α = -(d - 1) * (d - 2) * jScale S d * (jdPre α : ℂ) *
      jpF d (jParS S) (jParT S) α (jNumer S) := by
  rw [jTerm, pre_eq, jpF, jdKer_eq d (par_nonneg S).1 (par_nonneg S).2 h, jForU, jForE]
  ring

/-- The split of a self-energy coefficient used in `jpA2`: the mass row `2 + (d² - 4) x / 2` and
the non-mass shape `(d + 2) x - 4` (`docs/campaign/SETE-MARGINS-D.md`, section 2) determine the mass
coefficient `M`. -/
theorem jShape_split {d : ℂ} (hd : (d + 2) * (d - 1) ≠ 0) {c₀ c₁ M N : ℂ} :
    (∀ x : ℂ, c₀ + c₁ * x = M * (2 + (d ^ 2 - 4) * x / 2) / 2 + N * ((d + 2) * x - 4)) ↔
      M = ((d + 2) * c₀ + 4 * c₁) / ((d + 2) * (d - 1)) ∧ N = (M - c₀) / 4 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    refine ⟨?_, by linear_combination (1 / 4) * h0⟩
    rw [eq_div_iff hd]
    linear_combination (-(d + 2) + 4) * h0 - 4 * h1
  · rintro ⟨hM, hN⟩ x
    rw [eq_div_iff hd] at hM
    rw [hN]
    linear_combination (-x / 4) * hM

/-! ### Regrouping -/

/-- **The four-corner identity**, with the exact kernels: `jpF d s t α l` is the numerator `l`
times `(V W T) ^ (-d / 2) exp (-Φ)` at the parameters `s, t` (`jdKer_eq`), and the sum of the
twelve terms is the mixed difference of `jpY1`, the difference in `s` of `jpY2`, the difference in
`t` of `jpY3`, and the value of `jpY4` at `(1, 1)`. -/
theorem jSub_eq (d : ℂ) (hd : (d + 2) * (d - 1) ≠ 0) {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) :
    jSub d α = -(d - 1) * (d - 2) / (8 * ((d + 2) * (d - 1))) * ((jdPre α : ℂ) *
      ((jpF d 1 1 α jpY1 - jpF d 0 1 α jpY1 - (jpF d 1 0 α jpY1 - jpF d 0 0 α jpY1)) +
        (jpF d 1 1 α jpY2 - jpF d 0 1 α jpY2) + (jpF d 1 1 α jpY3 - jpF d 1 0 α jpY3) +
        jpF d 1 1 α jpY4)) := by
  obtain ⟨hd₁, hd₂⟩ := mul_ne_zero_iff.1 hd
  have n1 (s t : ℝ) : jpF d s t α jpN1 = 8 * ((d + 2) * (d - 1)) * jpF d s t α jpN := by
    unfold jpF jpEv jpN1
    rw [LinComb.eval_smul]
    simp [Poly.eval_smul, jpS, jpDen]; ring
  simp only [jSub, JForest.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [jTerm_eq _ d h, jScale, jParS, jParT, jNumer, JForest.card, JForest.hasA,
    JForest.hasC, JForest.hasD, JForest.hasP, Bool.or_false, Bool.or_true, Bool.cond_false,
    Bool.cond_true, Bool.toNat_true, Bool.toNat_false, jpY1, jpY2, jpY3, jpY4, jpF_sum, n1, jpN2,
    jpN3, jpN4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Poly.eval_smul,
    Poly.eval_neg, Poly.eval_cons, Poly.eval_nil, jpS, jpDen]
  push_cast
  field_simp
  ring

/-! ### Domination -/

/-- Domination of a nonnegative family by one integrable function near dimension four. -/
private def Dom (J : ℂ → (Fin 6 → ℝ) → ℝ) : Prop :=
  ∃ g : (Fin 6 → ℝ) → ℝ, IntegrableOn g jdOrth ∧
    ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 50 → ∀ α ∈ jdOrth, J d α ≤ g α

private theorem Dom.mono {J J' : ℂ → (Fin 6 → ℝ) → ℝ} (h : Dom J)
    (e : ∀ d : ℂ, ∀ α ∈ jdOrth, J' d α ≤ J d α) : Dom J' := by
  obtain ⟨g, hg, b⟩ := h
  exact ⟨g, hg, fun d hd α hα => (e d α hα).trans (b d hd α hα)⟩

private theorem Dom.list {ι : Type*} (L : List ι) (f : ι → ℂ → (Fin 6 → ℝ) → ℝ)
    (h : ∀ i ∈ L, Dom (f i)) : Dom fun d α => (L.map fun i => f i d α).sum := by
  induction L with
  | nil => exact ⟨fun _ => 0, integrableOn_zero, fun _ _ _ _ => by simp⟩
  | cons i L ih =>
    obtain ⟨g, hg, b⟩ := h i List.mem_cons_self
    obtain ⟨g', hg', b'⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨fun α => g α + g' α, hg.add hg', fun d hd α hα => by
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (b d hd α hα) (b' d hd α hα)⟩

private theorem Dom.coeff {J : ℂ → (Fin 6 → ℝ) → ℝ} (h : Dom J)
    (h0 : ∀ d, ∀ α ∈ jdOrth, 0 ≤ J d α) {c : ℂ → ℂ} (hc : Continuous c) :
    Dom fun d α => ‖c d‖ * J d α := by
  obtain ⟨g, hg, b⟩ := h
  obtain ⟨C, hC⟩ := (isCompact_closedBall (4 : ℂ) (1 / 50)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨fun α => C * g α, hg.const_mul C, fun d hd α hα => ?_⟩
  have h1 := hC d (by rwa [Metric.mem_closedBall, dist_eq_norm])
  exact mul_le_mul h1 (b d hd α hα) (h0 d α hα) ((norm_nonneg _).trans h1)

/-- The derivative lists with coefficients as functions of the dimension. -/
private theorem jdDs_fun (m : JMon) : ∃ L : List ((ℂ → ℂ) × JMon),
    (∀ d, jdDs d m = L.map fun q => (q.1 d, q.2)) ∧
      ∀ q ∈ L, Continuous q.1 ∧ ((∀ d, q.1 d = 0) ∨ q.2 ∈ jpDs m) := by
  refine ⟨[(fun d => -(d / 2) - m.j - m.b', m.mul ⟨-1, 1, 0, 1, 1, 0, 0, 0, 0⟩),
    (fun _ => m.b, m.mul ⟨-1, 1, 0, 1, 1, -1, 1, 0, 0⟩),
    (fun _ => -2, m.mul ⟨-1, 0, 0, 1, 1, 1, 0, 0, 0⟩),
    (fun _ => 1, m.mul ⟨-1, 0, 0, 1, 1, 2, 0, 0, 0⟩),
    (fun d => -(d / 2) - m.k - m.c, m.mul ⟨-1, 0, 1, 1, 1, 0, 2, 0, 1⟩),
    (fun _ => m.c, m.mul ⟨-1, 0, 1, 1, 1, 0, 2, -1, 1⟩),
    (fun _ => -2, m.mul ⟨-1, 0, 0, 1, 1, 0, 2, 1, 1⟩),
    (fun _ => 1, m.mul ⟨-1, 0, 0, 1, 1, 0, 2, 2, 1⟩)], fun d => rfl, ?_⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  unfold jpDs
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by fun_prop, ?_⟩
  · simp
  · cases h : intIsZero m.b
    · simp
    · left; simp [eq_zero_of_intIsZero h]
  · simp
  · simp
  · simp
  · cases h : intIsZero m.c
    · simp
    · left; simp [eq_zero_of_intIsZero h]
  · simp
  · simp

private theorem jdDt_fun (m : JMon) : ∃ L : List ((ℂ → ℂ) × JMon),
    (∀ d, jdDt d m = L.map fun q => (q.1 d, q.2)) ∧
      ∀ q ∈ L, Continuous q.1 ∧ ((∀ d, q.1 d = 0) ∨ q.2 ∈ jpDt m) := by
  refine ⟨[(fun d => -(d / 2) - m.k - m.c, m.mul ⟨0, -1, 1, 0, 0, 1, 1, 0, 0⟩),
    (fun _ => m.c, m.mul ⟨0, -1, 1, 0, 0, 1, 1, -1, 0⟩),
    (fun _ => -2, m.mul ⟨0, -1, 0, 0, 0, 1, 1, 1, 0⟩),
    (fun _ => 1, m.mul ⟨0, -1, 0, 0, 0, 1, 1, 2, 0⟩)], fun d => rfl, ?_⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  unfold jpDt
  rcases hq with rfl | rfl | rfl | rfl <;> refine ⟨by fun_prop, ?_⟩
  · simp
  · cases h : intIsZero m.c
    · simp
    · left; simp [eq_zero_of_intIsZero h]
  · simp
  · simp

/-- Domination of a weighted list, given domination on the monomials that occur. -/
private theorem Dom.terms {L : List ((ℂ → ℂ) × JMon)} {S : List JMon}
    {f : JMon → ℂ → (Fin 6 → ℝ) → ℝ} (h0 : ∀ m d, ∀ α ∈ jdOrth, 0 ≤ f m d α)
    (hL : ∀ q ∈ L, Continuous q.1 ∧ ((∀ d, q.1 d = 0) ∨ q.2 ∈ S)) (hS : ∀ m ∈ S, Dom (f m)) :
    Dom fun d α => (L.map fun q => ‖q.1 d‖ * f q.2 d α).sum := by
  refine Dom.list L (fun q d α => ‖q.1 d‖ * f q.2 d α) fun q hq => ?_
  obtain ⟨hc, hz | hm⟩ := hL q hq
  · exact ⟨fun _ => 0, integrableOn_zero, fun d _ α _ => by simp [hz d]⟩
  · exact (hS _ hm).coeff (h0 _) hc

private theorem jdQ_nonneg (d : ℂ) (L : List (ℂ × JMon)) (si ti : Bool) {α : Fin 6 → ℝ}
    (h : ∀ i, 0 < α i) : 0 ≤ jdQ d L si ti α :=
  List.sum_nonneg fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (norm_nonneg _) (jdP_nonneg d q.2 si ti h)

private theorem dom_Ds {m : JMon} {ti : Bool} (h : (jpDs m).all (jpOk true ti) = true) :
    Dom fun d α => jdQ d (jdDs d m) true ti α := by
  obtain ⟨L, e, hL⟩ := jdDs_fun m
  simp only [jdQ, e, List.map_map, Function.comp_def]
  exact Dom.terms (f := fun m d α => jdP d m true ti α)
    (fun m d α hα => jdP_nonneg d m _ _ (mem_jdOrth.1 hα)) hL
    fun m' hm' => jdP_dom (jdOk_of_jpOk (List.all_eq_true.1 h m' hm'))

private theorem dom_Dt {m : JMon} (h : (jpDt m).all (jpOk false true) = true) :
    Dom fun d α => jdQ d (jdDt d m) false true α := by
  obtain ⟨L, e, hL⟩ := jdDt_fun m
  simp only [jdQ, e, List.map_map, Function.comp_def]
  exact Dom.terms (f := fun m d α => jdP d m false true α)
    (fun m d α hα => jdP_nonneg d m _ _ (mem_jdOrth.1 hα)) hL
    fun m' hm' => jdP_dom (jdOk_of_jpOk (List.all_eq_true.1 h m' hm'))

private theorem dom_DsDt {m : JMon}
    (h : ((jpDt m).all fun m' => (jpDs m').all (jpOk true true)) = true) :
    Dom fun d α => ((jdDt d m).map fun q => ‖q.1‖ * jdQ d (jdDs d q.2) true true α).sum := by
  obtain ⟨L, e, hL⟩ := jdDt_fun m
  simp only [e, List.map_map, Function.comp_def]
  exact Dom.terms (f := fun m d α => jdQ d (jdDs d m) true true α)
    (fun m d α hα => jdQ_nonneg d _ _ _ (mem_jdOrth.1 hα)) hL
    fun m' hm' => dom_Ds (List.all_eq_true.1 h m' hm')

/-- Domination of a linear operation on the kernel times a split numerator. -/
private theorem dom_split {L : List (Poly × JMon)} (Δ : ℂ → JMon → (Fin 6 → ℝ) → ℂ)
    {B : JMon → ℂ → (Fin 6 → ℝ) → ℝ}
    (hB : ∀ p ∈ L, Dom (B p.2))
    (hb : ∀ p ∈ L, ∀ d, ∀ α ∈ jdOrth, jdPre α * ‖Δ d p.2 α‖ ≤ B p.2 d α) :
    Dom fun d α => jdPre α * ‖(L.map fun p => Poly.eval d p.1 * Δ d p.2 α).sum‖ := by
  have key : Dom fun d α => (L.map fun p => ‖Poly.eval d p.1‖ * (jdPre α * ‖Δ d p.2 α‖)).sum :=
    Dom.list L (fun p d α => ‖Poly.eval d p.1‖ * (jdPre α * ‖Δ d p.2 α‖)) fun p hp =>
      ((hB p hp).mono (hb p hp)).coeff (fun d α hα =>
        mul_nonneg (jdPre_pos (mem_jdOrth.1 hα)).le (norm_nonneg _)) (continuous_polyEval p.1)
  refine key.mono fun d α hα => ?_
  have pre := (jdPre_pos (mem_jdOrth.1 hα)).le
  clear hB hb key
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    calc _ ≤ jdPre α * (‖Poly.eval d p.1‖ * ‖Δ d p.2 α‖ +
          ‖(L.map fun p => Poly.eval d p.1 * Δ d p.2 α).sum‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
            (add_le_add (norm_mul _ _).le le_rfl)) pre
      _ ≤ _ := by rw [mul_add]; exact add_le_add (by ring_nf; exact le_rfl) ih

private theorem jpG_sub (d : ℂ) (s t s' t' : ℝ) (α : Fin 6 → ℝ) (L : List (Poly × JMon)) :
    jpG d s t α L - jpG d s' t' α L =
      (L.map fun p => Poly.eval d p.1 * (jdK d p.2 s t α - jdK d p.2 s' t' α)).sum := by
  induction L with
  | nil => simp [jpG]
  | cons p L ih =>
    simp only [jpG, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]; ring

private theorem jpG_sub₂ (d : ℂ) (α : Fin 6 → ℝ) (L : List (Poly × JMon)) :
    jpG d 1 1 α L - jpG d 0 1 α L - (jpG d 1 0 α L - jpG d 0 0 α L) =
      (L.map fun p => Poly.eval d p.1 * (jdK d p.2 1 1 α - jdK d p.2 0 1 α -
        (jdK d p.2 1 0 α - jdK d p.2 0 0 α))).sum := by
  induction L with
  | nil => simp [jpG]
  | cons p L ih =>
    simp only [jpG, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]; ring

private theorem one_pos_orth : ∀ i : Fin 6, 0 < (fun _ : Fin 6 => (1 : ℝ)) i := fun _ => one_pos

private theorem dom_Y1 : Dom fun d α => jdPre α * ‖jpF d 1 1 α jpY1 - jpF d 0 1 α jpY1 -
    (jpF d 1 0 α jpY1 - jpF d 0 0 α jpY1)‖ := by
  have hm := (jpChk_sound (d := 4) (s := 1) (t := 1) jpChk_Y1 one_pos_orth zero_le_one).2
  refine (dom_split (L := jpSplit jpY1) (fun d m α => jdK d m 1 1 α - jdK d m 0 1 α -
    (jdK d m 1 0 α - jdK d m 0 0 α))
    (B := fun m d α => ((jdDt d m).map fun q => ‖q.1‖ * jdQ d (jdDs d q.2) true true α).sum)
    (fun p hp => dom_DsDt (hm p hp).2)
    fun p hp d α hα => jdK_diff_st d p.2 (hm p hp).1 (mem_jdOrth.1 hα)).mono fun d α hα => ?_
  have e (s t : ℝ) (hs : 0 ≤ s) :=
    (jpChk_sound (d := d) (s := s) (t := t) jpChk_Y1 (mem_jdOrth.1 hα) hs).1
  rw [e 1 1 zero_le_one, e 0 1 le_rfl, e 1 0 zero_le_one, e 0 0 le_rfl, jpG_sub₂]

private theorem dom_Y2 : Dom fun d α => jdPre α * ‖jpF d 1 1 α jpY2 - jpF d 0 1 α jpY2‖ := by
  have hm := (jpChk_sound (d := 4) (s := 1) (t := 1) jpChk_Y2 one_pos_orth zero_le_one).2
  refine (dom_split (L := jpSplit jpY2) (fun d m α => jdK d m 1 1 α - jdK d m 0 1 α)
    (B := fun m d α => jdQ d (jdDs d m) true false α) (fun p hp => dom_Ds (hm p hp).2)
    fun p hp d α hα => jdK_diff_s d p.2 (mem_jdOrth.1 hα)).mono fun d α hα => ?_
  have e (s t : ℝ) (hs : 0 ≤ s) :=
    (jpChk_sound (d := d) (s := s) (t := t) jpChk_Y2 (mem_jdOrth.1 hα) hs).1
  rw [e 1 1 zero_le_one, e 0 1 le_rfl, jpG_sub]

private theorem dom_Y3 : Dom fun d α => jdPre α * ‖jpF d 1 1 α jpY3 - jpF d 1 0 α jpY3‖ := by
  have hm := (jpChk_sound (d := 4) (s := 1) (t := 1) jpChk_Y3 one_pos_orth zero_le_one).2
  refine (dom_split (L := jpSplit jpY3) (fun d m α => jdK d m 1 1 α - jdK d m 1 0 α)
    (B := fun m d α => jdQ d (jdDt d m) false true α) (fun p hp => dom_Dt (hm p hp).2)
    fun p hp d α hα => jdK_diff_t d p.2 (hm p hp).1 (mem_jdOrth.1 hα)).mono fun d α hα => ?_
  have e (s t : ℝ) (hs : 0 ≤ s) :=
    (jpChk_sound (d := d) (s := s) (t := t) jpChk_Y3 (mem_jdOrth.1 hα) hs).1
  rw [e 1 1 zero_le_one, e 1 0 zero_le_one, jpG_sub]

private theorem dom_Y4 : Dom fun d α => jdPre α * ‖jpF d 1 1 α jpY4‖ := by
  have hm := (jpChk_sound (d := 4) (s := 1) (t := 1) jpChk_Y4 one_pos_orth zero_le_one).2
  refine (dom_split (L := jpSplit jpY4) (fun d m α => jdK d m 1 1 α)
    (B := fun m d α => jdP d m false false α) (fun p hp => jdP_dom (jdOk_of_jpOk (hm p hp).2))
    fun p hp d α hα => (jdK_le d p.2).le).mono fun d α hα => ?_
  rw [(jpChk_sound (d := d) (s := 1) (t := 1) jpChk_Y4 (mem_jdOrth.1 hα) zero_le_one).1]
  exact le_rfl

private theorem den_ne {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) : (d + 2) * (d - 1) ≠ 0 := by
  intro h0
  have e : (d - 4) * (d - 4) + 9 * (d - 4) + 18 = 0 := by linear_combination h0
  have h1 : (18 : ℝ) ≤ ‖d - 4‖ * ‖d - 4‖ + 9 * ‖d - 4‖ := by
    calc (18 : ℝ) = ‖(d - 4) * (d - 4) + 9 * (d - 4)‖ := by
          rw [show (d - 4) * (d - 4) + 9 * (d - 4) = -18 by linear_combination e]; simp
      _ ≤ _ := (norm_add_le _ _).trans (by simp)
  nlinarith [norm_nonneg (d - 4)]

/-- **The forest sum of f3j is dominated near dimension four**: one integrable function bounds
the signed sum of the twelve terms for every complex `d` close to `4`. -/
theorem jSub_dominated : ∃ δ > (0 : ℝ), ∃ g : (Fin 6 → ℝ) → ℝ,
    IntegrableOn g {α | ∀ i, 0 < α i} ∧
      ∀ d : ℂ, ‖d - 4‖ < δ → ∀ α, (∀ i, 0 < α i) → ‖jSub d α‖ ≤ g α := by
  obtain ⟨g₁, i₁, b₁⟩ := dom_Y1
  obtain ⟨g₂, i₂, b₂⟩ := dom_Y2
  obtain ⟨g₃, i₃, b₃⟩ := dom_Y3
  obtain ⟨g₄, i₄, b₄⟩ := dom_Y4
  have hc : ContinuousOn (fun d : ℂ => -(d - 1) * (d - 2) / (8 * ((d + 2) * (d - 1))))
      (Metric.closedBall 4 (1 / 50)) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun d hd => ?_
    exact mul_ne_zero (by norm_num) (den_ne (by rwa [← dist_eq_norm]))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (4 : ℂ) (1 / 50)).exists_bound_of_continuousOn hc
  have eO : {α : Fin 6 → ℝ | ∀ i, 0 < α i} = jdOrth := by ext; exact mem_jdOrth.symm
  refine ⟨1 / 50, by norm_num, fun α => C * (g₁ α + g₂ α + g₃ α + g₄ α), ?_, ?_⟩
  · rw [eO]; exact (((i₁.add i₂).add i₃).add i₄).const_mul C
  intro d hd α h
  have hα := mem_jdOrth.2 h
  have hd' := hd.le
  have h1 := hC d (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hd')
  rw [jSub_eq d (den_ne hd') h, norm_mul]
  refine mul_le_mul h1 ?_ (norm_nonneg _) ((norm_nonneg _).trans h1)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (jdPre_pos h).le]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) (jdPre_pos h).le).trans ?_
  rw [mul_add, mul_add, mul_add]
  exact add_le_add (add_le_add (add_le_add (b₁ d hd' α hα) (b₂ d hd' α hα)) (b₃ d hd' α hα))
    (b₄ d hd' α hα)

/-- The same function bounds the forest sum times a regulator factor with values in `[0, 1]`. -/
theorem jSub_dominated_reg : ∃ δ > (0 : ℝ), ∃ g : (Fin 6 → ℝ) → ℝ,
    IntegrableOn g {α | ∀ i, 0 < α i} ∧
      ∀ ρ : (Fin 6 → ℝ) → ℝ, (∀ α, (∀ i, 0 < α i) → ρ α ∈ Icc (0 : ℝ) 1) →
        ∀ d : ℂ, ‖d - 4‖ < δ → ∀ α, (∀ i, 0 < α i) → ‖(ρ α : ℂ) * jSub d α‖ ≤ g α := by
  obtain ⟨δ, hδ, g, hg, b⟩ := jSub_dominated
  refine ⟨δ, hδ, g, hg, fun ρ hρ d hd α h => ?_⟩
  obtain ⟨h0, h1⟩ := hρ α h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (b d hd α h)

/-! ### Measurability and continuity -/

private theorem measurable_jpJ (s t : ℝ) (l : List ℤ) : Measurable fun α => jpJ s t α l := by
  have mV : Measurable jV := by unfold jV; fun_prop
  have mD : Measurable jdDel := by unfold jdDel jV; fun_prop
  have mB : Measurable (jdB s) := by unfold jdB; fun_prop
  have mW : Measurable (jdW s) := by unfold jdW; fun_prop
  have mC : Measurable (jdC s t) := by unfold jdC; fun_prop
  have mT : Measurable (jdT s t) := by unfold jdT; fun_prop
  unfold jpJ
  split
  · unfold jdMon; fun_prop
  · exact measurable_const

private theorem measurable_jpEv (d : ℂ) (s t : ℝ) (l : LinComb) :
    Measurable fun α => jpEv d s t α l := by
  unfold jpEv
  induction l with
  | nil => simp only [LinComb.eval_nil]; exact measurable_const
  | cons x l ih =>
    simp only [LinComb.eval_cons]
    exact ((measurable_jpJ s t x.1).const_mul _).add ih

theorem measurable_jTerm (S : JForest) (d : ℂ) : Measurable (jTerm S d) := by
  have mV : Measurable jV := by unfold jV; fun_prop
  have mD : Measurable jdDel := by unfold jdDel jV; fun_prop
  have mB : Measurable (jdB (jParS S)) := by unfold jdB; fun_prop
  have mW : Measurable (jdW (jParS S)) := by unfold jdW; fun_prop
  have mC : Measurable (jdC (jParS S) (jParT S)) := by unfold jdC; fun_prop
  have mT : Measurable (jdT (jParS S) (jParT S)) := by unfold jdT; fun_prop
  have mU : Measurable (jForU S) := (mV.mul mW).mul mT
  have mE : Measurable (jForE S) := by unfold jForE jdPhi; fun_prop
  have mp : Measurable fun α : Fin 6 → ℝ => ∏ i, (α i : ℂ) ^ (jNu i - 1) := by
    simp only [pre_eq]; unfold jdPre; fun_prop
  exact ((mp.mul ((Complex.measurable_ofReal.comp mU).pow_const _)).mul
    (Complex.measurable_ofReal.comp (Real.measurable_exp.comp mE.neg))).mul
    (((measurable_jpEv d _ _ _).const_mul _).const_mul _)

/-- The forest sum is measurable, for every `d`. -/
theorem measurable_jSub (d : ℂ) : Measurable (jSub d) := by
  unfold jSub
  induction JForest.all with
  | nil => simp only [List.map_nil, List.sum_nil]; exact measurable_const
  | cons S L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((measurable_jTerm S d).const_mul _).add ih

private theorem continuous_jpF (s t : ℝ) (α : Fin 6 → ℝ) (l : LinComb) :
    Continuous fun d => jpF d s t α l := by
  refine Continuous.mul ?_ (by unfold jdKer; fun_prop)
  unfold jpEv
  induction l with
  | nil => simp only [LinComb.eval_nil]; exact continuous_const
  | cons x l ih =>
    simp only [LinComb.eval_cons]
    exact ((continuous_polyEval x.2).mul continuous_const).add ih

/-- The forest sum is continuous in `d` at dimension four, at every point of the orthant. -/
theorem continuousAt_jSub {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) :
    ContinuousAt (fun d => jSub d α) 4 := by
  have hs (S : JForest) : ContinuousAt (jScale S) 4 := by
    unfold jScale
    refine continuousAt_const.mul ?_
    cases S.hasA
    · exact continuousAt_const
    · exact continuousAt_const.div (by fun_prop) (by norm_num)
  have hT (S : JForest) : ContinuousAt (fun d => jTerm S d α) 4 := by
    simp only [jTerm_eq S _ h]
    exact (((by fun_prop : ContinuousAt (fun d : ℂ => -(d - 1) * (d - 2)) 4).mul (hs S)).mul
      continuousAt_const).mul (continuous_jpF _ _ α _).continuousAt
  unfold jSub
  induction JForest.all with
  | nil => simp only [List.map_nil, List.sum_nil]; exact continuousAt_const
  | cons S L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuousAt_const.mul (hT S)).add ih

end QED.ThreeLoopE.SetEF3j
