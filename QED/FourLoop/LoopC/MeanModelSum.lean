/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.MeanCover
public import QED.FourLoop.LoopC.MeanSlot

/-!
# Group IV(c): the integrable bound of a product

* `momC_eq`: the nine momenta;
* `prodSum`: the product over the momenta of the sums of the factors in a list of choices;
* `integrable_prodSum`: **it is integrable** for the choices of each product;
* `loop_plain_le`, `loop_gain_le`: the factors of the closed loop, with a small power of `1 + ‖l‖`
  and of `1 + t` to spare;
* `exists_outer`: the factors of the open line for given bounds at `k₁` and `k₃`.
-/

@[expose] public section

open MeasureTheory

namespace QED.FourLoop.LoopC

open QED.FourLoop.LoopB.Link (pathElec loopFac slack loopFac_nonneg)

theorem momC_eq (h : Fin 9) (k : Fin 4 → Fin 4 → ℝ) : momC h k =
    (![k 0, k 1, k 1 - k 0, k 3, k 0 + k 3, k 1 + k 3, k 2, k 0 + k 2, k 1 + k 2] :
      Fin 9 → Fin 4 → ℝ) h := by
  fin_cases h <;> funext μ <;> simp [momC, lineC, Fin.sum_univ_four]
  ring

/-! ### Sums over choices -/

/-- The product of the factors of the momenta from the number `h` on. -/
noncomputable def valFrom (k : Fin 4 → Fin 4 → ℝ) : ℕ → List Size → ℝ
  | _, [] => 1
  | h, z :: l => z.fac pathElec (momC (Fin.ofNat 9 h) k) * valFrom k (h + 1) l

/-- The product of the sums of factors of the momenta from the number `h` on. -/
noncomputable def prodSum (k : Fin 4 → Fin 4 → ℝ) : ℕ → List (List Size) → ℝ
  | _, [] => 1
  | h, L :: l => sumFac L (momC (Fin.ofNat 9 h) k) * prodSum k (h + 1) l

theorem prodSum_nonneg (k : Fin 4 → Fin 4 → ℝ) : ∀ (l : List (List Size)) (h : ℕ),
    0 ≤ prodSum k h l
  | [], _ => zero_le_one
  | L :: l, h => mul_nonneg (sumFac_nonneg L _) (prodSum_nonneg k l (h + 1))

theorem prodSum_eq (k : Fin 4 → Fin 4 → ℝ) : ∀ (l : List (List Size)) (h : ℕ),
    prodSum k h l = ((pick l).map (valFrom k h)).sum
  | [], _ => by simp [prodSum, pick, valFrom]
  | L :: l, h => by
    rw [prodSum, prodSum_eq k l (h + 1), pick, sumFac]
    induction L with
    | nil => simp
    | cons z L ih =>
      rw [List.map_cons, List.sum_cons, add_mul, ih, List.flatMap_cons, List.map_append,
        List.sum_append]
      congr 1
      rw [List.map_map, ← List.sum_map_mul_left]
      rfl

theorem length_of_mem_pick {α : Type*} : ∀ {l : List (List α)} {z : List α}, z ∈ pick l →
    z.length = l.length
  | [], z, h => by
    rw [pick, List.mem_singleton] at h
    rw [h]
    rfl
  | L :: l, z, h => by
    simp only [pick, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, -, y, hy, rfl⟩ := h
    simp [length_of_mem_pick hy]

theorem valFrom_eq (k : Fin 4 → Fin 4 → ℝ) (z : List Size) (hz : z.length = 9) :
    valFrom k 0 z = ∏ i : Fin 9, (z.getD i.val (.large 0)).fac pathElec (momC i k) := by
  match z, hz with
  | [a, b, c, d, e, f, g, h, i], _ =>
    simp only [valFrom, Fin.prod_univ_succ, Fin.prod_univ_zero]
    rfl

/-- **The bound is integrable** for the choices of each product. -/
theorem integrable_prodSum {τ : List (QED.DimReg.FormalTrace.Factor Mom) × Term} (h : IsTerm τ)
    {f : List (List Size)} (hf : f ∈ families (rawOf τ) (loopPow τ)) :
    Integrable fun k => prodSum k 0 f := by
  have hlen : f.length = 9 := by
    simp only [families, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> rfl
  have key : ∀ L : List (List Size), (∀ z ∈ L, z ∈ pick f) →
      Integrable fun k => (L.map (valFrom k 0)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons z L ih =>
      intro hL
      have hz := hL z (by simp)
      obtain ⟨l, hl, hok⟩ := covered_of_isTerm h f hf z hz
      have hz9 := (length_of_mem_pick hz).trans hlen
      have h1 := integrable_sizes weight_pathElec hl (z := fun i => z.getD i.val (.large 0))
        fun i => by
          have hi : i.val < z.length := by rw [hz9]; exact i.2
          have e : z.getD i.val (.large 0) = z[i.val] := by simp [List.getD, hi]
          rw [e]
          exact hok i hi
      simp only [List.map_cons, List.sum_cons]
      refine Integrable.add (h1.congr (.of_forall fun k => ?_)) (ih fun y hy => hL y (by simp [hy]))
      exact (valFrom_eq k z hz9).symm
  simp only [prodSum_eq]
  exact key _ fun _ hz => hz

/-! ### The closed loop -/

/-- The power that is left over for the growth of the momenta. -/
noncomputable def spare : ℝ := 1 / 400

theorem one_le_loopFac (p : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    ((1 + ‖v‖ + t) ^ p)⁻¹ ≤ loopFac p v := by
  have hv := norm_nonneg v
  by_cases hp : p = 0
  · simp [loopFac, hp]
  · rw [loopFac, ite_eq_right hp]
    have h1 : (1 + ‖v‖) ^ p ≤ (1 + ‖v‖ + t) ^ p :=
      pow_le_pow_left₀ (by positivity) (by linarith) p
    calc _ ≤ ((1 + ‖v‖) ^ p)⁻¹ := inv_anti₀ (by positivity) h1
      _ = (1 + ‖v‖) ^ (-(p : ℝ)) := by rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [slack])

/-- A power with a large base takes the growth of two smaller bases. -/
theorem pow_spare {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hac : a ≤ c) (hbc : b ≤ c) {p q : ℕ}
    (hq : 1 ≤ q) (hpq : q ≤ p) :
    (c ^ p)⁻¹ * (a ^ spare * b ^ spare) ≤ a ^ (slack - q) := by
  have hc : 1 ≤ c := ha.trans hac
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (q : ℝ) ≤ p := by exact_mod_cast hpq
  have s0 : 0 ≤ spare := by norm_num [spare]
  calc _ ≤ (c ^ p)⁻¹ * (c ^ spare * c ^ spare) := by gcongr
    _ = c ^ (-(p : ℝ) + (spare + spare)) := by
      rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith), Real.rpow_neg (by linarith),
        Real.rpow_natCast]
    _ ≤ c ^ (slack - q) := Real.rpow_le_rpow_of_exponent_le hc (by
      norm_num [slack, spare]
      linarith)
    _ ≤ a ^ (slack - q) := Real.rpow_le_rpow_of_nonpos (by linarith) hac (by
      norm_num [slack]
      linarith)

/-- The lines of the closed loop. -/
theorem loop_plain_le (p : Fin 3 → ℕ) (hp : 1 ≤ p 0) (a b c : Fin 4 → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (((1 + ‖a‖ + t) ^ p 0)⁻¹ * ((1 + ‖b‖ + t) ^ p 1)⁻¹ * ((1 + ‖c‖ + t) ^ p 2)⁻¹) *
      ((1 + ‖a‖) ^ spare * (1 + t) ^ spare) ≤
        loopFac (p 0) a * (loopFac (p 1) b * loopFac (p 2) c) := by
  have ha := norm_nonneg a
  have h1 := pow_spare (a := 1 + ‖a‖) (b := 1 + t) (c := 1 + ‖a‖ + t) (by linarith) (by linarith)
    (by linarith) (by linarith) hp le_rfl
  have h2 : loopFac (p 0) a = (1 + ‖a‖) ^ (slack - (p 0 : ℕ)) := by
    rw [loopFac, ite_eq_right (by omega)]
  have h3 := one_le_loopFac (p 1) b t ht
  have h4 := one_le_loopFac (p 2) c t ht
  calc _ = (((1 + ‖a‖ + t) ^ p 0)⁻¹ * ((1 + ‖a‖) ^ spare * (1 + t) ^ spare)) *
        (((1 + ‖b‖ + t) ^ p 1)⁻¹ * ((1 + ‖c‖ + t) ^ p 2)⁻¹) := by ring
    _ ≤ _ := by
      rw [h2]
      exact mul_le_mul h1 (mul_le_mul h3 h4 (by positivity) (loopFac_nonneg _ _)) (by positivity)
        (by positivity)

/-- The mean of the closed loop. -/
theorem loop_gain_le {a : Fin 4 → ℝ} {t L : ℝ} (ht : 0 ≤ t) (ha : ‖a‖ ≤ L) (hL : t ≤ L) :
    ((1 + L) ^ 6)⁻¹ * ((1 + ‖a‖) ^ spare * (1 + t) ^ spare) ≤ loopFac 5 a := by
  have h0 := norm_nonneg a
  rw [loopFac, ite_eq_right (by norm_num)]
  exact pow_spare (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
    (by norm_num)

/-! ### The open line -/

/-- **The factors of the open line** for given bounds at `k₁` and `k₃`, with powers of the lengths
of `k₁`, `k₃` and `r` to spare. -/
theorem outer_assemble {S C B : Fin 6 → ℝ} {g x y z θ θ' A A' : ℝ} (hS : ∀ h, 0 ≤ S h)
    (hC : ∀ h, 0 ≤ C h) (hB : ∀ h, 0 ≤ B h) (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (hA : 0 ≤ A)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h0 : θ * (S 0 * x) ≤ C 0 * A)
    (h1 : θ' * (S 1 * y) ≤ C 1 * A') (h2 : S 2 ≤ C 2 * B 2) (h3 : S 3 * z ≤ C 3 * B 3)
    (h4 : S 4 ≤ C 4 * B 4) (h5 : S 5 ≤ C 5 * B 5) (hg : g ≤ x * y * z) :
    θ * θ' * ((∏ h, S h) * g) ≤
      (∏ h, C h) * (A * (A' * (B 2 * (B 3 * (B 4 * B 5))))) := by
  have hP : 0 ≤ ∏ h, S h := Finset.prod_nonneg fun h _ => hS h
  have hA' : 0 ≤ C 1 * A' := (mul_nonneg hθ' (mul_nonneg (hS 1) hy)).trans h1
  calc _ ≤ θ * θ' * ((∏ h, S h) * (x * y * z)) := by gcongr
    _ = (θ * (S 0 * x)) * ((θ' * (S 1 * y)) * (S 2 * ((S 3 * z) * (S 4 * S 5)))) := by
      rw [Fin.prod_univ_six]; ring
    _ ≤ (C 0 * A) * ((C 1 * A') * ((C 2 * B 2) * ((C 3 * B 3) * ((C 4 * B 4) * (C 5 * B 5))))) := by
      have s2 := hS 2
      have s3 := mul_nonneg (hS 3) hz
      have s4 := hS 4
      have s5 := hS 5
      have c0 := mul_nonneg (hC 0) hA
      have c2 := mul_nonneg (hC 2) (hB 2)
      have c3 := mul_nonneg (hC 3) (hB 3)
      have c4 := mul_nonneg (hC 4) (hB 4)
      have t1 := mul_nonneg hθ' (mul_nonneg (hS 1) hy)
      gcongr
    _ = _ := by rw [Fin.prod_univ_six]; ring

end QED.FourLoop.LoopC

end
