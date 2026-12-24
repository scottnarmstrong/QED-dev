/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansionEuler
public import QED.ThreeLoopE.SetEI1TabWB2Def

/-!
# Tables of side B: derivative in `s` and expansions along rays

* `i1TabSum_hasDerivAt`: the derivative of a table in `s` is a sum over the outermost letters of
  the kernel times the table with that letter removed (`i1BStrip`);
* `i1TabSum_mem`: with `s = exp X` and `g = g(Y)`, a table is in the class `WexpMem M` if its
  letters are, and if `log g = ± Y + const` up to an exponentially small error.
-/

@[expose] public section

open Real Set QED.Polylog Filter Topology

namespace QED.ThreeLoopE

/-- The terms whose word in `s` starts with the letter `l`, with this letter removed. -/
def i1BStrip (l : ℕ) (T : List I1TabTerm) : List I1TabTerm :=
  T.filterMap fun c => match c.2.2.2.1 with
    | [] => none
    | a :: v => if a = l then some (c.1, c.2.1, c.2.2.1, v, c.2.2.2.2) else none

/-- All letters of the words in `s` are below `N`. -/
def i1BLetters (N : ℕ) (T : List I1TabTerm) : Prop := ∀ c ∈ T, ∀ a ∈ c.2.2.2.1, a < N

instance (N : ℕ) (T : List I1TabTerm) : Decidable (i1BLetters N T) := by
  unfold i1BLetters; infer_instance

variable {S G : ℕ → ℝ} {N : ℕ} {T : List I1TabTerm} {s g : ℝ}

theorem i1TabSum_nil : i1TabSum S G [] s g = 0 := rfl

theorem i1TabSum_cons (c : I1TabTerm) (T : List I1TabTerm) :
    i1TabSum S G (c :: T) s g = (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
      mword (c.2.2.2.1.map S) s * mword (c.2.2.2.2.map G) g + i1TabSum S G T s g := by
  simp [i1TabSum]

theorem i1TabSum_append (T U : List I1TabTerm) :
    i1TabSum S G (T ++ U) s g = i1TabSum S G T s g + i1TabSum S G U s g := by
  simp [i1TabSum]

/-- **The derivative of a table in `s`.** -/
theorem i1TabSum_hasDerivAt (hS : ∀ a < N, 0 ≤ S a) (hT : i1BLetters N T) (hs : 0 < s) :
    HasDerivAt (fun s => i1TabSum S G T s g)
      (∑ l ∈ Finset.range N, (s + S l)⁻¹ * i1TabSum S G (i1BStrip l T) s g) s := by
  induction T with
  | nil => simpa [i1TabSum, i1BStrip] using hasDerivAt_const s (0 : ℝ)
  | cons c T ih =>
    obtain ⟨n, d, k, v, w⟩ := c
    have h1 := ih fun c hc => hT c (List.mem_cons_of_mem _ hc)
    have hv : ∀ a ∈ v, a < N := hT _ List.mem_cons_self
    simp only [i1TabSum_cons]
    cases v with
    | nil =>
      refine ((hasDerivAt_const s ((n : ℝ) / d * i1WB2Const k * 1 * mword (w.map G) g)).add
        h1).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun x => by simp [mword])
      simp [i1BStrip]
    | cons a v =>
      have h2 := mword_hasDerivAt (a := S a) (w := v.map S) (fun r hr => by
        rw [← List.map_cons] at hr
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
        exact hS b (hv b hb)) hs
      refine (((h2.const_mul ((n : ℝ) / d * i1WB2Const k)).mul_const (mword (w.map G) g)).add
        h1).congr_deriv ?_
      have h3 (l : ℕ) : i1TabSum S G (i1BStrip l ((n, d, k, a :: v, w) :: T)) s g =
          (if l = a then (n : ℝ) / d * i1WB2Const k * mword (v.map S) s * mword (w.map G) g
            else 0) + i1TabSum S G (i1BStrip l T) s g := by
        by_cases h : l = a
        · subst h
          simp [i1BStrip, i1TabSum_cons]
        · simp [i1BStrip, h, Ne.symm h]
      simp only [h3, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_range, hv a List.mem_cons_self, ↓reduceIte]
      ring

/-! ### Class membership -/

variable {M : Set ℝ}

/-- A measurable function of `Y` that is a polynomial up to an exponentially small error. -/
theorem wexpMem_of_near (h0 : 0 ∈ M) {r : ℝ → ℝ} (hm : Measurable r) {p : Polynomial ℝ}
    (h : ReparNear r p) : WexpMem M fun _ Y => r Y := by
  obtain ⟨ε, C, hε, _, h⟩ := h
  refine ((WexpMem.poly_right h0 p 0 1).add (.small (neg_lt_zero.2 hε) (.of_poly (.mono 0
    (fun Y => r Y - p.eval Y) (hm.sub p.continuous.measurable) C fun Y hY => ?_)))).congr
    fun X Y _ => by simp
  simpa only [neg_mul] using h Y hY

/-- Words with fixed letters at a point `g(Y)` with `log g(Y) = ς Y + const` approximately. -/
theorem mword_near {w : List ℝ} (hw : ∀ r ∈ w, r = 0 ∨ 0 < r) {γ : ℝ → ℝ} (hγ : ∀ Y, 0 < γ Y)
    (hm : Measurable γ) {ς c : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hn : ReparNear (fun Y => log (γ Y)) (.C ς * .X + .C c)) :
    Measurable (fun Y => mword w (γ Y)) ∧ ∃ p, ReparNear (fun Y => mword w (γ Y)) p := by
  have h1 : WexpE fun T => mword w (exp T) := by
    have := (wexp_word (M := {0}) (mem_singleton 0) (w := w.map fun r _ => r) fun f hf => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
      rcases hw r hr with h | h
      · exact .inl fun _ _ => h
      · exact .inr ⟨0, mem_singleton 0, measurable_const, r, r, 0, 1, h, h, le_rfl, one_pos,
          fun Y _ => by simp⟩).restrict
    simpa only [List.map_map, Function.comp_def, List.map_id'] using this
  have hc : Continuous fun T => mword w (exp T) := WexpFam.cont h1 0 le_rfl
  have e : (fun Y => mword w (γ Y)) = fun Y => mword w (exp (log (γ Y))) :=
    funext fun Y => by rw [exp_log (hγ Y)]
  rw [e]
  refine ⟨hc.measurable.comp (measurable_log.comp hm), ?_⟩
  obtain ⟨P, Q, ⟨e₁, he₁, h2⟩, e₂, he₂, h3⟩ := h1.expansion
  obtain ⟨R, δ, C, hδ, hC, hR⟩ : ∃ (R : Polynomial ℝ) (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ T, |mword w (exp T) - R.eval T| ≤ C * exp (-(δ * (ς * T))) := by
    rcases hς with rfl | rfl
    · obtain ⟨C, hC, h⟩ := h3 _ (half_pos he₂) (half_lt_self he₂)
      exact ⟨Q, _, C, half_pos he₂, hC, fun T => by simpa using h T 0 le_rfl⟩
    · obtain ⟨C, hC, h⟩ := h2 _ (half_pos he₁) (half_lt_self he₁)
      exact ⟨P, _, C, half_pos he₁, hC, fun T => by simpa using h T 0 le_rfl⟩
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  refine ⟨R.comp (.C ς * .X + .C c), ?_⟩
  obtain ⟨ε₁, C₁, k1, k2, k3⟩ := hn
  have k4 : ReparNear (fun Y => mword w (exp (log (γ Y))) - R.eval (log (γ Y))) 0 := by
    refine ⟨δ, C * exp (δ * (|c| + C₁)), hδ, by positivity, fun Y hY => ?_⟩
    rw [Polynomial.eval_zero, sub_zero]
    refine (hR _).trans ?_
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
    have k5 := k3 Y hY
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at k5
    have k6 : C₁ * exp (-(ε₁ * Y)) ≤ C₁ :=
      mul_le_of_le_one_right k2 (exp_le_one_iff.2 (by nlinarith))
    have k7 : ς * (log (γ Y) - (ς * Y + c)) = ς * log (γ Y) - Y - ς * c := by
      linear_combination (-Y) * hς2
    have habs : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
    have k8 : |ς * (log (γ Y) - (ς * Y + c))| ≤ C₁ := by
      rw [abs_mul, habs, one_mul]; exact k5.trans k6
    have k9 : |ς * c| = |c| := by rw [abs_mul, habs, one_mul]
    have k10 : Y - |c| - C₁ ≤ ς * log (γ Y) := by
      rw [k7] at k8
      linarith [(abs_le.1 k8).1, neg_abs_le (ς * c)]
    nlinarith
  have k5 := k4.add (ReparNear.comp ⟨ε₁, C₁, k1, k2, k3⟩ R)
  simpa using k5

/-- **A table is in the class.** -/
theorem i1TabSum_mem (h0 : 0 ∈ M) {S : ℕ → ℝ → ℝ} {γ : ℝ → ℝ} (hγ : ∀ Y, 0 < γ Y)
    (hm : Measurable γ) {ς c : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hn : ReparNear (fun Y => log (γ Y)) (.C ς * .X + .C c))
    (hS : ∀ a < N, (∀ Y, 0 ≤ Y → S a Y = 0) ∨ ∃ m ∈ M, WexpLetter m (S a))
    (hG : ∀ b, G b = 0 ∨ 0 < G b) (hT : i1BLetters N T) :
    WexpMem M fun X Y => i1TabSum (S · Y) G T (exp X) (γ Y) := by
  unfold i1TabSum
  refine WexpMem.list_sum h0 T fun q hq => ?_
  have h1 := wexp_word h0 (w := q.2.2.2.1.map S) fun f hf => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
    exact hS a (hT q hq a ha)
  obtain ⟨h2, p, h3⟩ := mword_near (w := q.2.2.2.2.map G) (fun r hr => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hr
    exact hG b) hγ hm hς hn
  refine ((h1.mul (wexpMem_of_near h0 h2 h3)).mul_const
    ((q.1 : ℝ) / q.2.1 * i1WB2Const q.2.2.1)).congr fun X Y _ => ?_
  simp only [List.map_map, Function.comp_def]
  ring

end QED.ThreeLoopE

end
