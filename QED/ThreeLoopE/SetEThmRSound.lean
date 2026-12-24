/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRTree
public import QED.ThreeLoopE.SetEThmRFst
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the checker: Theorem R

`dominated`: if the rays, the cones and the tree pass the checks, the density is bounded by
`C * SetEPC.pMaj δ` for every positive parameter vector and all complex `d` with `‖d - 4‖ ≤ p / q`,
with one constant `C`. The checks are separate hypotheses, so they can be evaluated in separate
modules.
-/

public section

open Finset

namespace QED.ThreeLoopE.ThmR

/-! ### Masks and orders -/

theorem maskOf_spec {v : List ℤ} {o : ℤ} (p : Poly) : ∀ k, maskOf v o p = some k →
    (∀ m ∈ p, o ≤ idot m.1 v) ∧
      ∀ i, k.testBit i = true → ∃ m, p[i]? = some m ∧ idot m.1 v = o := by
  induction p with
  | nil => intro k h; obtain rfl : 0 = k := by simpa [maskOf] using h
           simp
  | cons m p ih =>
    intro k h
    rw [maskOf] at h
    cases hr : maskOf v o p with
    | none => simp [hr] at h
    | some r =>
      obtain ⟨h1, h2⟩ := ih r hr
      simp only [hr] at h
      split_ifs at h with h3 h4
      · obtain rfl : 2 * r + 1 = k := by simpa using h
        refine ⟨by simpa [h3] using h1, fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨m, rfl, h3⟩
        | succ i =>
          rw [Nat.testBit_succ, show (2 * r + 1) / 2 = r by lia] at hi
          simpa using h2 i hi
      · obtain rfl : 2 * r = k := by simpa using h
        refine ⟨by simpa [h4.le] using h1, fun i hi => ?_⟩
        cases i with
        | zero => simp [Nat.testBit_zero] at hi
        | succ i =>
          rw [Nat.testBit_succ, show 2 * r / 2 = r by lia] at hi
          simpa using h2 i hi

theorem masksOK_spec {v : List ℤ} (P : List Poly) : ∀ os ks, masksOK v P os ks = true →
    ∀ k < P.length, maskOf v (os.getD k 0) (P.getD k []) = some (ks.getD k 0) := by
  induction P with
  | nil => intro _ _ _ k hk; simp at hk
  | cons p P ih =>
    intro os ks h k hk
    cases os with
    | nil => simp [masksOK] at h
    | cons o os =>
      cases ks with
      | nil => simp [masksOK] at h
      | cons c ks =>
        simp only [masksOK, Bool.and_eq_true, beq_iff_eq] at h
        cases k with
        | zero => simpa using h.1
        | succ k => simpa using ih os ks h.2 k (by simpa using hk)

theorem ordsOK_spec {v : List ℤ} (A : List (Poly × ℕ)) : ∀ os, ordsOK v A os = true →
    ∀ a, ∀ m ∈ (A.getD a ([], 0)).1, os.getD a 0 ≤ idot m.1 v := by
  induction A with
  | nil => intro _ _ a m hm; simp at hm
  | cons p A ih =>
    intro os h a m hm
    cases os with
    | nil => simp [ordsOK] at h
    | cons o os =>
      simp only [ordsOK, Bool.and_eq_true] at h
      cases a with
      | zero => simpa using List.all_eq_true.1 h.1 m (by simpa using hm)
      | succ a => simpa using ih os h.2 a m (by simpa using hm)

theorem masks_spec (rs : List Ray) : ∀ k i, ((masks rs).getD k 0).testBit i = true →
    ∀ r ∈ rs, (r.ms.getD k 0).testBit i = true := by
  have land : ∀ (a b : List ℕ) (k i : ℕ), ((zland a b).getD k 0).testBit i = true →
      (a.getD k 0).testBit i = true ∧ (b.getD k 0).testBit i = true := by
    intro a
    induction a with
    | nil => intro b k i h; simp [zland] at h
    | cons x a ih =>
      intro b k i h
      cases b with
      | nil => simp [zland] at h
      | cons y b =>
        cases k with
        | zero =>
          have h : (x &&& y).testBit i = true := h
          simpa [Nat.testBit_land] using h
        | succ k => simpa using ih b k i (by simpa [zland] using h)
  induction rs with
  | nil => intro k i _ r hr; simp at hr
  | cons r rs ih =>
    intro k i h r' hr'
    cases rs with
    | nil => obtain rfl : r' = r := by simpa using hr'
             exact h
    | cons s rs =>
      obtain ⟨h1, h2⟩ := land _ _ k i h
      rcases List.mem_cons.1 hr' with rfl | h3
      · exact h1
      · exact ih k i h2 r' h3

/-! ### From the checks to the hypotheses of the cone bound -/

variable {n : ℕ} {S : Data} {R : List Ray}

/-- What `Data.wfOK` says. -/
theorem wf_spec (h : S.wfOK n = true) : S.nu.length = n ∧ (∀ a ∈ S.nu, 1 ≤ a) ∧
    (∀ k, ∀ m ∈ S.p k, 0 < m.2) ∧ (∀ a, (S.at a).2 < S.P.length) ∧ ∀ X ∈ S.terms, S.Wf X ∧
      ∀ m ∈ X.num, ∀ p ∈ m.2, p.1 < S.atoms.length := by
  simp only [Data.wfOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hA : ∀ a, (S.at a).2 < S.P.length := by
    intro a
    rw [Data.at, List.getD]
    cases ha : S.atoms[a]? with
    | none => simpa using h4
    | some x => exact h5 x (List.mem_of_getElem? ha)
  refine ⟨h1, h2, fun k m hm => ?_, hA, fun X hX => ?_⟩
  · rw [Data.p, List.getD] at hm
    cases hk : S.P[k]? with
    | none => simp [hk] at hm
    | some x => exact h3 x (List.mem_of_getElem? hk) m (by simpa [hk] using hm)
  · obtain ⟨⟨h7, h8⟩, h9⟩ := h6 X hX
    exact ⟨⟨h7, h8, fun _ _ _ _ => hA _⟩, h9⟩

/-- A radius for the discs. -/
theorem exists_rad (S : Data) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ k, ρ * cs (S.p k) ≤ 1 / 4 := by
  set A : ℝ := 1 + ∑ k ∈ range S.P.length, cs (S.p k)
  have h0 := sum_nonneg fun k (_ : k ∈ range S.P.length) => cs_nonneg (S.p k)
  have hA : 1 ≤ A := by simp only [A]; linarith
  refine ⟨1 / (4 * A), by positivity, by rw [div_le_one (by positivity)]; linarith, fun k => ?_⟩
  have h1 : cs (S.p k) ≤ A := by
    by_cases hk : k < S.P.length
    · have := single_le_sum (f := fun k => cs (S.p k)) (fun k _ => cs_nonneg _) (mem_range.2 hk)
      simp only [A]; linarith
    · rw [Data.p, List.getD, List.getElem?_eq_none (not_lt.1 hk)]
      exact le_trans (by simp [cs]) (zero_le_one.trans hA)
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem l1_le (n : ℕ) : ∀ v : List ℤ, ∑ i ∈ range n, |(v.getD i 0 : ℝ)| ≤
    ((v.foldr (fun x s => |x| + s) 0 : ℤ) : ℝ) := by
  have nn : ∀ v : List ℤ, 0 ≤ v.foldr (fun x s => |x| + s) 0 := by
    intro v; induction v with
    | nil => simp
    | cons a v ih => rw [List.foldr_cons]; positivity
  induction n with
  | zero => intro v; simpa using (Int.cast_nonneg (nn v) : (0 : ℝ) ≤ _)
  | succ n ih =>
    intro v
    cases v with
    | nil => simp
    | cons a v =>
      rw [sum_range_succ', List.foldr_cons]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      push_cast
      linarith [ih v]

variable (hw : S.wfOK n = true) (hF : R.all S.rayF = true) 
  (hV : ∀ r ∈ R, S.rayV r = true ∨ ∃ f, S.rayV1 r f = true)

include hw hF

/-- (F) on a simplex spanned by rays of a cone. -/
theorem geo_of_check {c : Cone} (hc : S.coneOK R c = true) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    (hρ : ∀ k, ρ * cs (S.p k) ≤ 1 / 4) {sx : Fin n → ℕ} (hs : ∀ j, sx j ∈ c.rs) :
    Geo S (fun j => R.getD (sx j) ray0) ρ := by
  obtain ⟨-, -, hpos, -, -⟩ := wf_spec hw
  simp only [Data.coneOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, -⟩, -⟩, -⟩ := hc
  have mem : ∀ k ∈ c.rs, R.getD k ray0 ∈ R := fun k hk => by
    rw [List.getD, List.getElem?_eq_getElem (c1 k hk)]; exact List.getElem_mem _
  have rF : ∀ r ∈ R, masksOK r.v S.P r.oP r.ms = true ∧ ordsOK r.v S.atoms r.oN = true :=
    fun r hr => by simpa [Data.rayF] using List.all_eq_true.1 hF r hr
  have mk : ∀ k ∈ c.rs, ∀ l < S.P.length, _ := fun k hk l hl =>
    maskOf_spec _ _ (masksOK_spec _ _ _ (rF _ (mem k hk)).1 l hl)
  refine ⟨h0, h1, hρ, fun k m hm j => ?_, hpos, fun k hk => ?_, fun a m hm j =>
    ordsOK_spec _ _ (rF _ (mem _ (hs j))).2 a m hm⟩
  · by_cases hk : k < S.P.length
    · exact (mk _ (hs j) k hk).1 m hm
    · simp [Data.p, List.getD, List.getElem?_eq_none (not_lt.1 hk)] at hm
  · have hk' := c2.symm ▸ hk
    have h2 : (masks (c.rs.map fun i => R.getD i ray0)).getD k 0 ≠ 0 := by
      rw [List.getD, List.getElem?_eq_getElem hk']; exact c3 _ (List.getElem_mem _)
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h2
    have h3 : ∀ l ∈ c.rs, ∃ m, (S.p k)[i]? = some m ∧ idot m.1 (R.getD l ray0).v =
        (R.getD l ray0).oP.getD k 0 := fun l hl =>
      (mk l hl k hk).2 i (masks_spec _ k i hi _ (List.mem_map.2 ⟨l, hl, rfl⟩))
    obtain ⟨l, hl⟩ : ∃ l, l ∈ c.rs := by
      by_contra h
      have : c.rs = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => h ⟨l, hl⟩
      simp [this, masks] at h2
    obtain ⟨m, hm, -⟩ := h3 l hl
    refine ⟨m, List.mem_of_getElem? hm, fun j => ?_⟩
    obtain ⟨m', hm', e⟩ := h3 _ (hs j)
    obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
    exact e

include hV

/-- The bound on a simplex spanned by rays of a cone. -/
theorem simplex_bound {p q a b : ℕ} (hq : 0 < q) (hb : 0 < b)
    (hM : R.all (S.margOK p q a b) = true) (hl : (R.all fun r => decide (r.v.length ≤ n)) = true)
    {c : Cone} (hc : S.coneOK R c = true) {sx : Fin n → ℕ} (hs : ∀ j, sx j ∈ c.rs) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ (p / q : ℝ) → ∀ α : Fin n → ℝ, (∀ i, 0 < α i) →
      ∀ s : Fin n → ℝ, (∀ j, 0 ≤ s j) →
      (∀ i : Fin n, -Real.log (α i) = ∑ j, s j * (R.getD (sx j) ray0).v.getD i 0) →
      ‖S.dens d α‖ ≤ K * SetEPC.pMaj (a / b) α := by
  obtain ⟨ρ, h0, h1, hρ⟩ := exists_rad S
  have g := geo_of_check hw hF hc h0 h1 hρ hs
  obtain ⟨w1, w2, -, hA, w5⟩ := wf_spec hw
  simp only [Data.coneOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, List.isPerm_iff] at hc
  obtain ⟨⟨⟨⟨⟨c1, -⟩, -⟩, c4⟩, c5⟩, c6⟩ := hc
  have mem : ∀ j, R.getD (sx j) ray0 ∈ R := fun j => by
    rw [List.getD, List.getElem?_eq_getElem (c1 _ (hs j))]; exact List.getElem_mem _
  have mem' : ∀ j, R.getD (sx j) ray0 ∈ c.rs.map fun i => R.getD i ray0 := fun j =>
    List.mem_map.2 ⟨_, hs j, rfl⟩
  obtain ⟨σ, rV⟩ : ∃ σ : Fin n → ℕ, ∀ j, let r := R.getD (sx j) ray0
      ((∀ X ∈ S.terms, r.flat X = true ∨ ∀ m ∈ X.num, 0 ≤ S.oM r X m.2 + σ j) ∧
        r.rep.length = S.atoms.length ∧ S.repOK r 0 r.rep = true ∧
        ∀ c ∈ r.cls, S.classOK r (σ j) c = true) ∧ 
          (σ j = 0 ∨ σ j = 1 ∧ ∃ f, S.rayV1 r f = true) := by
    refine ⟨fun j => if S.rayV (R.getD (sx j) ray0) = true then 0 else 1, fun j => ?_⟩
    by_cases h : S.rayV (R.getD (sx j) ray0) = true
    · simp only [h, ite_true]
      simp only [Data.rayV, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        beq_iff_eq] at h
      exact ⟨⟨by simpa using h.1.1.1, h.1.1.2, h.1.2, h.2⟩, .inl trivial⟩
    · obtain ⟨f, hf⟩ := (hV _ (mem j)).resolve_left h
      simp only [h]
      refine ⟨?_, .inr ⟨rfl, f, hf⟩⟩
      simp only [Data.rayV1, Data.class1OK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, beq_iff_eq] at hf
      exact ⟨by simpa using hf.1.1.1.1, hf.1.1.1.2, hf.1.1.2, fun c hc => (hf.2 c hc).1.1.1⟩
  have good : ∀ X ∈ S.terms, Good S (fun j => R.getD (sx j) ray0) σ X := fun X hX =>
    ⟨(w5 X hX).1, fun e he => (c4 X hX e he).imp (fun h j => h _ (mem' j)) fun h j => h _ (mem' j),
      fun j hj => ((rV j).1.1 X hX).resolve_left (Bool.ne_true_of_eq_false hj)⟩
  have tmem : ∀ k < S.terms.length, S.tm k ∈ S.terms := fun k hk => by
    rw [Data.tm, List.getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
  refine cone_bound (σ := σ) (V := fun j =>
      (((R.getD (sx j) ray0).v.foldr (fun x s => |x| + s) 0 : ℤ) : ℝ)) g (by positivity) w1 w2
    (fun j => by simpa using List.all_eq_true.1 hl _ (mem j))
    (fun j => by rw [← sum_range fun i => |((R.getD (sx j) ray0).v.getD i 0 : ℝ)|]; exact l1_le _ _)
    (c.gr.map fun G => G.map S.tm) ?_ fun G₁ hG₁ => ?_
  · rw [← List.map_flatten]
    refine (c5.map _).trans (List.Perm.of_eq (List.ext_getElem (by simp) fun k h2 h3 => ?_))
    simp [Data.tm, List.getD, List.getElem?_eq_getElem h3]
  obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hG₁
  have lt : ∀ k ∈ G, k < S.terms.length := fun k hk =>
    List.mem_range.1 (c5.subset (List.mem_flatten.2 ⟨G, hG, hk⟩))
  rcases G with _ | ⟨k₀, G⟩
  · exact ⟨fun _ => true, fun _ => 0, by simp, by simp, by simp, by simp, by simp, by simp⟩
  set g₀ := k₀ :: G
  have k0 : k₀ ∈ g₀ := by simp [g₀]
  have cg := c6 g₀ hG
  simp only [Data.grpOK, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    List.isPerm_iff] at cg
  have cg := fun j => cg _ (mem' j)
  refine ⟨fun j => (R.getD (sx j) ray0).flat (S.tm k₀), fun j =>
    (R.getD (sx j) ray0).oP.getD (S.tm k₀).u 0, fun X hX => ?_, fun X hX j => ?_, fun X hX j => ?_,
    fun j hj => ?_, fun d z i hi hz hn => ?_, fun d z i hi hz hn => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hX; exact good _ (tmem k (lt k hk))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hX; exact ((cg j).1 k hk).1
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hX; exact ((cg j).1 k hk).2
  · have h2 := List.all_eq_true.1 (List.all_eq_true.1 hM _ (mem j)) _ (tmem k₀ (lt k₀ k0))
    simp only [hj, Bool.false_or, decide_eq_true_eq] at h2
    have h3 : (2 * (q : ℝ) * a * (((R.getD (sx j) ray0).v.foldr (fun x s => |x| + s) 0 : ℤ) : ℝ) +
        b * p * |((R.getD (sx j) ray0).oP.getD (S.tm k₀).u 0 : ℝ)| ≤ 2 * q * b) := by
      exact_mod_cast h2
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [← sub_nonneg]
    have e : ∀ x y : ℝ, 1 - (a / b * x + y * (p / q) / 2) =
        (2 * q * b - (2 * q * a * x + b * p * y)) / (2 * q * b) := fun x y => by field_simp
    rw [e]
    exact div_nonneg (sub_nonneg.2 h3) (by positivity)
  · have h2 := (cg i).2.resolve_left (Bool.ne_true_of_eq_false hi)
    have h3 : ∀ L : List (List ℕ), (∀ C ∈ L, C ∈ (R.getD (sx i) ray0).cls ∧ ∀ k ∈ C, k ∈ g₀) →
        (L.flatten.map fun k => S.rtm (fun j => R.getD (sx j) ray0) σ (S.tm k) d
          (Function.update z i 0)).sum = 0 := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons C L ih =>
        intro h
        obtain ⟨h4, h5⟩ := h C (by simp)
        rw [List.flatten_cons, List.map_append, List.sum_append,
          ih fun C' h' => h C' (by simp [h']), add_zero]
        refine class_van g hz hn hA (rV i).1.2.2.1 C ((rV i).1.2.2.2 C h4) (fun k hk => ?_) _
          (fun k hk j => ((cg j).1 k (h5 k hk)).2) d
        have h6 := w5 _ (tmem k (lt k (h5 k hk)))
        exact ⟨fun e he => (h6.1.2.1 e he).2, by rw [(rV i).1.2.1]; exact h6.2⟩
    have h4 := h3 ((R.getD (sx i) ray0).cls.filter fun c => c.all g₀.contains) fun C hC =>
      ⟨(List.mem_filter.1 hC).1, fun k hk => by
      simpa using List.all_eq_true.1 (List.mem_filter.1 hC).2 k hk⟩
    rw [List.map_map, ← (h2.map _).sum_eq]
    exact h4
  · refine (rV i).2.imp_right fun h => ⟨h.1, ?_⟩
    obtain ⟨hσ, f, hf⟩ := h
    have h2 := (cg i).2.resolve_left (Bool.ne_true_of_eq_false hi)
    simp only [Data.rayV1, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hf
    have h3 : ∀ L : List (List ℕ), (∀ C ∈ L, C ∈ (R.getD (sx i) ray0).cls ∧ ∀ k ∈ C, k ∈ g₀) →
        HasDerivAt (fun w => (L.flatten.map fun k => S.rtm (fun j => R.getD (sx j) ray0) σ (S.tm k)
          d (Function.update z i w)).sum) 0 0 := by
      intro L
      induction L with
      | nil => intro _; simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)
      | cons C L ih =>
        intro h
        obtain ⟨h4, h5⟩ := h C (by simp)
        have h7 := class_der g hz hn hA (rV i).1.2.2.1 (fun a ha => hf.1.2 a ((rV i).1.2.1 ▸ ha)) hσ
          C (hf.2 C h4).1 (fun k hk => ?_) _ (fun k hk j => ((cg j).1 k (h5 k hk)).2) d
        · refine ((h7.add (ih fun C' h' => h C' (by simp [h']))).congr_deriv (add_zero _))
            |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
          simp only [List.flatten_cons, List.map_append, List.sum_append]; rfl
        have h6 := w5 _ (tmem k (lt k (h5 k hk)))
        have h8 := ((cg i).1 k (h5 k hk)).1.trans hi
        exact ⟨h6.1, by rw [(rV i).1.2.1]; exact h6.2, by
          simpa only [hσ, Nat.cast_one] using (good _ (tmem k (lt k (h5 k hk)))).ord i h8,
          fun e he => pc_nonneg h8 he, (hf.2 C h4).2 k hk⟩
    have h4 := h3 ((R.getD (sx i) ray0).cls.filter fun c => c.all g₀.contains) fun C hC =>
      ⟨(List.mem_filter.1 hC).1, fun k hk => by
      simpa using List.all_eq_true.1 (List.mem_filter.1 hC).2 k hk⟩
    refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    simp only [List.map_map]
    exact ((h2.map _).sum_eq).symm

/-- The density is dominated where the forms of the path are nonnegative, in logarithmic
coordinates. -/
@[expose] def Bd (S : Data) (n p q a b : ℕ) (path : List (List ℤ)) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℕ → ℝ, (∀ f ∈ path, 0 ≤ lf f x) → ∀ d : ℂ, ‖d - 4‖ ≤ (p / q : ℝ) →
    ∀ α : Fin n → ℝ, (∀ i, 0 < α i) → (∀ i : Fin n, x i = -Real.log (α i)) →
      ‖S.dens d α‖ ≤ K * SetEPC.pMaj (a / b) α

/-- A subtree with its own cones gives the bound on its region. -/
theorem part {vs path : List (List ℤ)} (hvs : R.map Ray.v = vs) {p q a b : ℕ} (hq : 0 < q)
    (hb : 0 < b) (hM : R.all (S.margOK p q a b) = true)
    (hl : (R.all fun r => decide (r.v.length ≤ n)) = true) {C : List Cone} {T : Tree}
    (hC : C.all (S.coneOK R) = true) (hT : treeOK n vs (C.map Cone.rs) path T = true) :
    Bd S n p q a b path := by
  subst hvs
  exact tree_sound (n := n) (Q := fun K x => ∀ d : ℂ, ‖d - 4‖ ≤ (p / q : ℝ) →
      ∀ α : Fin n → ℝ, (∀ i, 0 < α i) → (∀ i : Fin n, x i = -Real.log (α i)) →
      ‖S.dens d α‖ ≤ K * SetEPC.pMaj (a / b) α)
    (fun K L x hKL h d hd α hα hx => (h d hd α hα hx).trans
      (mul_le_mul_of_nonneg_right hKL (SetEPC.pMaj_nonneg hα)))
    (fun c hc sx hs => by
      rw [List.length_map] at hc
      have e1 : (C.map Cone.rs).getD c [] = (C[c]).rs := by
        simp [List.getD, List.getElem?_eq_getElem hc]
      obtain ⟨K, h0, H⟩ := simplex_bound hw hF hV hq hb hM hl
        (List.all_eq_true.1 hC _ (List.getElem_mem hc)) (sx := sx) fun j => e1 ▸ hs j
      refine ⟨K, h0, fun s x hs' hx d hd α hα h => H d hd α hα s hs' fun i => ?_⟩
      rw [← h, hx]
      refine sum_congr rfl fun j _ => ?_
      have e2 : (R.map Ray.v).getD (sx j) [] = (R.getD (sx j) ray0).v := by
        simp only [List.getD, List.getElem?_map]
        cases R[sx j]? <;> rfl
      rw [e2]) T path hT

omit hw hF hV in
/-- A check on a list, in two pieces. -/
theorem all_split {l : List Ray} {f : Ray → Bool} (a k : ℕ) (h : ((l.drop a).take k).all f = true)
    (h' : (l.drop (a + k)).all f = true) : (l.drop a).all f = true := by
  rw [← List.take_append_drop k (l.drop a), List.all_append, h, List.drop_drop, h']; rfl

omit hw hF hV in
/-- The bounds on both sides of a node give the bound at the node. -/
theorem Bd.node {p q a b : ℕ} {path : List (List ℤ)} (h : List ℤ) (h1 : Bd S n p q a b (h :: path))
    (h2 : Bd S n p q a b (h.map (fun x => -x) :: path)) : Bd S n p q a b path := by
  obtain ⟨K, hK, H1⟩ := h1
  obtain ⟨L, hL, H2⟩ := h2
  refine ⟨K + L, by positivity, fun x hx d hd α hα e => ?_⟩
  have hp := SetEPC.pMaj_nonneg (δ := a / b) hα
  rw [add_mul]
  rcases le_total 0 (lf h x) with h0 | h0
  · exact (H1 x (by simpa using ⟨h0, hx⟩) d hd α hα e).trans
      (le_add_of_nonneg_right (mul_nonneg hL hp))
  · refine (H2 x (List.forall_mem_cons.2 ⟨?_, hx⟩) d hd α hα e).trans
      (le_add_of_nonneg_left (mul_nonneg hK hp))
    have e : lf (h.map fun y => -y) x = -lf h x := by simpa [neg_one_mul] using lf_smul (-1) h x
    rw [e]; linarith

omit hw hF hV in
/-- The bound at the root, for all positive parameters. -/
theorem Bd.all {p q a b : ℕ} (h : Bd S n p q a b []) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ (p / q : ℝ) → ∀ α : Fin n → ℝ, (∀ i, 0 < α i) →
      ‖S.dens d α‖ ≤ K * SetEPC.pMaj (a / b) α := by
  obtain ⟨K, h0, H⟩ := h
  refine ⟨K, h0, fun d hd α hα => H (fun i => if h : i < n then -Real.log (α ⟨i, h⟩) else 0)
    (by simp) d hd α hα fun i => by simp⟩

omit hV in
/-- **Theorem R.** A density that passes the checks is dominated by an integrable function, with one
constant for all `d` in the disc of radius `p / q` around `4`. -/
theorem dominated (hV : R.all S.rayV = true) {C : List Cone} {T : Tree} {vs : List (List ℤ)}
    {cs : List (List ℕ)} {p q a b : ℕ} (hq : 0 < q) (hb : 0 < b)
    (hM : R.all (S.margOK p q a b) = true)
    (hl : (R.all fun r => decide (r.v.length ≤ n)) = true) (hC : C.all (S.coneOK R) = true)
    (hvs : R.map Ray.v = vs) (hcs : C.map Cone.rs = cs) (hT : treeOK n vs cs [] T = true) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ (p / q : ℝ) → ∀ α : Fin n → ℝ, (∀ i, 0 < α i) →
      ‖S.dens d α‖ ≤ K * SetEPC.pMaj (a / b) α := by
  subst hcs
  exact (part hw hF (fun r hr => .inl (List.all_eq_true.1 hV r hr)) hvs hq hb hM hl hC hT).all

end QED.ThreeLoopE.ThmR
