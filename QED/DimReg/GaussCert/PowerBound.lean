/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineSector
public import QED.DimReg.GaussCert.Relation
public import QED.DimReg.GaussLinePower
import QED.DimReg.GaussSub
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith

/-!
# A check for the decay by a power of the mass

`GaussForm.exists_decayOn_of_lines` bounds the value of a convergent label by `C t ^ (-θ)`. Here the
label is a packed label of a family of lines on the mass shell, and the conditions of convergence
in the dimension `4` follow from two lists of bases with weights:

* `powerOk`: **the check** of a certificate `PowerCert`, with natural numbers only. In the first
  list twice the mean number of times that a line occurs is less than its power minus `q i`; in the
  second list this mean number is large enough for the lines without the constant `t`. Then the
  inequalities hold for all sets of lines, because they are sums over the lines;
* `Prob.exists_decayOn_of_mask`: the bound for a label with powers at most `0` on some lines;
* `exists_packVal_decayOn`: **the bound for a finite list of certificates**, with the same
  constants for the whole list.
-/

@[expose] public section

open Matrix Finset QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx dgt_lt)

namespace QED.DimReg.LineCone

variable {L N M : ℕ}

/-! ### Weighted lists of bases -/

/-- How often the line `i` occurs in a list of tuples with weights. -/
def cover (l : List (ℕ × (Fin L → Fin N))) (i : Fin N) : ℕ := (l.map fun e => e.1 * cnt e.2 {i}).sum

/-- An inequality for each line gives one tuple of the list with the inequality for the set `S`. -/
theorem exists_mem_of_cover {l : List (ℕ × (Fin L → Fin N))} {S : Finset (Fin N)}
    (hS : S.Nonempty) {y : Fin N → ℝ} {D : ℝ}
    (h : ∀ i ∈ S, D * cover l i < (l.map Prod.fst).sum * y i) :
    ∃ e ∈ l, cnt e.2 S * D < ∑ i ∈ S, y i := by
  by_contra! hc
  have h1 := sum_lt_sum_of_nonempty hS h
  rw [← mul_sum, ← mul_sum] at h1
  have h2 (q : Fin L → Fin N) : (cnt q S : ℝ) = ∑ i ∈ S, (cnt q {i} : ℝ) := by
    have h := sum_mul_cnt q fun i => if i ∈ S then (1 : ℝ) else 0
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter] at h
    rw [h, cnt_eq_sum]
    push_cast
    rfl
  have h3 : ((l.map Prod.fst).sum : ℝ) * ∑ i ∈ S, y i ≤ D * ∑ i ∈ S, (cover l i : ℝ) := by
    clear h h1
    induction l with
    | nil => simp [cover]
    | cons e l ih =>
      have h4 := ih fun e he => hc e (List.mem_cons_of_mem _ he)
      have h5 := mul_le_mul_of_nonneg_left (hc e List.mem_cons_self) (Nat.cast_nonneg (α := ℝ) e.1)
      simp only [cover, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul,
        sum_add_distrib, ← mul_sum, ← h2] at h4 ⊢
      linarith
  linarith

theorem cnt_map (f : Fin M ↪ Fin N) (b : Fin L → Fin M) (S : Finset (Fin M)) :
    cnt (f ∘ b) (S.map f) = cnt b S := by
  rw [cnt_eq_sum, cnt_eq_sum]
  simp

/-- If the conditions of convergence hold, then no photons split off. -/
theorem StrictBounds.nonSplit {u : Fin N → Fin L → ℝ} {Hv El : Fin N → Prop} {ν : Fin N → ℝ}
    {D : ℝ} (h : StrictBounds u Hv El ν D) (h0 : ∃ b, IsBase u b) : NonSplit u Hv El := by
  intro S hS hp
  by_contra! hc
  obtain ⟨b, hb⟩ := h0
  have h1 := h.lower S (cnt b S) hS fun b' hb' => hc b' b hb' hb
  have h2 := h.upper S ∅ (cnt b S) (by simpa using hS) hp (by simp) fun b' hb' => by
    rw [union_empty]
    exact hc b b' hb hb'
  rw [sum_empty] at h2
  linarith

end QED.DimReg.LineCone

namespace QED.DimReg.GaussCert

/-! ### Labels with powers at most `0` on some lines -/

variable {P : Prob} {k : ℕ} {c D : ℤ}

/-- **The bound for a label of a family**, from two lists of bases with weights. The lines with
positive powers are `p`; the powers are reduced by the numbers `q i`. -/
theorem Prob.exists_decayOn_of_mask (h : P.Shell k c D) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hc : (c : ℝ) / D < t₀) (p : Finset (Fin (P.sec k).N))
    {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ} (hn1 : ∀ i ∈ p, 1 ≤ n ((P.sec k).lines i))
    (hn0 : ∀ i ∉ p, n ((P.sec k).lines i) = 0) (hoff : ∀ b ∉ Set.range (P.sec k).lines, n b = 0)
    {q : Fin (P.sec k).N → ℝ} (hq : ∀ i, 0 ≤ q i) (hqp : ∀ i ∉ p, q i = 0)
    (hqb : ∀ i, q i ≠ 0 → ((P.sec k).var i).b ≠ 0) (hq0 : 0 < ∑ i, q i)
    {l l' : List (ℕ × (Fin P.L → Fin (P.sec k).N))}
    (hl : ∀ e ∈ l ++ l',
      IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) e.2 ∧ ∀ j, e.2 j ∈ p)
    (hne : l ≠ [])
    (h1 : ∀ i ∈ p, 2 * (cover l i : ℝ) < (l.map Prod.fst).sum * (n ((P.sec k).lines i) - q i))
    (h2 : ∀ i ∈ p, ((P.sec k).var i).b = 0 → (l'.map Prod.fst).sum *
      ((n ((P.sec k).lines i) : ℝ) / if ((P.sec k).var i).u.getD P.L 0 = 0 then 1 else 2) <
        2 * (cover l' i : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ I : ℝ → ℝ → ℝ,
      DecayOn (Set.Icc (4 - δ) (4 + δ)) (2 * t₀) C (∑ i, q i) I ∧ ∀ d ∈ Set.Icc (4 - δ) (4 + δ),
        Irr d → 0 < d → ∀ t : ℝ, 2 * t₀ ≤ t → P.val d t k n = I d t := by
  classical
  let S := P.sec k
  let u : Fin S.N → Fin (P.L + 1) → ℝ := fun i => (S.var i).vec P.L
  let f : Fin p.card ↪ Fin S.N := (p.orderEmbOfFin rfl).toEmbedding
  let g : Fin p.card ↪ Fin (S.N + S.M) := f.trans S.lines
  have hf (i : Fin p.card) : f i ∈ p := p.orderEmbOfFin_mem rfl i
  have hf' (i : Fin S.N) (hi : i ∈ p) : ∃ j, f j = i := by
    have h1 : i ∈ Set.range (p.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    exact h1
  have hsum (y : Fin S.N → ℝ) (A : Finset (Fin p.card)) :
      ∑ i ∈ A.map f, y i = ∑ i ∈ A, y (f i) := sum_map _ _ _
  have hback (b : Fin P.L → Fin S.N) (hb : ∀ j, b j ∈ p) : ∃ b', f ∘ b' = b := by
    choose b' hb' using fun j => hf' _ (hb j)
    exact ⟨b', funext hb'⟩
  have hbn (i : Fin S.N) : (0 : ℝ) ≤ (S.var i).b := by
    have h3 := h.shell.line i
    simp only [Var.isLine, Bool.and_eq_true, decide_eq_true_eq] at h3
    exact_mod_cast h3.2.2.1
  have hsg := h.signs_of hc
  have ho := h.shell.onShell ht₀.le
  have hm (t : ℝ) (i : Fin S.N) :
      (S.form P.L t).m (S.lines i) = (S.var i).a + (S.var i).b * t := rfl
  -- the kinds of the lines
  have hphot (i : Fin S.N) (h3 : ¬ IsHeavy u (fun i => (S.form P.L t₀).m (S.lines i)) i)
      (h4 : ¬ IsElectron u i) : (S.var i).b = 0 ∧ (S.var i).u.getD P.L 0 = 0 := by
    have h5 : ((S.var i).u.getD P.L 0 : ℝ) = 0 := by
      have h6 := not_not.1 h4
      simpa only [u, Var.vec, Fin.val_last] using h6
    refine ⟨?_, by exact_mod_cast h5⟩
    by_contra h6
    refine h3 ⟨not_not.1 h4, ?_⟩
    have h7 : (0 : ℝ) < (S.var i).b := (hbn i).lt_of_ne fun h => h6 (by exact_mod_cast h.symm)
    have h8 := h.shell.line i
    simp only [Var.isLine, Bool.and_eq_true, decide_eq_true_eq] at h8
    have h9 : (0 : ℝ) ≤ (S.var i).a := by exact_mod_cast h8.2.1
    change (0 : ℝ) < (S.form P.L t₀).m (S.lines i)
    rw [hm]
    positivity
  have hel (i : Fin S.N) (h3 : IsElectron u i) : (S.var i).b = 0 ∧ (S.var i).u.getD P.L 0 ≠ 0 := by
    have h4 : (S.var i).u.getD P.L 0 ≠ 0 := fun h5 => h3 (by
      simp only [u, Var.vec, Fin.val_last, h5, Int.cast_zero])
    exact ⟨((h.shell.kind i).resolve_left h4).1, h4⟩
  have hb0 : ∃ b, IsBase (loopPart (u ∘ f)) b := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil l hne
    obtain ⟨h3, h4⟩ := hl e (List.mem_append_left _ he)
    obtain ⟨b', hb'⟩ := hback e.2 h4
    refine ⟨b', ?_⟩
    rw [← hb'] at h3
    exact h3
  have hbase : ∀ e ∈ l ++ l', ∃ b', IsBase (loopPart (u ∘ f)) b' ∧ f ∘ b' = e.2 := by
    intro e he
    obtain ⟨h3, h4⟩ := hl e he
    obtain ⟨b', hb'⟩ := hback e.2 h4
    refine ⟨b', ?_, hb'⟩
    rw [← hb'] at h3
    exact h3
  have hstr : StrictBounds (loopPart (u ∘ f))
      (IsHeavy (u ∘ f) fun i => (S.form P.L t₀).m (g i)) (IsElectron (u ∘ f))
      (fun i => (n (g i) : ℝ) - q (f i)) (4 / 2) := by
    refine .of_bases (by norm_num) (fun A hA => ?_) fun A B hAB hA hB => ?_
    · obtain ⟨e, he, h3⟩ := exists_mem_of_cover (l := l) (S := A.map f) (hA.map)
        (y := fun i => (n (S.lines i) : ℝ) - q i) (D := 4 / 2) fun i hi => by
          obtain ⟨j, -, rfl⟩ := mem_map.1 hi
          have h4 := h1 _ (hf j)
          rw [show (4 : ℝ) / 2 = 2 by norm_num]
          exact h4
      obtain ⟨b', hb', h4⟩ := hbase e (List.mem_append_left _ he)
      refine ⟨b', hb', ?_⟩
      rw [← h4, cnt_map, hsum] at h3
      exact h3
    · let y : Fin S.N → ℝ := fun i =>
        (n (S.lines i) : ℝ) / if (S.var i).u.getD P.L 0 = 0 then 1 else 2
      have hA' (i : Fin p.card) (hi : i ∈ A) :
          (S.var (f i)).b = 0 ∧ (S.var (f i)).u.getD P.L 0 = 0 :=
        hphot (f i) (hA i hi).1 (hA i hi).2
      have hB' (i : Fin p.card) (hi : i ∈ B) :
          (S.var (f i)).b = 0 ∧ (S.var (f i)).u.getD P.L 0 ≠ 0 := hel (f i) (hB i hi)
      obtain ⟨e, he, h3⟩ := exists_mem_of_cover (l := l') (S := (A ∪ B).map f) (hAB.map)
        (y := fun i => -y i) (D := -(4 / 2)) fun i hi => by
          obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
          have h4 := h2 _ (hf j) ((mem_union.1 hj).elim (fun h => (hA' j h).1) fun h => (hB' j h).1)
          simp only [y, mul_neg, neg_mul, neg_lt_neg_iff]
          rw [show (4 : ℝ) / 2 = 2 by norm_num]
          exact h4
      obtain ⟨b', hb', h4⟩ := hbase e (List.mem_append_right _ he)
      refine ⟨b', hb', ?_⟩
      have hd : Disjoint A B := disjoint_left.2 fun i h5 h6 => (hB' i h6).2 (hA' i h5).2
      rw [← h4, cnt_map, hsum, sum_neg_distrib, sum_union hd] at h3
      have h5 : ∑ i ∈ A, y (f i) = ∑ i ∈ A, ((n (g i) : ℝ) - q (f i)) := by
        refine sum_congr rfl fun i hi => ?_
        have h6 : q (f i) = 0 := by
          by_contra h7
          exact hqb _ h7 (hA' i hi).1
        simp only [y, (hA' i hi).2, ite_true, div_one, h6, sub_zero]
        rfl
      have h6 : ∑ i ∈ B, y (f i) = (∑ i ∈ B, ((n (g i) : ℝ) - q (f i))) / 2 := by
        rw [sum_div]
        refine sum_congr rfl fun i hi => ?_
        have h6 : q (f i) = 0 := by
          by_contra h7
          exact hqb _ h7 (hB' i hi).1
        simp only [y, (hB' i hi).2, ite_false, h6, sub_zero]
        rfl
      rw [h5, h6] at h3
      linarith
  have hBl (t : ℝ) (i : Fin S.N) : (S.form P.L t).B (S.lines i) = vecMulVec (u i) (u i) :=
    h.shell.form_eq i
  have hqs : ∑ i, q (f i) = ∑ i, q i := by
    rw [← hsum q univ]
    refine sum_subset (subset_univ _) fun i _ hi => hqp i fun h3 => hi ?_
    obtain ⟨j, hj⟩ := hf' i h3
    exact mem_map.2 ⟨j, mem_univ _, hj⟩
  have hr : ∀ b ∉ Set.range g, n b = 0 := fun b hb => by
    by_cases h3 : b ∈ Set.range S.lines
    · obtain ⟨i, rfl⟩ := h3
      refine hn0 i fun hi => hb ?_
      obtain ⟨j, rfl⟩ := hf' i hi
      exact ⟨j, rfl⟩
    · exact hoff b h3
  have hrg : Set.range g ⊆ Set.range S.lines := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨δ, hδ, C, hC, I, hI, hv⟩ := exists_decayOn_of_lines (E := fun t => S.form P.L t) (g := g)
    (u := u ∘ f) (a := fun i => ((S.var (f i)).a : ℝ)) (b := fun i => ((S.var (f i)).b : ℝ))
    (q := fun i => q (f i)) (n := n) (d₀ := 4) (fun _ _ => rfl) (fun t i => hm t (f i))
    (fun i => hbn (f i)) ht₀ (S.form_symm P.L t₀) (fun i => hBl t₀ (f i)) (ho.comp f)
    (hsg.comp f.injective) hb0 (hstr.nonSplit hb0) (fun i => hq (f i))
    (fun i hi => (hbn (f i)).lt_of_ne fun h3 => hqb _ hi (by exact_mod_cast h3.symm))
    (by rw [hqs]; exact hq0) (fun i => hn1 _ (hf i)) hr (by norm_num) hstr
  rw [hqs] at hI
  refine ⟨δ, hδ, C, hC, I, hI, fun d hdδ hd hd0 t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have ht1 : (c : ℝ) / D < t := by linarith
  obtain ⟨hL, hV⟩ := h.fine hd ht1
  rw [h.sq t] at hL hV
  have hot := h.shell.onShell ht0.le
  have hL' : (S.form P.L t).Lines g (-1) :=
    OnShell.lines (u := u ∘ f) (g := g) (hot.comp f) (S.form_symm P.L t) (fun i => hBl t (f i))
      hb0 (-1)
  have hoff' : Off S.lines n := fun b hb => (hoff b hb).le
  have hsub {m : Fin (S.N + S.M) → ℤ} (hm : Off g m) {v : ℂ}
      (h3 : (S.form P.L t).IsVal S.lines d (-1) m v) : (S.form P.L t).IsVal g d (-1) m v :=
    h3.sub hd0 hL' hm hL hrg
  have hV' : (S.form P.L t).Valued g d (-1) := fun m hm => by
    obtain ⟨v, h3⟩ := hV m fun b hb => hm b fun h => hb (hrg h)
    exact ⟨v, hsub hm h3⟩
  have h3 := hv d hdδ t ht hV'
  have hog : Off g n := fun b hb => (hr b hb).le
  rw [Prob.val, h.sq t, ← h3]
  exact ((hsub hog (hV.isVal hoff')).val_eq hog).symm

/-! ### The check -/

/-- **A certificate for the decay** of a packed label: the label, a common denominator `den`, the
numerators `q` of the reductions of the powers, and two lists of bases with weights. A base is
packed into one number with one digit of 4 bits for each line. -/
structure PowerCert where
  /-- The packed label. -/
  key : ℕ
  /-- The common denominator of the reductions. -/
  den : ℕ
  /-- The numerators of the reductions of the powers. -/
  q : List ℕ
  /-- The bases for large momenta. -/
  uv : List (ℕ × ℕ)
  /-- The bases for small momenta. -/
  ir : List (ℕ × ℕ)

/-- The exponent of the bound. -/
noncomputable def PowerCert.theta (e : PowerCert) (N : ℕ) : ℝ :=
  (∑ i : Fin N, (e.q.getD i 0 : ℝ)) / e.den

/-- The number of the digits of `b` below `L` that are equal to `i`. -/
def digCnt (b i : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => (bif Nat.beq (dgt b L) i then 1 else 0) + digCnt b i L

/-- How often the line `i` occurs in a list of packed bases with weights. -/
def digCover (L i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: l => e.1 * digCnt e.2 i L + digCover L i l

/-- The sum of the weights. -/
def wSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: l => e.1 + wSum l

/-- The check of a packed base: its lines have positive powers, and the determinant of their loop
parts is not `0`. -/
def baseOk (P : Prob) (k key b : ℕ) : Bool :=
  (List.range P.L).all (fun j => Nat.blt (dgt b j) (P.sec k).N && Nat.ble 7 (dgt key (dgt b j))) &&
    !isZ (detL P.L ((List.range P.L).map fun j => (((P.sec k).var (dgt b j)).row P.L 0 1).k))

/-- The check of one line of the label. -/
def lineOk (P : Prob) (k : ℕ) (e : PowerCert) (i : ℕ) : Bool :=
  Nat.ble 6 (dgt e.key i) && (bif Nat.beq (dgt e.key i) 6 then Nat.beq (e.q.getD i 0) 0 else
    Nat.blt (2 * e.den * digCover P.L i e.uv + wSum e.uv * e.q.getD i 0)
      (wSum e.uv * (e.den * (dgt e.key i - 6))) &&
    (bif isZ ((P.sec k).var i).b then Nat.beq (e.q.getD i 0) 0 &&
      Nat.blt (wSum e.ir * (dgt e.key i - 6))
        ((bif isZ (((P.sec k).var i).u.getD P.L 0) then 2 else 4) * digCover P.L i e.ir)
      else true))

/-- **The check of a certificate** for a label with `K` digits in the family `k`. -/
def powerOk (P : Prob) (K k : ℕ) (e : PowerCert) : Bool :=
  Nat.beq (e.key / 16 ^ K) k && (Nat.blt 0 e.den && (!e.uv.isEmpty &&
    ((List.range (P.sec k).M).all (fun j => Nat.beq (dgt e.key ((P.sec k).N + j)) 6) &&
    ((List.range (P.sec k).N).all (lineOk P k e) &&
    ((List.range (P.sec k).N).any (fun i => Nat.blt 0 (e.q.getD i 0)) &&
      (e.uv ++ e.ir).all fun b => baseOk P k e.key b.2)))))

/-- The tuple of a packed base. -/
def unpack (N L b : ℕ) (hN : 0 < N) (j : Fin L) : Fin N := ⟨dgt b j % N, Nat.mod_lt _ hN⟩

theorem digCnt_eq {N L b : ℕ} (hN : 0 < N) (h : ∀ j < L, dgt b j < N) (i : Fin N) :
    digCnt b i L = cnt (unpack N L b hN) {i} := by
  induction L with
  | zero => simp [digCnt, cnt]
  | succ L ih =>
    rw [digCnt, ih fun j hj => h j (by omega), cnt_eq_sum, cnt_eq_sum, Fin.sum_univ_castSucc,
      add_comm]
    congr 1
    have h1 : dgt b L % N = dgt b L := Nat.mod_eq_of_lt (h L (by omega))
    have h2 : (unpack N (L + 1) b hN (Fin.last L) = i) ↔ dgt b L = i := by
      rw [Fin.ext_iff]
      change dgt b L % N = i ↔ _
      rw [h1]
    by_cases h3 : dgt b L = i
    · simp [h2.2 h3, h3]
    · have h4 : Nat.beq (dgt b L) i = false := by
        rw [Bool.eq_false_iff]
        exact fun h => h3 (Nat.eq_of_beq_eq_true h)
      simp [mt h2.1 h3, h4]

theorem digCover_eq {N L : ℕ} (hN : 0 < N) (i : Fin N) : ∀ {l : List (ℕ × ℕ)},
    (∀ e ∈ l, ∀ j < L, dgt e.2 j < N) →
      digCover L i l = cover (l.map fun e => (e.1, unpack N L e.2 hN)) i
  | [], _ => rfl
  | e :: l, h => by
    rw [digCover, digCover_eq hN i fun e he => h e (List.mem_cons_of_mem _ he),
      digCnt_eq hN (h e List.mem_cons_self) i]
    simp [cover]

theorem wSum_eq {N L : ℕ} (hN : 0 < N) : ∀ l : List (ℕ × ℕ),
    wSum l = ((l.map fun e => (e.1, unpack N L e.2 hN)).map Prod.fst).sum
  | [] => rfl
  | e :: l => by
    rw [wSum, wSum_eq (L := L) hN l]
    simp

theorem isBase_unpack {κ b : ℕ} (hN : 0 < (P.sec k).N) (h : baseOk P k κ b = true) :
    IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L)
      (unpack (P.sec k).N P.L b hN) ∧ ∀ j < P.L, dgt b j < (P.sec k).N ∧ 7 ≤ dgt κ (dgt b j) := by
  simp only [baseOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    isZ_eq, decide_eq_false_iff_not] at h
  obtain ⟨h1, h2⟩ := h
  have h3 (j : ℕ) (hj : j < P.L) : dgt b j < (P.sec k).N ∧ 7 ≤ dgt κ (dgt b j) := by
    obtain ⟨h4, h5⟩ := h1 j hj
    exact ⟨Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5⟩
  refine ⟨?_, h3⟩
  have h4 := isBase_rowU (T := (P.sec k).tab P.L 0 1) (length_tab (P.sec k) P.L 0 1)
    (b := unpack (P.sec k).N P.L b hN) (by
      have h5 : (List.ofFn fun j => ((P.sec k).tab P.L 0 1 (unpack (P.sec k).N P.L b hN j)).k) =
          (List.range P.L).map fun j => (((P.sec k).var (dgt b j)).row P.L 0 1).k := by
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        rw [List.length_ofFn] at hj
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Sec.tab, unpack,
          Nat.mod_eq_of_lt (h3 j hj).1]
      rw [minorZ, h5]
      exact h2)
  rwa [funext rowU_tab] at h4

/-- **The bound for one certificate.** -/
theorem Prob.Shell.exists_packVal_decayOn (h : P.Shell k c D) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hc : (c : ℝ) / D < t₀) {K : ℕ} (hK : (P.sec k).K = K) {e : PowerCert}
    (he : powerOk P K k e = true) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ I : ℝ → ℝ → ℝ,
      DecayOn (Set.Icc (4 - δ) (4 + δ)) (2 * t₀) C (e.theta (P.sec k).N) I ∧
        ∀ d ∈ Set.Icc (4 - δ) (4 + δ), Irr d → 0 < d → ∀ t : ℝ, 2 * t₀ ≤ t →
          P.packVal K d t e.key = I d t := by
  simp only [powerOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Nat.beq_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at he
  obtain ⟨h1, h2, h3, h4, h5, ⟨i₀, hi₀, h6⟩, h7⟩ := he
  replace h2 : 0 < e.den := Nat.le_of_ble_eq_true h2
  replace h6 : 0 < e.q.getD i₀ 0 := Nat.le_of_ble_eq_true h6
  have hN : 0 < (P.sec k).N := by omega
  have hQ : (0 : ℝ) < e.den := by exact_mod_cast h2
  have hbs := fun b hb => isBase_unpack hN (h7 b hb)
  let p : Finset (Fin (P.sec k).N) := univ.filter fun i => 7 ≤ dgt e.key i
  have hp (i : Fin (P.sec k).N) : i ∈ p ↔ 7 ≤ dgt e.key i := by simp [p]
  have hline (i : Fin (P.sec k).N) := h5 i i.2
  simp only [lineOk, Bool.and_eq_true] at hline
  have h6' (i : Fin (P.sec k).N) : 6 ≤ dgt e.key i := Nat.le_of_ble_eq_true (hline i).1
  have hout (i : Fin (P.sec k).N) (hi : i ∉ p) : dgt e.key i = 6 := by
    have := h6' i
    have := mt (hp i).2 hi
    omega
  -- what the check says about a line with a positive power
  have hin (i : Fin (P.sec k).N) (hi : i ∈ p) :
      2 * e.den * digCover P.L i e.uv + wSum e.uv * e.q.getD i 0 <
        wSum e.uv * (e.den * (dgt e.key i - 6)) ∧ (((P.sec k).var i).b = 0 → e.q.getD i 0 = 0 ∧
          wSum e.ir * (dgt e.key i - 6) <
            (if ((P.sec k).var i).u.getD P.L 0 = 0 then 2 else 4) * digCover P.L i e.ir) := by
    have h8 := (hline i).2
    have h9 : Nat.beq (dgt e.key i) 6 = false := by
      rw [Bool.eq_false_iff]
      intro h
      have := Nat.eq_of_beq_eq_true h
      have := (hp i).1 hi
      omega
    rw [h9, Bool.cond_false, Bool.and_eq_true] at h8
    refine ⟨Nat.le_of_ble_eq_true h8.1, fun hb => ?_⟩
    have h10 := h8.2
    rw [isZ_eq, decide_eq_true hb, Bool.cond_true, Bool.and_eq_true] at h10
    refine ⟨Nat.eq_of_beq_eq_true h10.1, ?_⟩
    have h11 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h10.2)
    simpa only [isZ_eq, Bool.cond_decide] using h11
  have hn (i : Fin (P.sec k).N) :
      idx ((P.sec k).N + (P.sec k).M) e.key ((P.sec k).lines i) = (dgt e.key i : ℤ) - 6 := rfl
  let Q : Fin (P.sec k).N → ℝ := fun i => (e.q.getD i 0 : ℝ) / e.den
  have hcast (i : Fin (P.sec k).N) : ((dgt e.key i - 6 : ℕ) : ℝ) = (dgt e.key i : ℝ) - 6 := by
    rw [Nat.cast_sub (h6' i)]
    norm_num
  have hd1 : ∀ b ∈ e.uv, ∀ j < P.L, dgt b.2 j < (P.sec k).N := fun b hb j hj =>
    ((hbs b (List.mem_append_left _ hb)).2 j hj).1
  have hd2 : ∀ b ∈ e.ir, ∀ j < P.L, dgt b.2 j < (P.sec k).N := fun b hb j hj =>
    ((hbs b (List.mem_append_right _ hb)).2 j hj).1
  have hth : ∑ i, Q i = e.theta (P.sec k).N := by rw [PowerCert.theta, sum_div]
  obtain ⟨δ, hδ, C, hC, I, hI, hv⟩ := Prob.exists_decayOn_of_mask h ht₀ hc p
    (n := idx _ e.key) (q := Q)
    (l := e.uv.map fun b => (b.1, unpack (P.sec k).N P.L b.2 hN))
    (l' := e.ir.map fun b => (b.1, unpack (P.sec k).N P.L b.2 hN))
    (fun i hi => by rw [hn]; have := (hp i).1 hi; omega)
    (fun i hi => by rw [hn, hout i hi]; rfl)
    (fun b hb => by
      refine Fin.addCases (fun i hi => ?_) (fun i _ => ?_) b hb
      · exact absurd ⟨i, rfl⟩ hi
      · have h8 := h4 i i.2
        change (dgt e.key ((P.sec k).N + i) : ℤ) - 6 = 0
        rw [h8]
        rfl)
    (fun i => by positivity)
    (fun i hi => by
      have h8 := (hline i).2
      rw [hout i hi] at h8
      have h9 : e.q.getD i 0 = 0 := Nat.eq_of_beq_eq_true h8
      simp only [Q, h9, Nat.cast_zero, zero_div])
    (fun i hi hb => hi (by
      by_cases hip : i ∈ p
      · simp only [Q, ((hin i hip).2 hb).1, Nat.cast_zero, zero_div]
      · have h8 := (hline i).2
        rw [hout i hip] at h8
        have h9 : e.q.getD i 0 = 0 := Nat.eq_of_beq_eq_true h8
        simp only [Q, h9, Nat.cast_zero, zero_div]))
    (sum_pos' (fun i _ => by positivity) ⟨⟨i₀, hi₀⟩, mem_univ _, by
      have : (0 : ℝ) < e.q.getD i₀ 0 := by exact_mod_cast h6
      positivity⟩)
    (fun b hb => by
      rw [← List.map_append] at hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      refine ⟨(hbs a ha).1, fun j => (hp _).2 ?_⟩
      have h8 := (hbs a ha).2 j j.2
      change 7 ≤ dgt e.key (dgt a.2 j % (P.sec k).N)
      rw [Nat.mod_eq_of_lt h8.1]
      exact h8.2)
    (by simpa using h3)
    (fun i hi => by
      have h8 := (hin i hi).1
      rw [digCover_eq hN i hd1, wSum_eq (L := P.L) hN] at h8
      generalize (List.map Prod.fst
        (e.uv.map (fun b => (b.1, unpack (P.sec k).N P.L b.2 hN)))).sum = w at h8 ⊢
      generalize cover
        (e.uv.map (fun b => (b.1, unpack (P.sec k).N P.L b.2 hN))) i = m at h8 ⊢
      have h9 : (2 * (e.den : ℝ) * m + w * (e.q.getD i 0 : ℝ) : ℝ) <
        w * ((e.den : ℝ) * ((dgt e.key i - 6 : ℕ) : ℝ)) := by exact_mod_cast h8
      rw [hcast] at h9
      rw [hn]
      push_cast
      simp only [Q]
      refine lt_of_mul_lt_mul_left ?_ hQ.le
      rw [← sub_pos] at h9 ⊢
      refine h9.trans_eq ?_
      field_simp
      ring)
    (fun i hi hb => by
      have h8 := ((hin i hi).2 hb).2
      rw [digCover_eq hN i hd2, wSum_eq (L := P.L) hN] at h8
      generalize (List.map Prod.fst
        (e.ir.map (fun b => (b.1, unpack (P.sec k).N P.L b.2 hN)))).sum = w at h8 ⊢
      generalize cover
        (e.ir.map (fun b => (b.1, unpack (P.sec k).N P.L b.2 hN))) i = m at h8 ⊢
      have h9 : (w * ((dgt e.key i - 6 : ℕ) : ℝ) : ℝ) <
        ((if ((P.sec k).var i).u.getD P.L 0 = 0 then 2 else 4 : ℕ) : ℝ) * m := by exact_mod_cast h8
      rw [hcast] at h9
      rw [hn]
      push_cast
      split_ifs at h9 ⊢ with h10
      · simpa using h9
      · push_cast at h9
        linarith)
  rw [hth] at hI
  refine ⟨δ, hδ, C, hC, I, hI, fun d hdδ hd hd0 t ht => ?_⟩
  rw [P.packVal_eq hK h1]
  exact hv d hdδ hd hd0 t ht

/-- **The bound for a list of certificates**: one `δ` and one `C` for all labels of the list. The
pairs are the number of the family and the certificate. The values are convex in `d`. -/
theorem exists_packVal_decayOn {K N : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀) (hc : (c : ℝ) / D < t₀) :
    ∀ {T : List (ℕ × PowerCert)}, (∀ e ∈ T, P.Shell e.1 c D ∧ (P.sec e.1).K = K ∧
      (P.sec e.1).N = N ∧ powerOk P K e.1 e.2 = true) →
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ T, ∃ I : ℝ → ℝ → ℝ,
      DecayOn (Set.Icc (4 - δ) (4 + δ)) (2 * t₀) C (e.2.theta N) I ∧
        ∀ d ∈ Set.Icc (4 - δ) (4 + δ), Irr d → ∀ t : ℝ, 2 * t₀ ≤ t →
          P.packVal K d t e.2.key = I d t
  | [], _ => ⟨1, one_pos, 0, le_rfl, by simp⟩
  | e :: T, h => by
    obtain ⟨δ, hδ, C, hC, h1⟩ := exists_packVal_decayOn ht₀ hc fun e he =>
      h e (List.mem_cons_of_mem _ he)
    obtain ⟨h2, h3, h4, h5⟩ := h e List.mem_cons_self
    obtain ⟨δ', hδ', C', -, I, hI, h6⟩ := h2.exists_packVal_decayOn ht₀ hc h3 h5
    rw [h4] at hI
    have hT : 0 ≤ 2 * t₀ := by linarith
    have hs {η : ℝ} (hη : min (min δ δ') 1 ≤ η) :
        Set.Icc (4 - min (min δ δ') 1) (4 + min (min δ δ') 1) ⊆ Set.Icc (4 - η) (4 + η) :=
      Set.Icc_subset_Icc (by linarith) (by linarith)
    have h7 := hs ((min_le_left _ _).trans (min_le_left _ _))
    have h8 := hs ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨min (min δ δ') 1, lt_min (lt_min hδ hδ') one_pos, max C C', hC.trans (le_max_left _ _),
      fun e' he' => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · refine ⟨I, hI.mono hT h8 (convex_Icc _ _) (le_max_right _ _), fun d hd hdI t ht =>
        h6 d (h8 hd) hdI ?_ t ht⟩
      linarith [(hs (min_le_right _ _) hd).1]
    · obtain ⟨I, hI, h9⟩ := h1 e' he'
      exact ⟨I, hI.mono hT h7 (convex_Icc _ _) (le_max_left _ _), fun d hd => h9 d (h7 hd)⟩

end QED.DimReg.GaussCert

end
