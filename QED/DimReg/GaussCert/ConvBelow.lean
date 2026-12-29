/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineBelow
public import QED.DimReg.GaussCert.LineConv
import Mathlib.Tactic.Linarith

/-!
# Labels without a pole, below the threshold

Below the threshold a line with a constant acts as a massive line without external momentum. So the
strict inequalities for the electrons do not occur, and more labels have no pole than on the mass
shell.

* `Sec.vac`, `Prob.vac`: the lines without their external momentum;
* `Prob.mixOk`: **the check of a packed label** without numerators, with a stored certificate: a
  few bases with weights for the inequalities at large momenta, and a base with all photons for
  those at small momenta. No list of subsets of the lines is computed;
* `Prob.Below.isBigO_val_of_conv`: the strict inequalities for the monomials of the numerators give
  a bounded value;
* `Prob.Below.ext_pack_of_isBigO`: a label with a bounded value has a holomorphic extension;
* `Prob.Below.ext_pack_of_mix`: **a label that passes the check** has a holomorphic extension near
  `(4, t₀)`, so it has a limit for `d → 4`, and the limit is analytic in the parameter.
-/

@[expose] public section

open Filter Topology Asymptotics Finset QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.LineCont.JetBound
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.DimReg.GaussCert

/-- The variables without the external momentum: the first `L` entries of the linear forms. -/
def Sec.vac (S : Sec) (L : ℕ) : Sec :=
  ⟨S.N, S.M, S.vars.map fun w => ⟨w.a, w.b, w.u.take L, w.v.take L⟩⟩

/-- The sector `k` without the external momentum, as the only sector of a problem. -/
def Prob.vac (P : Prob) (k : ℕ) : Prob := ⟨P.L, 0, 0, [(P.sec k).vac P.L]⟩

/-- The base of number `i` in a list, or `[]`. -/
def baseAt (bs : List (List ℕ)) (i : ℕ) : List ℕ := bs.getD i []

/-- The sum of the weights of the bases with the line `i`. -/
def load (ws : List (List ℕ × ℕ)) (i : ℕ) : ℕ :=
  (ws.map fun w => bif w.1.contains i then w.2 else 0).sum

/-- **The check of a packed label without numerators**, below the threshold. The label has `N`
digits, and the list `bs k` contains the bases of the family. All powers `n i` of the lines are at
least `0`, and the powers of the numerators are `0`. The certificate `ws` is a list of bases, given
by their numbers in the list `bs k`, with weights; `p` is the number of one more base. All these
bases use only lines with positive powers.

* For each line with a positive power, twice the sum of the weights of the bases with this line is
  less than `n i` times the sum of all weights.
* Each line with a positive power and the constant `0` has the power `1` and is in the base `p`. -/
def Prob.mixOk (P : Prob) (N : ℕ) (bs : ℕ → List (List ℕ)) (κ p : ℕ) (ws : List (ℕ × ℕ)) : Bool :=
  let k := κ / 16 ^ N
  let S := P.sec k
  let b₀ := baseAt (bs k) p
  let us := ws.map fun w => (baseAt (bs k) w.1, w.2)
  let c := (ws.map Prod.snd).sum
  let good := fun b : List ℕ => !b.isEmpty && b.all fun i => Nat.blt 6 (dgt κ i)
  good b₀ && (us.all (fun u => good u.1) && (List.range N).all fun i =>
    bif Nat.blt i S.N then
      Nat.beq (dgt κ i) 6 || (Nat.blt 6 (dgt κ i) &&
        (Nat.blt (2 * load us i) (c * (dgt κ i - 6)) &&
          (!(decide ((S.var i).a = 0) && decide ((S.var i).b = 0)) ||
            (Nat.beq (dgt κ i) 7 && b₀.contains i))))
    else Nat.beq (dgt κ i) 6)

variable {P : Prob} {k : ℕ} {R : ℝ → Prop}

/-- The variable `i` of `S.vac L` is that of `S` with both linear forms cut to their first `L`
entries. -/
theorem Sec.var_vac (S : Sec) (L i : ℕ) : (S.vac L).var i =
    ⟨(S.var i).a, (S.var i).b, (S.var i).u.take L, (S.var i).v.take L⟩ := by
  simp only [Sec.var, Sec.vac, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases S.vars[i]? <;> simp

/-- After cutting a list to its first `L` entries, the entry number `L` is `0`. -/
theorem getD_take_self (l : List ℤ) (L : ℕ) : (l.take L).getD L 0 = 0 := by
  simp [List.getD_eq_getElem?_getD]

/-- Cutting a list to its first `L` entries keeps the entries with a number below `L`. -/
theorem getD_take {L j : ℕ} (l : List ℤ) (hj : j < L) : (l.take L).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- The loop parts of the lines do not change. -/
theorem Prob.loopPart_vac (P : Prob) (k : ℕ) :
    (loopPart fun i : Fin (P.sec k).N => (((P.sec k).vac P.L).var i).vec P.L) =
      loopPart (P.vecs k) := by
  funext i j
  change ((((P.sec k).vac P.L).var i).u.getD (j.castSucc : ℕ) 0 : ℝ) =
    (((P.sec k).var i).u.getD (j.castSucc : ℕ) 0 : ℝ)
  rw [Sec.var_vac]
  exact congrArg _ (getD_take _ j.2)

/-- A base contains each line at most once. -/
theorem injective_of_isBase {L N : ℕ} {u : Fin N → Fin L → ℝ} {b : Fin L → Fin N}
    (h : IsBase u b) : Function.Injective b := fun i j hij => by
  by_contra hne
  exact h (Matrix.det_zero_of_row_eq hne (by
    funext x
    simp only [Matrix.of_apply, hij]))

/-- A base has at most `S.card` entries in a set `S` of lines. -/
theorem cnt_le {L N : ℕ} {u : Fin N → Fin L → ℝ} {b : Fin L → Fin N} (h : IsBase u b)
    (S : Finset (Fin N)) : cnt b S ≤ S.card := by
  rw [cnt, ← card_image_of_injective _ (injective_of_isBase h)]
  exact card_le_card fun i hi => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    exact (mem_filter.1 hj).2

/-- The weights of the bases, summed over a set of lines. -/
theorem sum_load {L N : ℕ} {u : Fin N → Fin L → ℝ} (ws : List ((Fin L → Fin N) × ℕ))
    (h : ∀ w ∈ ws, IsBase u w.1) (S : Finset (Fin N)) :
    ∑ i ∈ S, load (ws.map fun w => (List.ofFn fun j => (w.1 j : ℕ), w.2)) i =
      (ws.map fun w => w.2 * cnt w.1 S).sum := by
  classical
  induction ws with
  | nil => simp [load]
  | cons w ws ih =>
    simp only [load, List.map_cons, List.sum_cons, sum_add_distrib] at ih ⊢
    rw [ih fun w hw => h w (List.mem_cons_of_mem _ hw)]
    congr 1
    have h1 := injective_of_isBase (h w List.mem_cons_self)
    have h2 (i : Fin N) : (List.ofFn fun j => (w.1 j : ℕ)).contains (i : ℕ) = true ↔
        i ∈ univ.image w.1 := by
      simp [List.mem_ofFn', Fin.ext_iff]
    have h3 (i : Fin N) : (bif (List.ofFn fun j => (w.1 j : ℕ)).contains (i : ℕ) then w.2 else 0) =
        if i ∈ univ.image w.1 then w.2 else 0 := by
      by_cases h4 : i ∈ univ.image w.1
      · rw [(h2 i).2 h4, ite_eq_left h4, Bool.cond_true]
      · rw [Bool.eq_false_iff.2 fun h5 => h4 ((h2 i).1 h5), ite_eq_right h4, Bool.cond_false]
    rw [sum_congr rfl fun i _ => h3 i, ← sum_filter, sum_const, smul_eq_mul, mul_comm, cnt,
      ← card_image_of_injective _ h1]
    congr 2
    ext i
    simp only [mem_filter, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨h5, j, h6⟩ => ⟨j, h6 ▸ h5, h6⟩, fun ⟨j, h5, h6⟩ => ⟨h6 ▸ h5, j, h6⟩⟩

/-- **The certificate gives the strict inequalities.** -/
theorem Prob.conv_of_mix {N κ p : ℕ} {ws : List (ℕ × ℕ)} (hN : (P.sec k).K = N)
    (hk : κ / 16 ^ N = k) {bs : ℕ → List (List ℕ)} (hbs : bs k = P.bases k)
    (hκ : P.mixOk N bs κ p ws = true) :
    (∀ a < N, 6 ≤ dgt κ a ∧ ((P.sec k).N ≤ a → dgt κ a = 6)) ∧
      (P.vac k).Conv 0 (fun i : Fin (P.sec k).N => ((dgt κ i : ℕ) : ℤ) - 6) 0
        (∑ i : Fin (P.sec k).N, (dgt κ i - 6)) := by
  classical
  simp only [Prob.mixOk, hk, hbs, Bool.and_eq_true] at hκ
  obtain ⟨h1, h2, h3⟩ := hκ
  have hbase {b : List ℕ} (hb : (!b.isEmpty && b.all fun i => Nat.blt 6 (dgt κ i)) = true) {i : ℕ}
      (hi : b = baseAt (P.bases k) i) : ∃ b' : Fin P.L → Fin (P.sec k).N,
        IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) b' ∧
          b = (List.ofFn fun j => (b' j : ℕ)) ∧ ∀ j, 6 < dgt κ (b' j) := by
    rw [Bool.and_eq_true] at hb
    have h4 : b ∈ P.bases k := by
      rw [hi, baseAt, List.getD_eq_getElem?_getD] at hb ⊢
      cases h5 : (P.bases k)[i]? with
      | none => simp [h5] at hb
      | some x => exact List.mem_of_getElem? h5
    obtain ⟨b', h5, rfl⟩ := exists_base_of_mem h4
    refine ⟨b', h5, rfl, fun j => ?_⟩
    have h6 := List.all_eq_true.1 hb.2 _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩)
    rwa [Nat.blt_eq] at h6
  have h0 (a : ℕ) (ha : a < N) := List.all_eq_true.1 h3 a (List.mem_range.2 ha)
  have hK : (P.sec k).N ≤ N := (Nat.le_add_right _ _).trans_eq hN
  -- the test at a line with a positive power
  have hline (i : Fin (P.sec k).N) (hi : 6 < dgt κ i) :
      2 * load (ws.map fun w => (baseAt (P.bases k) w.1, w.2)) i <
          (ws.map Prod.snd).sum * (dgt κ i - 6) ∧
        (((P.sec k).var i).a = 0 → ((P.sec k).var i).b = 0 →
          dgt κ i = 7 ∧ (baseAt (P.bases k) p).contains (i : ℕ) = true) := by
    have h4 := h0 i (i.2.trans_le hK)
    have h5 : Nat.blt i (P.sec k).N = true := by rw [Nat.blt_eq]; exact i.2
    simp only [h5, Bool.cond_true, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h4
    obtain ⟨-, h6, h7⟩ := h4.resolve_left hi.ne'
    refine ⟨h6, fun ha hb => h7.resolve_left ?_⟩
    simp [ha, hb]
  refine ⟨fun a ha => ?_, ?_⟩
  · have h4 := h0 a ha
    by_cases h5 : a < (P.sec k).N
    · have h6 : Nat.blt a (P.sec k).N = true := by rwa [Nat.blt_eq]
      simp only [h6, Bool.cond_true, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq,
        Nat.blt_eq] at h4
      exact ⟨by rcases h4 with h4 | h4 <;> omega, fun h7 => absurd h5 (not_lt.2 h7)⟩
    · have h6 : Nat.blt a (P.sec k).N = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]
        exact h5
      simp only [h6, Bool.cond_false, Nat.beq_eq] at h4
      exact ⟨h4.ge, fun _ => h4⟩
  have hv : (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) =
      loopPart fun i : Fin (P.sec k).N => (((P.sec k).vac P.L).var i).vec P.L :=
    (P.loopPart_vac k).symm
  refine ⟨?_, fun S hS hne => ?_, fun A E hAE hA hE hne => ?_⟩
  · let T : Finset (Fin (P.sec k).N) := univ.filter fun i => 1 ≤ ((dgt κ (i : ℕ) : ℕ) : ℤ) - 6
    change ∑ i ∈ T, (((dgt κ i : ℕ) : ℤ) - 6) <
      (2 + ((0 : ℕ) : ℤ)) * (P.L + 1) + ((∑ i : Fin (P.sec k).N, (dgt κ i - 6) : ℕ) : ℤ)
    have h4 : ∑ i ∈ T, (((dgt κ i : ℕ) : ℤ) - 6) ≤
        ((∑ i : Fin (P.sec k).N, (dgt κ i - 6) : ℕ) : ℤ) := by
      push_cast
      refine (sum_le_sum fun i hi => ?_).trans
        (sum_le_univ_sum_of_nonneg fun i => Nat.cast_nonneg (dgt κ i - 6))
      have := (mem_filter.1 hi).2
      omega
    have h5 : (0 : ℤ) ≤ P.L := Nat.cast_nonneg _
    push_cast at h4 ⊢
    linarith
  · change Finset (Fin (P.sec k).N) at S
    have hS' (i) (hi : i ∈ S) : 6 < dgt κ i := by
      have := hS i hi
      omega
    -- the bases of the certificate
    have h4 : ∀ ws : List (ℕ × ℕ), ((ws.map fun w => (baseAt (P.bases k) w.1, w.2)).all fun u =>
        !u.1.isEmpty && u.1.all fun i => Nat.blt 6 (dgt κ i)) = true →
        ∃ vs : List ((Fin P.L → Fin (P.sec k).N) × ℕ),
          (ws.map fun w => (baseAt (P.bases k) w.1, w.2)) =
            vs.map (fun w => (List.ofFn fun j => (w.1 j : ℕ), w.2)) ∧
          (ws.map Prod.snd).sum = (vs.map Prod.snd).sum ∧
          ∀ w ∈ vs, IsBase (loopPart fun i : Fin (P.sec k).N => ((P.sec k).var i).vec P.L) w.1 ∧
            ∀ j, 6 < dgt κ (w.1 j) := by
      intro ws
      induction ws with
      | nil => exact fun _ => ⟨[], rfl, rfl, by simp⟩
      | cons w ws ih =>
        intro h
        rw [List.map_cons, List.all_cons, Bool.and_eq_true] at h
        obtain ⟨vs, h5, h6, h7⟩ := ih h.2
        obtain ⟨b, h8, h9, h10⟩ := hbase h.1 rfl
        refine ⟨(b, w.2) :: vs, ?_, ?_, fun x hx => ?_⟩
        · rw [List.map_cons, List.map_cons, h5]
          exact congrArg (· :: _) (Prod.ext h9 rfl)
        · simp [h6]
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨h8, h10⟩
          · exact h7 x hx
    obtain ⟨vs, h5, h6, h7⟩ := h4 ws h2
    rw [h5, h6] at hline
    by_contra! hcon
    have h8 : ∀ w ∈ vs, w.2 * ∑ i ∈ S, (dgt κ i - 6) ≤ w.2 * (2 * cnt w.1 S) := fun w hw => by
      refine Nat.mul_le_mul_left _ ?_
      have h9 := hcon w.1 (by
        change IsBase (loopPart fun i : Fin (P.sec k).N => (((P.sec k).vac P.L).var i).vec P.L) w.1
        rw [← hv]
        exact (h7 w hw).1) fun j => by
          have := (h7 w hw).2 j
          omega
      have h10 : ((∑ i ∈ S, (dgt κ i - 6) : ℕ) : ℤ) = ∑ i ∈ S, (((dgt κ i : ℕ) : ℤ) - 6) := by
        push_cast
        refine sum_congr rfl fun i hi => ?_
        have := hS' i hi
        omega
      have h11 : ∑ i ∈ S, (((dgt κ i : ℕ) : ℤ) - 6) ≤ (2 + ((0 : ℕ) : ℤ)) * (cnt w.1 S : ℤ) := h9
      rw [← h10, Nat.cast_zero, add_zero] at h11
      exact Int.ofNat_le.1 (h11.trans_eq (Nat.cast_mul 2 _).symm)
    have h9 : (vs.map Prod.snd).sum * ∑ i ∈ S, (dgt κ i - 6) ≤
        2 * ∑ i ∈ S, load (vs.map fun w => (List.ofFn fun j => (w.1 j : ℕ), w.2)) i := by
      rw [sum_load vs (fun w hw => (h7 w hw).1), ← List.sum_map_mul_right, ← List.sum_map_mul_left]
      exact List.sum_le_sum fun w hw => (h8 w hw).trans_eq (Nat.mul_left_comm _ _ _)
    rw [mul_sum, mul_sum] at h9
    exact absurd h9 (not_le.2 (sum_lt_sum_of_nonempty hne fun i hi => (hline i (hS' i hi)).1))
  · change Finset (Fin (P.sec k).N) at A E
    obtain rfl : E = ∅ := eq_empty_of_forall_notMem fun i hi => hE i hi (by
      change (((P.sec k).vac P.L).var i).u.getD P.L 0 = 0
      rw [Sec.var_vac]
      exact getD_take_self _ _)
    replace hAE (i) (hi : i ∈ A) := hAE i (mem_union_left _ hi)
    replace hne : A.Nonempty :=
      hne.imp fun i hi => (mem_union.1 hi).resolve_right (notMem_empty _)
    obtain ⟨b, h4, h5, h6⟩ :=
      hbase (b := baseAt (P.bases k) p) (by rw [Bool.and_eq_true]; exact h1) rfl
    have h7 (i) (hi : i ∈ A) : dgt κ i = 7 ∧ i ∈ univ.image b := by
      have h8 : (((P.sec k).vac P.L).var i).a = 0 ∧ (((P.sec k).vac P.L).var i).b = 0 :=
        (hA i hi).2
      rw [Sec.var_vac] at h8
      obtain ⟨h9, h10⟩ := (hline i (by have := hAE i hi; omega)).2 h8.1 h8.2
      refine ⟨h9, ?_⟩
      rw [h5] at h10
      simpa [List.mem_ofFn', Fin.ext_iff] using h10
    have h8 : cnt b A = A.card := by
      rw [cnt, ← card_image_of_injective _ (injective_of_isBase h4)]
      congr 1
      ext i
      simp only [mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨j, h9, h10⟩ => h10 ▸ h9, fun hi => ?_⟩
      obtain ⟨j, -, h9⟩ := mem_image.1 (h7 i hi).2
      exact ⟨j, h9 ▸ hi, h9⟩
    refine ⟨b, ?_, fun j => ?_, 0, fun b' hb' _ => ?_, ?_⟩
    · change IsBase (loopPart fun i : Fin (P.sec k).N => (((P.sec k).vac P.L).var i).vec P.L) b
      rwa [← hv]
    · have := h6 j
      omega
    · change IsBase (loopPart fun i : Fin (P.sec k).N =>
        (((P.sec k).vac P.L).var i).vec P.L) b' at hb'
      change 2 * cnt b' A + cnt b' ∅ + 0 ≤ 2 * cnt b (A ∪ ∅)
      have h9 := cnt_le hb' A
      have h11 : cnt b' (∅ : Finset (Fin (P.sec k).N)) = 0 :=
        Nat.le_zero.1 (cnt_le hb' ∅)
      have h12 (x y z : ℕ) (h1 : x ≤ z) (h2 : y = 0) : 2 * x + y + 0 ≤ 2 * z := by omega
      rw [union_empty, h8]
      exact h12 _ _ _ h9 h11
    · change 2 * ∑ i ∈ A, (((dgt κ i : ℕ) : ℤ) - 6) + ∑ i ∈ (∅ : Finset (Fin (P.sec k).N)),
        (((dgt κ i : ℕ) : ℤ) - 6) <
          2 * (2 + ((0 : ℕ) : ℤ)) * (cnt b (A ∪ ∅) : ℤ) + _ * ((0 : ℕ) : ℤ)
      have h9 : ∑ i ∈ A, (((dgt κ i : ℕ) : ℤ) - 6) = A.card := by
        rw [sum_congr rfl fun i hi => by rw [(h7 i hi).1], sum_const]
        simp
      have h10 : 0 < A.card := hne.card_pos
      rw [union_empty, h8, h9, sum_empty]
      push_cast
      omega

/-- **A label without a pole, below the threshold.** The strict inequalities hold for the lines
without their external momentum and for each monomial of the symbol of the numerators. Then the
value is bounded near `d = 4`. -/
theorem Prob.Below.isBigO_val_of_conv (h : P.Below k R)
    {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ} (hn : Off (P.sec k).lines n)
    (hC : ∀ α : Option (Fin ((P.sec k).N + (P.sec k).M)) →₀ ℕ,
      (∃ t : ℝ, α ∈ (F3cJet.jetPow (PolyJet.total ((P.sec k).form P.L t).polyU
        (((P.sec k).form P.L t).phi (P.sq t))) (JetParams.negPart n) 1).support) →
      (∀ b, n b ≤ 0 → α (some b) = 0) →
        ∃ m, (P.vac k).Conv 0 (fun i : Fin (P.sec k).N =>
          n ((P.sec k).lines i) + (α (some ((P.sec k).lines i)) : ℤ)) (α none) m)
    {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ}
    (hR : ∀ᶠ t in 𝓝 t₀, R t) :
    (fun x : ℝ × ℝ => P.val x.1 x.2 k n) =O[l ×ˢ 𝓝 t₀] fun _ => (1 : ℂ) := by
  classical
  rcases h.exists_jet hn hl hi hR with h1 | ⟨N, f, v, Hv, Phi, hK, h0, hv, hS, A, J,
    ⟨hv', hHv⟩, hJ, hn1, hoff, -, -, -, hT, h1⟩
  · exact (isBigO_zero _ _).congr' h1.symm .rfl
  refine (J.isBigO_jetJ_of_support fun α ⟨x, hx⟩ hα => ?_).congr' h1.symm .rfl
  obtain ⟨t, ht⟩ := hT x
  obtain ⟨m, hC⟩ := hC α ⟨t, ht ▸ hx⟩ fun b hb => hα b fun ⟨i, hi⟩ => by
    have := hn1 i
    rw [hi] at this
    omega
  let n' (b : Fin ((P.sec k).N + (P.sec k).M)) : ℤ := n b + (α (some b) : ℤ)
  have hf (i : Fin N) : 1 ≤ n' ((P.sec k).lines (f i)) := by
    have := hn1 i
    rw [hJ] at this
    simp only [n']
    omega
  have hf' (i : Fin (P.sec k).N) (hi : 1 ≤ n' ((P.sec k).lines i)) : ∃ j, f j = i := by
    by_contra h2
    have h3 := hoff ((P.sec k).lines i) (by
      rintro ⟨j, hj⟩
      rw [hJ] at hj
      exact h2 ⟨j, (P.sec k).lines.injective hj⟩)
    have h4 := hα ((P.sec k).lines i) (by
      rintro ⟨j, hj⟩
      rw [hJ] at hj
      exact h2 ⟨j, (P.sec k).lines.injective hj⟩)
    simp only [n', h4] at hi
    omega
  -- bases of the lines with positive powers
  have hbase (b : Fin P.L → Fin (P.sec k).N)
      (hb : IsBase (loopPart fun i : Fin (P.sec k).N => (((P.sec k).vac P.L).var i).vec P.L) b)
      (hp : ∀ j, 1 ≤ n' ((P.sec k).lines (b j))) :
      ∃ b' : Fin P.L → Fin N, IsBase v b' ∧ ∀ S : Finset (Fin N), cnt b' S = cnt b (S.map f) := by
    choose b' hb' using fun j => hf' (b j) (hp j)
    obtain rfl : f ∘ b' = b := funext hb'
    refine ⟨b', ?_, fun S => by simp [cnt_eq_sum]⟩
    have h2 : (fun j => v (b' j)) = fun j => loopPart
        (fun i : Fin (P.sec k).N => (((P.sec k).vac P.L).var i).vec P.L) ((f ∘ b') j) :=
      funext fun j => (hv' (b' j)).trans (congrFun (P.loopPart_vac k).symm _)
    unfold IsBase at hb ⊢
    rw [h2]
    exact hb
  have hconv : LineCone.Conv v Hv (fun _ => False) (fun i => n' (J.g i)) (α none) m := by
    have hsum (S : Finset (Fin N)) :
        ∑ i ∈ S, n' (J.g i) = ∑ i ∈ S.map f, n' ((P.sec k).lines i) := by
      rw [sum_map]
      exact sum_congr rfl fun i _ => by rw [hJ]
    refine ⟨?_, fun S hS => ?_, fun S E hA hE hne => ?_⟩
    · have h2 : (univ : Finset (Fin N)).map f =
          univ.filter fun i => 1 ≤ n' ((P.sec k).lines i) := by
        ext i
        simp only [Finset.mem_map, mem_univ, true_and, mem_filter]
        exact ⟨fun ⟨j, hj⟩ => hj ▸ hf j, hf' i⟩
      have h3 : ∑ i : Fin (P.sec k).N with 1 ≤ n' ((P.sec k).lines i), n' ((P.sec k).lines i) <
          (2 + (α none : ℤ)) * (P.L + 1) + m := hC.total
      rw [hsum, h2]
      linarith
    · obtain ⟨b, hb, h2, h3⟩ := hC.lower (S.map f) (fun i hi => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
        exact hf j) (hS.map)
      obtain ⟨b', hb', h4⟩ := hbase b hb h2
      refine ⟨b', hb', ?_⟩
      rw [hsum, h4]
      exact h3
    · obtain rfl : E = ∅ := eq_empty_of_forall_notMem hE
      rw [union_empty] at hne
      have hA' : ∀ i ∈ S.map f, (((P.vac k).sec 0).var i).u.getD P.L 0 = 0 ∧
          (((P.vac k).sec 0).var i).a = 0 ∧ (((P.vac k).sec 0).var i).b = 0 := fun i hi => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
        have h5 : (P.sec k).N = ((P.vac k).sec 0).N := rfl
        have h4 := not_not.1 fun h => (hA j hj).1 ((hHv j).2 h)
        change (((P.sec k).vac P.L).var (f j)).u.getD P.L 0 = 0 ∧
          (((P.sec k).vac P.L).var (f j)).a = 0 ∧ (((P.sec k).vac P.L).var (f j)).b = 0
        rw [Sec.var_vac]
        exact ⟨getD_take_self _ _, h4⟩
      obtain ⟨b, hb, h2, g, h3, h3'⟩ := hC.upper (S.map f) ∅ (fun i hi => by
        rw [union_empty] at hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
        exact hf j) hA' (by simp) (by rw [union_empty]; exact hne.map)
      obtain ⟨b', hb', h4⟩ := hbase b hb h2
      refine ⟨b', hb', g, fun b₁ hb₁ => ?_, ?_⟩
      · have h5 (T : Finset (Fin N)) : cnt b₁ T = cnt (f ∘ b₁) (T.map f) := by
          simp [cnt_eq_sum]
        have h6 : IsBase (loopPart fun i : Fin (P.sec k).N => (((P.sec k).vac P.L).var i).vec P.L)
            (f ∘ b₁) := by
          have h7 : (fun j => v (b₁ j)) = fun j => loopPart
              (fun i : Fin (P.sec k).N => (((P.sec k).vac P.L).var i).vec P.L) ((f ∘ b₁) j) :=
            funext fun j => (hv' (b₁ j)).trans (congrFun (P.loopPart_vac k).symm _)
          unfold IsBase at hb₁ ⊢
          rw [h7] at hb₁
          exact hb₁
        rw [h4, h5, h5, map_union]
        exact h3 _ h6 fun j => hf (b₁ j)
      · have h3' : 2 * ∑ i ∈ S.map f, n' ((P.sec k).lines i) + 0 <
            2 * (2 + (α none : ℤ)) * (cnt b (S.map f ∪ ∅) : ℤ) + m * g := h3'
        rw [union_empty] at h3'
        rw [sum_empty, hsum, union_empty, h4]
        exact h3'
  exact hconv.isBigO_normJ A fun i => by
    have := hn1 i
    simp only [n']
    omega

/-- **A packed label with a bounded value** near `(4, t₀)` has a holomorphic extension there. The
powers of the numerators are at most `0`. -/
theorem Prob.Below.ext_pack_of_isBigO (h : P.Below k R) {N κ : ℕ} (hN : (P.sec k).K = N)
    (hk : κ / 16 ^ N = k) (hκ : ∀ a < N, (P.sec k).N ≤ a → dgt κ a ≤ 6) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (hR : ∀ᶠ t in 𝓝 t₀, R t)
    (hb : (fun x : ℝ × ℝ => P.packVal N x.1 x.2 κ) =O[l ×ˢ 𝓝 t₀] fun _ => (1 : ℂ)) :
    Ext l t₀ 0 fun x => P.packVal N x.1 x.2 κ :=
  (h.ext_pack hN hk hκ hl hi hR).of_isBigO hl (ne_four_of_irr hi)
    (by simpa only [pow_zero] using hb)

/-- **A packed label that passes the check** has a holomorphic extension near `(4, t₀)`: it has no
pole at `d = 4`, and it has a limit. -/
theorem Prob.Below.ext_pack_of_mix (h : P.Below k R) {N κ p : ℕ} {ws : List (ℕ × ℕ)}
    (hN : (P.sec k).K = N) (hk : κ / 16 ^ N = k) {bs : ℕ → List (List ℕ)} (hbs : bs k = P.bases k)
    (hκ : P.mixOk N bs κ p ws = true) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (hR : ∀ᶠ t in 𝓝 t₀, R t) :
    Ext l t₀ 0 fun x => P.packVal N x.1 x.2 κ := by
  obtain ⟨h1, hC⟩ := P.conv_of_mix hN hk hbs hκ
  have h4 := off_idx hN (κ := κ) fun a ha h5 => ((h1 a ha).2 h5).le
  have h3 : JetParams.negPart (idx (P.sec k).K κ) = 0 := funext fun b => by
    have h5 := (h1 b (b.2.trans_eq hN)).1
    change (-(((dgt κ b : ℕ) : ℤ) - 6)).toNat = 0
    omega
  have h6 : (fun x : ℝ × ℝ => P.packVal N x.1 x.2 κ) =
      fun x => P.val x.1 x.2 k (idx (P.sec k).K κ) :=
    funext fun x => packVal_eq (d := x.1) (t := x.2) hN hk
  rw [h6]
  refine (h.ext_val h4 hl hi hR).of_isBigO hl (ne_four_of_irr hi) ?_
  simp only [pow_zero]
  refine h.isBigO_val_of_conv h4 (fun α ⟨t, hα⟩ _ =>
    ⟨∑ i : Fin (P.sec k).N, (dgt κ i - 6), ?_⟩) hl hi hR
  have h7 : α = 0 := by
    rw [h3, F3cJet.jetPow_zero, Module.End.one_apply] at hα
    by_contra h8
    exact (MvPolynomial.mem_support_iff.1 hα) (MvPolynomial.coeff_one α |>.trans
      (ite_eq_right (Ne.symm h8)))
  subst h7
  refine hC.congr (fun i => ?_) fun i _ => ?_
  all_goals
    have h10 : idx (P.sec k).K κ ((P.sec k).lines i) = ((dgt κ i : ℕ) : ℤ) - 6 := rfl
    simp only [h10, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, add_zero]

end QED.DimReg.GaussCert

end
