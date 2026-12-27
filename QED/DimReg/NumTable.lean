/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetBound
public import QED.DimReg.PoleTable

/-!
# The table for numerators, packed for the kernel

The key of an entry is the packed list of the powers of the numerators that are still to be used,
followed by the digits `1 + |r| w u - s`, where `s` is the slack of the row `u` (the row of the
total degree has the digit `0`). The number `w u` is stored in the row, after its last entry. A
raise by an exponent is a truncated subtraction of the digits (`Pack.satS`), as for the positive
labels. Once no power is left, the key is the state of the table for the positive labels.
`numTable_ok`: if all entries pass `stepQ`, the table passes `JetBound.numOk`.
-/

@[expose] public section

open QED.DimReg.LineCont.FacetPole QED.DimReg.LineCont.JetBound

namespace QED.DimReg.LineCont.Pack

variable {N K : ℕ}

/-- The bound for the loss of the slack for each unit of a numerator power, stored in the row. -/
def lossW (N : ℕ) (u : List ℤ) : ℤ := u.getD (N + 1) 0

/-- The value at a key; without powers of numerators it is that of the table `tP`. -/
noncomputable def getQ (s : ℕ) (tP tQ : Tab) (r c : ℕ) : Option ℕ :=
  bif r == 0 then tP.get c else tQ.get (r * 2 ^ s + c)

/-- **The check of one entry**: `x` is the key, `v = p + 8 b` the entry, `b` the chosen variable. -/
noncomputable def stepQ (H HK s : ℕ) (Es : List (ℕ × ℕ)) (tP tQ : Tab) (x v : ℕ) : Bool :=
  let r := x / 2 ^ s
  let c := x % 2 ^ s
  let b := 4 * (v / 8)
  Nat.ble 1 ((r >>> b) % 16) && Es.all fun e => (e.1 >>> b) % 16 == 0 ||
    (!(satS HK e.1 r == 0) || (getQ s tP tQ (satS HK r e.1) (satS H c e.2)).elim false
      fun w => Nat.ble (w % 8) (v % 8))

/-- The part of an exponent off the face with the variables `gl`. -/
def offL (K : ℕ) (gl e : List ℕ) : List ℕ :=
  (List.range K).map fun c => bif gl.contains c then 0 else e.getD c 0

/-- The raise of the digit of the row `u` by the exponent `e`. -/
def raiseL (N K : ℕ) (gl e : List ℕ) (u : List ℤ) : ℤ :=
  ((offL K gl e).sum : ℤ) * lossW N u + rowNat N u (gl.map fun c => e.getD c 0)

/-- The conditions on the rows and exponents that do not concern the table. -/
def expsOk (N Lp K : ℕ) (U : List (List ℤ)) (gl : List ℕ) (E : List (List ℕ)) (Es : List (ℕ × ℕ)) :
    Bool :=
  E.all fun e => (U.all fun u => decide (0 ≤ raiseL N K gl e u) && decide (raiseL N K gl e u < 8))
    && (((offL K gl e).all fun d => decide (d < 8)) && ((offL K gl e).all (fun d => d == 0) ||
      Es.contains (enc (offL K gl e), enc (U.map fun u => dig N Lp u (raiseL N K gl e u)))))

/-- The digits of the slacks `v` when the powers `r` are still to be used. -/
def digs (N Lp : ℕ) (U : List (List ℤ)) (r : Fin K → ℕ) (v : List ℤ) : List ℕ :=
  List.zipWith (fun u s => dig N Lp u (1 + (∑ c, r c : ℕ) * lossW N u - s)) U v

open Classical in
/-- The table as a function of the powers and the slacks. -/
noncomputable def tabQ (Lp : ℕ) (U : List (List ℤ)) (g : Fin N → Fin K) (tP tQ : Tab)
    (r : Fin K → ℕ) (v : List ℤ) : Option ℕ :=
  if v.length = U.length ∧ (∀ i, r (g i) = 0) ∧ (∀ c, r c < 8) ∧
      ∀ d ∈ digs N Lp U r v, d < 8 then
    (getQ (4 * U.length) tP tQ (enc (List.ofFn r)) (enc (digs N Lp U r v))).map (· % 8)
  else none

theorem enc_lt : ∀ l : List ℕ, (∀ d ∈ l, d < 16) → enc l < 2 ^ (4 * l.length)
  | [], _ => by simp [enc]
  | a :: l, h => by
    have := enc_lt l fun d hd => h d (List.mem_cons_of_mem _ hd)
    have := h a List.mem_cons_self
    rw [enc, List.length_cons, show 4 * (l.length + 1) = 4 * l.length + 4 by ring, pow_add]
    omega

/-- The part of the exponent `e` off the face, as a function. -/
def offF (g : Fin N → Fin K) (e : List ℕ) : Fin K → ℕ :=
  fun c => if ∃ i, g i = c then 0 else exF K e c

theorem offL_eq {g : Fin N → Fin K} {gl : List ℕ} (hg : gl = List.ofFn fun i => (g i : ℕ))
    (e : List ℕ) : offL K gl e = List.ofFn (offF g e) := by
  refine List.ext_getElem (by simp [offL]) fun c h1 h2 => ?_
  have hc : gl.contains c = true ↔ ∃ i, (g i : ℕ) = c := by
    rw [List.contains_iff_mem, hg, List.mem_ofFn]
  simp only [offL, List.getElem_map, List.getElem_range, List.getElem_ofFn, offF, exF, Fin.ext_iff]
  by_cases h : ∃ i, (g i : ℕ) = c
  · rw [hc.2 h, ite_eq_left h]; rfl
  · rw [Bool.eq_false_iff.2 fun h' => h (hc.1 h'), ite_eq_right h]; rfl

theorem raiseL_eq {g : Fin N → Fin K} {gl : List ℕ} (hg : gl = List.ofFn fun i => (g i : ℕ))
    (e : List ℕ) (u : List ℤ) :
    raiseL N K gl e u = (∑ c, offF g e c : ℕ) * lossW N u + rowF u g (exF K e) := by
  rw [raiseL, offL_eq hg, List.sum_ofFn]
  congr 1
  rw [rowNat, rowF, hg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) < ((List.ofFn fun i => (g i : ℕ)).map fun c => e.getD c 0).length := by simp
  rw [List.getD_eq_getElem _ 0 hi]
  simp [exF]

theorem lossOk_of {Lp : ℕ} {g : Fin N → Fin K} {gl : List ℕ}
    (hg : gl = List.ofFn fun i => (g i : ℕ)) {U : List (List ℤ)} {E : List (List ℕ)}
    {Es : List (ℕ × ℕ)} (h : expsOk N Lp K U gl E Es = true) : LossOk U (lossW N) g E := by
  intro u hu e he
  simp only [expsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have h1 := ((h e he).1 u hu).1
  rw [raiseL_eq hg] at h1
  have h2 : ∑ c, offF g e c = ∑ c, if ∃ i, g i = c then 0 else exF K e c := rfl
  rw [h2] at h1
  omega

theorem enc_zeros : ∀ n, enc (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, enc, enc_zeros n]

/-- **Soundness of the packed check for numerators.** -/
theorem numTable_ok {Lp : ℕ} {g : Fin N → Fin K} {gl : List ℕ}
    (hg : gl = List.ofFn fun i => (g i : ℕ))
    {U : List (List ℤ)} {E : List (List ℕ)} {Es : List (ℕ × ℕ)} {tP tQ : Tab}
    (hE : expsOk N Lp K U gl E Es = true)
    (ht : tQ.all (stepQ (rep 8 U.length) (rep 8 K) (4 * U.length) Es tP tQ) = true)
    (r : Fin K → ℕ) (v : List ℤ) (p : ℕ) (h : tabQ Lp U g tP tQ r v = some p) :
    numOk U (lossW N) g E (tabP N Lp U tP) (tabQ Lp U g tP tQ) r v p := by
  classical
  rw [tabQ] at h
  split_ifs at h with hv
  obtain ⟨hl, hr, hr32, hd⟩ := hv
  have hdl : (digs N Lp U r v).length = U.length := by simp [digs, hl]
  rw [numOk]
  by_cases h0 : r = 0
  · subst h0
    have h0 : enc (List.ofFn (0 : Fin K → ℕ)) = 0 := by
      rw [show List.ofFn (0 : Fin K → ℕ) = List.replicate K 0 from List.ofFn_const K 0, enc_zeros]
    have hdv : digs N Lp U (0 : Fin K → ℕ) v =
        List.zipWith (fun u e => dig N Lp u (1 - e)) U (v.map (min 1)) := by
      refine List.ext_getElem (by simp [digs, hl]) fun i h1 h2 => ?_
      simp only [digs, List.getElem_zipWith, List.getElem_map, Pi.zero_apply,
        Finset.sum_const_zero, Nat.cast_zero, zero_mul, add_zero, dig]
      cases FacetFamily.isDeg N Lp (U[i]'(by simp [digs] at h1; omega)) with
      | true => rfl
      | false => simp only [Bool.cond_false]; omega
    rw [ite_eq_left rfl]
    rw [h0, getQ, beq_self_eq_true, Bool.cond_true, hdv] at h
    rw [hdv] at hd
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨(w % 8, w / 8), ?_, le_rfl⟩
    rw [tabP, ite_eq_left ⟨by simpa using hl, hd⟩, encV, hw]
    rfl
  rw [ite_eq_right h0]
  have hr64 : ∀ d ∈ List.ofFn r, d < 8 := fun d hd => by
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hd
    exact hr32 c
  have hrne : enc (List.ofFn r) ≠ 0 := fun h' => h0 (funext fun c =>
    enc_eq_zero _ h' _ (List.mem_ofFn.2 ⟨c, rfl⟩))
  rw [getQ, beq_eq_false_iff_ne.2 hrne, Bool.cond_false] at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  have hs := Tab.of_get ht hw
  have hlt := enc_lt (digs N Lp U r v) fun d h' => (hd d h').trans (by norm_num)
  rw [hdl] at hlt
  set c₀ := enc (digs N Lp U r v) with hc₀
  have hdiv : (enc (List.ofFn r) * 2 ^ (4 * U.length) + c₀) / 2 ^ (4 * U.length) =
      enc (List.ofFn r) := by
    rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, add_zero]
  have hmod : (enc (List.ofFn r) * 2 ^ (4 * U.length) + c₀) % 2 ^ (4 * U.length) = c₀ := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  simp only [stepQ, hdiv, hmod, Bool.and_eq_true, Nat.ble_eq] at hs
  obtain ⟨h1, h2⟩ := hs
  rw [enc_digit _ _ fun d h' => (hr64 d h').trans (by norm_num)] at h1
  have hbK : w / 8 < K := by
    by_contra hk
    rw [List.getD_eq_default _ _ (by simpa using hk)] at h1
    omega
  rw [List.getD_eq_getElem _ _ (by simpa using hbK), List.getElem_ofFn] at h1
  refine ⟨⟨w / 8, hbK⟩, h1, fun e he => ?_⟩
  have hbf : ¬ ∃ i, g i = ⟨w / 8, hbK⟩ := fun ⟨i, hi⟩ => by
    have := hr i
    rw [hi] at this
    omega
  simp only [expsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hE
  obtain ⟨hE1, hE2, hE3⟩ := hE e he
  rw [offL_eq hg] at hE2 hE3
  rw [Bool.or_eq_true] at hE3
  rcases hE3 with hE3 | hE3
  · left
    have := List.all_eq_true.1 hE3 _ (List.mem_ofFn.2 ⟨⟨w / 8, hbK⟩, rfl⟩)
    simpa [offF, hbf] using this
  have h3 := List.all_eq_true.1 h2 _ (List.contains_iff_mem.1 hE3)
  simp only [Bool.or_eq_true, beq_iff_eq] at h3
  have hE64 : ∀ d ∈ List.ofFn (offF g e), d < 16 := fun d h' => (hE2 d h').trans (by norm_num)
  rcases h3 with h3 | h3 | h3
  · left
    rw [enc_digit _ _ hE64, List.getD_eq_getElem _ _ (by simpa using hbK), List.getElem_ofFn] at h3
    simpa [offF, hbf] using h3
  · right; left
    by_contra hc
    have hle : ∀ c, offF g e c ≤ r c := fun c => by
      by_cases hf : ∃ i, g i = c
      · simp [offF, hf]
      · have : ¬ r c < exF K e c := fun h' => hc ⟨c, fun i hi => hf ⟨i, hi⟩, h'⟩
        simp only [offF, hf, ite_false]
        omega
    have h4 := satS_enc (List.ofFn (offF g e)) (List.ofFn r) (by simp) hE2 hr64
    rw [List.length_ofFn] at h4
    have h5 : List.zipWith (· - ·) (List.ofFn (offF g e)) (List.ofFn r) =
        List.replicate K 0 := by
      refine List.ext_getElem (by simp) fun c h6 h7 => ?_
      have := hle ⟨c, by simpa using h7⟩
      simp only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_replicate]
      omega
    rw [h4, h5, enc_zeros] at h3
    simp at h3
  right
  -- the powers and the digits after the raise
  have hrest : satS (rep 8 K) (enc (List.ofFn r)) (enc (List.ofFn (offF g e))) =
      enc (List.ofFn (rest g r (exF K e))) := by
    have h4 := satS_enc (List.ofFn r) (List.ofFn (offF g e)) (by simp) hr64 hE2
    rw [List.length_ofFn] at h4
    rw [h4]
    congr 1
    refine List.ext_getElem (by simp) fun c h6 h7 => ?_
    simp only [List.getElem_zipWith, List.getElem_ofFn, rest, offF]
    split_ifs with hf
    · obtain ⟨i, hi⟩ := hf
      rw [← hi, hr i]
    · rfl
  by_cases hle : ∀ c, offF g e c ≤ r c
  swap
  · left
    push Not at hle
    obtain ⟨c, hc⟩ := hle
    by_cases hf : ∃ i, g i = c
    · simp [offF, hf] at hc
    · refine ⟨c, fun i hi => hf ⟨i, hi⟩, ?_⟩
      simpa only [offF, hf, ite_false] using hc
  right
  set r' := rest g r (exF K e) with hr'
  have hr'f : ∀ i, r' (g i) = 0 := fun i => by simp [hr', rest]
  have hr'r : ∀ c, r' c + offF g e c = r c := fun c => by
    have := hle c
    simp only [hr', rest, offF] at this ⊢
    split_ifs at this ⊢ with hf
    · obtain ⟨i, hi⟩ := hf
      rw [← hi, hr i]
    · omega
  have hsum : ∑ c, r c = ∑ c, r' c + ∑ c, offF g e c := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => (hr'r c).symm
  -- the digits after the raise
  set v' := List.zipWith (fun u s => min (s + rowF u g (exF K e))
    (1 + (∑ c, r' c : ℕ) * lossW N u)) U v with hv'
  have hl' : v'.length = U.length := by simp [hv', hl]
  have hdig : digs N Lp U r' v' = List.zipWith (· - ·) (digs N Lp U r v)
      (U.map fun u => dig N Lp u (raiseL N K gl e u)) := by
    refine List.ext_getElem (by simp [digs, hl, hl']) fun i h1 h2 => ?_
    have hiU : i < U.length := by simp [digs] at h1; omega
    have h6 := (hE1 _ (List.getElem_mem hiU)).1
    simp only [digs, hv', List.getElem_zipWith, List.getElem_map, dig]
    cases FacetFamily.isDeg N Lp U[i] with
    | true => rfl
    | false =>
      simp only [Bool.cond_false]
      rw [raiseL_eq hg] at h6 ⊢
      have h7 : ((∑ c, r c : ℕ) : ℤ) * lossW N U[i] = (∑ c, r' c : ℕ) * lossW N U[i] +
          (∑ c, offF g e c : ℕ) * lossW N U[i] := by rw [hsum, Nat.cast_add, add_mul]
      generalize ((∑ c, r c : ℕ) : ℤ) * lossW N U[i] = a₀ at *
      generalize ((∑ c, r' c : ℕ) : ℤ) * lossW N U[i] = a at *
      generalize ((∑ c, offF g e c : ℕ) : ℤ) * lossW N U[i] = b at *
      omega
  have hd' : ∀ d ∈ digs N Lp U r' v', d < 8 := fun d h' => by
    rw [hdig] at h'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h'
    rw [List.getElem_zipWith]
    exact (Nat.sub_le _ _).trans_lt (hd _ (List.getElem_mem _))
  have hslack : satS (rep 8 U.length) c₀ (enc (U.map fun u => dig N Lp u (raiseL N K gl e u))) =
      enc (digs N Lp U r' v') := by
    have h4 := satS_enc (digs N Lp U r v) (U.map fun u => dig N Lp u (raiseL N K gl e u))
      (by simp [hdl]) hd (fun d h' => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h'
        have := hE1 u hu
        unfold dig
        cases FacetFamily.isDeg N Lp u <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega)
    rw [hdl] at h4
    rw [hc₀, h4, hdig]
  rw [hrest, hslack] at h3
  rw [tabQ, ite_eq_left ⟨hl', hr'f, fun c => by have := hr'r c; have := hr32 c; omega, hd'⟩]
  cases hget : getQ (4 * U.length) tP tQ (enc (List.ofFn r')) (enc (digs N Lp U r' v')) with
  | none => rw [hget] at h3; simp at h3
  | some z =>
    rw [hget, Option.elim_some, Nat.ble_eq] at h3
    exact ⟨z % 8, h3, rfl⟩

end QED.DimReg.LineCont.Pack
