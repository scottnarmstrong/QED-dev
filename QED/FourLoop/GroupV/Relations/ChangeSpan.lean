/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.PackedHosts
public import QED.FourLoop.GroupV.Relations.ChangeLines

/-!
# Change Span

Recovery of matrix span identities from the packed span check.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV Finset
namespace QED.FourLoop.GroupV.Relations.ChangeProof

/-- The coefficient of a momentum in the proposed combination of target lines. -/
def spanCoeff (k : ℕ) (c : List ℕ) (ls : List (ℕ × ℕ)) (i : Fin 5) : ℤ :=
  (List.zipWith (fun z w => ((z : ℤ) - 128) * ((prob.sec k).var w.2).u.getD i 0)
    c ls).sum

/-- Adding the number `lineMinus` amounts to subtracting `128` modulo `2 ^ 800`. -/
theorem N1_mod (z : ℕ) : (↑(z + lineMinus) : ℤ) ≡ (z : ℤ) - 128 [ZMOD 2 ^ 800] := by
  rw [Nat.cast_add, show (lineMinus : ℤ) = 2 ^ 800 - 128 by decide +kernel]
  simpa only [sub_eq_add_neg, zero_add] using
    (Int.ModEq.refl (z : ℤ)).add (Int.modulus_modEq_zero.sub (Int.ModEq.refl (128 : ℤ)))

private theorem lin_add (f g : Fin 5 → ℤ) :
    lin (fun i => f i + g i) = lin f + lin g := by simp [lin, add_mul, sum_add_distrib]

private theorem lin_smul (z : ℤ) (f : Fin 5 → ℤ) :
    lin (fun i => z * f i) = z * lin f := by simp [lin, Finset.mul_sum, mul_assoc]

/-- The packed line combination encodes its signed coefficients modulo the word base. -/
theorem span_mod (k : ℕ) (c : List ℕ) (ls : List (ℕ × ℕ))
    (hb : ∀ w ∈ ls, w.2 < 14) :
    (spanS (hdOf k).p c ls : ℤ) ≡ lin (spanCoeff k c ls) [ZMOD 2 ^ 800] := by
  induction c generalizing ls with
  | nil => simp [spanS, spanCoeff, lin, -Int.reducePow]
  | cons z c ih =>
    cases ls with
    | nil => simp [spanS, spanCoeff, lin, -Int.reducePow]
    | cons w ls =>
      change (↑((z + lineMinus) * at8 (hdOf k).p w.2 + spanS (hdOf k).p c ls) : ℤ) ≡
        lin (fun i => ((z : ℤ) - 128) * ((prob.sec k).var w.2).u.getD i 0 +
          spanCoeff k c ls i) [ZMOD 2 ^ 800]
      rw [Nat.cast_add, Nat.cast_mul, lin_add, lin_smul, at8_p k w.2 (hb w List.mem_cons_self)]
      exact (N1_mod z |>.mul (packF_mod _)).add (ih ls fun w hw => hb w (List.mem_cons_of_mem _ hw))

/-- The recursive span test with an explicit list of expected positions. -/
private noncomputable def spanCheck (p E : ℕ) (ls : List (ℕ × ℕ))
    (C : List (List ℕ)) (es : List ℕ) : Bool :=
  List.rec (fun es => List.rec true (fun _ _ _ => false) es)
    (fun c _ ih es => List.rec false (fun e es' _ =>
      andB (List.rec true (fun z _ i => andB (Nat.ble z 255) i) c)
        (andB (Nat.beq (Nat.land (spanS p c ls) (Nat.sub (Nat.pow 2 352) 1))
          (Nat.mul E (Nat.pow 2 e))) (ih es'))) es) C es

private theorem spanCheck_spec (p E : ℕ) (ls : List (ℕ × ℕ)) (C : List (List ℕ)) (es : List ℕ)
    (h : spanCheck p E ls C es = true) (i : ℕ) (hi : i < es.length) :
    (∀ z ∈ C.getD i [], z ≤ 255) ∧
      Nat.land (spanS p (C.getD i []) ls) (2 ^ 352 - 1) = E * 2 ^ es.getD i 0 := by
  have hc (c : List ℕ) :
      List.rec true (fun z _ i => andB (Nat.ble z 255) i) c = true ↔ ∀ z ∈ c, z ≤ 255 := by
    induction c <;> simp_all [andB_true]
  induction es generalizing C i with
  | nil => simp at hi
  | cons e es ih =>
    cases C with
    | nil => cases h
    | cons c C =>
      change andB _ (andB _ (spanCheck p E ls C es)) = true at h
      rw [andB_true, andB_true, hc, Nat.beq_eq] at h
      cases i with
      | zero =>
        generalize (352 : ℕ) = m at h ⊢
        exact ⟨h.1, h.2.1⟩
      | succ i => simpa only [List.getD_cons_succ] using ih C h.2.2 i (by simpa using hi)

/-- The span check certifies the bound and packed identities for each row. -/
theorem spanN_spec {p E : ℕ} {ls : List (ℕ × ℕ)} {C : List (List ℕ)}
    (h : spanN p E ls C = true) :
    1 ≤ E ∧ E ≤ 100 ∧ ∀ i : Fin 4,
      (∀ z ∈ C.getD i [], z ≤ 255) ∧
      Nat.land (spanS p (C.getD i []) ls) (2 ^ 352 - 1) = E * 2 ^ (32 * eL i) := by
  change andB (Nat.ble 1 E)
    (andB (Nat.ble E 100) (spanCheck p E ls C [0, 32, 128, 288])) = true at h
  obtain ⟨h₁, h₂, hc⟩ := by simpa only [andB_true, Nat.ble_eq] using h
  refine ⟨h₁, h₂, fun i => ?_⟩
  have hv := spanCheck_spec p E ls C [0, 32, 128, 288] hc i i.isLt
  have he : ∀ j : Fin 4, [0, 32, 128, 288].getD j 0 = 32 * eL j := by decide
  simpa only [he i] using hv

private theorem sum_zip_bound {k : ℕ} (hk : k < 17) (c : List ℕ) (ls : List (ℕ × ℕ))
    (hc : ∀ z ∈ c, z ≤ 255) (hb : ∀ w ∈ ls, w.2 < 14) (j : Fin 5) :
    |spanCoeff k c ls j| ≤ (ls.length : ℤ) * 256 := by
  induction c generalizing ls with
  | nil => simp [spanCoeff]
  | cons z c ih =>
    cases ls with
    | nil => simp [spanCoeff]
    | cons w ls =>
      change |((z : ℤ) - 128) * ((prob.sec k).var w.2).u.getD j 0 +
        spanCoeff k c ls j| ≤ ((ls.length + 1 : ℕ) : ℤ) * 256
      have hz : |(z : ℤ) - 128| ≤ 128 := by
        have := hc z List.mem_cons_self
        rw [abs_le]
        omega
      have hw := ((host_bounds ⟨k, hk⟩ ⟨w.2, hb w List.mem_cons_self⟩).2.2 j).1
      have hp : |((z : ℤ) - 128) * ((prob.sec k).var w.2).u.getD j 0| ≤ 128 * 2 := by
        rw [abs_mul]
        exact mul_le_mul hz hw (abs_nonneg _) (by decide)
      have hh := abs_add_le (((z : ℤ) - 128) * ((prob.sec k).var w.2).u.getD j 0)
        (spanCoeff k c ls j)
      have ht := ih ls (fun z hz => hc z (List.mem_cons_of_mem _ hz))
        (fun w hw => hb w (List.mem_cons_of_mem _ hw))
      push_cast
      omega

/-- The checked span identities recover the signed coefficients on the loop momenta. -/
theorem span_eq {k : ℕ} (hk : k < 17) {ls : List (ℕ × ℕ)} (hls : (ls.map Prod.snd).Nodup)
    (hb : ∀ w ∈ ls, w.2 < 14) {E : ℕ} {C : List (List ℕ)}
    (ht : spanN (hdOf k).p E ls C = true) :
    spanOk 4 (ls.map fun w => ((prob.sec k).var w.2).u) E
      (C.map fun r => r.map fun z => (z : ℤ) - 128) = true := by
  classical
  obtain ⟨h₁, h₂, hC⟩ := spanN_spec ht
  have hlen : ls.length ≤ 14 := by
    have hh := hls.length_le_of_subset (l₂ := List.range 14) (by
      intro b h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
      exact List.mem_range.2 (hb w hw))
    simpa using hh
  simp only [spanOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨by omega, fun a ha c hc => ?_⟩
  let i : Fin 4 := ⟨a, ha⟩
  let j : Fin 4 := ⟨c, hc⟩
  let loc (r : Fin 4) : Fin 11 :=
    ⟨eL r.val, (show ∀ r : Fin 4, eL r.val < 11 by decide) r⟩
  have hloc : Function.Injective loc := by
    intro r s h
    have hh : (r.castSucc : Fin 5) = s.castSucc :=
      eL_injective (congrArg Fin.val h)
    exact Fin.ext (congrArg (fun t : Fin 5 => t.val) hh)
  let f (r : Fin 4) := spanCoeff k (C.getD a []) ls r.castSucc
  let g (r : Fin 4) := if r = i then (E : ℤ) else 0
  have hB : (2 : ℤ) ^ 800 = 2 ^ 352 * 2 ^ 448 := by decide +kernel
  have hmod := (span_mod k (C.getD a []) ls hb).of_dvd (show (2 : ℤ) ^ 352 ∣ 2 ^ 800 from ⟨_, hB⟩)
  have he := low_eq (spanS (hdOf k).p (C.getD a []) ls) 352
  have htest := (hC i).2
  change Nat.land (spanS (hdOf k).p (C.getD a []) ls) (2 ^ 352 - 1) = E * 2 ^ (32 * eL a) at htest
  rw [htest, Nat.cast_mul, cast_pow32] at he
  have hg : encode LBase (place loc g) = (E : ℤ) * LBase ^ eL a := by
    rw [encode_place]
    simp [g, loc, ite_mul, i]
  have hf : lin (spanCoeff k (C.getD a []) ls) ≡ encode LBase (place loc f) [ZMOD 2 ^ 352] := by
    rw [encode_place, lin, Fin.sum_univ_castSucc]
    change (∑ r : Fin 4, f r * LBase ^ eL r.val) +
        (spanCoeff k (C.getD a []) ls (Fin.last 4)) * LBase ^ eL 4 ≡
      ∑ r : Fin 4, f r * LBase ^ eL r.val [ZMOD 2 ^ 352]
    rw [show LBase ^ eL 4 = (2 : ℤ) ^ 352 by decide +kernel, Int.add_mul_modulus_modEq_iff]
  have hfg := (he.trans hmod).trans hf
  rw [← hg] at hfg
  have hcoeff : place loc f = place loc g := by
    refine encode_inj (B := LBase) (by positivity) _ _ (fun q => ?_) ?_
    · have hff : |place loc f q| ≤ 3584 := by
        apply place_bound hloc (by decide)
        intro r
        have hh := sum_zip_bound hk _ _ (hC i).1 hb r.castSucc
        change |spanCoeff k (C.getD a []) ls r.castSucc| ≤ (ls.length : ℤ) * 256 at hh
        change |spanCoeff k (C.getD a []) ls r.castSucc| ≤ _
        omega
      have hgg : |place loc g q| ≤ 100 := by
        apply place_bound hloc (by decide)
        intro r
        unfold g
        split <;> simp only [abs_of_nonneg (Int.natCast_nonneg E), abs_zero] <;> omega
      have hh := abs_sub_triangle (place loc f q) (place loc g q)
      have hsmall : (3684 : ℤ) < LBase := by decide
      omega
    · simpa only [LBase, ← pow_mul] using hfg.symm
  have hh := congrFun hcoeff (loc j)
  simp only [place_hit hloc] at hh
  have hget : ((C.map fun r => r.map fun z => (z : ℤ) - 128).getD a []) =
      (C.getD a []).map fun z => (z : ℤ) - 128 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases C[a]? <;> rfl
  rw [hget]
  have hzip (r : List ℕ) (ls : List (ℕ × ℕ)) :
      (List.zipWith (fun z u => z * u.getD c 0) (r.map fun z => (z : ℤ) - 128)
        (ls.map fun w => ((prob.sec k).var w.2).u)).sum = spanCoeff k r ls j.castSucc := by
    induction r generalizing ls with
    | nil => rfl
    | cons z r ih => cases ls <;> simp [spanCoeff, j]
  rw [hzip]
  simpa [f, g, i, j, eq_comm, Fin.ext_iff] using hh

end QED.FourLoop.GroupV.Relations.ChangeProof
