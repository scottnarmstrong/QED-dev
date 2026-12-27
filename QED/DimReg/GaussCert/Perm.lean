/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Route
public import QED.DimReg.GaussPerm

/-!
# Kernel checks of symmetries of sets of lines

A `Perm` is a change of the loop momenta which maps some lines of a sector to lines of a sector,
with equal constants. `Perm.value_eq`: two labels which are positive on these lines, with
corresponding powers, and have the power `0` for all other variables, have the same value. The other
lines of the sectors do not have to correspond, in contrast to `Route`.
-/

@[expose] public section

open QED.Algebra.CompactCert Matrix Set

namespace QED.DimReg.GaussCert

variable {P : Prob} {d t : ℝ}

/-- **A change of the momenta** from lines of the sector `k` to lines of the sector `k'`. -/
structure Perm where
  /-- The first sector. -/
  k : ℕ
  /-- The second sector. -/
  k' : ℕ
  /-- The lines, each with the number in the first and in the second sector. -/
  ls : List (ℕ × ℕ)
  /-- The matrix of the change of the momenta. -/
  A : List (List ℤ)
  /-- The inverse of the block of the loop momenta. -/
  B : List (List ℤ)
  /-- The common denominators of the certificates that the lines span, for both sectors. -/
  D : ℤ × ℤ
  /-- The certificates that the lines span. -/
  C : List (List ℤ) × List (List ℤ)

/-- The entry `j` of the form `u` after the change of the momenta. -/
def pullE (L : ℕ) (A : List (List ℤ)) (u : List ℤ) (j : ℕ) : ℤ :=
  ((List.range (L + 1)).map fun a => u.getD a 0 * ent A a j).sum

/-- The finite check of a symmetry. -/
def Perm.ok (r : Perm) (P : Prob) : Bool :=
  let S := P.sec r.k
  let S' := P.sec r.k'
  (r.ls.all fun u => decide (u.1 < S.N) && (decide (u.2 < S'.N) &&
    ((S.var u.1).isLine P.L && ((S'.var u.2).isLine P.L &&
    (decide ((S.var u.1).a = (S'.var u.2).a) && (decide ((S.var u.1).b = (S'.var u.2).b) &&
    ((List.range (P.L + 1)).all (fun j =>
      decide ((S.var u.1).u.getD j 0 = pullE P.L r.A (S'.var u.2).u j)) ||
    (List.range (P.L + 1)).all (fun j =>
      decide ((S.var u.1).u.getD j 0 = -pullE P.L r.A (S'.var u.2).u j))))))))) &&
  (decide (r.ls.map Prod.fst).Nodup && (decide (r.ls.map Prod.snd).Nodup &&
  ((List.range P.L).all (fun j => decide (ent r.A P.L j = 0)) &&
  (decide (ent r.A P.L P.L * ent r.A P.L P.L = 1) &&
  ((List.range P.L).all (fun i => (List.range P.L).all fun j =>
    decide (((List.range P.L).map fun a => ent r.A i a * ent r.B a j).sum =
      if i = j then 1 else 0)) &&
  (spanOk P.L (r.ls.map fun u => (S.var u.1).u) r.D.1 r.C.1 &&
  spanOk P.L (r.ls.map fun u => (S'.var u.2).u) r.D.2 r.C.2))))))

/-- The labels `κ` and `κ'` are positive on the lines, with equal powers, and all other powers
are `0`. -/
def Perm.fits (r : Perm) (P : Prob) (κ κ' : ℕ) : Bool :=
  let S := P.sec r.k
  let S' := P.sec r.k'
  r.ls.all (fun u => decide (7 ≤ dgt κ u.1) && decide (dgt κ u.1 = dgt κ' u.2)) &&
    ((List.range (S.N + S.M)).all (fun h =>
      decide (h ∈ r.ls.map Prod.fst) || decide (dgt κ h = 6)) &&
    (List.range (S'.N + S'.M)).all fun h =>
      decide (h ∈ r.ls.map Prod.snd) || decide (dgt κ' h = 6))

/-- The lines with the numbers in the list `l`. -/
def pick (S : Sec) (l : List ℕ) (hl : l.Nodup) (h : ∀ a ∈ l, a < S.N) :
    Fin l.length ↪ Fin (S.N + S.M) :=
  ⟨fun i => ⟨l.get i, (h _ (List.get_mem l i)).trans_le (Nat.le_add_right _ _)⟩,
    fun _ _ hij => hl.injective_get (congrArg Fin.val hij)⟩

theorem mem_range_pick {S : Sec} {l : List ℕ} {hl : l.Nodup} {h : ∀ a ∈ l, a < S.N}
    {b : Fin (S.N + S.M)} : b ∈ range (pick S l hl h) ↔ (b : ℕ) ∈ l := by
  constructor
  · rintro ⟨i, rfl⟩
    exact List.get_mem l i
  · intro hb
    obtain ⟨i, hi⟩ := List.get_of_mem hb
    exact ⟨i, Fin.ext hi⟩

/-- A value of a label may be computed with the lines `l`, if all other powers are at most `0`. -/
theorem isVal_pick {k : ℕ} (hd : 0 < d) (hF : P.Fine d t k) (ht : 0 ≤ t) {l : List ℕ}
    (hl : l.Nodup) (h : ∀ a ∈ l, a < (P.sec k).N)
    (hline : ∀ a ∈ l, ((P.sec k).var a).isLine P.L = true) {D : ℤ} {C : List (List ℤ)}
    (hs : spanOk P.L (l.map fun a => ((P.sec k).var a).u) D C = true)
    {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : ∀ b : Fin ((P.sec k).N + (P.sec k).M), (b : ℕ) ∉ l → n b ≤ 0) :
    ((P.sec k).form P.L t).IsVal (pick _ l hl h) d (P.sq t) n (P.val d t k n) := by
  refine (hF.2.val_sub hd hF.1 (Sec.lines_of_span hs (fun u hu => ?_) (fun i => ?_) ht) ?_
    fun b hb => hn b fun h' => hb (mem_range_pick.2 h')).2
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    exact ⟨i, rfl⟩
  · exact hline _ (List.get_mem l i)
  · rintro _ ⟨i, rfl⟩
    exact mem_range_lines.2 (h _ (List.get_mem l i))

/-- **Labels which correspond under a symmetry have equal values.** -/
theorem Perm.value_eq {r : Perm} (h : r.ok P = true) (hd : 0 < d) (ht : 0 ≤ t)
    (hF : P.Fine d t r.k) (hF' : P.Fine d t r.k') {κ κ' : ℕ} (hκ : κ / 16 ^ 9 = r.k)
    (hκ' : κ' / 16 ^ 9 = r.k') (hf : r.fits P κ κ' = true) : P.value d t κ = P.value d t κ' := by
  simp only [Perm.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨hls, hnd, hnd', hA0, hA1, hAB, hs, hs'⟩ := h
  simp only [Perm.fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hf
  obtain ⟨hp, h0, h0'⟩ := hf
  rw [P.value_eq hκ, P.value_eq hκ']
  have hlt : ∀ a ∈ r.ls.map Prod.fst, a < (P.sec r.k).N := by
    simp only [List.mem_map]; rintro _ ⟨u, hu, rfl⟩; exact (hls u hu).1
  have hlt' : ∀ a ∈ r.ls.map Prod.snd, a < (P.sec r.k').N := by
    simp only [List.mem_map]; rintro _ ⟨u, hu, rfl⟩; exact (hls u hu).2.1
  have hz (b : Fin ((P.sec r.k).N + (P.sec r.k).M)) (hb : (b : ℕ) ∉ r.ls.map Prod.fst) :
      idx _ κ b = 0 := by
    have := (h0 b b.2).resolve_left hb
    simp [idx, this]
  have hz' (b : Fin ((P.sec r.k').N + (P.sec r.k').M)) (hb : (b : ℕ) ∉ r.ls.map Prod.snd) :
      idx _ κ' b = 0 := by
    have := (h0' b b.2).resolve_left hb
    simp [idx, this]
  have v := isVal_pick hd hF ht hnd hlt (by
    simp only [List.mem_map]; rintro _ ⟨u, hu, rfl⟩; exact (hls u hu).2.2.1)
    (by rw [List.map_map]; exact hs) fun b hb => (hz b hb).le
  have v' := isVal_pick hd hF' ht hnd' hlt' (by
    simp only [List.mem_map]; rintro _ ⟨u, hu, rfl⟩; exact (hls u hu).2.2.2.1)
    (by rw [List.map_map]; exact hs') fun b hb => (hz' b hb).le
  have hN : (r.ls.map Prod.fst).length = (r.ls.map Prod.snd).length := by simp
  let c : Fin (r.ls.map Prod.fst).length ↪ Fin ((P.sec r.k').N + (P.sec r.k').M) :=
    (finCongr hN).toEmbedding.trans (pick _ _ hnd' hlt')
  have hc : range c = range (pick (P.sec r.k') _ hnd' hlt') := by
    simp only [c, Function.Embedding.coe_trans, Equiv.coe_toEmbedding]
    exact (finCongr hN).surjective.range_comp _
  have hget (i : Fin (r.ls.map Prod.fst).length) : ∃ u ∈ r.ls,
      ((pick _ _ hnd hlt i : Fin _) : ℕ) = u.1 ∧ ((c i : Fin _) : ℕ) = u.2 :=
    ⟨r.ls.get ⟨i, by simpa using i.2⟩, List.get_mem _ _, by simp [pick], by simp [c, pick]⟩
  -- the value for the lines in the order of the first sector
  have w : ((P.sec r.k').form P.L t).IsVal c d (P.sq t) (idx _ κ') (P.val d t r.k' (idx _ κ')) := by
    have h1 (N : ℕ) (e : Fin (r.ls.map Prod.fst).length ≃ Fin N)
        (g : Fin N ↪ Fin ((P.sec r.k').N + (P.sec r.k').M)) (v : ℂ)
        (hg : ((P.sec r.k').form P.L t).IsVal g d (P.sq t) (idx _ κ') v)
        (hN : (r.ls.map Prod.fst).length = N) (he : e = finCongr hN) :
        ((P.sec r.k').form P.L t).IsVal (e.toEmbedding.trans g) d (P.sq t) (idx _ κ') v := by
      subst hN he
      exact hg
    exact h1 _ (finCongr hN) _ _ v' hN rfl
  let A : Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ := of fun i j => (ent r.A i j : ℝ)
  refine GaussForm.IsVal.eq_of_lines (M := A) (g := pick _ _ hnd hlt) (g' := c) (fun j => ?_) ?_ ?_
    (Sec.form_symm _ _ _) (fun i => ?_) (fun i => ?_) hd (fun i => ?_) (fun i => ?_)
    (fun b hb => hz b fun h' => hb (mem_range_pick.2 h'))
    (fun b hb => hz' b fun h' => hb (hc ▸ mem_range_pick.2 h')) v w
  · have := hA0 j j.2
    simp only [A, of_apply]
    exact_mod_cast this
  · have : (ent r.A P.L P.L : ℝ) * ent r.A P.L P.L = 1 := by exact_mod_cast hA1
    rw [sq]
    exact this
  · let A₀ : Matrix (Fin P.L) (Fin P.L) ℤ := of fun i j => ent r.A i j
    let B₀ : Matrix (Fin P.L) (Fin P.L) ℤ := of fun i j => ent r.B i j
    have h1 : A₀ * B₀ = 1 := by
      ext i j
      have h2 := hAB i i.2 j j.2
      rw [list_sum_eq] at h2
      rw [Matrix.mul_apply, one_apply]
      exact h2.trans (if_congr Fin.ext_iff.symm rfl rfl)
    have h3 : |A₀.det| = 1 := Int.isUnit_iff_abs_eq.1
      (IsUnit.of_mul_eq_one _ (by rw [← det_mul, h1, det_one]))
    have h4 : loopBlock A = A₀.map (Int.castRingHom ℝ) := rfl
    rw [h4, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have h5 := congrArg (Int.cast (R := ℝ)) h3
    simpa using h5
  · obtain ⟨u, hu, e1, e2⟩ := hget i
    obtain ⟨-, -, l1, l2, -, -, h3⟩ := hls u hu
    rw [Sec.form_line (by rw [e1]; exact l1), Sec.form_line (by rw [e2]; exact l2)]
    have h4 (j : Fin (P.L + 1)) : ((pullE P.L r.A ((P.sec r.k').var u.2).u j : ℤ) : ℝ) =
        (((P.sec r.k').var u.2).vec P.L ᵥ* A) j := by
      rw [pullE, list_sum_eq, vecMul, dotProduct]
      push_cast
      rfl
    have h5 : ∃ ε : ℝ, ε * ε = 1 ∧ ((P.sec r.k).var u.1).vec P.L =
        ε • (((P.sec r.k').var u.2).vec P.L ᵥ* A) := by
      rcases h3 with h3 | h3
      · refine ⟨1, by ring, funext fun j => ?_⟩
        rw [one_smul, ← h4, Var.vec, h3 j j.2]
      · refine ⟨-1, by ring, funext fun j => ?_⟩
        rw [Pi.smul_apply, ← h4, Var.vec, h3 j j.2]
        simp
    obtain ⟨ε, h6, h7⟩ := h5
    rw [e1, e2, h7]
    ext a b
    rw [mul_vecMulVec, vecMulVec_mul, vecMulVec_apply, vecMulVec_apply, mulVec_transpose]
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (((P.sec r.k').var u.2).vec P.L ᵥ* A) a *
      (((P.sec r.k').var u.2).vec P.L ᵥ* A) b * h6
  · obtain ⟨u, hu, e1, e2⟩ := hget i
    obtain ⟨-, -, -, -, h1, h2, -⟩ := hls u hu
    rw [Sec.form_m, Sec.form_m, e1, e2, h1, h2]
  · obtain ⟨u, hu, e1, -⟩ := hget i
    have := (hp u hu).1
    simp only [idx, e1]
    omega
  · obtain ⟨u, hu, e1, e2⟩ := hget i
    simp only [idx, e1, e2, (hp u hu).2]

end QED.DimReg.GaussCert
