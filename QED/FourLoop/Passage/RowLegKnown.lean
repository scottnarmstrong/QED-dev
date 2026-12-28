/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegLabelStart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The row at infinity, with several known functions

As in the test with derivatives of some functions, but besides the start function finitely many
further functions are known: the function `k` is `c / x ^ n` for each entry `(k, n)` of the list
`ks`. The weight of such a function may grow like `x ^ n`, and its coefficient enters the value of
the row at infinity. The value is `startVal * c₀ + ∑ e, knownVal e * c e`.

* `Block.knownTest`: the test of one block. The list `vs` of the block contains for each entry of
  `ks` the coefficient, in the same form as the integer `v` of the start function;
* `KnownStart`: the conditions of the theorem, `Stored.knownStart`: they follow from the tests;
* `knownVal`: the weight of a known function at infinity;
* `tendsto_known_far_labels`: **the value of the row on the functions at infinity**.

The file ends with a small example with two known functions.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Matrix Filter Topology
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

noncomputable section

variable {N : ℕ} {S : List Col} {B : Block} {F : LabData} {x : ℝ} {dec : ℕ → ℕ → ℕ × ℕ}
  {j₀ m m₁ m₂ : ℕ} {v : ℤ} {ls : List (ℕ × ℕ × ℕ)} {ks : List (ℕ × ℕ)} {vs : List ℤ}

/-! ### The test -/

/-- The value `f n v` for the entry `(j, n)` of `ks` with the number `v` at the same place of `vs`,
and `d` if `j` does not occur. -/
def pickK {α : Type} (j : ℕ) (f : ℕ → ℤ → α) (d : α) (ks : List (ℕ × ℕ)) : List ℤ → α :=
  List.rec (motive := fun _ => List ℤ → α) (fun _ => d)
    (fun k _ ih vs => bif Nat.beq k.1 j then f k.2 (vs.headD 0) else ih vs.tail) ks

theorem pickK_of_notMem {α : Type} {j : ℕ} {f : ℕ → ℤ → α} {d : α} :
    ∀ {ks : List (ℕ × ℕ)} {vs : List ℤ}, j ∉ ks.map Prod.fst → pickK j f d ks vs = d
  | [], _, _ => rfl
  | k :: ks, vs, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    change (bif Nat.beq k.1 j then _ else pickK j f d ks vs.tail) = d
    rw [Bool.eq_false_iff.2 fun h' => h.1 (Nat.eq_of_beq_eq_true h').symm]
    exact pickK_of_notMem h.2

theorem pickK_get {α : Type} {f : ℕ → ℤ → α} {d : α} :
    ∀ {ks : List (ℕ × ℕ)} {vs : List ℤ}, (ks.map Prod.fst).Nodup → ∀ e : Fin ks.length,
      pickK ks[e].1 f d ks vs = f ks[e].2 (vs.getD e 0)
  | [], _, _, e => e.elim0
  | k :: ks, vs, h, ⟨0, _⟩ => by
    change (bif Nat.beq k.1 k.1 then f k.2 (vs.headD 0) else _) = f k.2 (vs.getD 0 0)
    rw [Nat.beq_eq.mpr rfl]
    cases vs <;> rfl
  | k :: ks, vs, h, ⟨e + 1, he⟩ => by
    rw [List.map_cons, List.nodup_cons] at h
    have he' : e < ks.length := Nat.lt_of_succ_lt_succ he
    change (bif Nat.beq k.1 ks[e].1 then _ else pickK ks[e].1 f d ks vs.tail) = f ks[e].2 _
    have h1 : Nat.beq k.1 ks[e].1 = false := Bool.eq_false_iff.2 fun h' => h.1 (by
      rw [Nat.eq_of_beq_eq_true h']
      exact List.mem_map_of_mem (List.getElem_mem he'))
    rw [h1]
    refine (pickK_get h.2 ⟨e, he'⟩).trans ?_
    cases vs <;> simp

/-- The first coefficients of the component `j` of a block: those of `Block.labFirsts`, where `j`
takes the place of the start function if it is a known function. -/
def Block.knownFirsts (B : Block) (F : LabData) (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ) (v : ℤ)
    (ks : List (ℕ × ℕ)) (vs : List ℤ) (j t : ℕ) : List ℤ :=
  pickK j (fun n u => B.labFirsts F dec j n u j t) (B.labFirsts F dec j₀ m v j t) ks vs

/-- The exponent of a known component is not made smaller if it has the power `x ^ n`. -/
def Block.knownB (B : Block) (F : LabData) (ks : List (ℕ × ℕ)) : Bool :=
  List.rec true (fun k _ ih => and (or (Nat.beq (F.b.get k.1) 0) (not (B.isStart k.1 k.2))) ih) ks

theorem Block.knownB_sound (h : B.knownB F ks = true) :
    ∀ k ∈ ks, F.b.get k.1 = 0 ∨ B.isStart k.1 k.2 = false := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    refine List.forall_mem_cons.2 ⟨?_, ih h2⟩
    simpa using h1

/-- **The test of a block at infinity**, with the derivatives of the functions in the list `ls` and
the further known functions in the list `ks`. -/
def Block.knownTest (B : Block) (F : LabData) (N : ℕ) (S : List Col) (m₁ m₂ : ℕ)
    (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ) (v : ℤ) (ks : List (ℕ × ℕ)) (vs : List ℤ)
    (ls : List (ℕ × ℕ × ℕ)) : Bool :=
  and (and (and (Nat.blt 0 F.den) (Nat.ble B.L.D F.D)) (and (labSupp N ls F.U)
    (B.knownB F ((j₀, m) :: ks))))
  (bindN (Nat.mul B.L.R (Nat.pow 2 B.L.w)) fun X => bindN (Nat.mul B.L.R (Nat.pow 2 F.w)) fun X' =>
    mixTest S B.L F m₁ m₂ (Nat.pow (Nat.max B.L.R B.L.Q) B.L.D)
      (Nat.pow (Nat.max B.L.R B.L.Q) F.D) (Nat.pow (Nat.max B.L.R B.L.Q) (Nat.sub F.D B.L.D))
      (fun k => Nat.mul (Nat.pow X (Nat.sub B.L.D k)) (Nat.pow B.L.Q k))
      (fun k => Nat.mul (Nat.pow X' (Nat.sub F.D k)) (Nat.pow B.L.Q k)) (B.labFac F)
      (B.knownFirsts F dec j₀ m v ks vs) (fun p q a b => zeros B.s (Nat.add B.a b) a p q) ls)

/-- What the test gives for a block. -/
structure Block.KnownOk (B : Block) (F : LabData) (N : ℕ) (S : List Col) (dec : ℕ → ℕ → ℕ × ℕ)
    (j₀ m : ℕ) (v : ℤ) (ks : List (ℕ × ℕ)) (vs : List ℤ) (ls : List (ℕ × ℕ × ℕ)) : Prop where
  far : B.FarOk S fun _ : Fin N => 0
  den : 0 < F.den
  deg : B.L.D ≤ F.D
  supp : ∀ i < N, (F.U.get i).u = [] ∨ ∃ e ∈ ls, e.1 = i
  start : ∀ k ∈ (j₀, m) :: ks, F.b.get k.1 = 0 ∨ B.isStart k.1 k.2 = false
  mix : ∀ j < N, MixOk (farGeo B.L) (labGeo B.L F.D) (B.labFac F) F B.L (S.getD j default) j
    (B.knownFirsts F dec j₀ m v ks vs j)
  lead : ∀ e ∈ ls, e.1 < N → LeadOk (labGeo B.L F.D) F (S.getD e.1 default) e.1 B.L.es.length
    (zeros B.s (B.a + (F.U.get e.1).b) (F.U.get e.1).a e.2.1 e.2.2)

theorem Block.knownTest_sound (h : B.FarOk S fun _ : Fin N => 0) (hS : sumTest S m₁ m₂ = true)
    (ht : B.knownTest F N S m₁ m₂ dec j₀ m v ks vs ls = true) :
    B.KnownOk F N S dec j₀ m v ks vs ls := by
  simp only [Block.knownTest, bindN_eq, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ht⟩ := ht
  have hy : MulLe (C (B.L.R : ℤ) * X) B.L.R := by simpa using (MulLe.C (B.L.R : ℤ)).mul MulLe.X
  have hp (D k : ℕ) (hk : k ≤ D) : B.L.R ^ (D - k) * B.L.Q ^ k ≤ max B.L.R B.L.Q ^ D := by
    calc _ ≤ max B.L.R B.L.Q ^ (D - k) * max B.L.R B.L.Q ^ k := by
          gcongr
          exacts [le_max_left _ _, le_max_right _ _]
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hg (D k : ℕ) (hk : k ≤ D) : MulLe ((C (B.L.R : ℤ) * X) ^ (D - k) * C ((B.L.Q : ℤ) ^ k))
      (max B.L.R B.L.Q ^ D) := by
    refine ((hy.pow (D - k)).mul (MulLe.C ((B.L.Q : ℤ) ^ k))).mono ?_
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact hp D k hk
  have key := mixTest_sound (G := farGeo B.L) (G' := labGeo B.L F.D) rfl rfl
    (fun k _ => by simp [farGeo]) (fun k _ => by simp [labGeo, farGeo])
    (fun k hk => hg _ k hk) (fun k hk => hg _ k hk) (fun b hb => by
      have h5 := hp (F.D - B.L.D) (F.D - B.L.D - b) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self (by omega)] at h5) hS ht
  exact ⟨h, Nat.blt_eq.mp h1, Nat.le_of_ble_eq_true h2, labSupp_sound h3,
    Block.knownB_sound h4, fun j hj => key.1 j (hj.trans_le h.len),
    fun e he hk => key.2 e he (hk.trans_le h.len)⟩

/-! ### One block -/

/-- The conditions for the start function do not use the decay. -/
theorem Block.labFirsts_self (dec dec' : ℕ → ℕ → ℕ × ℕ) (j n : ℕ) (u : ℤ) (t : ℕ) :
    B.labFirsts F dec j n u j t = B.labFirsts F dec' j n u j t := by
  have h : Nat.beq j j = true := Nat.beq_eq.mpr rfl
  unfold Block.labFirsts
  rw [h]
  cases h1 : Nat.beq (F.b.get j) 0
  · rfl
  · simp only [Bool.and_self, Bool.cond_true]
    unfold Block.firsts
    rw [h]
    rfl

theorem Block.labFirsts_ne {i : ℕ} (h : i ≠ j₀) (t : ℕ) : B.labFirsts F dec j₀ m v i t =
    List.replicate (zeros B.s (B.a + F.b.get i) (B.L.U.get i).a (dec i 0).1 (dec i 0).2) 0 := by
  rw [Block.labFirsts, Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')]
  rfl

/-- The exponent of a decay for which the test has no condition. -/
def Block.free (B : Block) (F : LabData) (i : ℕ) : ℕ × ℕ := (B.a + F.b.get i + 1, 1)

theorem Block.labFirsts_free {i : ℕ} (h : i ≠ j₀) (hd : dec i 0 = B.free F i) (t : ℕ) :
    B.labFirsts F dec j₀ m v i t = [] := by
  have h1 : Nat.blt (2 * 1 * (B.a + F.b.get i))
      (2 * (B.a + F.b.get i + 1) + 1 * (B.s + 2 * (B.L.U.get i).a)) = true :=
    Nat.blt_eq.mpr (by omega)
  rw [Block.labFirsts_ne h, hd, Block.free, show zeros B.s (B.a + F.b.get i) (B.L.U.get i).a
    (B.a + F.b.get i + 1) 1 = 0 from by
      unfold zeros
      exact (congrArg (fun b => bif b then 0 else _) h1)]
  rfl

/-- The conditions with one start function, if each component has the same conditions or none. -/
theorem Block.KnownOk.labOk (h : B.KnownOk F N S dec j₀ m v ks vs ls) {dec' : ℕ → ℕ → ℕ × ℕ}
    {j n : ℕ} {u : ℤ} (h1 : F.b.get j = 0 ∨ B.isStart j n = false)
    (h2 : ∀ i < N, (∀ t, B.labFirsts F dec' j n u i t = B.knownFirsts F dec j₀ m v ks vs i t) ∨
      ∀ t, B.labFirsts F dec' j n u i t = []) : B.LabOk F N S dec' j n u ls where
  far := h.far
  den := h.den
  deg := h.deg
  supp := h.supp
  start := h1
  mix i hi := by
    have h3 := h.mix i hi
    refine ⟨h3.deg, h3.ent, fun t ht k hk => ?_⟩
    rcases h2 i hi with h4 | h4
    · rw [h4] at hk ⊢
      exact h3.coeff t ht k hk
    · rw [h4] at hk
      exact absurd hk (Nat.not_lt_zero _)
  lead := h.lead

theorem Block.isStart_big (B : Block) (j : ℕ) : B.isStart j (B.a + 1) = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  have := (Block.isStart_iff.1 h).2.2
  omega

section

variable (hS : incrs S = true) (hn : (ls.map Prod.fst).Nodup)

include hS hn

/-- The component of a function that takes the place of the start function. -/
theorem Block.KnownOk.tendsto_place (h : B.KnownOk F N S dec j₀ m v ks vs ls) {j : Fin N} {n : ℕ}
    {u : ℤ} (h1 : F.b.get j = 0 ∨ B.isStart j n = false)
    (h2 : ∀ t, B.knownFirsts F dec j₀ m v ks vs j t = B.labFirsts F dec j n u j t) :
    Tendsto (fun x => B.labRow F S ls x j * x ^ (-(n : ℝ))) atTop
      (𝓝 (B.startVal j n u : ℝ)) := by
  refine (h.labOk (dec' := fun i _ => B.free F i) h1 fun i _ => ?_).tendsto_start hS hn rfl
  by_cases h3 : i = j
  · subst h3
    exact .inl fun t => (Block.labFirsts_self _ _ _ _ _ _).trans (h2 t).symm
  · exact .inr fun t => Block.labFirsts_free h3 rfl t

/-- The component of the start function. -/
theorem Block.KnownOk.tendsto_start (h : B.KnownOk F N S dec j₀ m v ks vs ls) {j : Fin N}
    (hj : (j : ℕ) = j₀) (hk : j₀ ∉ ks.map Prod.fst) :
    Tendsto (fun x => B.labRow F S ls x j * x ^ (-(m : ℝ))) atTop
      (𝓝 (B.startVal j₀ m v : ℝ)) := by
  subst hj
  exact h.tendsto_place hS hn (h.start _ List.mem_cons_self) fun t => pickK_of_notMem hk

/-- The component of a known function. -/
theorem Block.KnownOk.tendsto_known (h : B.KnownOk F N S dec j₀ m v ks vs ls)
    (hk : (ks.map Prod.fst).Nodup) (e : Fin ks.length) {j : Fin N} (hj : (j : ℕ) = ks[e].1) :
    Tendsto (fun x => B.labRow F S ls x j * x ^ (-(ks[e].2 : ℝ))) atTop
      (𝓝 (B.startVal ks[e].1 ks[e].2 (vs.getD e 0) : ℝ)) := by
  rw [← hj]
  refine h.tendsto_place hS hn ?_ fun t => ?_
  · rw [hj]
    exact h.start _ (List.mem_cons_of_mem _ (List.getElem_mem _))
  · rw [Block.knownFirsts, hj]
    exact pickK_get hk e

/-- The other components. -/
theorem Block.KnownOk.tendsto_zero (h : B.KnownOk F N S dec j₀ m v ks vs ls) {j : Fin N}
    (hj : (j : ℕ) ≠ j₀) (hk : (j : ℕ) ∉ ks.map Prod.fst) (hq : 0 < (dec j 0).2) :
    Tendsto (fun x => B.labRow F S ls x j * x ^ (-growth (dec j 0))) atTop (𝓝 0) := by
  have h1 := (h.labOk (dec' := fun i _ => if i = j then dec i 0 else B.free F i) (j := N)
    (n := B.a + 1) (u := 0) (.inr (B.isStart_big N)) fun i hi => ?_).tendsto_zero hS hn
      (j := j) j.2.ne (by simpa using hq)
  · simpa using h1
  · by_cases h3 : i = j
    · subst h3
      refine .inl fun t => ?_
      rw [Block.knownFirsts, pickK_of_notMem hk, Block.labFirsts_ne hj,
        Block.labFirsts_ne hi.ne]
      simp
    · exact .inr fun t => Block.labFirsts_free hi.ne (ite_eq_right h3) t

end

/-- The weights of the derivatives. -/
theorem Block.KnownOk.tendsto_lead (h : B.KnownOk F N S dec j₀ m v ks vs ls) {e : ℕ × ℕ × ℕ}
    (he : e ∈ ls) (hk : e.1 < N) (hq : 0 < e.2.2) :
    Tendsto (fun x => F.om B x e.1 * evp (eqLead S e.1) x * x ^ (-growth e.2)) atTop (𝓝 0) :=
  (h.labOk (dec' := fun i _ => B.free F i) (j := N) (n := B.a + 1) (u := 0)
    (.inr (B.isStart_big N)) fun _ hi => .inr fun t =>
      Block.labFirsts_free hi.ne rfl t).tendsto_lead he hk hq

/-! ### All blocks -/

/-- The conditions on the blocks of the last leg, with the data of the functions `ω k` and with the
coefficients for the known functions. -/
structure KnownStart (Bs : List (((Block × ℕ) × ℤ) × LabData × List ℤ)) (N : ℕ) (S : List Col)
    (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ) (ks : List (ℕ × ℕ)) (ls : List (ℕ × ℕ × ℕ)) : Prop where
  ok : ∀ B ∈ Bs, B.1.1.1.KnownOk B.2.1 N S dec j₀ m B.1.2 ks B.2.2 ls
  incr : incrs S = true
  nodup : (ls.map Prod.fst).Nodup
  lt : ∀ e ∈ ls, e.1 < N
  pos : ∀ e ∈ ls, 0 < e.2.2
  known : (j₀ :: ks.map Prod.fst).Nodup

/-- The weight of the known function with the number `e` in the list at infinity. -/
def knownVal (Bs : List (((Block × ℕ) × ℤ) × LabData × List ℤ)) (ks : List (ℕ × ℕ))
    (e : Fin ks.length) : ℚ :=
  (Bs.map fun B => B.1.1.1.startVal ks[e].1 ks[e].2 (B.2.2.getD e 0)).sum

variable {Bs : List (((Block × ℕ) × ℤ) × LabData × List ℤ)}

/-- The blocks with the data of the functions `ω k` only. -/
def dropVs (Bs : List (((Block × ℕ) × ℤ) × LabData × List ℤ)) :
    List (((Block × ℕ) × ℤ) × LabData) := Bs.map fun B => (B.1, B.2.1)

theorem dropVs_fst : (dropVs Bs).map Prod.fst = Bs.map Prod.fst := by
  rw [dropVs, List.map_map]; rfl

theorem dropVs_sum (f : ((Block × ℕ) × ℤ) × LabData → ℝ) :
    ((dropVs Bs).map f).sum = (Bs.map fun B => f (B.1, B.2.1)).sum := by
  rw [dropVs, List.map_map]; rfl

section Weights

variable {lam : ℝ → Ord (fun _ : Fin N => 0) → ℝ} (h : KnownStart Bs N S dec j₀ m ks ls)
  (hl : ∀ᶠ x in atTop, lam x = farRow ((Bs.map Prod.fst).map Prod.fst) S (fun _ => 0) x)

include hl

/-- The limit of a weight from the limits in the blocks. -/
theorem tendsto_weight {i : Fin N} {n : ℝ} {c : ((Block × ℕ) × ℤ) × LabData × List ℤ → ℝ}
    (h1 : ∀ B ∈ Bs, Tendsto (fun x => B.1.1.1.labRow B.2.1 S ls x i * x ^ (-n)) atTop
      (𝓝 (c B))) :
    Tendsto (fun x => labWeights (dropVs Bs) S ls lam x (.inl i) * x ^ (-n)) atTop
      (𝓝 (Bs.map c).sum) := by
  refine (tendsto_sum_map (g := fun x => x ^ (-n))
    (f := fun B x => B.1.1.1.labRow B.2.1 S ls x i) h1).congr' ?_
  filter_upwards [hl] with x hx
  have h2 := sum_labRow (N := N) (S := S) (ls := ls) (dropVs Bs) x i
  rw [dropVs_fst, dropVs_sum] at h2
  rw [labWeights, Sum.elim_inl, hx, h2]

include h

/-- **The weight of the start function.** -/
theorem tendsto_knownWeights_start {i : Fin N} (hi : (i : ℕ) = j₀) :
    Tendsto (fun x => labWeights (dropVs Bs) S ls lam x (.inl i) * x ^ (-(m : ℝ))) atTop
      (𝓝 (startVal (Bs.map Prod.fst) j₀ m : ℝ)) := by
  refine (tendsto_weight hl fun B hB => (h.ok B hB).tendsto_start h.incr h.nodup hi
    (List.nodup_cons.1 h.known).1).trans (le_of_eq (congrArg 𝓝 ?_))
  rw [startVal, List.map_map, Stored.cast_sum_map]; rfl

/-- **The weight of a known function.** -/
theorem tendsto_knownWeights_known (e : Fin ks.length) {i : Fin N} (hi : (i : ℕ) = ks[e].1) :
    Tendsto (fun x => labWeights (dropVs Bs) S ls lam x (.inl i) * x ^ (-(ks[e].2 : ℝ))) atTop
      (𝓝 (knownVal Bs ks e : ℝ)) := by
  refine (tendsto_weight hl fun B hB => (h.ok B hB).tendsto_known h.incr h.nodup
    (List.nodup_cons.1 h.known).2 e hi).trans (le_of_eq (congrArg 𝓝 ?_))
  rw [knownVal, Stored.cast_sum_map]

/-- The growth of the other weights. -/
theorem exists_knownWeights_le {i : Fin N} (h1 : (i : ℕ) ≠ j₀)
    (h2 : (i : ℕ) ∉ ks.map Prod.fst) (hq : 0 < (dec i 0).2) :
    ∃ C : ℝ, ∀ᶠ x in atTop,
      |labWeights (dropVs Bs) S ls lam x (.inl i)| ≤ C * x ^ growth (dec i 0) := by
  refine exists_le_of_tendsto ?_
  have h3 := tendsto_weight hl (c := fun _ => 0) (n := growth (dec i 0)) (i := i) (ls := ls)
    fun B hB => (h.ok B hB).tendsto_zero h.incr h.nodup h1 h2 hq
  rwa [List.map_const', List.sum_replicate, smul_zero] at h3

omit hl in
/-- The growth of the weights of the derivatives. -/
theorem exists_knownWeights_lead_le (e : Fin ls.length) :
    ∃ C : ℝ, ∀ᶠ x in atTop,
      |labWeights (dropVs Bs) S ls lam x (.inr e)| ≤ C * x ^ growth ls[e].2 := by
  have he : ls[e] ∈ ls := List.getElem_mem _
  refine exists_le_of_tendsto ?_
  have h2 := tendsto_sum_map (g := fun x => x ^ (-growth ls[e].2)) (c := fun _ => 0)
    (f := fun B x => B.2.1.om B.1.1.1 x ls[e].1 * evp (eqLead S ls[e].1) x)
    fun B hB => (h.ok B hB).tendsto_lead he (h.lt _ he) (h.pos _ he)
  rw [List.map_const', List.sum_replicate, smul_zero] at h2
  refine h2.congr fun x => ?_
  rw [List.sum_map_mul_right, labWeights, Sum.elim_inr, labOm, dropVs_sum]

end Weights

/-- The product of a weight and a function that decays faster than the weight grows. -/
theorem tendsto_mul_zero {f g : ℝ → ℝ} {n θ : ℝ} (hf : ∃ C, ∀ᶠ x in atTop, |f x| ≤ C * x ^ n)
    (hg : ∃ C, ∀ᶠ x in atTop, |g x| ≤ C * x ^ (-θ)) (h : n < θ) :
    Tendsto (fun x => f x * g x) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  have h2 := (tendsto_rpow_neg_atTop (sub_pos.2 h)).const_mul (C * C')
  rw [mul_zero] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hC, hC', eventually_gt_atTop 0] with x h3 h4 h5
  rw [Real.norm_eq_abs, abs_mul]
  calc |f x| * |g x| ≤ (C * x ^ n) * (C' * x ^ (-θ)) :=
        mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)
    _ = C * C' * x ^ (-(θ - n)) := by
        rw [show -(θ - n) = n + -θ by ring, Real.rpow_add h5]
        ring

/-- The product of a weight and a known function. -/
theorem tendsto_mul_known {f g : ℝ → ℝ} {a c : ℝ} {n : ℕ}
    (hf : Tendsto (fun x => f x * x ^ (-(n : ℝ))) atTop (𝓝 a))
    (hg : ∀ᶠ x in atTop, g x = c / x ^ n) : Tendsto (fun x => f x * g x) atTop (𝓝 (a * c)) := by
  refine (hf.mul_const c).congr' ?_
  filter_upwards [hg, eventually_gt_atTop 0] with x hx hx0
  rw [hx, Real.rpow_neg hx0.le, Real.rpow_natCast]
  ring

/-- **The value of the row at infinity.** The start function `i₀` is `c₀ / x ^ m`, and the function
with the number `ks[e].1` is `c e / x ^ ks[e].2`. Each other function `i` decays at least like
`x ^ (-p / q)` with `(p, q) = dec i 0`. The function `H e` is the derivative of the function with
the number `ls[e].1`, given by its equation, and decays at least like `x ^ (-p / q)` with
`(p, q) = ls[e].2`. -/
theorem tendsto_known_far_labels (h : KnownStart Bs N S dec j₀ m ks ls) (hk : ∀ k ∈ ks, k.1 < N)
    {i₀ : Fin N} (hi : (i₀ : ℕ) = j₀) {G : ℝ → Fin N → ℝ} {H : Fin ls.length → ℝ → ℝ} {c₀ : ℝ}
    {c : Fin ks.length → ℝ} (h0 : ∀ᶠ x in atTop, G x i₀ = c₀ / x ^ m)
    (hc : ∀ e, ∀ᶠ x in atTop, G x ⟨ks[e].1, hk _ (List.getElem_mem _)⟩ = c e / x ^ ks[e].2)
    (hd : ∀ i : Fin N, i ≠ i₀ → (i : ℕ) ∉ ks.map Prod.fst → 0 < (dec i 0).2 ∧
      ∃ C, ∀ᶠ x in atTop, |G x i| ≤ C * x ^ (-((dec i 0).1 / (dec i 0).2 : ℝ)))
    (he : ∀ e ∈ ls, ∀ᶠ x in atTop, evp (eqLead S e.1) x ≠ 0)
    (hH : ∀ e, ∀ᶠ x in atTop, H e x =
      ∑ i : Fin N, evp (eqCoef S ls[e].1 i) x / evp (eqLead S ls[e].1) x * G x i)
    (hB : ∀ e : Fin ls.length,
      ∃ C, ∀ᶠ x in atTop, |H e x| ≤ C * x ^ (-(ls[e].2.1 / ls[e].2.2 : ℝ))) :
    Tendsto (fun x => ∑ i : Fin N,
      farRow ((Bs.map Prod.fst).map Prod.fst) S (fun _ => 0) x ⟨i, 0⟩ * G x i) atTop
      (𝓝 (startVal (Bs.map Prod.fst) j₀ m * c₀ + ∑ e, (knownVal Bs ks e : ℝ) * c e)) := by
  classical
  set lam := farRow ((Bs.map Prod.fst).map Prod.fst) S (fun _ : Fin N => 0) with hlam
  have hl : ∀ᶠ x in atTop, lam x = farRow ((Bs.map Prod.fst).map Prod.fst) S (fun _ => 0) x :=
    .of_forall fun _ => rfl
  obtain ⟨hk1, hk2⟩ := List.nodup_cons.1 h.known
  let pos (e : Fin ks.length) : Fin N := ⟨ks[e].1, hk _ (List.getElem_mem _)⟩
  have hpos : Function.Injective pos := fun a b hab => by
    have h1 : ks[a].1 = ks[b].1 := congrArg Fin.val hab
    refine Fin.ext ((hk2.getElem_inj_iff (hi := by simp) (hj := by simp)).1 ?_)
    simpa using h1
  have hmem (e : Fin ks.length) : (pos e : ℕ) ∈ ks.map Prod.fst :=
    List.mem_map_of_mem (List.getElem_mem _)
  -- the limits of the products for the functions
  let lm (i : Fin N) : ℝ := (if i = i₀ then startVal (Bs.map Prod.fst) j₀ m * c₀ else 0) +
    ∑ e, if pos e = i then (knownVal Bs ks e : ℝ) * c e else 0
  have h1 (i : Fin N) : Tendsto (fun x => labWeights (dropVs Bs) S ls lam x (.inl i) * G x i) atTop
      (𝓝 (lm i)) := by
    by_cases h2 : i = i₀
    · subst h2
      have h3 : lm i = startVal (Bs.map Prod.fst) j₀ m * c₀ := by
        simp only [lm, ite_true]
        rw [sum_eq_zero fun e _ => ite_eq_right fun (h4 : pos e = i) =>
          hk1 (hi ▸ h4 ▸ hmem e), add_zero]
      rw [h3]
      exact tendsto_mul_known (tendsto_knownWeights_start h hl hi) h0
    · by_cases h3 : (i : ℕ) ∈ ks.map Prod.fst
      · obtain ⟨k, hk3, hk4⟩ := List.mem_map.1 h3
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hk3
        have h5 : pos ⟨a, ha⟩ = i := Fin.ext hk4
        have h6 : lm i = (knownVal Bs ks ⟨a, ha⟩ : ℝ) * c ⟨a, ha⟩ := by
          simp only [lm, ite_eq_right h2, zero_add]
          rw [sum_eq_single (⟨a, ha⟩ : Fin ks.length) (fun b _ hb => ite_eq_right fun h7 =>
            hb (hpos (h7.trans h5.symm))) (by simp), ite_eq_left h5]
        rw [h6]
        refine tendsto_mul_known (tendsto_knownWeights_known h hl ⟨a, ha⟩ hk4.symm) ?_
        rw [← h5]
        exact hc ⟨a, ha⟩
      · have h4 : lm i = 0 := by
          simp only [lm, ite_eq_right h2, zero_add]
          exact sum_eq_zero fun e _ => ite_eq_right fun (h5 : pos e = i) => h3 (h5 ▸ hmem e)
        rw [h4]
        obtain ⟨h5, h6⟩ := hd i h2 h3
        exact tendsto_mul_zero (exists_knownWeights_le h hl
          (fun h7 => h2 (Fin.ext (h7.trans hi.symm))) h3 h5) h6 (growth_lt h5)
  have h2 (e : Fin ls.length) : Tendsto (fun x =>
      labWeights (dropVs Bs) S ls lam x (.inr e) * H e x) atTop (𝓝 0) :=
    tendsto_mul_zero (exists_knownWeights_lead_le h e) (hB e)
      (growth_lt (h.pos _ (List.getElem_mem _)))
  have key := (tendsto_finsetSum univ fun i _ => h1 i).add (tendsto_finsetSum univ fun e _ => h2 e)
  have h3 : ∑ i, lm i + ∑ _e : Fin ls.length, (0 : ℝ) =
      startVal (Bs.map Prod.fst) j₀ m * c₀ + ∑ e, (knownVal Bs ks e : ℝ) * c e := by
    simp only [lm, sum_add_distrib, sum_const_zero, add_zero]
    rw [sum_comm]
    simp
  rw [h3] at key
  refine key.congr' ?_
  have h4 : ∀ᶠ x in atTop, ∀ e : Fin ls.length, evp (eqLead S ls[e].1) x ≠ 0 :=
    eventually_all.2 fun e => he _ (List.getElem_mem _)
  filter_upwards [h4, eventually_all.2 hH] with x h5 h6
  have h7 (i : Fin N) := labWeights_split (S := S) (ls := ls) (dropVs Bs) lam (x := x)
    (fun e he' => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he'
      exact h5 ⟨k, hk⟩) i
  simp only [h7, h6, add_mul, sum_add_distrib, sum_mul, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => by rw [labRel]; ring

/-- The numbers of the known functions differ from each other and from that of the start
function, and are below `N`. -/
def ksTest (N j₀ : ℕ) (ks : List (ℕ × ℕ)) : Bool :=
  decide ((j₀ :: ks.map Prod.fst).Nodup) && ks.all fun k => Nat.blt k.1 N

theorem ksTest_sound (h : ksTest N j₀ ks = true) :
    (j₀ :: ks.map Prod.fst).Nodup ∧ ∀ k ∈ ks, k.1 < N := by
  rw [ksTest, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  exact ⟨h.1, fun k hk => Nat.blt_eq.mp (h.2 k hk)⟩

/-- **The conditions from the tests** of a stored row. The list `Ts` contains for each block of the
last leg the functions `ω k` and the coefficients for the known functions. -/
theorem Stored.knownStart {D : Stored} (h : FarChecks N D.cs D.far) (hS : incrs D.sys = true)
    (h1 : withCols 1 D.cs (fun S => sumTest S m₁ m₂) = true) (hls : lsTest N ls 0 = true)
    (hks : ksTest N j₀ ks = true) {l : List (ℕ × ℕ)} (Ts : List (LabData × List ℤ))
    (h2 : ∀ B ∈ D.far.zip Ts, withCols 1 D.cs (fun S =>
      B.1.1.1.knownTest B.2.1 N S m₁ m₂ (decOf l) j₀ m B.1.2 ks B.2.2 ls) = true) :
    KnownStart (D.far.zip Ts) N D.sys (decOf l) j₀ m ks ls := by
  rw [withCols_eq] at h1
  obtain ⟨h3, h4⟩ := lsTest_sound hls
  refine ⟨fun B hB => ?_, hS, h4, fun e he => (h3 e he).2.1, fun e he => (h3 e he).2.2,
    (ksTest_sound hks).1⟩
  have h5 := h2 B hB
  rw [withCols_eq] at h5
  exact Block.knownTest_sound (h.sound B.1 (List.of_mem_zip hB).1).1 h1 h5

/-! ### An example

The row, the equations and the function `ω 1` are those of the example with one start function: the
components are `x` for `F₀` and `-2 * x ^ 2` for `F₁`. Without the multiple of the equation both
functions can be known: `F₀ = c / x` has the coefficient `1`, and `F₁ = c / x ^ 2` has `-2`. -/

namespace LabExample

/-- The test without derivatives, if `F₀` is the start function and `F₁` is known. -/
def runKnown (v : ℤ) (ks : List (ℕ × ℕ)) (vs : List ℤ) : Bool :=
  blk.knownTest (fn 3 0) 2 sys 1 2 (fun _ _ => (1, 1)) 0 1 v ks vs [(1, 4, 1)]

example : runKnown 1 [(1, 2)] [-2] = true := by decide +kernel
example : runKnown 1 [(1, 2)] [2] = false := by decide +kernel
example : runKnown 2 [(1, 2)] [-2] = false := by decide +kernel
example : runKnown 1 [(1, 2)] [] = false := by decide +kernel
example : runKnown 1 [(1, 1)] [-2] = false := by decide +kernel
example : runKnown 1 [] [] = false := by decide +kernel

end LabExample

end

end QED.FourLoop.Passage.Leg
