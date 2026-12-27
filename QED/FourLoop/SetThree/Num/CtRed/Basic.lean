/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Comb
public import QED.DimReg.GaussCert.Perm
public import QED.FourLoop.SetThree.Num.Ct.Density
public import QED.FourLoop.SetThree.Num.Comb
public import QED.FourLoop.SetThree.Num.Exist

/-!
# Reduction of the counterterms: general statements

* `keys`: a combination of labels of a sector as a combination of packed labels, `val_keys`;
* `Gen d T`: the conditions on `d` and `T` under which the denominators do not vanish;
* `reduce_sound`: the elimination of labels by known reductions;
* `piece25`, `piece26`, `piece3`: the products of two or three reduced factors;
* `total_sound`: the sum of the products.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert QED.Algebra.IBPCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.CtRed

/-! ### Packed labels -/

/-- A combination of labels of the sector `k` with packed labels. -/
noncomputable def keys (k : ℕ) (l : LabList) : CombL := l.map fun u => (packLab k u.2, u.1)

/-- The labels have `K` powers in the range of the packing. -/
def labOk (K : ℕ) (l : LabList) : Bool :=
  l.all fun u => decide (u.2.length = K) && u.2.all fun x => decide (-6 ≤ x ∧ x ≤ 9)

theorem value_packLab_le {P : Prob} {d t : ℝ} {k K : ℕ} (hK : (P.sec k).N + (P.sec k).M = K)
    (h9 : K ≤ 9) {n : List ℤ} (hl : n.length = K) (h : ∀ x ∈ n, -6 ≤ x ∧ x ≤ 9) :
    P.value d t (packLab k n) = P.val d t k (toVec _ n) := by
  have hlt : shPack n < 16 ^ 9 := (shPack_lt n h).trans_le
    (Nat.pow_le_pow_right (by norm_num) (hl.trans_le h9))
  have hsec : packLab k n / 16 ^ 9 = k := by
    rw [packLab, add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hlt, zero_add]
  rw [Prob.value_eq hsec]
  refine congrArg _ (funext fun j => ?_)
  have hj' : (j : ℕ) < n.length := j.2.trans_eq (hK.trans hl.symm)
  have hj : (j : ℕ) < 9 := hj'.trans_le (hl.trans_le h9)
  have hr := h _ (List.getElem_mem hj')
  have hr' : n.getD j 0 = n[(j : ℕ)] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; rfl
  rw [idx, packLab, dgt_add_mul k 9 _ j hj, dgt_shPack n h j hj', toVec, hr']
  omega

/-- **The value of a combination of labels by packed labels.** -/
theorem val_keys {P : Prob} {d t : ℝ} {k K : ℕ} (hK : (P.sec k).N + (P.sec k).M = K) (h9 : K ≤ 9)
    {l : LabList} (h : labOk K l = true) :
    LabList.val P d t k l = cmb (P.value d t) (d : ℂ) (t : ℂ) (keys k l) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [labOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rw [LabList.val_cons, ih (by simpa [labOk] using h.2),
      ← value_packLab_le hK h9 h.1.1 h.1.2]
    rfl

/-! ### Denominators -/

/-- The constant polynomial. -/
def fc (c : ℤ) : PolyXY := [(0, 0, c)]

/-- The polynomial `d - k`. -/
def fd (k : ℤ) : PolyXY := [(1, 0, 1), (0, 0, -k)]

/-- The polynomial `3 d - k`. -/
def f3 (k : ℤ) : PolyXY := [(1, 0, 3), (0, 0, -k)]

/-- The polynomial `T - k`. -/
def ft (k : ℤ) : PolyXY := [(0, 1, 1), (0, 0, -k)]

/-- The polynomial `(d - 4) (T - 2) - 2`. -/
def fm : PolyXY := [(1, 1, 1), (1, 0, -2), (0, 1, -4), (0, 0, 6)]

theorem evL_fc (c : ℤ) (x y : ℂ) : evL (fc c) x y = c := by simp [fc]

theorem evL_fd (k : ℤ) (x y : ℂ) : evL (fd k) x y = x - k := by simp [fd, sub_eq_add_neg]

theorem evL_f3 (k : ℤ) (x y : ℂ) : evL (f3 k) x y = 3 * x - k := by simp [f3, sub_eq_add_neg]

theorem evL_ft (k : ℤ) (x y : ℂ) : evL (ft k) x y = y - k := by simp [ft, sub_eq_add_neg]

theorem evL_fm (x y : ℂ) : evL fm x y = (x - 4) * (y - 2) - 2 := by simp [fm]; ring

/-- **The conditions on `d` and `T`** under which the denominators do not vanish: `d` is positive
and not rational, `T` is positive and different from `2` and `4`, and `(d - 4) (T - 2) ≠ 2`. -/
structure Gen (d T : ℝ) : Prop where
  pos : 0 < d
  irr : Irr d
  posT : 0 < T
  ne2 : T ≠ 2
  ne4 : T ≠ 4
  nem : (d - 4) * (T - 2) ≠ 2

/-- The factors of the denominators. -/
inductive IsFac : PolyXY → Prop
  | fc {c : ℤ} (h : c ≠ 0) : IsFac (fc c)
  | fd (k : ℤ) : IsFac (fd k)
  | f3 (k : ℤ) : IsFac (f3 k)
  | ft {k : ℤ} (h : k = 0 ∨ k = 2 ∨ k = 4) : IsFac (ft k)
  | fm : IsFac fm

theorem IsFac.ne_zero {d T : ℝ} (h : Gen d T) {f : PolyXY} (hf : IsFac f) :
    evL f (d : ℂ) (T : ℂ) ≠ 0 := by
  cases hf with
  | fc h => rw [evL_fc]; exact_mod_cast h
  | fd k =>
    rw [evL_fd]
    intro h0
    refine h.irr k ?_
    have : ((d : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by push_cast; exact sub_eq_zero.1 h0
    exact_mod_cast Complex.ofReal_injective this
  | f3 k =>
    rw [evL_f3]
    intro h0
    refine h.irr (k / 3) ?_
    push_cast
    linear_combination h0 / 3
  | @ft k hk =>
    rw [evL_ft]
    intro h0
    have h1 : ((T : ℝ) : ℂ) = ((k : ℤ) : ℝ) := by push_cast; exact sub_eq_zero.1 h0
    have h2 : T = (k : ℝ) := Complex.ofReal_injective h1
    rcases hk with rfl | rfl | rfl
    · exact h.posT.ne' (by simpa using h2)
    · exact h.ne2 (by simpa using h2)
    · exact h.ne4 (by simpa using h2)
  | fm =>
    rw [evL_fm]
    intro h0
    refine h.nem ?_
    have h1 : (((d - 4) * (T - 2) : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
      push_cast
      linear_combination h0
    exact Complex.ofReal_injective h1

theorem facs_append (F G : List PolyXY) (x y : ℂ) :
    facs x y (F ++ G) = facs x y F * facs x y G := by
  simp [facs]

/-- The check that two products of polynomials are equal. -/
noncomputable def same (W D : ℕ) (F G : List PolyXY) : Bool :=
  checkI W D (.lf 0 0 0) [(F, [(0, [(0, 0, 1)])]), (fc (-1) :: G, [(0, [(0, 0, 1)])])]

theorem facs_same {W D : ℕ} {F G : List PolyXY} (h : same W D F G = true) (x y : ℂ) :
    facs x y F = facs x y G := by
  have h1 := checkI_sound h (fun _ => 1) x y
  simp only [cmbs_cons, cmbs_nil, cmb_cons, cmb_nil, facs_cons, evL_fc, evL_cons, evL_nil] at h1
  push_cast at h1
  linear_combination h1

theorem facs_ne_zero {d T : ℝ} (h : Gen d T) {F : List PolyXY} (hF : ∀ f ∈ F, IsFac f) :
    facs (d : ℂ) (T : ℂ) F ≠ 0 := by
  induction F with
  | nil => simp
  | cons f F ih =>
    rw [facs_cons]
    exact mul_ne_zero ((hF f List.mem_cons_self).ne_zero h)
      (ih fun g hg => hF g (List.mem_cons_of_mem _ hg))

/-- Proves that all entries of a list are factors of denominators. -/
macro "isFacs" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact .fd _ | exact .f3 _ | exact .ft (by norm_num) | exact .fm | exact .fc (by norm_num)))

/-! ### Elimination of labels -/

/-- Multiples `z.1` of sums `z.2`, as one sum. -/
def flatC (Z : List (List PolyXY × List (List PolyXY × CombL))) : List (List PolyXY × CombL) :=
  Z.flatMap fun z => z.2.map fun u => (z.1 ++ u.1, u.2)

theorem cmbs_append (I : ℕ → ℂ) (x y : ℂ) (C C' : List (List PolyXY × CombL)) :
    cmbs I x y (C ++ C') = cmbs I x y C + cmbs I x y C' := by simp [cmbs]

theorem cmbs_flatC {I : ℕ → ℂ} {x y : ℂ} : ∀ {Z : List (List PolyXY × List (List PolyXY × CombL))},
    (∀ z ∈ Z, cmbs I x y z.2 = 0) → cmbs I x y (flatC Z) = 0
  | [], _ => rfl
  | z :: Z, h => by
    have h1 (C : List (List PolyXY × CombL)) :
        cmbs I x y (C.map fun u => (z.1 ++ u.1, u.2)) = facs x y z.1 * cmbs I x y C := by
      induction C with
      | nil => simp
      | cons u C ih => rw [List.map_cons, cmbs_cons, cmbs_cons, ih, facs_append]; ring
    rw [flatC, List.flatMap_cons, cmbs_append, h1, h z List.mem_cons_self, mul_zero, zero_add]
    exact cmbs_flatC fun z hz => h z (List.mem_cons_of_mem _ hz)

/-- **Elimination of labels**: a reduction of `F` to the combination `V`, and known relations `Z`,
give the reduction to the combination `R`. -/
theorem reduce_sound {W D : ℕ} {S : T} {I : ℕ → ℂ} {d t : ℝ} (hg : Gen d t) {F : ℂ}
    {q A K q' : List PolyXY} {V R : CombL} {Z : List (List PolyXY × List (List PolyXY × CombL))}
    (h : checkI W D S ((A, V) :: (fc (-1) :: K, R) :: flatC Z) = true)
    (hF : cmbs I (d : ℂ) (t : ℂ) [([fc (-1)], V)] + facs (d : ℂ) (t : ℂ) q * F = 0)
    (hZ : ∀ z ∈ Z, cmbs I (d : ℂ) (t : ℂ) z.2 = 0)
    {W' D' : ℕ} (hp : same W' D' (A ++ q) (K ++ q') = true) (hK : ∀ f ∈ K, IsFac f) :
    facs (d : ℂ) (t : ℂ) q' * F = cmb I (d : ℂ) (t : ℂ) R := by
  have h1 := checkI_sound h I (d : ℂ) (t : ℂ)
  rw [cmbs_cons, cmbs_cons, cmbs_flatC hZ, facs_cons, evL_fc] at h1
  have h2 := facs_same hp (d : ℂ) (t : ℂ)
  rw [facs_append, facs_append] at h2
  simp only [cmbs_cons, cmbs_nil, facs_cons, facs_nil, evL_fc] at hF
  push_cast at h1 hF
  refine mul_left_cancel₀ (facs_ne_zero hg hK) ?_
  linear_combination (-F) * h2 + (facs (d : ℂ) (t : ℂ) A) * hF + h1

/-! ### Products -/

section Pieces

variable {d t : ℝ} (hg : Gen d t) {X Y W : ℂ} {q₁ q₂ q₃ : List PolyXY} {l₁ l₂ : LabList}

include hg

/-- The product of a massive one-loop factor and a massless two-loop factor. -/
theorem piece25 (h₁ : facs (d : ℂ) (t : ℂ) q₁ * X = LabList.val probOne d t 1 l₁)
    (h₂ : facs (d : ℂ) (t : ℂ) q₂ * W = LabList.val probTwo d t 0 l₂)
    (h : labOk 9 (prodLabs pat25 l₁ l₂) = true) : facs (d : ℂ) (t : ℂ) (q₁ ++ q₂) * (X * W) =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) (keys 25 (prodLabs pat25 l₁ l₂)) := by
  rw [← val_keys (P := prob) (k := 25) rfl le_rfl h, ← val_mul25 hg.irr hg.posT, ← h₁, ← h₂,
    facs_append]
  ring

/-- The product of a massless one-loop factor and a massive two-loop factor. -/
theorem piece26 (h₁ : facs (d : ℂ) (t : ℂ) q₁ * X = LabList.val probOne d t 0 l₁)
    (h₂ : facs (d : ℂ) (t : ℂ) q₂ * W = LabList.val probTwo d t 1 l₂)
    (h : labOk 9 (prodLabs pat25 l₁ l₂) = true) : facs (d : ℂ) (t : ℂ) (q₁ ++ q₂) * (X * W) =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) (keys 26 (prodLabs pat25 l₁ l₂)) := by
  rw [← val_keys (P := prob) (k := 26) rfl le_rfl h, ← val_mul26 hg.irr hg.posT, ← h₁, ← h₂,
    facs_append]
  ring

end Pieces

/-! ### The factors -/

/-- A two-loop factor with massless photons, from the tables of `f2a` and `f2b`. -/
noncomputable def wN (A B : LinComb) (d t : ℝ) : ℂ :=
  LabList.val probTwo d t 0 (twoP A) + LabList.val probTwo d t 3 (twoP B)

/-- A two-loop factor with each photon massive in turn. -/
noncomputable def wM (A B : LinComb) (d t : ℝ) : ℂ :=
  LabList.val probTwo d t 1 (twoM 0 A) + LabList.val probTwo d t 4 (twoM 0 B) +
    (LabList.val probTwo d t 2 (twoM 1 A) + LabList.val probTwo d t 5 (twoM 1 B))

/-- The packed labels of `wN`. -/
noncomputable def kN (A B : LinComb) : CombL := keys 0 (twoP A) ++ keys 3 (twoP B)

/-- The packed labels of `wM`. -/
noncomputable def kM (A B : LinComb) : CombL :=
  keys 1 (twoM 0 A) ++ keys 4 (twoM 0 B) ++ (keys 2 (twoM 1 A) ++ keys 5 (twoM 1 B))

theorem wN_eq {A B : LinComb} {d t : ℝ}
    (h : (labOk 5 (twoP A) && labOk 5 (twoP B)) = true) :
    wN A B d t = cmb (probTwo.value d t) (d : ℂ) (t : ℂ) (kN A B) := by
  rw [Bool.and_eq_true] at h
  rw [kN, cmb_append, ← val_keys (P := probTwo) (k := 0) rfl (by decide) h.1,
    ← val_keys (P := probTwo) (k := 3) rfl (by decide) h.2, wN]

theorem wM_eq {A B : LinComb} {d t : ℝ} (h : (labOk 5 (twoM 0 A) && labOk 5 (twoM 0 B) &&
    (labOk 5 (twoM 1 A) && labOk 5 (twoM 1 B))) = true) :
    wM A B d t = cmb (probTwo.value d t) (d : ℂ) (t : ℂ) (kM A B) := by
  simp only [Bool.and_eq_true] at h
  rw [kM, cmb_append, cmb_append, cmb_append,
    ← val_keys (P := probTwo) (k := 1) rfl (by decide) h.1.1,
    ← val_keys (P := probTwo) (k := 4) rfl (by decide) h.1.2,
    ← val_keys (P := probTwo) (k := 2) rfl (by decide) h.2.1,
    ← val_keys (P := probTwo) (k := 5) rfl (by decide) h.2.2, wM]

theorem goodOne {d t : ℝ} (h : Gen d t) : probOne.Good d t where
  pos := h.pos
  irr := h.irr
  nonneg := h.posT.le
  le k := by
    rcases k with _ | _ | k
    · decide
    · decide
    · simp [Prob.sec, probOne]
  fine k hk := by
    have hk' : k < 2 := hk
    interval_cases k
    · exact famsOne0.fine h.irr h.posT
    · exact famsOne1.fine h.irr h.posT

theorem goodTwo {d t : ℝ} (h : Gen d t) : probTwo.Good d t where
  pos := h.pos
  irr := h.irr
  nonneg := h.posT.le
  le k := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    iterate 7 decide
    simp [Prob.sec, probTwo]
  fine k hk := by
    have hk' : k < 7 := hk
    interval_cases k
    · exact famsTwo0.fine h.irr h.posT
    · exact famsTwo1.fine h.irr h.posT
    · exact famsTwo2.fine h.irr h.posT
    · exact famsTwo3.fine h.irr h.posT
    · exact famsTwo4.fine h.irr h.posT
    · exact famsTwo5.fine h.irr h.posT
    · exact famsTwo6.fine h.irr h.posT

theorem goodProb {d t : ℝ} (h : Gen d t) : prob.Good d t := good h.pos h.irr h.posT

/-- Two labels with the same value, as a sum which vanishes. -/
def eqC (κ κ' : ℕ) : List (List PolyXY × CombL) := [([], [(κ, fc 1), (κ', fc (-1))])]

/-- **Labels with the same value** by a change of the momenta. -/
theorem eqC_zero {P : Prob} {d t : ℝ} (hP : P.Good d t) (r : Perm) (h : r.ok P = true)
    (hk : r.k < P.secs.length ∧ r.k' < P.secs.length) {κ κ' : ℕ}
    (h1 : (decide (κ / 16 ^ 9 = r.k ∧ κ' / 16 ^ 9 = r.k') && r.fits P κ κ') = true) :
    cmbs (P.value d t) (d : ℂ) (t : ℂ) (eqC κ κ') = 0 := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at h1
  have h2 := Perm.value_eq h hP.pos hP.nonneg (hP.fine _ hk.1) (hP.fine _ hk.2) h1.1.1 h1.1.2 h1.2
  simp [eqC, evL_fc, h2]

/-! ### Sums of products -/

/-- A term of a sum: an integer, the factor of the check, the denominator and the combination. -/
structure Item where
  /-- The integer. -/
  c : ℤ
  /-- The factor in the check. -/
  a : List PolyXY
  /-- The denominator. -/
  q : List PolyXY
  /-- The combination. -/
  E : CombL

/-- **The sum of reduced products.** -/
theorem total_sound {W D : ℕ} {S : T} {I : ℕ → ℂ} {d t : ℝ} (hg : Gen d t) {L : List (Item × ℂ)}
    {K Q : List PolyXY} {R : CombL} {Z : List (List PolyXY × List (List PolyXY × CombL))}
    (h : checkI W D S ((fc (-1) :: K, R) :: ((L.map Prod.fst).map fun u => (fc u.c :: u.a, u.E)) ++
      flatC Z) = true)
    (hL : ∀ u ∈ L, facs (d : ℂ) (t : ℂ) u.1.q * u.2 = cmb I (d : ℂ) (t : ℂ) u.1.E)
    (hZ : ∀ z ∈ Z, cmbs I (d : ℂ) (t : ℂ) z.2 = 0)
    {W' D' : ℕ}
    (hp : ((L.map Prod.fst).all fun u => same W' D' (u.a ++ u.q) (K ++ Q)) = true)
    (hK : ∀ f ∈ K, IsFac f) :
    facs (d : ℂ) (t : ℂ) Q * (L.map fun u => (u.1.c : ℂ) * u.2).sum =
      cmb I (d : ℂ) (t : ℂ) R := by
  have h1 := checkI_sound h I (d : ℂ) (t : ℂ)
  rw [List.cons_append, cmbs_cons, cmbs_append, cmbs_flatC hZ, facs_cons, evL_fc] at h1
  have h2 : cmbs I (d : ℂ) (t : ℂ) ((L.map Prod.fst).map fun u => (fc u.c :: u.a, u.E)) =
      facs (d : ℂ) (t : ℂ) K * facs (d : ℂ) (t : ℂ) Q * (L.map fun u => (u.1.c : ℂ) * u.2).sum := by
    clear h h1
    induction L with
    | nil => simp
    | cons u L ih =>
      rw [List.map_cons, List.all_cons, Bool.and_eq_true] at hp
      have h3 := facs_same hp.1 (d : ℂ) (t : ℂ)
      rw [facs_append, facs_append] at h3
      rw [List.map_cons, List.map_cons, cmbs_cons, List.map_cons, List.sum_cons,
        ih (fun v hv => hL v (List.mem_cons_of_mem _ hv)) hp.2, ← hL u List.mem_cons_self]
      simp only [facs_cons, evL_fc]
      linear_combination (u.1.c * u.2 : ℂ) * h3
  rw [h2] at h1
  push_cast at h1
  refine mul_left_cancel₀ (facs_ne_zero hg hK) ?_
  linear_combination h1

end QED.FourLoop.SetThree.Num.CtRed
