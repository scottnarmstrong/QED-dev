/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RestMerge
public import QED.Quadrature.ListPoly
public import QED.FourLoop.SetOneD.Num.StartVacuum
public import QED.FourLoop.SetOneD.Num.Rel.StillCerts0
public import QED.FourLoop.SetOneD.Num.Rel.StillCerts1
public import QED.FourLoop.SetOneD.Num.Rel.StillCerts2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The masters at rest

`Reduced κ q c`: the value of the packed label `κ` at `s = 0`, times the polynomial `q` in `d`, is
minus the combination with the coefficients `c` of the three vacuum integrals. `reduced`: this holds
for the 36 masters. For each of them equal lines are joined (`Label.joinsTo`), and a certificate
which the kernel checks reduces the label that remains.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.Algebra.CompactCert (dgt)
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.QuenchedLoop.Num

open Rel Rel.Still

/-! ### Lists of coefficients -/

/-- The sum of two lists of coefficients. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addL p q

theorem ev_addL (x : ℝ) : ∀ p q : List ℤ, ev (addL p q) x = ev p x + ev q x
  | [], q => by simp [addL, ev_nil]
  | a :: p, [] => by simp [addL, ev_nil]
  | a :: p, b :: q => by
    rw [addL, ev_cons, ev_cons, ev_cons, ev_addL x p q]
    push_cast
    ring

/-- The product of two lists of coefficients. -/
def mulL (p q : List ℤ) : List ℤ := p.foldr (fun a r => addL (q.map (a * ·)) (0 :: r)) []

theorem ev_map (a : ℤ) (x : ℝ) (q : List ℤ) : ev (q.map (a * ·)) x = a * ev q x := by
  induction q with
  | nil => simp [ev_nil]
  | cons b q ih =>
    rw [List.map_cons, ev_cons, ev_cons, ih]
    push_cast
    ring

theorem ev_mulL (x : ℝ) (p q : List ℤ) : ev (mulL p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mulL, ev_nil]
  | cons a p ih =>
    have h : mulL (a :: p) q = addL (q.map (a * ·)) (0 :: mulL p q) := rfl
    rw [h, ev_addL, ev_map, ev_cons, ih, ev_cons]
    push_cast
    ring

/-- The coefficients of a polynomial given by its terms, at `s = 1`. -/
def termL (l : List (ℕ × ℕ × ℤ)) : List ℤ :=
  l.foldr (fun t r => addL (List.replicate t.1 0 ++ [t.2.2]) r) []

theorem ev_termL (x : ℝ) (l : List (ℕ × ℕ × ℤ)) : ev (termL l) x = evL l x 1 := by
  induction l with
  | nil => simp [termL, ev_nil, evL]
  | cons t l ih =>
    have h1 (n : ℕ) (c : ℤ) : ev (List.replicate n 0 ++ [c]) x = c * x ^ n := by
      induction n with
      | zero => simp [ev_cons, ev_nil]
      | succ n ih =>
        rw [List.replicate_succ, List.cons_append, ev_cons, ih]
        push_cast
        ring
    have h : termL (t :: l) = addL (List.replicate t.1 0 ++ [t.2.2]) (termL l) := rfl
    rw [h, ev_addL, h1, ih, evL_cons, one_pow, mul_one]

/-- The coefficient of the label `κ` in a combination. -/
def coefOf (E : List (ℕ × List (ℕ × ℕ × ℤ))) (κ : ℕ) : List ℤ :=
  E.foldr (fun p r => if p.1 = κ then addL (termL p.2) r else r) []

theorem ev_coefOf (x : ℝ) (p : ℕ × List (ℕ × ℕ × ℤ)) (E : List (ℕ × List (ℕ × ℕ × ℤ))) (κ : ℕ) :
    ev (coefOf (p :: E) κ) x = (if κ = p.1 then evL p.2 x 1 else 0) + ev (coefOf E κ) x := by
  have h : coefOf (p :: E) κ =
    if p.1 = κ then addL (termL p.2) (coefOf E κ) else coefOf E κ := rfl
  rw [h]
  by_cases h1 : p.1 = κ
  · rw [ite_eq_left h1, ite_eq_left h1.symm, ev_addL, ev_termL]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.symm, zero_add]

/-- A combination, sorted by labels. -/
theorem sum_coefOf (x : ℝ) (F : ℕ → ℝ) (ks : List ℕ) (hk : ks.Nodup) :
    ∀ E : List (ℕ × List (ℕ × ℕ × ℤ)), (∀ p ∈ E, p.1 ∈ ks) →
      (E.map fun p => evL p.2 x 1 * F p.1).sum = (ks.map fun κ => ev (coefOf E κ) x * F κ).sum
  | [], _ => by
    rw [List.map_nil, List.sum_nil, eq_comm]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨κ, -, rfl⟩ := List.mem_map.1 hy
    simp [coefOf, ev_nil]
  | p :: E, h => by
    rw [List.map_cons, List.sum_cons, sum_coefOf x F ks hk E fun q hq => h q (.tail _ hq)]
    simp only [ev_coefOf, add_mul, List.sum_map_add, ite_mul, zero_mul]
    congr 1
    have h1 := h p List.mem_cons_self
    rw [← List.sum_toFinset _ hk, Finset.sum_ite_eq', ite_eq_left (List.mem_toFinset.2 h1)]

/-! ### The vacuum integrals -/

/-- The packed labels of the three vacuum integrals. -/
def vacKey (v : Fin 3) : ℕ := ![27487790967, 164926748535, 508524132215] v

/-- The values of the three vacuum integrals. -/
noncomputable def vacVal (d : ℝ) : Fin 3 → ℝ :=
  ![(Point.mk cube true).val d 0, (Point.mk vacTwo true).val d 0, (Point.mk vacFour true).val d 0]

/-- The value at rest of a packed label of the sectors at rest. -/
noncomputable def stillVal (d : ℝ) (κ : ℕ) : ℝ := (Point.mk (unpack stillSectors κ) true).val d 0

theorem stillVal_vacKey (d : ℝ) : ∀ v, stillVal d (vacKey v) = vacVal d v
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-! ### Reductions -/

/-- **The relation of a label at rest to the vacuum integrals.** -/
def Reduced (κ : ℕ) (q : List ℤ) (c : Fin 3 → List ℤ) : Prop := ∀ d ∈ Dims,
  ev q d * (Point.mk (unpack sectors κ) true).val d 0 + ∑ v, ev (c v) d * vacVal d v = 0

/-- The same relation for a label of the sectors at rest. -/
def StillReduced (κ : ℕ) (q : List ℤ) (c : Fin 3 → List ℤ) : Prop := ∀ d ∈ Dims,
  ev q d * stillVal d κ + ∑ v, ev (c v) d * vacVal d v = 0

/-- The label belongs to one of the sectors at rest. -/
def stillLabel (κ : ℕ) : Bool :=
  decide (Proper stillSectors κ) && decide (κ / 16 ^ 9 ∈ [0, 2, 4, 7, 11, 17, 27]) &&
    (stillSectors.getD (κ / 16 ^ 9) ⟨0, [], []⟩).likeOK
      (sectors.getD (κ / 16 ^ 9) ⟨0, [], []⟩) &&
    (stillSectors.getD (κ / 16 ^ 9) ⟨0, [], []⟩).still &&
    (sectors.getD (κ / 16 ^ 9) ⟨0, [], []⟩).still

theorem stillFams : ∀ k ∈ [0, 2, 4, 7, 11, 17, 27], prob.Fams k := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fams0, fams2, fams4, fams7, fams11, fams17, fams27⟩

theorem stillLabel_hasValue {κ : ℕ} (h : stillLabel κ = true) {d : ℝ} (hd : d ∈ Dims) :
    (unpack stillSectors κ).HasValue d 0 := by
  simp only [stillLabel, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hk : κ / 16 ^ 9 < sectors.length := by
    have h6 : ∀ k ∈ [0, 2, 4, 7, 11, 17, 27], k < sectors.length := by decide +kernel
    exact h6 _ h2
  refine Label.hasValue _ (fun i hi => ?_) (by simp [unpack])
    (Sector.valued_of_fams hk (stillFams _ h2) h3 (irr_of_mem hd) (.inr ⟨le_rfl, h4, h5⟩))
  have h6 := h1.2.1 i hi
  have h7 : (unpack stillSectors κ).den.getD i 0 = dgt κ i - 6 := getD_range hi
  omega

/-- **Equal lines are joined.** -/
theorem Reduced.join {κ κ' : ℕ} {g : List ℕ} {M : List (List ℤ)} {q : List ℤ}
    {c : Fin 3 → List ℤ} (h1 : stillLabel κ' = true)
    (h2 : (unpack sectors κ).joinsTo (unpack stillSectors κ') g M = true)
    (h : StillReduced κ' q c) : Reduced κ q c := by
  intro d hd
  have h3 := Label.val_of_joinsTo h2 (stillLabel_hasValue h1 hd)
  have h4 : (Point.mk (unpack sectors κ) true).val d 0 = stillVal d κ' := by
    simp only [Label.joinsTo, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨⟨⟨⟨⟨⟨h5, h6⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h2
    simp only [stillVal, Point.val, ite_true, h3, h5, h6]
  rw [h4]
  exact h d hd

/-- A label that is one of the vacuum integrals. -/
theorem of_vacuum (w : Fin 3) :
    StillReduced (vacKey w) [1] fun v => if v = w then [-1] else [] := by
  intro d _
  rw [stillVal_vacKey]
  simp only [Fin.sum_univ_three]
  fin_cases w <;> simp [ev_cons, ev_nil]

/-- **A certificate gives the relation.** -/
theorem of_check {E : List (ℕ × List (ℕ × ℕ × ℤ))} {κ : ℕ}
    (h : Expands (fun _ _ => 0) (combOf stillSectors true E))
    (h1 : (decide ([κ, vacKey 0, vacKey 1, vacKey 2].Nodup) &&
      E.all fun p => decide (p.1 ∈ [κ, vacKey 0, vacKey 1, vacKey 2]) &&
        decide (deg (unpack stillSectors p.1) = 0)) = true) :
    StillReduced κ (coefOf E κ) fun v => coefOf E (vacKey v) := by
  intro d hd
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
  obtain ⟨h1, h2⟩ := h1
  have h3 := h d hd 1 one_pos
  have h4 : (combOf stillSectors true E).val d 1 =
      (E.map fun p => evL p.2 d 1 * stillVal d p.1).sum := by
    rw [combOf, Comb.val, List.map_map]
    refine congrArg _ (List.map_congr_left fun p hp => ?_)
    simp only [Function.comp_apply, (h2 p hp).2, pow_zero, mul_one]
    rfl
  rw [h4, sum_coefOf d (stillVal d) _ h1 E fun p hp => (h2 p hp).1] at h3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stillVal_vacKey] at h3
  rw [Fin.sum_univ_three]
  linear_combination -h3

/-! ### The masters -/

/-- The first coefficient: the factor of the master. -/
def restQ (a : ℕ) : List ℤ := [
  [1],
  [1],
  coefOf stillE0 164926752631,
  coefOf stillE1 164926748536,
  [1],
  [1],
  coefOf stillE2 302365702007,
  coefOf stillE3 302365706103,
  coefOf stillE4 27487791223,
  coefOf stillE5 508524132727,
  [1],
  coefOf stillE6 508524132471,
  coefOf stillE7 164926748791,
  coefOf stillE8 783402104951,
  coefOf stillE9 783402104695,
  coefOf stillE10 783402108791,
  coefOf stillE11 302365702023,
  coefOf stillE12 302365706119,
  coefOf stillE13 1195718969207,
  coefOf stillE14 1195718965111,
  coefOf stillE15 27487791239,
  coefOf stillE16 508524136311,
  coefOf stillE17 164926752887,
  coefOf stillE18 783402170231,
  coefOf stillE19 1882914785143,
  coefOf stillE20 1882915829623,
  coefOf stillE21 1882914781047,
  coefOf stillE22 1195718969463,
  coefOf stillE23 1195718965367,
  coefOf stillE24 508524136583,
  coefOf stillE25 508524136327,
  coefOf stillE26 27487791240,
  coefOf stillE27 783402170743,
  coefOf stillE28 783402170487,
  coefOf stillE29 1882914850935,
  coefOf stillE30 1882914846839].getD a []

/-- The coefficients of the three vacuum integrals. -/
def restC (a : ℕ) : Fin 3 → List ℤ := [
  fun v => if v = 0 then [-1] else [],
  fun v => if v = 1 then [-1] else [],
  fun v => coefOf stillE0 (vacKey v),
  fun v => coefOf stillE1 (vacKey v),
  fun v => if v = 1 then [-1] else [],
  fun v => if v = 2 then [-1] else [],
  fun v => coefOf stillE2 (vacKey v),
  fun v => coefOf stillE3 (vacKey v),
  fun v => coefOf stillE4 (vacKey v),
  fun v => coefOf stillE5 (vacKey v),
  fun v => if v = 2 then [-1] else [],
  fun v => coefOf stillE6 (vacKey v),
  fun v => coefOf stillE7 (vacKey v),
  fun v => coefOf stillE8 (vacKey v),
  fun v => coefOf stillE9 (vacKey v),
  fun v => coefOf stillE10 (vacKey v),
  fun v => coefOf stillE11 (vacKey v),
  fun v => coefOf stillE12 (vacKey v),
  fun v => coefOf stillE13 (vacKey v),
  fun v => coefOf stillE14 (vacKey v),
  fun v => coefOf stillE15 (vacKey v),
  fun v => coefOf stillE16 (vacKey v),
  fun v => coefOf stillE17 (vacKey v),
  fun v => coefOf stillE18 (vacKey v),
  fun v => coefOf stillE19 (vacKey v),
  fun v => coefOf stillE20 (vacKey v),
  fun v => coefOf stillE21 (vacKey v),
  fun v => coefOf stillE22 (vacKey v),
  fun v => coefOf stillE23 (vacKey v),
  fun v => coefOf stillE24 (vacKey v),
  fun v => coefOf stillE25 (vacKey v),
  fun v => coefOf stillE26 (vacKey v),
  fun v => coefOf stillE27 (vacKey v),
  fun v => coefOf stillE28 (vacKey v),
  fun v => coefOf stillE29 (vacKey v),
  fun v => coefOf stillE30 (vacKey v)].getD a fun _ => []

/-- The packed labels of the 36 masters. -/
def restKey (a : ℕ) : ℕ := [
  27487790967, 96207271799, 96207275895, 96207271815, 164926748535, 508524132215,
  233646225271, 233646229367, 371085178743, 439804663671, 439804655479, 439804659575,
  577243674487, 645963216759, 645963151223, 645963155319, 852121581431, 852121646967,
  1058280077175, 1058280011639, 1264438441847, 1333157918583, 1676756350839, 1401878443895,
  1745476876151, 1745475831671, 1745475827575, 2020354783095, 2020353734519, 2226513213303,
  2226512164727, 2295231641463, 2432704149367, 2432687372151, 2982980056951, 2982711621495].getD a 0

theorem reduced0 : Reduced (restKey 0) (restQ 0) (restC 0) :=
  Reduced.join (κ' := 27487790967) (g := [2, 1, 0])
    (M := [[0, 0, 1], [0, 1, 0], [1, 0, 0]]) (by decide +kernel) (by decide +kernel) <|
    of_vacuum 0

theorem reduced1 : Reduced (restKey 1) (restQ 1) (restC 1) :=
  Reduced.join (κ' := 164926748535) (g := [1, 0, 2, 3])
    (M := [[0, 1, 0], [1, 0, 0], [0, 0, -1]]) (by decide +kernel) (by decide +kernel) <|
    of_vacuum 1

theorem reduced2 : Reduced (restKey 2) (restQ 2) (restC 2) :=
  Reduced.join (κ' := 164926752631) (g := [1, 0, 2, 3])
    (M := [[0, 1, 0], [1, 0, 0], [0, 0, -1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE0)
      (still_relation_of_check (by decide +kernel) stillC0) (by decide +kernel)

theorem reduced3 : Reduced (restKey 3) (restQ 3) (restC 3) :=
  Reduced.join (κ' := 164926748536) (g := [1, 0, 2, 3])
    (M := [[0, 1, 0], [1, 0, 0], [0, 0, -1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE1)
      (still_relation_of_check (by decide +kernel) stillC1) (by decide +kernel)

theorem reduced4 : Reduced (restKey 4) (restQ 4) (restC 4) :=
  Reduced.join (κ' := 164926748535) (g := [1, 0, 2, 3])
    (M := [[0, 1, 0], [1, 0, 0], [0, 0, -1]]) (by decide +kernel) (by decide +kernel) <|
    of_vacuum 1

theorem reduced5 : Reduced (restKey 5) (restQ 5) (restC 5) :=
  Reduced.join (κ' := 508524132215) (g := [3, 1, 2, 0])
    (M := [[0, 0, 1], [0, -1, 0], [1, 0, 0]]) (by decide +kernel) (by decide +kernel) <|
    of_vacuum 2

theorem reduced6 : Reduced (restKey 6) (restQ 6) (restC 6) :=
  Reduced.join (κ' := 302365702007) (g := [0, 1, 2, 3])
    (M := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE2)
      (still_relation_of_check (by decide +kernel) stillC2) (by decide +kernel)

theorem reduced7 : Reduced (restKey 7) (restQ 7) (restC 7) :=
  Reduced.join (κ' := 302365706103) (g := [0, 1, 2, 3])
    (M := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE3)
      (still_relation_of_check (by decide +kernel) stillC3) (by decide +kernel)

theorem reduced8 : Reduced (restKey 8) (restQ 8) (restC 8) :=
  Reduced.join (κ' := 27487791223) (g := [2, 2, 1, 0])
    (M := [[0, 0, 1], [0, 1, 0], [1, 0, 0]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE4)
      (still_relation_of_check (by decide +kernel) stillC4) (by decide +kernel)

theorem reduced9 : Reduced (restKey 9) (restQ 9) (restC 9) :=
  Reduced.join (κ' := 508524132727) (g := [3, 1, 0, 2])
    (M := [[0, 0, 1], [0, -1, 0], [-1, 1, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE5)
      (still_relation_of_check (by decide +kernel) stillC5) (by decide +kernel)

theorem reduced10 : Reduced (restKey 10) (restQ 10) (restC 10) :=
  Reduced.join (κ' := 508524132215) (g := [3, 1, 2, 0])
    (M := [[0, 0, 1], [0, -1, 0], [1, 0, 0]]) (by decide +kernel) (by decide +kernel) <|
    of_vacuum 2

theorem reduced11 : Reduced (restKey 11) (restQ 11) (restC 11) :=
  Reduced.join (κ' := 508524132471) (g := [3, 1, 0, 2])
    (M := [[0, 0, 1], [0, -1, 0], [-1, 1, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE6)
      (still_relation_of_check (by decide +kernel) stillC6) (by decide +kernel)

theorem reduced12 : Reduced (restKey 12) (restQ 12) (restC 12) :=
  Reduced.join (κ' := 164926748791) (g := [1, 0, 2, 2, 3])
    (M := [[0, 1, 0], [1, 0, 0], [0, 0, -1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE7)
      (still_relation_of_check (by decide +kernel) stillC7) (by decide +kernel)

theorem reduced13 : Reduced (restKey 13) (restQ 13) (restC 13) :=
  Reduced.join (κ' := 783402104951) (g := [1, 0, 4, 3, 2])
    (M := [[0, 1, 0], [1, 0, 0], [1, -1, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE8)
      (still_relation_of_check (by decide +kernel) stillC8) (by decide +kernel)

theorem reduced14 : Reduced (restKey 14) (restQ 14) (restC 14) :=
  Reduced.join (κ' := 783402104695) (g := [1, 0, 4, 3, 2])
    (M := [[0, 1, 0], [1, 0, 0], [1, -1, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE9)
      (still_relation_of_check (by decide +kernel) stillC9) (by decide +kernel)

theorem reduced15 : Reduced (restKey 15) (restQ 15) (restC 15) :=
  Reduced.join (κ' := 783402108791) (g := [1, 0, 4, 3, 2])
    (M := [[0, 1, 0], [1, 0, 0], [1, -1, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE10)
      (still_relation_of_check (by decide +kernel) stillC10) (by decide +kernel)

theorem reduced16 : Reduced (restKey 16) (restQ 16) (restC 16) :=
  Reduced.join (κ' := 302365702023) (g := [0, 1, 1, 2, 3])
    (M := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE11)
      (still_relation_of_check (by decide +kernel) stillC11) (by decide +kernel)

theorem reduced17 : Reduced (restKey 17) (restQ 17) (restC 17) :=
  Reduced.join (κ' := 302365706119) (g := [0, 1, 1, 2, 3])
    (M := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE12)
      (still_relation_of_check (by decide +kernel) stillC12) (by decide +kernel)

theorem reduced18 : Reduced (restKey 18) (restQ 18) (restC 18) :=
  Reduced.join (κ' := 1195718969207) (g := [0, 2, 1, 4, 3])
    (M := [[1, 0, 0], [0, 0, 1], [0, 1, 0]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE13)
      (still_relation_of_check (by decide +kernel) stillC13) (by decide +kernel)

theorem reduced19 : Reduced (restKey 19) (restQ 19) (restC 19) :=
  Reduced.join (κ' := 1195718965111) (g := [0, 2, 1, 4, 3])
    (M := [[1, 0, 0], [0, 0, 1], [0, 1, 0]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE14)
      (still_relation_of_check (by decide +kernel) stillC14) (by decide +kernel)

theorem reduced20 : Reduced (restKey 20) (restQ 20) (restC 20) :=
  Reduced.join (κ' := 27487791239) (g := [2, 2, 1, 1, 0])
    (M := [[0, 0, 1], [0, 1, 0], [1, 0, 0]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE15)
      (still_relation_of_check (by decide +kernel) stillC15) (by decide +kernel)

theorem reduced21 : Reduced (restKey 21) (restQ 21) (restC 21) :=
  Reduced.join (κ' := 508524136311) (g := [3, 3, 1, 2, 0])
    (M := [[0, 0, 1], [0, -1, 0], [1, 0, 0]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE16)
      (still_relation_of_check (by decide +kernel) stillC16) (by decide +kernel)

theorem reduced22 : Reduced (restKey 22) (restQ 22) (restC 22) :=
  Reduced.join (κ' := 164926752887) (g := [1, 0, 2, 2, 3, 3])
    (M := [[0, 1, 0], [1, 0, 0], [0, 0, -1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE17)
      (still_relation_of_check (by decide +kernel) stillC17) (by decide +kernel)

theorem reduced23 : Reduced (restKey 23) (restQ 23) (restC 23) :=
  Reduced.join (κ' := 783402170231) (g := [1, 0, 4, 4, 3, 2])
    (M := [[0, 1, 0], [1, 0, 0], [1, -1, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE18)
      (still_relation_of_check (by decide +kernel) stillC18) (by decide +kernel)

theorem reduced24 : Reduced (restKey 24) (restQ 24) (restC 24) :=
  Reduced.join (κ' := 1882914785143) (g := [1, 0, 2, 5, 4, 3])
    (M := [[0, 1, 0], [1, 0, 0], [0, 0, -1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE19)
      (still_relation_of_check (by decide +kernel) stillC19) (by decide +kernel)

theorem reduced25 : Reduced (restKey 25) (restQ 25) (restC 25) :=
  Reduced.join (κ' := 1882915829623) (g := [1, 0, 2, 5, 4, 3])
    (M := [[0, 1, 0], [1, 0, 0], [0, 0, -1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE20)
      (still_relation_of_check (by decide +kernel) stillC20) (by decide +kernel)

theorem reduced26 : Reduced (restKey 26) (restQ 26) (restC 26) :=
  Reduced.join (κ' := 1882914781047) (g := [1, 0, 2, 5, 4, 3])
    (M := [[0, 1, 0], [1, 0, 0], [0, 0, -1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE21)
      (still_relation_of_check (by decide +kernel) stillC21) (by decide +kernel)

theorem reduced27 : Reduced (restKey 27) (restQ 27) (restC 27) :=
  Reduced.join (κ' := 1195718969463) (g := [0, 2, 2, 1, 4, 3])
    (M := [[1, 0, 0], [0, 0, 1], [0, 1, 0]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE22)
      (still_relation_of_check (by decide +kernel) stillC22) (by decide +kernel)

theorem reduced28 : Reduced (restKey 28) (restQ 28) (restC 28) :=
  Reduced.join (κ' := 1195718965367) (g := [0, 2, 2, 1, 4, 3])
    (M := [[1, 0, 0], [0, 0, 1], [0, 1, 0]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE23)
      (still_relation_of_check (by decide +kernel) stillC23) (by decide +kernel)

theorem reduced29 : Reduced (restKey 29) (restQ 29) (restC 29) :=
  Reduced.join (κ' := 508524136583) (g := [3, 3, 1, 1, 0, 2])
    (M := [[0, 0, 1], [0, -1, 0], [-1, 1, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE24)
      (still_relation_of_check (by decide +kernel) stillC24) (by decide +kernel)

theorem reduced30 : Reduced (restKey 30) (restQ 30) (restC 30) :=
  Reduced.join (κ' := 508524136327) (g := [3, 3, 1, 1, 2, 0])
    (M := [[0, 0, 1], [0, -1, 0], [1, 0, 0]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE25)
      (still_relation_of_check (by decide +kernel) stillC25) (by decide +kernel)

theorem reduced31 : Reduced (restKey 31) (restQ 31) (restC 31) :=
  Reduced.join (κ' := 27487791240) (g := [2, 2, 1, 1, 0, 0])
    (M := [[0, 0, 1], [0, 1, 0], [1, 0, 0]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE26)
      (still_relation_of_check (by decide +kernel) stillC26) (by decide +kernel)

theorem reduced32 : Reduced (restKey 32) (restQ 32) (restC 32) :=
  Reduced.join (κ' := 783402170743) (g := [1, 0, 4, 4, 3, 2, 2])
    (M := [[0, 1, 0], [1, 0, 0], [1, -1, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE27)
      (still_relation_of_check (by decide +kernel) stillC27) (by decide +kernel)

theorem reduced33 : Reduced (restKey 33) (restQ 33) (restC 33) :=
  Reduced.join (κ' := 783402170487) (g := [1, 0, 4, 4, 3, 2, 2])
    (M := [[0, 1, 0], [1, 0, 0], [1, -1, 1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE28)
      (still_relation_of_check (by decide +kernel) stillC28) (by decide +kernel)

theorem reduced34 : Reduced (restKey 34) (restQ 34) (restC 34) :=
  Reduced.join (κ' := 1882914850935) (g := [1, 0, 2, 2, 5, 4, 4, 3])
    (M := [[0, 1, 0], [1, 0, 0], [0, 0, -1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE29)
      (still_relation_of_check (by decide +kernel) stillC29) (by decide +kernel)

theorem reduced35 : Reduced (restKey 35) (restQ 35) (restC 35) :=
  Reduced.join (κ' := 1882914846839) (g := [1, 0, 2, 2, 5, 4, 4, 3])
    (M := [[0, 1, 0], [1, 0, 0], [0, 0, -1]]) (by decide +kernel) (by decide +kernel) <|
    of_check (E := stillE30)
      (still_relation_of_check (by decide +kernel) stillC30) (by decide +kernel)

/-- **The 36 masters at rest** are combinations of the three vacuum integrals. -/
theorem reduced : ∀ a < 36, Reduced (restKey a) (restQ a) (restC a) := by
  intro a ha
  interval_cases a
  · exact reduced0
  · exact reduced1
  · exact reduced2
  · exact reduced3
  · exact reduced4
  · exact reduced5
  · exact reduced6
  · exact reduced7
  · exact reduced8
  · exact reduced9
  · exact reduced10
  · exact reduced11
  · exact reduced12
  · exact reduced13
  · exact reduced14
  · exact reduced15
  · exact reduced16
  · exact reduced17
  · exact reduced18
  · exact reduced19
  · exact reduced20
  · exact reduced21
  · exact reduced22
  · exact reduced23
  · exact reduced24
  · exact reduced25
  · exact reduced26
  · exact reduced27
  · exact reduced28
  · exact reduced29
  · exact reduced30
  · exact reduced31
  · exact reduced32
  · exact reduced33
  · exact reduced34
  · exact reduced35

end QED.FourLoop.QuenchedLoop.Num
