/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Run
public import QED.FourLoop.SetOneD.Num.LabelLink
public import QED.FourLoop.SetOneD.Num.Rel.Slope

/-!
# From packed labels to the labels of the statement

The kernel checks of `QED.DimReg.GaussCert` work with sectors as lists of integers (`Sec`), with the
doubled scalar products `2 p i · p j` as numerators, and with packed labels. The statement uses
`Sector` and `Label`. `toSec` translates a sector, `unpack` translates a label, and
`Reads.value_eq` compares the values: the packed label has `2 ^ n` times the value of the label with
`n` numerators. `expands_of_check` turns a certificate that passes the check into a relation of the
statement, for values at the momentum `s` (`rest = false`) or at rest (`rest = true`).
-/

@[expose] public section

open Matrix Set QED.DimReg QED.DimReg.GaussCert QED.DimReg.DilVal
open QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num.Rel

/-! ### Sectors -/

/-- `c` times the unit vector of number `p`, with `n` entries. -/
def unitV (n p : ℕ) (c : ℤ) : List ℤ := (List.range n).map fun i => if i = p then c else 0

/-- The variables of a sector: the lines, and the doubled scalar products. -/
def toSec (S : Sector) : Sec where
  N := S.lines.length
  M := S.dots.length
  vars := (S.lines.map fun l => ⟨l.1, 0, l.2, l.2⟩) ++
    S.dots.map fun p => ⟨0, 0, unitV (S.loops + 1) p.1 2, unitV (S.loops + 1) p.2 1⟩

theorem getD_unitV {n p i : ℕ} {c : ℤ} (hi : i < n) :
    (unitV n p c).getD i 0 = if i = p then c else 0 := by
  simp [unitV, hi]

theorem toSec_line (S : Sector) (k : Fin S.lines.length) :
    (toSec S).var k = ⟨(S.lines.getD k (0, [])).1, 0, (S.lines.getD k (0, [])).2,
      (S.lines.getD k (0, [])).2⟩ := by
  simp [Sec.var, toSec, List.getElem?_append_left]

theorem toSec_dot (S : Sector) (k : Fin S.dots.length) :
    (toSec S).var (S.lines.length + k) = ⟨0, 0, unitV (S.loops + 1) (S.dots.getD k (0, 0)).1 2,
      unitV (S.loops + 1) (S.dots.getD k (0, 0)).2 1⟩ := by
  simp [Sec.var, toSec]

/-- The factor of a variable: `1` for a line and `1 / 2` for a numerator. -/
noncomputable def half (N b : ℕ) : ℝ := if b < N then 1 else 1 / 2

/-- The form of a sector with the doubled scalar products. -/
noncomputable def secForm (S : Sector) (t : ℝ) :
    GaussForm S.loops (S.lines.length + S.dots.length) := (toSec S).form S.loops t

theorem dot_aux (a b c e : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable e] :
    ((if a ∧ b then (1 : ℝ) else 0) + if e ∧ c then 1 else 0) / 2 =
      1 / 2 * ((((if a then 2 else 0) * (if b then 1 else 0) +
        (if e then 1 else 0) * (if c then 2 else 0) : ℤ) : ℝ) / 2) := by
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases e <;> simp_all
  norm_num

/-- **The scalar products and their doubles.** -/
theorem change_toSec (S : Sector) (t : ℝ) :
    GaussForm.Change (toForm S) (secForm S t) (lineEmb S) (lineEmb S) 1
      (fun b c => if c = b then half S.lines.length b else 0) (fun _ => 0) fun _ => 0 := by
  refine ⟨fun j => one_apply_ne (Fin.castSucc_lt_last j).ne', by simp, ?_, fun b => ?_,
    fun b => ?_, fun i b => ?_, fun _ => rfl, fun _ => rfl⟩
  · have : loopBlock (1 : Matrix (Fin (S.loops + 1)) (Fin (S.loops + 1)) ℝ) = 1 := by
      ext i j
      simp [loopBlock, one_apply]
    rw [this, det_one, abs_one]
  · rw [transpose_one, Matrix.one_mul, Matrix.mul_one, zero_smul, add_zero]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ext i j
    have h3 : (secForm S t).B b i j = (((toSec S).var b).mat i j : ℝ) / 2 := rfl
    rw [Matrix.smul_apply, h3, smul_eq_mul]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) b
    · rw [Fin.val_castAdd, toSec_line, half, ite_eq_left k.2]
      simp only [toForm, Fin.addCases_left, of_apply, Var.mat]
      push_cast
      ring
    · rw [Fin.val_natAdd, toSec_dot, half, ite_eq_right (by omega)]
      simp only [toForm, Fin.addCases_right, of_apply, Var.mat, getD_unitV i.2, getD_unitV j.2]
      exact dot_aux _ _ _ _
  · rw [add_zero]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h3 : (secForm S t).m b = ((toSec S).var b).a + ((toSec S).var b).b * t := rfl
    rw [h3]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) b
    · rw [Fin.val_castAdd, toSec_line, half, ite_eq_left k.2]
      simp [toForm]
    · rw [Fin.val_natAdd, toSec_dot]
      simp [toForm]
  · have h1 : ((lineEmb S i : Fin _) : ℕ) < S.lines.length := i.2
    rw [half, ite_eq_left h1]

/-! ### Values -/

/-- The value of a product of powers of the operators. -/
theorem polyVal_monomial {L K N : ℕ} (E : GaussForm L K) (g : Fin N ↪ Fin K) (d s : ℝ)
    (n : Fin K → ℤ) (α : Fin K →₀ ℕ) (r : ℝ) :
    E.polyVal g d s n (MvPolynomial.monomial α r) = r * E.val g d s fun b => n b - α b := by
  classical
  by_cases hr : r = 0
  · simp [hr, GaussForm.polyVal]
  · rw [GaussForm.polyVal, MvPolynomial.support_monomial, ite_eq_right hr, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-- The number of numerators of a label. -/
def deg (l : Label) : ℕ := ∑ k : Fin l.sector.dots.length, l.num.getD k 0

theorem mem_range_lineEmb {S : Sector} {b : Fin (S.lines.length + S.dots.length)} :
    b ∈ range (lineEmb S) ↔ (b : ℕ) < S.lines.length :=
  ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun h => ⟨⟨b, h⟩, rfl⟩⟩

theorem pow_line (l : Label) (i : Fin l.sector.lines.length) :
    l.pow (lineEmb l.sector i) = l.den.getD i 0 := by
  simp [Label.pow, lineEmb]

theorem pow_line' (l : Label) (i : Fin l.sector.lines.length) :
    l.pow (Fin.castAdd _ i) = l.den.getD i 0 := pow_line l i

theorem pow_dot (l : Label) (i : Fin l.sector.dots.length) :
    l.pow (Fin.natAdd _ i) = -(l.num.getD i 0 : ℤ) := by
  simp [Label.pow]

theorem ord_line (l : Label) (i : Fin l.sector.lines.length) : l.ord (Fin.castAdd _ i) = 0 := by
  simp [Label.ord]

theorem ord_dot (l : Label) (i : Fin l.sector.dots.length) :
    l.ord (Fin.natAdd _ i) = l.num.getD i 0 := by
  simp [Label.ord]

/-- **The value of a label** with the doubled scalar products. -/
theorem val_eq_form {l : Label} (hd : ∀ i < l.sector.lines.length, 1 ≤ l.den.getD i 0)
    (hn : l.num.length = l.sector.dots.length) {d t s : ℝ} (hd0 : 0 < d)
    (hl : (secForm l.sector t).Lines (lineEmb l.sector) s)
    (hv : (secForm l.sector t).Valued (lineEmb l.sector) d s) :
    (secForm l.sector t).val (lineEmb l.sector) d s l.pow =
      ((2 ^ deg l * l.val d s : ℝ) : ℂ) := by
  classical
  have hC := change_toSec l.sector t
  let n' : Fin (l.sector.lines.length + l.sector.dots.length) → ℤ :=
    Fin.addCases (fun k => (l.den.getD k 0 : ℤ)) fun _ => 0
  let α : Fin (l.sector.lines.length + l.sector.dots.length) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm l.ord
  have hα (b) : α b = l.ord b := rfl
  have h1 := hC.val_eq hd0 hl hv (Label.off_pow l) (n' := n')
    (fun i => (Fin.addCases_left (motive := fun _ => ℤ) i).trans
      (pow_line l i).symm) fun b hb => by
      rw [mem_range_lineEmb, not_lt] at hb
      obtain ⟨k, rfl⟩ : ∃ k, b = Fin.natAdd l.sector.lines.length k :=
        ⟨⟨b - l.sector.lines.length, by omega⟩, Fin.ext (Nat.add_sub_cancel' hb).symm⟩
      simp [n']
  have h2 : (∏ b with b ∉ range (lineEmb l.sector), GaussForm.changeForm
      (fun b c => if c = b then half l.sector.lines.length b else 0)
      (fun _ => s * 0 + 0) b ^ (-l.pow b).toNat) =
        MvPolynomial.monomial α ((1 / 2 : ℝ) ^ deg l) := by
    have h4 (b) (hb : b ∈ Finset.univ.filter fun b => b ∉ range (lineEmb l.sector)) :
        GaussForm.changeForm (fun b c => if c = b then half l.sector.lines.length b else 0)
          (fun _ => s * 0 + 0) b ^ (-l.pow b).toNat =
            MvPolynomial.C ((1 / 2 : ℝ) ^ l.ord b) * MvPolynomial.X b ^ l.ord b := by
      have hb' := (Finset.mem_filter.1 hb).2
      rw [mem_range_lineEmb, not_lt] at hb'
      obtain ⟨k, rfl⟩ : ∃ k, b = Fin.natAdd l.sector.lines.length k :=
        ⟨⟨b - l.sector.lines.length, by omega⟩, Fin.ext (Nat.add_sub_cancel' hb').symm⟩
      have h5 : (-l.pow (Fin.natAdd l.sector.lines.length k)).toNat =
          l.ord (Fin.natAdd l.sector.lines.length k) := by
        rw [pow_dot, ord_dot]
        simp
      rw [h5, GaussForm.changeForm]
      simp only [mul_zero, add_zero, map_zero, apply_ite MvPolynomial.C, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [half, ite_eq_right (by simp), mul_pow, ← map_pow]
    rw [Finset.prod_congr rfl h4, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
      MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    have h6 (b) (hb : b ∈ Finset.univ)
        (hb' : b ∉ Finset.univ.filter fun b => b ∉ range (lineEmb l.sector)) : l.ord b = 0 := by
      have h7 : (b : ℕ) < l.sector.lines.length := by
        by_contra h8
        exact hb' (Finset.mem_filter.2 ⟨hb, fun h => h8 (mem_range_lineEmb.1 h)⟩)
      obtain ⟨k, rfl⟩ : ∃ k, b = Fin.castAdd l.sector.dots.length k := ⟨⟨b, h7⟩, rfl⟩
      exact ord_line l k
    congr 1
    · congr 2
      rw [Finset.sum_subset (Finset.subset_univ _) h6, Fin.sum_univ_add]
      simp only [ord_line, ord_dot, Finset.sum_const_zero, zero_add]
      rfl
    · exact Finset.prod_subset (Finset.subset_univ _) fun b hb hb' => by
        rw [h6 b hb hb', pow_zero]
  rw [h2, polyVal_monomial] at h1
  have h4 : (fun b => n' b - α b) = l.pow := by
    funext b
    rw [hα]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) b
    · rw [ord_line, pow_line']
      simp [n']
    · rw [ord_dot, pow_dot]
      simp [n']
  rw [h4] at h1
  rw [Complex.ofReal_mul, Label.val_cast l hd hn (hC.valued hd0 hl hv), h1, ← mul_assoc]
  push_cast
  rw [← mul_pow]
  norm_num

/-! ### Labels -/

theorem getD_range {n i : ℕ} {f : ℕ → ℕ} (h : i < n) : ((List.range n).map f).getD i 0 = f i := by
  simp [h]

/-- The label of the statement for a packed label, with the sectors `Ss`. -/
def unpack (Ss : List Sector) (κ : ℕ) : Label where
  sector := Ss.getD (κ / 16 ^ 9) ⟨0, [], []⟩
  den := (List.range (Ss.getD (κ / 16 ^ 9) ⟨0, [], []⟩).lines.length).map fun i => dgt κ i - 6
  num := (List.range (Ss.getD (κ / 16 ^ 9) ⟨0, [], []⟩).dots.length).map fun j =>
    6 - dgt κ ((Ss.getD (κ / 16 ^ 9) ⟨0, [], []⟩).lines.length + j)

/-- The packed label belongs to a sector, its lines have positive powers, and its numerators have
powers that are at most `0`. -/
def Proper (Ss : List Sector) (κ : ℕ) : Prop :=
  κ / 16 ^ 9 < Ss.length ∧
    (∀ i < (Ss.getD (κ / 16 ^ 9) ⟨0, [], []⟩).lines.length, 7 ≤ dgt κ i) ∧
    ∀ j < (Ss.getD (κ / 16 ^ 9) ⟨0, [], []⟩).dots.length,
      dgt κ ((Ss.getD (κ / 16 ^ 9) ⟨0, [], []⟩).lines.length + j) ≤ 6

instance (Ss : List Sector) (κ : ℕ) : Decidable (Proper Ss κ) := by
  unfold Proper; infer_instance

/-- The sectors `Ss` are the sectors of the problem. -/
def Same (P : Prob) (Ss : List Sector) : Prop :=
  P.secs = Ss.map toSec ∧ ∀ S ∈ Ss, S.loops = P.L

theorem Same.sec {P : Prob} {Ss : List Sector} (h : Same P Ss) {k : ℕ} (hk : k < Ss.length) :
    P.sec k = toSec (Ss.getD k ⟨0, [], []⟩) ∧ (Ss.getD k ⟨0, [], []⟩).loops = P.L := by
  constructor
  · simp [Prob.sec, h.1, hk]
  · have h1 : Ss.getD k ⟨0, [], []⟩ ∈ Ss := by simp [hk]
    exact h.2 _ h1

/-- **The value of a packed label.** -/
theorem value_eq {P : Prob} {Ss : List Sector} (h : Same P Ss) {κ : ℕ} (hκ : Proper Ss κ)
    {d t : ℝ} (hd : 0 < d) (hF : P.Fine d t (κ / 16 ^ 9)) :
    P.value d t κ = ((2 ^ deg (unpack Ss κ) * (unpack Ss κ).val d (P.sq t) : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := hκ
  obtain ⟨h4, h5⟩ := h.sec h1
  have hs : (unpack Ss κ).sector = Ss.getD (κ / 16 ^ 9) ⟨0, [], []⟩ := rfl
  rw [Prob.value, Prob.val]
  rw [Prob.Fine] at hF
  generalize P.L = L at *
  subst h5
  generalize P.sec (κ / 16 ^ 9) = Q at *
  subst h4
  rw [← val_eq_form (l := unpack Ss κ) (t := t) ?_ ?_ hd hF.1 hF.2]
  · congr 1
    funext b
    refine Fin.addCases (fun k => ?_) (fun k => ?_) b
    · have h6 := h2 k k.2
      refine Eq.trans ?_ (pow_line' (unpack Ss κ) k).symm
      have h7 : (unpack Ss κ).den.getD k 0 = dgt κ k - 6 := getD_range k.2
      rw [h7, idx, Fin.val_castAdd]
      omega
    · have h6 := h3 k k.2
      refine Eq.trans ?_ (pow_dot (unpack Ss κ) k).symm
      have h7 : (unpack Ss κ).num.getD k 0 = 6 - dgt κ ((unpack Ss κ).sector.lines.length + k) :=
        getD_range k.2
      have h8 : dgt κ ((unpack Ss κ).sector.lines.length + k) ≤ 6 := h6
      have h9 : idx _ κ (Fin.natAdd (toSec (unpack Ss κ).sector).N k) =
        (dgt κ ((unpack Ss κ).sector.lines.length + k) : ℤ) - 6 := rfl
      refine h9.trans ?_
      rw [h7]
      omega
  · intro i hi
    have h6 := h2 i hi
    have h7 : (unpack Ss κ).den.getD i 0 = dgt κ i - 6 := getD_range hi
    omega
  · simp [unpack]

/-! ### Relations -/

/-- The combination of the statement for a combination of packed labels. -/
noncomputable def combOf (Ss : List Sector) (rest : Bool) (E : List (ℕ × List (ℕ × ℕ × ℤ))) :
    Comb :=
  E.map fun p => (fun d s => evL p.2 d s * 2 ^ deg (unpack Ss p.1), ⟨unpack Ss p.1, rest⟩)

theorem evL_cast (l : List (ℕ × ℕ × ℤ)) (x y : ℝ) :
    evL l (x : ℂ) (y : ℂ) = ((evL l x y : ℝ) : ℂ) := by
  induction l with
  | nil => simp
  | cons t l ih => rw [evL_cons, evL_cons, ih]; push_cast; ring

/-- **A certificate that passes the check is a relation.** -/
theorem expands_of_check {P : Prob} {Ss : List Sector} (h : Same P Ss) {rest : Bool}
    (hs : ∀ s, 0 < s → P.sq s = if rest then 0 else s)
    (hP : ∀ d ∈ Dims, ∀ s, 0 < s → P.Good d s) {W D : ℕ} {T : T}
    {E : List (ℕ × List (ℕ × ℕ × ℤ))} {l : List (Stp P)} (hE : ∀ p ∈ E, Proper Ss p.1)
    (hc : check W D T E l = true) : Expands (fun _ _ => 0) (combOf Ss rest E) := by
  intro d hd s hs0
  have hG := hP d hd s hs0
  have h1 := check_sound hG hc
  have hlen : P.secs.length = Ss.length := by rw [h.1, List.length_map]
  have h2 : (E.map fun p => evL p.2 (d : ℂ) (s : ℂ) * P.value d s p.1).sum =
      (((E.map fun p => evL p.2 d s * 2 ^ deg (unpack Ss p.1) *
        (unpack Ss p.1).val d (if rest then 0 else s)).sum : ℝ) : ℂ) := by
    clear h1 hc
    induction E with
    | nil => simp
    | cons p E ih =>
      have h3 := hE p List.mem_cons_self
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        ih fun p hp => hE p (List.mem_cons_of_mem _ hp),
        value_eq h h3 hG.pos (hG.fine _ (hlen ▸ h3.1)), hs s hs0, evL_cast]
      push_cast
      ring
  rw [h2, Complex.ofReal_eq_zero] at h1
  have h3 : (combOf Ss rest E).val d s = (E.map fun p => evL p.2 d s *
      2 ^ deg (unpack Ss p.1) * (unpack Ss p.1).val d (if rest then 0 else s)).sum /
        loopGamma d ^ P.L := by
    rw [Comb.val, combOf, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have h4 : (unpack Ss p.1).sector.loops = P.L := (h.sec (hE p hp).1).2
    simp only [Function.comp_apply, Point.val]
    rw [h4]
    ring
  rw [h3, h1, zero_div]

end QED.FourLoop.QuenchedLoop.Num.Rel
