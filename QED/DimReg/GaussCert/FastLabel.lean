/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.FastRegion
public import QED.DimReg.GaussCert.NumLabel
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A faster check of the bounds of packed labels

The certificates use the regions of `FastRegion`, with one table of bases for the whole label.

* `FastLab`: a certificate for a label with any number of numerators;
* `plainF`, `oneOkF`, `twoOkF`: **the checks** for no, one and two numerators; `oneDecF` allows a
  fraction as the power of `1 / t`;
* `FastLab.good`: a label without numerators that passes the check has the facts `LabCert.Good`;
* `Prob.Shell.serLe_packVal_plainF`, `Prob.Shell.serLe_packVal_oneF`,
  `Prob.Shell.serLe_packVal_twoF`: **the bounds** for no, one and two numerators;
* `Prob.Shell.serLe_packVal_oneDecF`: **the bound** `B t ^ (-pw / pd)` for one numerator.

Only the terms of the coefficient without `d - 4` are integrated, because the terms of the other
coefficients are among them.
-/

@[expose] public section

open Matrix Finset MeasureTheory QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone
open QED.DimReg.F3cJet QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)
open scoped ENNReal

namespace QED.DimReg.GaussCert

/-! ### The sum over the terms of a region -/

/-- A region with several lists of weights. -/
structure FastReg (A : Type) where
  /-- The region. -/
  f : RegF
  /-- The weights. -/
  ws : List WtF
  /-- The choice of the bounds. -/
  o : A
  /-- For each term the number of its weights. -/
  ix : List ℕ

/-- One is added to an entry. -/
def incA : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: l, 0 => (a + 1) :: l
  | a :: l, i + 1 => a :: incA l i

/-- One is taken from an entry. -/
def decA : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: l, 0 => (a - 1) :: l
  | a :: l, i + 1 => a :: decA l i

/-- Twice the powers of the lines after the multiplication by a term. -/
def termPowers (h : List ℕ) (t : NumTerm) : List ℕ := t.dn.foldl decA (t.up.foldl incA h)

/-- The check that the lines of a term exist and that the powers do not become negative. -/
def termF (m : ℕ) (h : List ℕ) (t : NumTerm) : Bool :=
  t.up.all (Nat.blt · m) && t.dn.all fun i => Nat.blt i m && Nat.ble (cntL i t.dn) (h.getD i 0)

/-- An entry of a list of weights. -/
def nthW : List WtF → ℕ → Option WtF
  | [], _ => none
  | w :: _, 0 => some w
  | _ :: l, i + 1 => nthW l i

/-- **The number for a list of terms** over one region. -/
def numF (f : RegF) (ws : List WtF) (m : ℕ) (h : List ℕ) (Dn Dn' Dd pw pd : ℕ) :
    List NumTerm → List ℕ → Option ℕ
  | [], _ => some 0
  | t :: l, ix => bif termF m h t then
      (nthW ws (ix.headD 0)).bind fun w =>
        (valF f w (termPowers h t) (Dn + t.J * Dd) (Dn' + t.J * Dd) Dd pw pd).bind fun v =>
          (numF f ws m h Dn Dn' Dd pw pd l ix.tail).map (t.c * v + ·) else none

/-- **The check of the regions**, which does not depend on the powers. -/
def geoF {A : Type} (L m : ℕ) (V : List (List ℤ)) (bk : List ℕ) (tb : List (ℕ × ℕ))
    (rs : List (FastReg A)) : Bool :=
  Nat.beq bk.length m && ((List.range m).all (fun i => !(Nat.beq (bk.getD i 0) 2)) &&
    (extOk L m V bk && (coverOk bk (rs.map (·.f.reg₀)) && (Nat.blt 0 tb.length &&
      (tabFast L m V tb && rs.all fun r => r.f.ok L m V bk &&
        r.ws.all (·.ok L m tb r.f.up))))))

/-- The sum of the numbers of the regions. -/
def allF {A : Type} (m : ℕ) (rs : List (FastReg A)) (T : A → List NumTerm) (h : List ℕ)
    (Dn Dn' Dd pw pd : ℕ) : Option ℕ :=
  sumUp (rs.map fun r => numF r.f r.ws m h Dn Dn' Dd pw pd (merT m (T r.o)) r.ix)

theorem length_incA : ∀ (l : List ℕ) (i : ℕ), (incA l i).length = l.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by simp [incA, length_incA l i]

theorem length_foldl_incA (u l : List ℕ) : (u.foldl incA l).length = l.length := by
  induction u generalizing l with
  | nil => rfl
  | cons j u ih => rw [List.foldl_cons, ih, length_incA]

theorem getD_incA : ∀ (l : List ℕ) (i j : ℕ), i < l.length →
    (incA l i).getD j 0 = l.getD j 0 + bif Nat.beq i j then 1 else 0
  | a :: l, 0, 0, _ => by simp [incA]
  | a :: l, 0, j + 1, _ => by simp [incA, beq_eq_false (Nat.succ_ne_zero j).symm]
  | a :: l, i + 1, 0, _ => by simp [incA, beq_eq_false (Nat.succ_ne_zero i)]
  | a :: l, i + 1, j + 1, h => by
    rw [incA, List.getD_cons_succ, getD_incA l i j (by simpa using h), List.getD_cons_succ]
    rfl

theorem getD_decA : ∀ (l : List ℕ) (i j : ℕ),
    (decA l i).getD j 0 = l.getD j 0 - bif Nat.beq i j then 1 else 0
  | [], i, j => by simp [decA]
  | a :: l, 0, 0 => by simp [decA]
  | a :: l, 0, j + 1 => by simp [decA, beq_eq_false (Nat.succ_ne_zero j).symm]
  | a :: l, i + 1, 0 => by simp [decA, beq_eq_false (Nat.succ_ne_zero i)]
  | a :: l, i + 1, j + 1 => by
    rw [decA, List.getD_cons_succ, getD_decA l i j, List.getD_cons_succ]
    rfl

theorem getD_foldl_incA (j : ℕ) : ∀ (u l : List ℕ), (∀ i ∈ u, i < l.length) →
    (u.foldl incA l).getD j 0 = l.getD j 0 + cntL j u
  | [], _, _ => rfl
  | i :: u, l, h => by
    rw [List.foldl_cons, getD_foldl_incA j u _ fun i hi => by
      rw [length_incA]; exact h i (List.mem_cons_of_mem _ hi),
      getD_incA l i j (h i List.mem_cons_self), cntL, add_assoc]

theorem getD_foldl_decA (j : ℕ) : ∀ u l : List ℕ,
    (u.foldl decA l).getD j 0 = l.getD j 0 - cntL j u
  | [], _ => rfl
  | i :: u, l => by rw [List.foldl_cons, getD_foldl_decA j u, getD_decA, cntL, Nat.sub_sub]

theorem termPowers_eq {m : ℕ} {h : List ℕ} (hm : h.length = m) {t : NumTerm}
    (ht : termF m h t = true) (i : ℕ) :
    (termPowers h t).getD i 0 = powT (fun i => h.getD i 0) t i := by
  simp only [termF, Bool.and_eq_true, List.all_eq_true] at ht
  rw [termPowers, getD_foldl_decA, getD_foldl_incA _ _ _ fun i hi => by
    rw [hm]; exact Nat.le_of_ble_eq_true (ht.1 i hi)]
  rfl

theorem cntL_eq_zero {i : ℕ} : ∀ {l : List ℕ}, i ∉ l → cntL i l = 0
  | [], _ => rfl
  | j :: l, h => by
    rw [cntL, beq_eq_false (fun h1 : j = i => h (List.mem_cons.2 (.inl h1.symm))),
      cntL_eq_zero fun h1 => h (List.mem_cons_of_mem _ h1)]
    rfl

theorem termOk_of_termF {m : ℕ} {h : List ℕ} {t : NumTerm} (ht : termF m h t = true) :
    termOk m (fun i => h.getD i 0) t = true := by
  simp only [termF, Bool.and_eq_true, List.all_eq_true] at ht
  simp only [termOk, Bool.and_eq_true, List.all_eq_true]
  refine ⟨ht.1, fun i hi => (ht.2 i hi).1, fun i _ => Nat.ble_eq_true_of_le ?_⟩
  by_cases h1 : i ∈ t.dn
  · exact (Nat.le_of_ble_eq_true (ht.2 i h1).2).trans (Nat.le_add_right _ _)
  · rw [cntL_eq_zero h1]
    exact Nat.zero_le _

theorem mem_of_nthW : ∀ {l : List WtF} {i : ℕ} {w : WtF}, nthW l i = some w → w ∈ l
  | w :: _, 0, _, h => by simp [nthW] at h; simp [h]
  | _ :: l, i + 1, _, h => List.mem_cons_of_mem _ (mem_of_nthW (l := l) h)

variable {L m : ℕ} {V : List (List ℤ)} {bk : List ℕ} {tb : List (ℕ × ℕ)} {hl : List ℕ}
  {Dn Dn' Dd pw pd D : ℕ}

/-- **The bound of the integral of a list of terms** over one region. -/
theorem lintegral_lval_numF_le {f : RegF} {ws : List WtF} (htb : tabOk L m V tb = true)
    (hf : f.ok L m V bk = true) (hws : ∀ w ∈ ws, w.ok L m tb f.up = true)
    (hpos : ∀ x : Fin m → ℝ, (∀ i, 0 < x i) → 0 < (loopBlock (lineQ L m V x)).det)
    (hext : extOk L m V bk = true) (hhl : hl.length = m) (hpd : 0 < pd) (hDd : 0 < Dd)
    (hD : Dn ≤ D) (hD' : D ≤ Dn') {T : ℝ} (hT : 1 ≤ T) :
    ∀ {l : List NumTerm} {ix : List ℕ} {v : ℕ}, numF f ws m hl Dn Dn' Dd pw pd l ix = some v →
      ∫⁻ x, (f.reg₀.region m).indicator (fun x => ENNReal.ofReal
        (lval (extY m x) (loopBlock (lineQ L m V x)).det l *
          dens L m V bk (fun i => hl.getD i 0) 1 ((D : ℝ) / Dd) T x)) x ≤
            ENNReal.ofReal (T ^ (-((pw : ℝ) / pd))) * ENNReal.ofReal (ofUnit v)
  | [], _, v, _ => by
    simp [lval]
  | t :: l, ix, v, hv => by
    rw [numF] at hv
    cases ht : termF m hl t
    · simp [ht] at hv
    simp only [ht, Bool.cond_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨w, hw, v₁, h1, v₂, h2, rfl⟩ := hv
    set h : ℕ → ℕ := fun i => hl.getD i 0
    have h3 := region_le_valF htb hf (hws w (mem_of_nthW hw)) hext hpd hDd
      (Nat.add_le_add_right hD _) (Nat.add_le_add_right hD' _) h1 hT
    have h4 := lintegral_lval_numF_le htb hf hws hpos hext hhl hpd hDd hD hD' hT h2
    have h5 : (((D + t.J * Dd : ℕ) : ℝ)) / Dd = (D : ℝ) / Dd + t.J := by
      have hD0 : (Dd : ℝ) ≠ 0 := by exact_mod_cast hDd.ne'
      push_cast
      field_simp
    rw [h5, show (fun i => (termPowers hl t).getD i 0) = powT h t from
      funext (termPowers_eq hhl ht)] at h3
    let F (h : ℕ → ℕ) (D : ℝ) (x : Fin m → ℝ) : ℝ≥0∞ :=
      (f.reg₀.region m).indicator (fun x => ENNReal.ofReal (dens L m V bk h 1 D T x)) x
    have hm : Measurable (F (powT h t) ((D : ℝ) / Dd + t.J)) :=
      (measurable_dens _ _ _ _).ennreal_ofReal.indicator (f.reg₀.measurableSet_region m)
    have h6 (x : Fin m → ℝ) : (f.reg₀.region m).indicator (fun x => ENNReal.ofReal
        (lval (extY m x) (loopBlock (lineQ L m V x)).det (t :: l) *
          dens L m V bk h 1 ((D : ℝ) / Dd) T x)) x =
        ENNReal.ofReal t.c * F (powT h t) ((D : ℝ) / Dd + t.J) x +
          (f.reg₀.region m).indicator (fun x => ENNReal.ofReal
            (lval (extY m x) (loopBlock (lineQ L m V x)).det l *
              dens L m V bk h 1 ((D : ℝ) / Dd) T x)) x := by
      by_cases hx : x ∈ f.reg₀.region m
      · have hx0 (i : Fin m) : 0 < x i := (hx i).1
        have hU := hpos x hx0
        have h7 : lval (extY m x) (loopBlock (lineQ L m V x)).det (t :: l) =
            t.val (extY m x) (loopBlock (lineQ L m V x)).det +
              lval (extY m x) (loopBlock (lineQ L m V x)).det l := by simp [lval]
        simp only [F, Set.indicator_of_mem hx]
        rw [h7, add_mul, val_mul_dens (termOk_of_termF ht) hx0 hU, ENNReal.ofReal_add,
          ENNReal.ofReal_mul]
        · exact Nat.cast_nonneg _
        · exact mul_nonneg (Nat.cast_nonneg _) (dens_nonneg hx0 hU _ _ _ _)
        · exact mul_nonneg (lval_nonneg hU.le _) (dens_nonneg hx0 hU _ _ _ _)
      · simp [F, Set.indicator_of_notMem hx]
    rw [lintegral_congr h6, lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm]
    have h8 : ofUnit (t.c * v₁ + v₂) = t.c * ofUnit v₁ + ofUnit v₂ := by
      rw [ofUnit_add, ofUnit, ofUnit, ofUnit]
      push_cast
      ring
    rw [h8, ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (ofUnit_nonneg _))
      (ofUnit_nonneg _), mul_add, ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_left_comm]
    exact add_le_add (mul_le_mul_right h3 _) h4

variable {A : Type} {rs : List (FastReg A)} {T : A → List NumTerm}

theorem exists_base_of_geoF (hg : geoF L m V bk tb rs = true) :
    ∃ b : Fin L → Fin m, 1 ≤ (of fun k => loopVec (lineVec L m V (b k))).det ^ 2 := by
  simp only [geoF, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hg
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hg
  obtain ⟨c, hc, -⟩ := exists_region (Nat.eq_of_beq_eq_true h1)
    (fun i hi => Nat.ne_of_beq_eq_false (h2 i hi)) h4 (x := fun _ : Fin m => 1) fun _ => one_pos
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
  have hm : 0 < m := by
    have h8 := (h7 r hr).1
    simp only [RegF.ok, Bool.and_eq_true] at h8
    exact Nat.zero_lt_of_lt (Nat.le_of_ble_eq_true h8.1)
  replace h6 := tabOk_of_tabFast h6
  simp only [tabOk, Bool.and_eq_true, List.all_eq_true] at h6
  obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos (Nat.le_of_ble_eq_true h5)
  exact ⟨_, (RegCert.isBase_of_basOk hm (h6.2 t ht).1).1⟩

/-- **The bound for the integral over all parameters**, for all dimensions between the two
numbers. -/
theorem lintegral_allF_le (hg : geoF L m V bk tb rs = true) (hhl : hl.length = m) (hpd : 0 < pd)
    (hDd : 0 < Dd) (hD : Dn ≤ D) (hD' : D ≤ Dn') {v : ℕ}
    (hv : allF m rs T hl Dn Dn' Dd pw pd = some v)
    {G : (Fin m → ℝ) → ℝ} (hG : ∀ r ∈ rs, ∀ x : Fin m → ℝ, (∀ i, 0 < x i) →
      |G x| ≤ lval (extY m x) (loopBlock (lineQ L m V x)).det (T r.o)) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ x in orth (Fin m), ENNReal.ofReal (|G x| *
      dens L m V bk (fun i => hl.getD i 0) 1 ((D : ℝ) / Dd) t x) ≤
        ENNReal.ofReal (ofUnit v * t ^ (-((pw : ℝ) / pd))) := by
  have hpos (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) : 0 < (loopBlock (lineQ L m V x)).det :=
    det_pos_of_base (exists_base_of_geoF hg) hx
  simp only [geoF, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hg
  obtain ⟨h1, h2, h3, h4, h5, h6', h7⟩ := hg
  have h6 : ∀ x ∈ orth (Fin m), ∃ r ∈ rs, x ∈ r.f.reg₀.region m := fun x hx => by
    obtain ⟨c, hc, h7⟩ := exists_region (Nat.eq_of_beq_eq_true h1)
      (fun i hi => Nat.ne_of_beq_eq_false (h2 i hi)) h4 (mem_orth.1 hx)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    exact ⟨r, hr, h7⟩
  set h : ℕ → ℕ := fun i => hl.getD i 0
  set F : (Fin m → ℝ) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (|G x| * dens L m V bk h 1 ((D : ℝ) / Dd) t x)
  refine (lintegral_mono_set h6).trans ?_
  have ht0 : (0 : ℝ) ≤ t ^ (-((pw : ℝ) / pd)) := Real.rpow_nonneg (by linarith) _
  rw [mul_comm, ENNReal.ofReal_mul ht0]
  have key (l : List (FastReg A)) (hl' : ∀ r ∈ l, r ∈ rs) (w : ℕ)
      (hw : allF m l T hl Dn Dn' Dd pw pd = some w) :
      ∫⁻ x in {x | ∃ r ∈ l, x ∈ r.f.reg₀.region m}, F x ≤
        ENNReal.ofReal (t ^ (-((pw : ℝ) / pd))) * ENNReal.ofReal (ofUnit w) := by
    induction l generalizing w with
    | nil => simp
    | cons r l ih =>
      have h9 : {x | ∃ r' ∈ r :: l, x ∈ r'.f.reg₀.region m} =
          r.f.reg₀.region m ∪ {x | ∃ r' ∈ l, x ∈ r'.f.reg₀.region m} := by
        ext x
        simp
      simp only [allF, List.map_cons, sumUp, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hw
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hw
      rw [h9, ofUnit_add, ENNReal.ofReal_add (ofUnit_nonneg _) (ofUnit_nonneg _), mul_add]
      refine (lintegral_union_le _ _ _).trans (add_le_add ?_
        (ih (fun r' hr' => hl' r' (List.mem_cons_of_mem _ hr')) w₂ hw₂))
      have hrs := hl' r List.mem_cons_self
      rw [← lintegral_indicator (r.f.reg₀.measurableSet_region m)]
      refine (lintegral_mono fun x => ?_).trans (lintegral_lval_numF_le (tabOk_of_tabFast h6')
        (h7 r hrs).1 (h7 r hrs).2 hpos h3 hhl hpd hDd hD hD' ht hw₁)
      refine Set.indicator_le_indicator' fun hx => ENNReal.ofReal_le_ofReal ?_
      have hx0 (i : Fin m) : 0 < x i := (hx i).1
      rw [lval_merT (extY_pos hx0)]
      exact mul_le_mul_of_nonneg_right (hG r hrs x hx0) (dens_nonneg hx0 (hpos x hx0) _ _ _ _)
  exact key rs (fun _ => id) v hv

/-! ### Labels -/

/-- **A certificate for the bound** of a packed label. -/
structure FastLab (A : Type) where
  /-- The packed label. -/
  key : ℕ
  /-- The lines with positive powers. -/
  on : List ℕ
  /-- The variables of the numerators. -/
  bs : List ℕ
  /-- The power of `1 / t`. -/
  pw : ℕ
  /-- The bound. -/
  B : ℕ
  /-- The table of the bases. -/
  tb : List (ℕ × ℕ)
  /-- The regions. -/
  rs : List (FastReg A)

namespace FastLab

variable (P : Prob) (K k q Dd : ℕ) (e : FastLab A)

/-- The label in the other form. -/
def num : NumLab A := ⟨e.key, e.on, e.bs, e.pw, e.B, []⟩

/-- A label without numerators in the other form. -/
def lab : LabCert := ⟨e.key, e.on, e.pw, e.B, []⟩

/-- Twice the powers of the lines. -/
def hs : List ℕ := e.on.map fun i => 2 * (dgt e.key i - 6)

/-- The check of the regions. -/
def geo : Bool := geoF P.L e.on.length (e.num.V P k) (e.num.bk P k) e.tb e.rs

/-- The sum over the regions, for the power `pw / pd` of `1 / t`. -/
def sum (pd : ℕ) (T : A → List NumTerm) : Option ℕ :=
  allF e.on.length e.rs T e.hs (2 * Dd - q) (2 * Dd + q) Dd e.pw pd

/-- **The check of the certificate** for lists of terms `T`. The factor of the numerators is
divided by `den`, and `pw / pd` is the power of `1 / t`. -/
def ok (pd den : ℕ) (T : A → List NumTerm) : Bool :=
  e.num.lineOk P K k && (e.geo P k && match e.sum q Dd pd T with
    | some a => Nat.ble ((Dd ^ 2 + 2 * q * Dd + 4 * q ^ 2) * (2 * a))
        (Dd ^ 2 * (e.B * unit * (facProd e.lab * den)))
    | none => false)

end FastLab

/-- **The check of the certificate** of a label without numerators. -/
def plainF (P : Prob) (K k q Dd : ℕ) (e : FastLab Unit) : Bool :=
  e.lab.lineOk P K k && (e.geo P k && match e.sum q Dd 1 fun _ => [⟨1, [], [], 0⟩] with
    | some a => Nat.ble (2 * a) (e.B * unit * facProd e.lab)
    | none => false)

/-- **The check of the certificate** of a label with one numerator, for the power `pw / pd` of
`1 / t`. -/
def oneDecF (P : Prob) (K k q Dd pd : ℕ) (e : FastLab NumOne) : Bool :=
  let b := (P.sec k).var (e.bs.getD 0 0)
  let V := e.num.V P k
  Nat.beq e.bs.length 1 && (Nat.blt (e.bs.getD 0 0) K && (b.natOk &&
    (e.rs.all (fun r => r.o.ok P.L e.on.length V b.u b.v) &&
      e.ok P K k q Dd pd 2 (oneT P.L e.on.length V b 0))))

/-- **The check of the certificate** of a label with one numerator. -/
def oneOkF (P : Prob) (K k q Dd : ℕ) (e : FastLab NumOne) : Bool := oneDecF P K k q Dd 1 e

/-- **The check of the certificate** of a label with two numerators. -/
def twoOkF (P : Prob) (K k q Dd : ℕ) (e : FastLab NumTwo) : Bool :=
  let b := (P.sec k).var (e.bs.getD 0 0)
  let c := (P.sec k).var (e.bs.getD 1 0)
  let V := e.num.V P k
  Nat.beq e.bs.length 2 && (Nat.blt (e.bs.getD 0 0) K && (Nat.blt (e.bs.getD 1 0) K &&
    (b.natOk && (c.natOk &&
      (e.rs.all (fun r => r.o.ok P.L e.on.length V b.u b.v c.u c.v) &&
        e.ok P K k q Dd 1 4 (twoT P.L e.on.length V b c 0))))))

variable {P : Prob} {K k q : ℕ} {e : FastLab A}

theorem FastLab.length_hs : e.hs.length = e.on.length := by simp [hs]

theorem FastLab.getD_hs {i : ℕ} (hi : i < e.on.length) :
    e.hs.getD i 0 = 2 * (dgt e.key (e.on.getD i 0) - 6) := by
  rw [hs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp [hi]

theorem dens_congr {h h' : ℕ → ℕ} (hh : ∀ i < m, h i = h' i) (c₀ D t : ℝ) :
    dens L m V bk h c₀ D t = dens L m V bk h' c₀ D t := by
  funext x
  simp only [dens]
  congr 2
  exact prod_congr rfl fun i _ => by rw [hh i i.2]

/-- The bound for the integral of a function that is bounded by the lists of terms. -/
theorem FastLab.lintegral_le {T : A → List NumTerm} (hg : e.geo P k = true) (hpd : 0 < pd)
    (hDd : 0 < Dd) {v : ℕ} (hv : e.sum q Dd pd T = some v) (hD : 2 * Dd - q ≤ D)
    (hD' : D ≤ 2 * Dd + q) {G : (Fin e.on.length → ℝ) → ℝ}
    (hG : ∀ r ∈ e.rs, ∀ x : Fin e.on.length → ℝ,
      (∀ i, 0 < x i) → |G x| ≤ lval (extY e.on.length x)
        (loopBlock (lineQ P.L e.on.length (e.num.V P k) x)).det (T r.o)) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ x in orth (Fin e.on.length), ENNReal.ofReal (|G x| * dens P.L e.on.length (e.num.V P k)
      (e.num.bk P k) (fun i => 2 * (dgt e.key (e.on.getD i 0) - 6)) 1 ((D : ℝ) / Dd) t x) ≤
        ENNReal.ofReal (ofUnit v * t ^ (-((e.pw : ℝ) / pd))) := by
  rw [← dens_congr (fun i hi => FastLab.getD_hs hi)]
  exact lintegral_allF_le hg FastLab.length_hs hpd hDd hD hD' hv hG ht

/-- **The facts about a label without numerators** that passes the check. -/
theorem FastLab.good {e : FastLab Unit} (hDd : 0 < Dd) (h : plainF P K k q Dd e = true) :
    e.lab.Good P K k q Dd := by
  simp only [plainF, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, exists_base_of_geoF h2, ?_⟩
  split at h3
  · next a ha =>
    refine ⟨a, a, by rw [← two_mul]; exact Nat.le_of_ble_eq_true h3, fun t ht => ?_⟩
    have key {D : ℕ} (hD : 2 * Dd - q ≤ D) (hD' : D ≤ 2 * Dd + q) :
        ∫⁻ x in orth (Fin e.on.length), ENNReal.ofReal (e.lab.den P k ((D : ℝ) / Dd) t x) ≤
          ENNReal.ofReal (ofUnit a * t ^ (-(e.pw : ℝ))) := by
      have h4 := FastLab.lintegral_le h2 one_pos hDd ha hD hD' (G := fun _ => 1)
        (fun r _ x _ => by simp [lval, NumTerm.val]) ht
      simp only [abs_one, one_mul, Nat.cast_one, div_one] at h4
      simp only [LabCert.den, Nat.cast_one, div_one]
      exact h4
    exact ⟨key le_rfl (by omega), key (by omega) le_rfl⟩
  · simp at h3

/-- **The bound for one certificate without numerators.** -/
theorem Prob.Shell.serLe_packVal_plainF {c D : ℤ} (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1)
    (hK : (P.sec k).K = K) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd) {e : FastLab Unit}
    (he : plainF P K k q Dd e = true) {t : ℝ} (ht : 1 ≤ t) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-(e.pw : ℝ))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) :=
  hP.serLe_packVal_of_good (e := e.lab) hc hK hDd hq (FastLab.good hDd he) ht

/-- **The bound for one certificate** of a label with numerators. -/
theorem Prob.Shell.serLe_packVal_fast {c D : ℤ} (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1)
    {den : ℕ} (hK : (P.sec k).K = K) (hpd : 0 < pd) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd)
    (hden : 0 < den) {T : A → List NumTerm} (he : e.ok P K k q Dd pd den T = true)
    {G : ℕ → Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ → ℝ}
    (hGm : ∀ j < 3, Measurable fun x => G j (lineSum P.L e.on.length (e.num.V P k) x))
    (hG : ∀ j < 3, ∀ r ∈ e.rs, ∀ x : Fin e.on.length → ℝ, (∀ i, 0 < x i) →
      0 < (loopBlock (lineQ P.L e.on.length (e.num.V P k) x)).det →
      |G j (lineQ P.L e.on.length (e.num.V P k) x)| ≤ lval (extY e.on.length x)
        (loopBlock (lineQ P.L e.on.length (e.num.V P k) x)).det (T r.o)) {t : ℝ} (ht : 1 ≤ t)
    (hins : ∀ (d : ℝ) (y : Fin ((P.sec k).N + (P.sec k).M) → ℝ),
      y ∈ ((P.sec k).form P.L t).dom → insPow (fun b => cntL b e.bs)
        (fun y => (((P.sec k).form P.L t).gauss d (-1) y : ℂ)) y =
          (((G 0 (((P.sec k).form P.L t).Q y) + (d - 4) * (G 1 (((P.sec k).form P.L t).Q y) +
            (d - 4) * G 2 (((P.sec k).form P.L t).Q y))) / den *
              ((P.sec k).form P.L t).gauss d (-1) y : ℝ) : ℂ)) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-((e.pw : ℝ) / pd))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) := by
  simp only [FastLab.ok, Bool.and_eq_true] at he
  obtain ⟨h1, h2, h3⟩ := he
  have hb := exists_base_of_geoF h2
  split at h3
  · next a ha =>
    refine hP.serLe_packVal_core (e := e.num) (a := fun _ => a + a) hc hK hDd hden h1 hb ht
      (fun j hj => ?_) ?_ hins
    · have h4 {D : ℕ} (hD : 2 * Dd - q ≤ D) (hD' : D ≤ 2 * Dd + q) :=
        FastLab.lintegral_le h2 hpd hDd ha hD hD'
          (G := fun x => G j (lineQ P.L e.on.length (e.num.V P k) x))
          (fun r hr x hx => hG j hj r hr x hx (det_pos_of_base hb hx)) ht
      exact serLe_of_bounds hb hDd hq (hGm j hj) ht (h4 le_rfl (by omega)) (h4 (by omega) le_rfl)
    · refine (le_of_eq ?_).trans (Nat.le_of_ble_eq_true h3)
      ring
  · simp at h3

theorem lval_scale_le {y : ℕ → ℝ} {U : ℝ} (hU : 0 ≤ U) {a : ℕ} (ha : 0 < a)
    (l : List NumTerm) : lval y U l ≤ lval y U (lscale a l) := by
  rw [lval_scale]
  exact le_mul_of_one_le_left (lval_nonneg hU _) (by exact_mod_cast ha)

/-- The terms of the pairing are among the terms of twice the factor. -/
theorem lval_p_le_main {y : ℕ → ℝ} {U : ℝ} (hU : 0 ≤ U) (a : ℕ)
    (w w' : List ℤ) (o : NumOne) :
    lval y U (o.p.terms L m V w w') ≤ lval y U (o.main L m V a w w') := by
  have h1 := lval_scale_le (y := y) hU (show 0 < 4 by norm_num) (o.p.terms L m V w w')
  have h2 := lval_nonneg (y := y) hU [⟨2 * a, [], [], 0⟩]
  have h3 := lval_nonneg (y := y) hU (lscale 2 (lmul (o.c.terms L m V w) (o.c'.terms L m V w')))
  rw [NumOne.main, ← List.singleton_append, lval_append, lval_append]
  linarith

theorem lval_oneT_le {y : ℕ → ℝ} {U : ℝ} (hU : 0 ≤ U) (b : Var) (o : NumOne)
    {j : ℕ} (hj : j < 3) : lval y U (oneT L m V b j o) ≤ lval y U (oneT L m V b 0 o) := by
  interval_cases j
  · exact le_rfl
  · exact lval_p_le_main hU _ _ _ _
  · refine le_trans (le_of_eq ?_) (lval_nonneg hU _)
    simp [oneT, lval]

theorem lval_twoT_le {y : ℕ → ℝ} {U : ℝ} (hU : 0 ≤ U) (b c : Var)
    (o : NumTwo) {j : ℕ} (hj : j < 3) :
    lval y U (twoT L m V b c j o) ≤ lval y U (twoT L m V b c 0 o) := by
  have p1 := lval_nonneg (y := y) hU (o.o.p.terms L m V b.u b.v)
  have p2 := lval_nonneg (y := y) hU (o.o'.p.terms L m V c.u c.v)
  have m1 : 4 * lval y U (o.o.p.terms L m V b.u b.v) ≤
      lval y U (o.o.main L m V b.a.toNat b.u b.v) := by
    have h2 := lval_nonneg (y := y) hU [⟨2 * b.a.toNat, [], [], 0⟩]
    have h3 := lval_nonneg (y := y) hU
      (lscale 2 (lmul (o.o.c.terms L m V b.u) (o.o.c'.terms L m V b.v)))
    rw [NumOne.main, ← List.singleton_append, lval_append, lval_append, lval_scale]
    push_cast
    linarith
  have m2 : 4 * lval y U (o.o'.p.terms L m V c.u c.v) ≤
      lval y U (o.o'.main L m V c.a.toNat c.u c.v) := by
    have h2 := lval_nonneg (y := y) hU [⟨2 * c.a.toNat, [], [], 0⟩]
    have h3 := lval_nonneg (y := y) hU
      (lscale 2 (lmul (o.o'.c.terms L m V c.u) (o.o'.c'.terms L m V c.v)))
    rw [NumOne.main, ← List.singleton_append, lval_append, lval_append, lval_scale]
    push_cast
    linarith
  have h3 := lval_nonneg (y := y) hU (o.cp L m V b.u b.v c.u c.v)
  have h4 := lval_nonneg (y := y) hU (lscale 2 (o.cc L m V b.u b.v c.u c.v))
  have h5 := mul_le_mul m1 m2 (mul_nonneg four_pos.le p2) ((mul_nonneg four_pos.le p1).trans m1)
  have h6 := mul_nonneg p1 p2
  have h7 := mul_le_mul_of_nonneg_left m2 ((mul_nonneg four_pos.le p1).trans m1)
  have h8 := mul_le_mul_of_nonneg_right m1 ((mul_nonneg four_pos.le p2).trans m2)
  interval_cases j
  · exact le_rfl
  · simp only [twoT, NumTwo.main₀, NumTwo.main₁, lval_append, lval_mul, lval_scale] at h4 ⊢
    push_cast at h4 ⊢
    linarith
  · simp only [twoT, NumTwo.main₀, NumTwo.main₂, lval_append, lval_mul, lval_scale] at h4 ⊢
    push_cast at h4 ⊢
    linarith

/-- **The bound for one certificate with one numerator**, with the power `pw / pd` of `1 / t`. -/
theorem Prob.Shell.serLe_packVal_oneDecF {c D : ℤ} (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1)
    (hK : (P.sec k).K = K) (hpd : 0 < pd) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd)
    {e : FastLab NumOne} (he : oneDecF P K k q Dd pd e = true) {t : ℝ} (ht : 1 ≤ t) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-((e.pw : ℝ) / pd))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) := by
  simp only [oneDecF, Bool.and_eq_true] at he
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (Nat.eq_of_beq_eq_true h1)
  have hb0 : e.bs.getD 0 0 = b := by rw [hb]; rfl
  rw [hb0] at h2 h3 h4 h5
  refine hP.serLe_packVal_fast hc hK hpd hDd hq two_pos h5 (G := oneG P.L ((P.sec k).var b))
    (fun j hj => measurable_oneG _ _ hj) (fun j hj r hr x hx hU =>
      (abs_oneG_le hx hU (List.all_eq_true.1 h4 r hr) hj).trans
        (lval_oneT_le hU.le _ _ hj)) ht fun d y hy => ?_
  rw [hb]
  exact insPow_oneG hK h2 h3 t d y hy

/-- **The bound for one certificate with one numerator.** -/
theorem Prob.Shell.serLe_packVal_oneF {c D : ℤ} (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1)
    (hK : (P.sec k).K = K) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd) {e : FastLab NumOne}
    (he : oneOkF P K k q Dd e = true) {t : ℝ} (ht : 1 ≤ t) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-(e.pw : ℝ))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) := by
  simpa only [Nat.cast_one, div_one] using
    hP.serLe_packVal_oneDecF hc hK one_pos hDd hq (pd := 1) he ht

/-- **The bound for one certificate with two numerators.** -/
theorem Prob.Shell.serLe_packVal_twoF {c D : ℤ} (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1)
    (hK : (P.sec k).K = K) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd) {e : FastLab NumTwo}
    (he : twoOkF P K k q Dd e = true) {t : ℝ} (ht : 1 ≤ t) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-(e.pw : ℝ))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) := by
  simp only [twoOkF, Bool.and_eq_true] at he
  obtain ⟨h1, h2, h2', h3, h3', h4, h5⟩ := he
  obtain ⟨b, b', hb⟩ := List.length_eq_two.1 (Nat.eq_of_beq_eq_true h1)
  have hb0 : e.bs.getD 0 0 = b := by rw [hb]; rfl
  have hb1 : e.bs.getD 1 0 = b' := by rw [hb]; rfl
  rw [hb0] at h2 h3 h4 h5
  rw [hb1] at h2' h3' h4 h5
  rw [show (e.pw : ℝ) = (e.pw : ℝ) / (1 : ℕ) by simp]
  refine hP.serLe_packVal_fast hc hK one_pos hDd hq four_pos h5
    (G := twoG P.L ((P.sec k).var b) ((P.sec k).var b')) (fun j hj => measurable_twoG _ _ _ hj)
      (fun j hj r hr x hx hU => (abs_twoG_le hx hU (List.all_eq_true.1 h4 r hr) hj).trans
        (lval_twoT_le hU.le _ _ _ hj)) ht fun d y hy => ?_
  rw [hb]
  exact insPow_twoG hK h2 h2' h3 h3' t d y hy

end QED.DimReg.GaussCert

end
