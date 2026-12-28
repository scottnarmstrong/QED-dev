/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.ExplicitLabel
public import QED.DimReg.GaussCert.NumTerm

/-!
# Integrals of lists of monomials

* `powT`: twice the powers of the parameters after the multiplication by a term;
* `val_mul_dens`: **a term times the integrand** is the coefficient times the integrand with other
  powers and another dimension;
* `numVal`: the number for the integral of a list of terms over one region;
* `lintegral_lval_le`: **the bound of this integral**;
* `norT`, `merT`: the terms in a normal form, and terms with the same powers put together;
* `serLe_num`: **the integral of a function that is bounded by lists of terms** on the regions, as a
  power series in the dimension.
-/

@[expose] public section

open Matrix Finset MeasureTheory QED.DimReg.DilVal QED.DimReg.LineCone
open scoped ENNReal

namespace QED.DimReg.GaussCert

/-- How often a number occurs in a list. -/
def cntL (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: l => (bif Nat.beq j i then 1 else 0) + cntL i l

/-- Twice the powers of the parameters after the multiplication by a term. -/
def powT (h : ℕ → ℕ) (t : NumTerm) (i : ℕ) : ℕ := h i + cntL i t.up - cntL i t.dn

/-- The check that the lines of a term exist and that the powers do not become negative. -/
def termOk (m : ℕ) (h : ℕ → ℕ) (t : NumTerm) : Bool :=
  t.up.all (fun i => Nat.blt i m) && (t.dn.all (fun i => Nat.blt i m) &&
    (List.range m).all fun i => Nat.ble (cntL i t.dn) (h i + cntL i t.up))

/-- Two certificates belong to the same region. -/
def sameReg (c c' : RegCert) : Bool := eqL c'.kd c.kd && (Nat.beq c'.j0 c.j0 && eqL c'.up c.up)

/-- **The number for the integral of a list of terms** over the region of `c`. A term is integrated
with the certificate of `cs` whose number is in the second list, and with `c` if there is none. -/
def numVal (c : RegCert) (cs : List RegCert) (L m : ℕ) (V : List (List ℤ)) (h : ℕ → ℕ)
    (Dn Dd pw : ℕ) : List NumTerm → List ℕ → Option ℕ
  | [], _ => some 0
  | t :: l, ix => bif termOk m h t then
      ((cs.getD (ix.headD 0) c).val L m V (powT h t) 1 (Dn + t.J * Dd) Dd pw).bind fun v =>
        (numVal c cs L m V h Dn Dd pw l ix.tail).map (t.c * v + ·) else none

variable {L m : ℕ} {V : List (List ℤ)} {bk : List ℕ} {h : ℕ → ℕ} {Dn Dd pw : ℕ}

/-- The parameters of the lines as a function of all numbers. -/
noncomputable def extY (m : ℕ) (x : Fin m → ℝ) (i : ℕ) : ℝ := if hi : i < m then x ⟨i, hi⟩ else 1

theorem extY_val (x : Fin m → ℝ) (i : Fin m) : extY m x i = x i := by simp [extY]

theorem extY_pos {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) (i : ℕ) : 0 < extY m x i := by
  unfold extY
  split_ifs
  · exact hx _
  · exact one_pos

theorem prod_map_eq (f : ℕ → ℝ) : ∀ {l : List ℕ}, (∀ i ∈ l, i < m) →
    (l.map f).prod = ∏ i : Fin m, f i ^ cntL i l
  | [], _ => by simp [cntL]
  | j :: l, hl => by
    have hj := hl j List.mem_cons_self
    rw [List.map_cons, List.prod_cons, prod_map_eq f fun i hi => hl i (List.mem_cons_of_mem _ hi)]
    simp only [cntL, pow_add, prod_mul_distrib]
    congr 1
    rw [prod_eq_single_of_mem (⟨j, hj⟩ : Fin m) (mem_univ _) fun i _ hi => ?_]
    · simp
    · rw [beq_eq_false fun h' => hi (Fin.ext h'.symm)]
      simp

/-- **A term times the integrand.** -/
theorem val_mul_dens {t : NumTerm} (ht : termOk m h t = true) {x : Fin m → ℝ} (hx : ∀ i, 0 < x i)
    (hU : 0 < (loopBlock (lineQ L m V x)).det) (c₀ D T : ℝ) :
    t.val (extY m x) (loopBlock (lineQ L m V x)).det * dens L m V bk h c₀ D T x =
      t.c * dens L m V bk (powT h t) c₀ (D + t.J) T x := by
  simp only [termOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ht
  obtain ⟨h1, h2, h3⟩ := ht
  have hQ : lineQ L m V x = ∑ i, x i • vecMulVec (lineVec L m V i) (lineVec L m V i) := rfl
  rw [NumTerm.val, prod_map_eq _ fun i hi => Nat.le_of_ble_eq_true (h1 i hi),
    prod_map_eq _ fun i hi => Nat.le_of_ble_eq_true (h2 i hi), dens, dens, ← hQ]
  set U := (loopBlock (lineQ L m V x)).det
  have h4 : ∏ i : Fin m, x i ^ ((powT h t i : ℝ) / 2 - 1) =
      (∏ i : Fin m, √(extY m x i) ^ cntL i t.up) *
        (∏ i : Fin m, (√(extY m x i))⁻¹ ^ cntL i t.dn) *
          ∏ i : Fin m, x i ^ ((h i : ℝ) / 2 - 1) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h5 := Nat.le_of_ble_eq_true (h3 i i.2)
    have h6 : (powT h t i : ℝ) = h i + cntL i t.up - cntL i t.dn := by
      rw [powT, Nat.cast_sub h5]
      push_cast
      ring
    rw [extY_val, Real.sqrt_eq_rpow, ← Real.rpow_neg (hx i).le, ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul (hx i).le, ← Real.rpow_mul (hx i).le,
      ← Real.rpow_add (hx i), ← Real.rpow_add (hx i), h6]
    congr 1
    ring
  have h7 : U ^ (-(D + t.J)) = U⁻¹ ^ t.J * U ^ (-D) := by
    rw [neg_add_rev, Real.rpow_add hU, Real.rpow_neg hU.le, Real.rpow_natCast, inv_pow]
  rw [h4, h7]
  ring

theorem dens_nonneg {x : Fin m → ℝ} (hx : ∀ i, 0 < x i)
    (hU : 0 < (loopBlock (lineQ L m V x)).det) (h : ℕ → ℕ) (c₀ D T : ℝ) :
    0 ≤ dens L m V bk h c₀ D T x :=
  mul_nonneg (mul_nonneg (prod_nonneg fun i _ => Real.rpow_nonneg (hx i).le _)
    (Real.rpow_nonneg hU.le _)) (Real.exp_pos _).le

theorem lineQ_eq_lineSum (x : Fin m → ℝ) : lineQ L m V x = lineSum L m V x := rfl

theorem measurable_dens (h : ℕ → ℕ) (c₀ D T : ℝ) : Measurable (dens L m V bk h c₀ D T) := by
  have h1 := measurable_shellExp_lineSum (L := L) (m := m) (V := V)
  have h2 := measurable_det_lineSum (L := L) (m := m) (V := V)
  change Measurable fun x : Fin m → ℝ => (∏ i : Fin m, x i ^ ((h i : ℝ) / 2 - 1)) *
    (loopBlock (lineSum L m V x)).det ^ (-D) *
      Real.exp (-(∑ i ∈ (elec m bk)ᶜ, (if bk.getD i 0 = 0 then T else 0) * x i +
        c₀ * shellExp (lineSum L m V x)))
  fun_prop

/-- The determinant is positive if there is a base. -/
theorem det_lineQ_pos {c : RegCert} (hc : c.geoOk L m V bk = true) {x : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) : 0 < (loopBlock (lineQ L m V x)).det := by
  have g := RegCert.Geo.of_check hc
  have hm := Nat.zero_lt_of_lt g.j0
  refine (LineCone.posDef_of_bases (u := lineVec L m V) hx
    (l := c.uv.map fun e => (e.1, unpack m L e.2 hm)) (fun e he => ?_) ?_).det_pos
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    exact (RegCert.isBase_of_basOk hm (g.uv b hb)).1
  · rw [← wSum_eq]
    exact g.wt

theorem region_eq {c c' : RegCert} (h : sameReg c c' = true) : c'.region m = c.region m := by
  simp only [sameReg, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [RegCert.region, RegCert.kind, eq_of_eqL h1, Nat.eq_of_beq_eq_true h2, eq_of_eqL h3]

/-- **The bound of the integral of a list of terms** over one region. -/
theorem lintegral_lval_le {c : RegCert} {cs : List RegCert} (hc : c.geoOk L m V bk = true)
    (hcs : ∀ c' ∈ cs, sameReg c c' = true ∧ c'.geoOk L m V bk = true)
    (hext : extOk L m V bk = true) (hDd : 0 < Dd) {T : ℝ} (hT : 1 ≤ T) :
    ∀ {l : List NumTerm} {ix : List ℕ} {v : ℕ}, numVal c cs L m V h Dn Dd pw l ix = some v →
      ∫⁻ x, (c.region m).indicator (fun x => ENNReal.ofReal
        (lval (extY m x) (loopBlock (lineQ L m V x)).det l *
          dens L m V bk h 1 ((Dn : ℝ) / Dd) T x)) x ≤
            ENNReal.ofReal (T ^ (-(pw : ℝ))) * ENNReal.ofReal (ofUnit v)
  | [], _, v, _ => by
    simp [lval]
  | t :: l, ix, v, hv => by
    have hD0 : (Dd : ℝ) ≠ 0 := by exact_mod_cast hDd.ne'
    rw [numVal] at hv
    cases ht : termOk m h t
    · simp [ht] at hv
    simp only [ht, Bool.cond_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨v₁, h1, v₂, h2, rfl⟩ := hv
    obtain ⟨hr, hc'⟩ : (cs.getD (ix.headD 0) c).region m = c.region m ∧
        (cs.getD (ix.headD 0) c).geoOk L m V bk = true := by
      rcases lt_or_ge (ix.headD 0) cs.length with h9 | h9
      · rw [List.getD_eq_getElem _ _ h9]
        exact ⟨region_eq (hcs _ (List.getElem_mem h9)).1, (hcs _ (List.getElem_mem h9)).2⟩
      · rw [List.getD_eq_default _ _ h9]
        exact ⟨rfl, hc⟩
    have h3 := RegCert.region_le hc' hext hDd Nat.one_pos h1 hT
    rw [hr] at h3
    have h4 := lintegral_lval_le hc hcs hext hDd hT h2
    have h5 : (((Dn + t.J * Dd : ℕ) : ℝ)) / Dd = (Dn : ℝ) / Dd + t.J := by
      push_cast
      field_simp
    rw [h5, Nat.cast_one, div_one] at h3
    let F (h : ℕ → ℕ) (D : ℝ) (x : Fin m → ℝ) : ℝ≥0∞ :=
      (c.region m).indicator (fun x => ENNReal.ofReal (dens L m V bk h 1 D T x)) x
    have hm : Measurable (F (powT h t) ((Dn : ℝ) / Dd + t.J)) :=
      (measurable_dens _ _ _ _).ennreal_ofReal.indicator (c.measurableSet_region m)
    have h6 (x : Fin m → ℝ) : (c.region m).indicator (fun x => ENNReal.ofReal
        (lval (extY m x) (loopBlock (lineQ L m V x)).det (t :: l) *
          dens L m V bk h 1 ((Dn : ℝ) / Dd) T x)) x =
        ENNReal.ofReal t.c * F (powT h t) ((Dn : ℝ) / Dd + t.J) x +
          (c.region m).indicator (fun x => ENNReal.ofReal
            (lval (extY m x) (loopBlock (lineQ L m V x)).det l *
              dens L m V bk h 1 ((Dn : ℝ) / Dd) T x)) x := by
      by_cases hx : x ∈ c.region m
      · have hx0 (i : Fin m) : 0 < x i := (hx i).1
        have hU := det_lineQ_pos hc hx0
        have h7 : lval (extY m x) (loopBlock (lineQ L m V x)).det (t :: l) =
            t.val (extY m x) (loopBlock (lineQ L m V x)).det +
              lval (extY m x) (loopBlock (lineQ L m V x)).det l := by simp [lval]
        simp only [F, Set.indicator_of_mem hx]
        rw [h7, add_mul, val_mul_dens ht hx0 hU, ENNReal.ofReal_add, ENNReal.ofReal_mul]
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

/-! ### The normal form of the terms -/

theorem cntL_append (i : ℕ) (l l' : List ℕ) : cntL i (l ++ l') = cntL i l + cntL i l' := by
  induction l with
  | nil => simp [cntL]
  | cons j l ih => rw [List.cons_append, cntL, cntL, ih, add_assoc]

/-- The list that contains each number `i < m` exactly `f i` times. -/
def repL (m : ℕ) (f : ℕ → ℕ) : List ℕ := (List.range m).flatMap fun i => List.replicate (f i) i

theorem prod_repL (f : ℕ → ℕ) (y : ℕ → ℝ) :
    ((repL m f).map y).prod = ∏ i : Fin m, y i ^ f i := by
  rw [repL]
  have h1 (l : List ℕ) : ((l.flatMap fun i => List.replicate (f i) i).map y).prod =
      (l.map fun i => y i ^ f i).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate,
        List.prod_replicate, List.map_cons, List.prod_cons]
  rw [h1, ← List.prod_ofFn]
  exact congrArg List.prod (List.ext_getElem (by simp) fun k h1 h2 => by simp)

/-- The normal form of a term. -/
def norT (m : ℕ) (t : NumTerm) : NumTerm :=
  bif t.up.all (fun i => Nat.blt i m) && t.dn.all fun i => Nat.blt i m then
    ⟨t.c, repL m fun i => cntL i t.up - cntL i t.dn, repL m fun i => cntL i t.dn - cntL i t.up,
      t.J⟩ else t

theorem val_norT {y : ℕ → ℝ} (hy : ∀ i, 0 < y i) (U : ℝ) (t : NumTerm) :
    (norT m t).val y U = t.val y U := by
  cases h : t.up.all (fun i => Nat.blt i m) && t.dn.all fun i => Nat.blt i m
  · rw [norT, h, Bool.cond_false]
  · rw [norT, h, Bool.cond_true]
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    rw [NumTerm.val, NumTerm.val, prod_repL, prod_repL,
      prod_map_eq _ fun i hi => Nat.le_of_ble_eq_true (h.1 i hi),
      prod_map_eq _ fun i hi => Nat.le_of_ble_eq_true (h.2 i hi)]
    simp only [mul_assoc (t.c : ℝ), ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun i _ => ?_
    have h1 : √(y i) ≠ 0 := (Real.sqrt_pos.2 (hy i)).ne'
    rcases le_total (cntL i t.up) (cntL i t.dn) with h2 | h2
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
      rw [hk, Nat.sub_eq_zero_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, pow_add,
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h1, one_pow, pow_zero]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
      rw [hk, Nat.sub_eq_zero_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, pow_add,
        mul_right_comm, ← mul_pow, mul_inv_cancel₀ h1, one_pow, pow_zero, one_mul, mul_one]

/-- A term is added to a list. -/
def addT (t : NumTerm) : List NumTerm → List NumTerm
  | [] => [t]
  | s :: l => bif Nat.beq s.J t.J && (eqL s.up t.up && eqL s.dn t.dn) then
      ⟨s.c + t.c, s.up, s.dn, s.J⟩ :: l else s :: addT t l

theorem lval_addT (y : ℕ → ℝ) (U : ℝ) (t : NumTerm) :
    ∀ l, lval y U (addT t l) = t.val y U + lval y U l
  | [] => by simp [addT, lval]
  | s :: l => by
    have h2 (a : NumTerm) (l) : lval y U (a :: l) = a.val y U + lval y U l := by simp [lval]
    cases h : Nat.beq s.J t.J && (eqL s.up t.up && eqL s.dn t.dn)
    · rw [addT, h, Bool.cond_false, h2, h2, lval_addT y U t l]
      ring
    · rw [addT, h, Bool.cond_true, h2, h2]
      simp only [Bool.and_eq_true] at h
      rw [NumTerm.val, NumTerm.val, NumTerm.val, ← Nat.eq_of_beq_eq_true h.1, ← eq_of_eqL h.2.1,
        ← eq_of_eqL h.2.2]
      push_cast
      ring

/-- The terms in normal form; terms with the same powers are put together, and terms with the
coefficient `0` are left out. -/
def merT (m : ℕ) (l : List NumTerm) : List NumTerm :=
  l.foldr (fun t l => bif Nat.beq t.c 0 then l else addT (norT m t) l) []

theorem lval_merT {y : ℕ → ℝ} (hy : ∀ i, 0 < y i) (U : ℝ) :
    ∀ l, lval y U (merT m l) = lval y U l
  | [] => rfl
  | t :: l => by
    have h1 := lval_merT hy U l
    rw [merT] at h1
    have h2 : lval y U (t :: l) = t.val y U + lval y U l := by simp [lval]
    rw [merT, List.foldr_cons, h2]
    by_cases h3 : t.c = 0
    · rw [h3, Nat.beq_refl, Bool.cond_true, h1, NumTerm.val, h3]
      simp
    · rw [beq_eq_false h3, Bool.cond_false, lval_addT, val_norT hy, h1]

/-! ### All regions -/

/-- The certificate of a region: the certificates for the terms, a choice of the bounds, and the
numbers of the certificates for the terms of each coefficient. -/
structure NumReg (A : Type) where
  /-- The region. -/
  c : RegCert
  /-- More certificates for the same region. -/
  cs : List RegCert
  /-- The choice of the bounds. -/
  o : A
  /-- For each coefficient the numbers of the certificates of its terms. -/
  ix : List (List ℕ)

/-- The check of the certificates of a region. -/
def NumReg.ok {A : Type} (L m : ℕ) (V : List (List ℤ)) (bk : List ℕ) (r : NumReg A) : Bool :=
  r.cs.all fun c' => sameReg r.c c' && c'.geoOk L m V bk

/-- The sum of the numbers of the regions for the coefficient `j`. -/
def numAll {A : Type} (L m : ℕ) (V : List (List ℤ)) (rs : List (NumReg A))
    (T : A → List NumTerm) (h : ℕ → ℕ) (Dn Dd pw j : ℕ) : Option ℕ :=
  sumUp (rs.map fun r => numVal r.c r.cs L m V h Dn Dd pw (merT m (T r.o)) (r.ix.getD j []))

variable {A : Type} {rs : List (NumReg A)} {T : A → List NumTerm} {j : ℕ}

/-- **The bound for the integral over all parameters.** -/
theorem lintegral_num_le (hg : geoAll L m V bk (rs.map (·.c)) = true)
    (hr : rs.all (·.ok L m V bk) = true) (hDd : 0 < Dd) {v : ℕ}
    (hv : numAll L m V rs T h Dn Dd pw j = some v) {G : (Fin m → ℝ) → ℝ}
    (hG : ∀ r ∈ rs, ∀ x ∈ r.c.region m,
      |G x| ≤ lval (extY m x) (loopBlock (lineQ L m V x)).det (T r.o)) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ x in orth (Fin m), ENNReal.ofReal (|G x| * dens L m V bk h 1 ((Dn : ℝ) / Dd) t x) ≤
      ENNReal.ofReal (ofUnit v * t ^ (-(pw : ℝ))) := by
  have hpos {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) : 0 < (loopBlock (lineQ L m V x)).det :=
    det_pos_of_geoAll hg hx
  simp only [geoAll, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  simp only [NumReg.ok, List.all_eq_true, Bool.and_eq_true] at hr
  have h6 : ∀ x ∈ orth (Fin m), ∃ r ∈ rs, x ∈ r.c.region m := fun x hx => by
    obtain ⟨c, hc, h7⟩ := exists_region (Nat.eq_of_beq_eq_true h1)
      (fun i hi => Nat.ne_of_beq_eq_false (h2 i hi)) h4 (mem_orth.1 hx)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    exact ⟨r, hr, h7⟩
  set F : (Fin m → ℝ) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (|G x| * dens L m V bk h 1 ((Dn : ℝ) / Dd) t x)
  refine (lintegral_mono_set h6).trans ?_
  have ht0 : (0 : ℝ) ≤ t ^ (-(pw : ℝ)) := Real.rpow_nonneg (by linarith) _
  rw [mul_comm, ENNReal.ofReal_mul ht0]
  have key (l : List (NumReg A)) (hl : ∀ r ∈ l, r ∈ rs) (w : ℕ)
      (hw : numAll L m V l T h Dn Dd pw j = some w) :
      ∫⁻ x in {x | ∃ r ∈ l, x ∈ r.c.region m}, F x ≤
        ENNReal.ofReal (t ^ (-(pw : ℝ))) * ENNReal.ofReal (ofUnit w) := by
    induction l generalizing w with
    | nil => simp
    | cons r l ih =>
      have h9 : {x | ∃ r' ∈ r :: l, x ∈ r'.c.region m} =
          r.c.region m ∪ {x | ∃ r' ∈ l, x ∈ r'.c.region m} := by
        ext x
        simp
      simp only [numAll, List.map_cons, sumUp, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hw
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hw
      rw [h9, ofUnit_add, ENNReal.ofReal_add (ofUnit_nonneg _) (ofUnit_nonneg _), mul_add]
      refine (lintegral_union_le _ _ _).trans (add_le_add ?_
        (ih (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')) w₂ hw₂))
      have hrs := hl r List.mem_cons_self
      rw [← lintegral_indicator (r.c.measurableSet_region m)]
      refine (lintegral_mono fun x => ?_).trans (lintegral_lval_le
        (h5 _ (List.mem_map_of_mem hrs)) (hr r hrs) h3 hDd ht hw₁)
      refine Set.indicator_le_indicator' fun hx => ENNReal.ofReal_le_ofReal ?_
      have hx0 (i : Fin m) : 0 < x i := (hx i).1
      rw [lval_merT (extY_pos hx0)]
      exact mul_le_mul_of_nonneg_right (hG r hrs x hx) (dens_nonneg hx0 (hpos hx0) _ _ _ _)
  exact key rs (fun _ => id) v hv

/-- **The integral of a function as a power series** in the change `y` of the dimension, from bounds
for two dimensions. -/
theorem serLe_of_bounds (hb : ∃ b : Fin L → Fin m,
      1 ≤ (of fun k => loopVec (lineVec L m V (b k))).det ^ 2)
    (hDd : 0 < Dd) {q v w : ℕ} (hq : q ≤ Dn) {G : (Fin m → ℝ) → ℝ} (hGm : Measurable G) {t θ : ℝ}
    (ht : 1 ≤ t)
    (hv : ∫⁻ x in orth (Fin m), ENNReal.ofReal (|G x| * dens L m V bk h 1
      (((Dn - q : ℕ) : ℝ) / Dd) t x) ≤ ENNReal.ofReal (ofUnit v * t ^ (-θ)))
    (hw : ∫⁻ x in orth (Fin m), ENNReal.ofReal (|G x| * dens L m V bk h 1
      (((Dn + q : ℕ) : ℝ) / Dd) t x) ≤ ENNReal.ofReal (ofUnit w * t ^ (-θ))) :
    SerLe (2 * q / Dd) (fun y => ∫ x in orth (Fin m),
      G x * dens L m V bk h 1 ((Dn : ℝ) / Dd + y / 2) t x) (ofUnit (v + w) * t ^ (-θ)) ∧
    ∀ y : ℝ, |y| ≤ 2 * q / Dd → IntegrableOn
      (fun x => G x * dens L m V bk h 1 ((Dn : ℝ) / Dd + y / 2) t x) (orth (Fin m)) := by
  classical
  have hO : MeasurableSet (orth (Fin m)) := measurableSet_posOrthant m
  have hD0 : (0 : ℝ) < Dd := by exact_mod_cast hDd
  let U : (Fin m → ℝ) → ℝ :=
    (orth (Fin m)).piecewise (fun x => (loopBlock (lineSum L m V x)).det) 1
  have hU : Measurable U := measurable_det_lineSum.piecewise hO measurable_const
  have hUx (x : Fin m → ℝ) (hx : x ∈ orth (Fin m)) : U x = (loopBlock (lineSum L m V x)).det := by
    simp only [U, Set.piecewise_eq_of_mem _ _ _ hx]
  have hU0 (x : Fin m → ℝ) : 0 < U x := by
    by_cases hx : x ∈ orth (Fin m)
    · rw [hUx x hx]
      exact det_pos_of_base hb (mem_orth.1 hx)
    · simp only [U, Set.piecewise_eq_of_notMem _ _ _ hx, Pi.one_apply, one_pos]
  let W : (Fin m → ℝ) → ℝ := (orth (Fin m)).indicator fun x =>
    G x * dens L m V bk h 1 ((Dn : ℝ) / Dd) t x
  have hW : Measurable W := (hGm.mul (measurable_dens _ _ _ _)).indicator hO
  have hdens (y : ℝ) (x : Fin m → ℝ) (hx : x ∈ orth (Fin m)) :
      dens L m V bk h 1 ((Dn : ℝ) / Dd) t x * U x ^ (-(y / 2)) =
        dens L m V bk h 1 ((Dn : ℝ) / Dd + y / 2) t x := by
    have h1 := hU0 x
    rw [hUx x hx] at h1 ⊢
    rw [dens, dens, ← lineSum, neg_add ((Dn : ℝ) / Dd), Real.rpow_add h1]
    ring
  have hWx (y : ℝ) (x : Fin m → ℝ) (hx : x ∈ orth (Fin m)) :
      W x * U x ^ (-(y / 2)) = G x * dens L m V bk h 1 ((Dn : ℝ) / Dd + y / 2) t x := by
    simp only [W, Set.indicator_of_mem hx]
    rw [mul_assoc, hdens y x hx]
  have hone (z : ℝ) (Dn' v' : ℕ) (hz : (Dn' : ℝ) / Dd = Dn / Dd + z / 2)
      (hv' : ∫⁻ x in orth (Fin m), ENNReal.ofReal (|G x| * dens L m V bk h 1
        ((Dn' : ℝ) / Dd) t x) ≤ ENNReal.ofReal (ofUnit v' * t ^ (-θ))) :
      ∫⁻ x in orth (Fin m), ENNReal.ofReal (|W x| * U x ^ (-(z / 2))) ≤
        ENNReal.ofReal (ofUnit v' * t ^ (-θ)) := by
    refine le_trans (le_of_eq (setLIntegral_congr_fun hO fun x hx => ?_)) hv'
    have h1 : 0 ≤ dens L m V bk h 1 ((Dn : ℝ) / Dd) t x :=
      dens_nonneg (mem_orth.1 hx) (det_pos_of_base hb (mem_orth.1 hx)) _ _ _ _
    simp only [W, Set.indicator_of_mem hx]
    rw [abs_mul, abs_of_nonneg h1, mul_assoc, hdens z x hx, hz]
  have hM : (∫⁻ x in orth (Fin m), ENNReal.ofReal (|W x| * U x ^ ((2 * q / Dd : ℝ) / 2))) +
      ∫⁻ x in orth (Fin m), ENNReal.ofReal (|W x| * U x ^ (-((2 * q / Dd : ℝ) / 2))) ≤
        ENNReal.ofReal (ofUnit (v + w) * t ^ (-θ)) := by
    have ht0 : (0 : ℝ) ≤ t ^ (-θ) := Real.rpow_nonneg (by linarith) _
    rw [ofUnit_add, add_mul, ENNReal.ofReal_add (mul_nonneg (ofUnit_nonneg _) ht0)
      (mul_nonneg (ofUnit_nonneg _) ht0)]
    refine add_le_add ?_ (hone (2 * q / Dd) _ w ?_ hw)
    · have h1 := hone (-(2 * q / Dd : ℝ)) _ v ?_ hv
      · simpa only [neg_div, neg_neg] using h1
      · rw [Nat.cast_sub hq]
        ring
    · push_cast
      ring
  have hs := serLe_integral hW hU hU0 (by positivity : (0 : ℝ) ≤ 2 * q / Dd)
    (mul_nonneg (ofUnit_nonneg (v + w))
      (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ t) (-θ))) hM
  exact ⟨hs.congr fun y _ => setIntegral_congr_fun hO fun x hx => hWx y x hx, fun y hy =>
    IntegrableOn.congr_fun (integrable_mul_rpow hW hU hU0 hy hM) (fun x hx => hWx y x hx) hO⟩

/-- **The integral of a function that is bounded by lists of terms**, as a power series in the
change `y` of the dimension. -/
theorem serLe_num (hg : geoAll L m V bk (rs.map (·.c)) = true)
    (hr : rs.all (·.ok L m V bk) = true) (hDd : 0 < Dd) {q v w : ℕ} (hq : q ≤ Dn)
    (hv : numAll L m V rs T h (Dn - q) Dd pw j = some v)
    (hw : numAll L m V rs T h (Dn + q) Dd pw j = some w) {G : (Fin m → ℝ) → ℝ}
    (hGm : Measurable G) (hG : ∀ r ∈ rs, ∀ x ∈ r.c.region m,
      |G x| ≤ lval (extY m x) (loopBlock (lineQ L m V x)).det (T r.o)) {t : ℝ} (ht : 1 ≤ t) :
    SerLe (2 * q / Dd) (fun y => ∫ x in orth (Fin m),
      G x * dens L m V bk h 1 ((Dn : ℝ) / Dd + y / 2) t x) (ofUnit (v + w) * t ^ (-(pw : ℝ))) ∧
    ∀ y : ℝ, |y| ≤ 2 * q / Dd → IntegrableOn
      (fun x => G x * dens L m V bk h 1 ((Dn : ℝ) / Dd + y / 2) t x) (orth (Fin m)) :=
  serLe_of_bounds (exists_base_of_geoAll hg) hDd hq hGm ht (lintegral_num_le hg hr hDd hv hG ht)
    (lintegral_num_le hg hr hDd hw hG ht)

end QED.DimReg.GaussCert
