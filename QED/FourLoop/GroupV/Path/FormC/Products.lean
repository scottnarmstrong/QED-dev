/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.RowSound
public import QED.FourLoop.GroupV.Path.MatrixLimits
import QED.FourLoop.GroupV.Path.FormC.Records
import QED.FourLoop.SetThree.Num.AssemblyPairs

/-!
# Product limits for wide path tables

Product certificates compare terms at a common denominator. A matrix certificate
also supplies support, nonvanishing, determinant and system identities.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC

open Filter Topology Polynomial QED.DimReg
open QED.Algebra.RowCert (Side Pol2 ev py)
open QED.Algebra.RatCert.Replay
open QED.FourLoop.SetThree.Num (toFour toFour_nhds)

noncomputable section

def coeff (A : Bank) (ts : List Term) (k : ℕ) : Fn :=
  sumFn (Term.coeff A) (ts.filter fun t => t.key == k)

/-- Each term's integral label appears in the list of column keys. -/
def Supported {N : ℕ} (κ : Fin N → ℕ) (ts : List Term) : Prop :=
  ∀ t ∈ ts, ∃ j, κ j = t.key

/-- Form every product of terms in the two lists whose keys agree. -/
def cross (ts vs : List Term) : List Pair :=
  ts.flatMap fun a => (vs.filter fun b => a.key == b.key).map fun b =>
    ⟨a.key, a.den.times b.den, a.num, b.num⟩

/-- The common denominator, grid, cleared terms and output cofactor for a product. -/
structure Product where
  W : Den
  g : Grid
  terms : List (Pair × Den)
  gap : Den

def Product.code (A : Bank) (p : Product) : Code :=
  total p.g (p.terms.map fun t =>
    scale p.g A t.2 (Code.mul p.g (t.1.x.read p.g) (t.1.y.read p.g)))

/-- Check the clearing factors and the product residue at depth beyond the pole. -/
def Product.ok (A : Bank) (D : Den) (Y : Num) (p : Product) : Bool :=
  p.W.good A && D.good A && D.pole == 0 && D.fits p.gap p.W &&
    1 + p.W.pole ≤ p.g.q &&
    (p.terms.all fun t => t.1.den.good A && t.1.den.fits t.2 p.W) &&
    p.g.equal (p.code A) (scale p.g A p.gap (Y.read p.g))

def change {N : ℕ} (A : Bank) (κ : Fin N → ℕ) (v : Fin N → List Term) (j k : Fin N) : Fn :=
  coeff A (v k) (κ j)

def matrix {N : ℕ} (A : Bank) (κ : Fin N → ℕ) (T : ℕ → List Term) (i : ℕ)
    (j : Fin N) : Fn :=
  coeff A (T i) (κ j)

def limitNum {N : ℕ} (Y : ℕ → Fin N → Num) (i : ℕ) (k : Fin N) : ℤ[X] :=
  (Y i k).pol.coeff 0

def limitDen (A : Bank) (D : ℕ → Den) (i : ℕ) : ℤ[X] := ((D i).pol A).coeff 0

structure MatrixData (N : ℕ) where
  keys : Fin N → ℕ
  T : ℕ → List Term
  V : Fin N → List Term
  Y : ℕ → Fin N → Num
  D : ℕ → Den
  tests : ℕ → Fin N → Product

/-- The row support, product checks and limit identities for the full system.
Nonvanishing of the leading polynomials must be proved separately. -/
structure MatrixData.Valid {n N : ℕ} (A : Bank) (hn : n ≤ N) (F : Fin N → Side)
    (den : Fin n → ℕ) (e : Fin n → ℤ[X]) (m : Fin n → Fin n → ℤ[X])
    (c : Fin n → ℤ[X]) (M : Fin n → Fin N → ℤ[X]) (d : MatrixData N) : Prop where
  inj : Function.Injective d.keys
  support : ∀ i < N + n, Supported d.keys (d.T i)
  pairs : ∀ i < N + n, ∀ k, (cross (d.T i) (d.V k)).Perm ((d.tests i k).terms.map Prod.fst)
  products : ∀ i < N + n, ∀ k, (d.tests i k).ok A (d.D i) (d.Y i k) = true
  nonzero : ∀ i < N + n, limitDen A d.D i ≠ 0
  det : (Matrix.of fun i k : Fin N => limitNum d.Y i k).det ≠ 0
  factor : ∀ i, c i ≠ 0
  system : ∀ i : Fin n, ∀ k, c i * limitNum d.Y (N + i) k =
    ∑ j : Fin N, M i j * limitNum d.Y j k
  coefficient : ∀ i j : Fin n, M i (Fin.castLE hn j) *
      ((e i).comp (1 - X) * (den j : ℤ[X]) * limitDen A d.D j) =
    -2 * X * (den i : ℤ[X]) * (m i j).comp (1 - X) * (c i * limitDen A d.D (N + i))
  relation : ∀ i, ∀ j : Fin N, n ≤ j → F j = [] ∨ M i j = 0

/-! ## Contracts for the four arithmetic proofs -/

/-- Regroup terms by their keys using an injective list of supported columns. -/
theorem weighted_coeff {N : ℕ} {κ : Fin N → ℕ} (A : Bank)
    (v : ℕ → Fn) (hi : Function.Injective κ)
    {ts : List Term} (hs : Supported κ ts) (d z : ℝ) :
    sumFn (fun t => t.coeff A * v t.key) ts d z = ∑ j, coeff A ts (κ j) d z * v (κ j) d z := by
  induction ts with
  | nil => simp [sumFn, coeff, Pi.mul_apply]
  | cons t ts ih =>
    obtain ⟨k, hk⟩ := hs t List.mem_cons_self
    have ht : Supported κ ts := fun a ha => hs a (List.mem_cons_of_mem _ ha)
    have he (j) : coeff A (t :: ts) (κ j) d z * v (κ j) d z =
        (if j = k then t.coeff A d z * v t.key d z else 0) +
          coeff A ts (κ j) d z * v (κ j) d z := by
      by_cases hj : j = k
      · subst j
        simp [coeff, sumFn, hk, add_mul]
      have hne : t.key ≠ κ j := fun h => hj (hi (h.symm.trans hk.symm))
      simp [coeff, sumFn, hne, hj]
    simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← ih ht]
    rfl

theorem value_coeff {N : ℕ} {κ : Fin N → ℕ} (A : Bank) (hi : Function.Injective κ)
    {ts : List Term} (hs : Supported κ ts) (d z : ℝ) :
    value A ts d z = ∑ j, coeff A ts (κ j) d z * integral (κ j) d z :=
  weighted_coeff A integral hi hs d z

theorem cross_sum {N : ℕ} {A : Bank} {κ : Fin N → ℕ} {ts : List Term}
    (hi : Function.Injective κ) (hs : Supported κ ts) (vs : List Term) (d z : ℝ) :
    sumFn (fun t => ratio A t.pol t.den) (cross ts vs) d z =
      ∑ j, coeff A ts (κ j) d z * coeff A vs (κ j) d z := by
  rw [← weighted_coeff A (coeff A vs) hi hs, cross, sum_flat]
  apply congrArg List.sum
  refine List.map_congr_left fun t _ => ?_
  dsimp only
  rw [sum_map, Pi.mul_apply, Pi.mul_apply, coeff, sumFn, sumFn, mul_list_sum]
  simp only [Pair.pol, ← ratio_mul, Pi.mul_apply, Term.coeff]
  have hj (b : Term) : (t.key == b.key) = (b.key == t.key) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
  simp only [hj]

theorem ratio_limit {A : Bank} {p r : Pol2} {W D C : Den} {q : ℕ}
    (hw : W.good A = true) (hd : D.good A = true) (hz : D.pole = 0)
    (hf : D.fits C W = true) (hq : 1 + W.pole ≤ q)
    (he : py ^ q ∣ p - C.pol A * r) :
    GenZ fun z => Tendsto (fun d => ratio A p W d z) toFour
      (𝓝 ((r.coeff 0).aeval (z : ℂ) / ((D.pol A).coeff 0).aeval (z : ℂ))) := by
  obtain ⟨R, hR, hn⟩ := split_scale hd
  have h₀ : (D.pol A).coeff 0 ≠ 0 := by simpa [hR, hz] using hn
  refine (((genZ_ne h₀).and (error_order hw hq he)).and
    (convert_ratio hf hw r).genZ).mono ?_
  rintro z _ _ ⟨⟨hdz, v, ⟨x, hx⟩, hv⟩, hc⟩
  have ht : Tendsto shift toFour (𝓝 0) :=
    (Continuous.tendsto' (by unfold shift; fun_prop) 4 0 (by simp [shift])).mono_left toFour_nhds
  have h := ((tends r z).div (tends (D.pol A) z) hdz).add (ht.mul hx)
  rw [zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [hv, hc] with d hd hc
  rw [pow_one] at hd
  change ratio A r D d z + shift d * v d = _
  rw [hc, ← hd]
  simp only [ratio, atDZ, map_sub, sub_div]
  abel

def productPol (A : Bank) (t : Pair × Den) := t.2.pol A * t.1.pol

/-- The tested product tends to the ratio of the constant terms in the shift. -/
theorem product_limit (arith : Arithmetic) {N : ℕ} {A : Bank} {κ : Fin N → ℕ}
    {ts vs : List Term} {p : Product} {D : Den} {Y : Num} (hi : Function.Injective κ)
    (hs : Supported κ ts)
    (hp : (cross ts vs).Perm (p.terms.map Prod.fst)) (test : p.ok A D Y = true) :
    GenZ fun z => Tendsto (fun d => ∑ j, coeff A ts (κ j) d z * coeff A vs (κ j) d z)
      toFour (𝓝 ((Y.pol.coeff 0).aeval (z : ℂ) / ((D.pol A).coeff 0).aeval (z : ℂ))) := by
  simp only [Product.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at test
  obtain ⟨⟨⟨⟨⟨⟨hw, hd⟩, hz⟩, hf⟩, hq⟩, hl⟩, he⟩ := test
  have hc : Reads p.g (p.code A) (p.terms.map (productPol A)).sum :=
    total_reads p.terms _ _ fun t _ =>
      arith.scale_reads A t.2 (arith.mul_reads (arith.num_reads _ _) (arith.num_reads _ _))
  have ht := ratio_limit hw hd hz hf hq (arith.equal_sound hc
    (arith.scale_reads A p.gap (arith.num_reads p.g Y)) he)
  have hj := join_ratio A p.W 1 p.terms (fun t => ratio A t.1.pol t.1.den) (productPol A)
    (fun t h => (convert_ratio (hl t h).2 hw t.1.pol).mono fun d z e => by
      simpa only [Pi.one_apply, mul_one, productPol] using e)
  refine (ht.and hj.genZ).mono fun z _ _ h => h.1.congr' ?_
  filter_upwards [h.2] with d h
  rw [← cross_sum hi hs vs, sum_perm _ hp, sum_map, h, Pi.one_apply, Pi.one_apply, mul_one]

/-- The matrix certificate gives the required product limits and identities. -/
theorem matrix_limits (arith : Arithmetic) {n N : ℕ} {A : Bank} {hn : n ≤ N}
    {F : Fin N → Side} {den : Fin n → ℕ} {e : Fin n → ℤ[X]}
    {m : Fin n → Fin n → ℤ[X]}
    {c : Fin n → ℤ[X]} {M : Fin n → Fin N → ℤ[X]} {d : MatrixData N}
    (h : d.Valid A hn F den e m c M) :
    HasMatrixLimits toFour hn F den e m (matrix A d.keys d.T) (change A d.keys d.V)
      (limitNum d.Y) (limitDen A d.D) c M :=
  ⟨fun i hi k => product_limit arith h.inj (h.support i hi) (h.pairs i hi k) (h.products i hi k),
    h.nonzero, h.det, h.factor, h.system, h.coefficient, h.relation⟩

end

end QED.FourLoop.GroupV.Path.FormC

end
