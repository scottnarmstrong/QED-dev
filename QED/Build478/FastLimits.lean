/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.SignedProof
public import QED.Build478.MatrixTargets
public import QED.FourLoop.GroupV.Path.FormC.Tables

/-! # Path rows stored only through the orders used in the products and limits -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open Filter Topology Polynomial QED.DimReg
open QED.Algebra.RowCert (Pol2 py Side)
open QED.Algebra.RatCert.Replay (DigitBlock)
open QED.FourLoop.SetThree.Num (toFour)

noncomputable section

theorem Jet.degree (j : Jet) (D : Den) (r i : Nat) (hi : D.pole + r < i) :
    (j.num D r).pol.coeff i = 0 := by
  ext k
  rw [coeff_zero]
  change QED.Algebra.RowCert.co (j.num D r).pol k i = 0
  simp [Jet.num, Num.pol, DigitBlock.pol, QED.Algebra.RatCert.co_ofDigits,
    show ¬i < min j.count (D.pole + r + 1) by omega]

/-- Truncating a safe entry after order four gives a vanishing error on the integral. -/
theorem cut_near {A : Bank} {D : Den} {p : Pol2} {k : Nat}
    (hs : safe k = true) (hd : D.good A = true) (r : Nat) (hr : 4 ≤ r) :
    Near (ratio A p D * integral k)
      (ratio A (clip (D.pole + r + 1) p) D * integral k) :=
  vanish hs hd (by omega : 5 + D.pole ≤ D.pole + r + 1) (clip_dvd _ _)

/-- A right numerator divisible by h^v reduces the number of needed left strips by v. -/
theorem cut_product (x y : Pol2) (q v : Nat) (hv : py ^ v ∣ y) :
    py ^ q ∣ x * y - clip (q - v) x * y := by
  rw [← sub_mul]
  have he := mul_dvd_mul (clip_dvd (q-v) x) hv
  rw [← pow_add] at he
  exact (pow_dvd_pow py (show q ≤ q-v+v by omega)).trans he

/-- Left rows use one denominator each. Each change column also has a single denominator. -/
structure Sheet (N : Nat) where
  keys : Fin N → Nat
  row : Nat → List Jet
  H : Nat → Den
  last : Nat → Nat
  E : Fin N → Den
  V : Fin N → Nat → Pol2
  D : Nat → Den
  Y : Nat → Fin N → ℤ[X]

variable {n N : Nat}

def Sheet.terms (d : Sheet N) (i : Nat) : List Term :=
  (d.row i).map fun j => j.term (d.H i) (d.last i)

def Sheet.change (d : Sheet N) (A : Bank) (j k : Fin N) : Fn :=
  ratio A (d.V k (d.keys j)) (d.E k)

def Sheet.numerator (d : Sheet N) (i : Nat) (k : Fin N) : Pol2 :=
  ((d.row i).map fun t => (t.num (d.H i) (d.last i)).pol * d.V k t.key).sum

/-- A row certificate applies directly to the cut coefficients. -/
def Rows (A : Bank) (hn : n ≤ N) (F : Fin N → Side) (d : Sheet N) : Prop :=
  ∀ i < N+n, Certified A (functionOrSlope hn F i) (d.terms i)

/-- The change of columns and every numerator use compatible orders and denominators. -/
structure Products (A : Bank) (n : Nat) (d : Sheet N) : Prop where
  inj : Function.Injective d.keys
  support : ∀ i < N+n, Supported d.keys (d.terms i)
  left : ∀ i < N+n, (d.H i).good A = true
  right : ∀ k, (d.E k).good A = true
  regular : ∀ i < N+n, (d.D i).good A = true ∧ (d.D i).pole = 0
  depth : ∀ i < N+n, 4 ≤ d.last i ∧ ∀ k, (d.E k).pole ≤ d.last i
  product : ∀ i < N+n, ∀ k, ∃ gap : Den,
    (d.D i).fits gap ((d.H i).times (d.E k)) = true ∧
    py ^ (1 + ((d.H i).times (d.E k)).pole) ∣
      d.numerator i k - gap.pol A * Polynomial.C (d.Y i k)

variable {d : Sheet N} {A : Bank} {hn : n ≤ N} {F : Fin N → Side}

theorem Products.den_ne (h : Products A n d) (i : Nat) (hi : i < N+n) :
    limitDen A d.D i ≠ 0 := by
  obtain ⟨R,he,hne⟩ := split_scale (h.regular i hi).1
  simpa [limitDen, he, (h.regular i hi).2] using hne

theorem Products.limits (h : Products A n d) (i : Nat) (hi : i < N+n) (k : Fin N) :
    GenZ fun z => Tendsto (fun x => ∑ j, matrix A d.keys d.terms i j x z * d.change A j k x z)
      toFour (𝓝 ((d.Y i k).aeval (z : ℂ) / (limitDen A d.D i).aeval (z : ℂ))) := by
  obtain ⟨gap,hg,hp⟩ := h.product i hi k
  have hl := ratio_limit (times_good (h.left i hi) (h.right k)) (h.regular i hi).1
    (h.regular i hi).2 hg le_rfl hp
  rw [coeff_C_zero] at hl
  let v (j : Nat) := ratio A (d.V k j) (d.E k)
  have ha := join_ratio A ((d.H i).times (d.E k)) 1 (d.terms i)
    (fun t => t.coeff A * v t.key) (fun t => t.num.pol * d.V k t.key) (by
      intro t ht
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      exact gen_true fun x z => by
        simp only [Term.coeff, v, ratio_mul, Jet.term, Pi.one_apply, mul_one])
  refine (hl.and ha.genZ).mono fun z _ _ hz => hz.1.congr' ?_
  filter_upwards [hz.2] with x hx
  rw [weighted_coeff A v h.inj (h.support i hi), Pi.one_apply, Pi.one_apply, mul_one] at hx
  simp only [Sheet.terms, List.map_map, Function.comp_def, Jet.term] at hx
  exact hx.symm

theorem row_errors (h : Products A n d) (rows : Rows A hn F d) :
    Errors hn F (fun j => integral (d.keys j)) (matrix A d.keys d.terms) := by
  intro i hi
  refine (certified_near library (rows i hi)).mono fun z _ _ ht => ht.congr fun x => ?_
  rw [value_coeff A h.inj (h.support i hi)]
  rfl

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
