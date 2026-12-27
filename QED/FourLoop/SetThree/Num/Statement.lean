/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.GroupValue
public import QED.Algebra.CompactCert.Link
public import QED.DimReg.GaussCert.CompactCut
public import QED.DimReg.GaussCert.Sector
public import QED.Quadrature.LimitSystemDense
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Decimals of group III: definitions and statements

The coefficient of group III is `∫₀¹ ρ(v) G(4 / (1 - v²)) dv` with a function `G = massive` of the
squared mass `T` of one photon in the three-loop vertex (`Dispersion`). In the dimension `d > 4`
the function `massiveAt d` is given by the same formula as `G`, with the density in the dimension
`d`; it converges to `G` for `d → 4` (`DimLimit`).

For irrational `d` the function `massiveAt d` is a linear combination of values of labels
(`Labelled`). A label is a list of nine powers in one of the sectors of a problem `Prob`; its value
is `GaussForm.val`, so it exists also if the integral diverges. The values satisfy relations
(`Valued`, `MassSlope`, `RelationsOf`, `Relations`) and have poles of finite order at `d = 4`
(`Poles`, `MixedPoles`). Certificates modulo a power of `d - 4` lead to the data `Reduction`: a
linear system in `T` for combinations of master integrals, one of which is `massiveAt d`, up to
remainders of a given order in `d - 4`. All identities are stated near `d = 4` and near each `T > 0`
outside a finite set `bad` (`Near`, `Small`, `BigO`), because the denominators have zeros that move
with `d`.
In the limit `d → 4` one obtains a system for `G` (`exists_solution`). It has singular points
`sing`; the other points of `bad` are removable, because `G` is analytic. The solution is fixed by
properties of `G` and by the values of integrals that do not depend on `T` (`Admissible`), and
`Numbers` is the enclosure of the integral. `decimals` and `decimals_of_packets` prove the bound for
the coefficient from these propositions.

The propositions of this file are the steps from the density to the decimals. They are definitions
of what has to be proved, not theorems, unless a theorem says so.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.ChainProof.SetECrossDom (crossB)
open QED.DimReg.DilVal (orth)
open QED.ThreeLoopE (ctDens)
open QED.ThreeLoopE.SetEShp (setEConst)
open QED.TwoLoop.VPUnit (rho)
open QED.Algebra.CompactCert (Solves Term Tree)
open QED.DimReg.GaussCert (Prob secVal)
open QED.Quadrature.LimitSystem (Observable open_limit_local exists_extension_of_analytic
  exists_observable_sdiff)

namespace QED.FourLoop.SetThree.Num

noncomputable section

/-! ### The dimensions -/

/-- **The dimensions**: irrational real numbers between `4` and `5`. This is the only place where
the side and the range are fixed. -/
def Dims : Set ℝ := {d | 4 < d ∧ d < 5 ∧ Irrational d}

/-- The limit `d → 4` through the dimensions `Dims`. -/
def toFour : Filter ℝ := 𝓝[Dims] 4

instance : toFour.NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨d, h1, h2, h3⟩ := exists_irrational_btwn
    (show (4 : ℝ) < 4 + min ε 1 from lt_add_of_pos_right _ (lt_min hε one_pos))
  refine ⟨d, ⟨h2, by linarith [min_le_right ε 1], h1⟩, ?_⟩
  rw [dist_comm, Real.dist_eq, abs_of_pos (by linarith)]
  linarith [min_le_left ε 1]

instance : toFour.IsCountablyGenerated := by unfold toFour; infer_instance

theorem toFour_dims : ∀ᶠ d in toFour, d ∈ Dims := self_mem_nhdsWithin

/-! ### The vertex with one massive photon -/

/-- The factor of one massive photon in the parameters of the three photons, summed over the
photons. `T` is the square of the mass of the photon in units of the mass of the electron. -/
def massSum (T : ℝ) (a : Fin 3 → ℝ) : ℝ := ∑ i, Real.exp (-(T * a i))

/-- **The three-loop vertex without electron loops and with one massive photon**, summed over the
three photons, as a function of the squared mass `T`. -/
def massive (T : ℝ) : ℝ := constantIII * ∫ a in orth (Fin 3), massSum T a * densityIII a

/-- **The same function in the dimension `d`.** Only the density of the sum of all families with
their counterterms is integrable for `d > 4`, not the densities of the single families. -/
def massiveAt (d T : ℝ) : ℝ :=
  (setEConst d * ∫ a in orth (Fin 3), (massSum T a : ℂ) * crossB ctDens d a).re

/-- **I1, the coefficient as an integral over the mass.** In `T = 4 / (1 - v²)` the weight is
`ρ(T) dT / T`. -/
def Dispersion : Prop :=
  IntegrableOn (fun v => rho v * massive (4 / (1 - v ^ 2))) (Ioo 0 1) ∧
    coefficientIII = ∫ v in Ioo (0 : ℝ) 1, rho v * massive (4 / (1 - v ^ 2))

/-- **I1, the function of the mass**: it is continuous for `T ≥ 0`, real-analytic for `T > 0`, and
tends to zero for `T → ∞`; at `T = 0` it is three times the coefficient of the three-loop vertex. -/
structure MassiveRegular : Prop where
  continuousOn : ContinuousOn massive (Ici 0)
  analytic : AnalyticOnNhd ℝ massive (Ioi 0)
  tendsto : Tendsto massive atTop (𝓝 0)
  zero : massive 0 = 3 * QED.ThreeLoop.a1SixSetE

/-- **I1, the function of the mass** is holomorphic for `Re T > 0`. -/
def MassiveHolo : Prop :=
  ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | 0 < z.re} ∧ ∀ T : ℝ, 0 < T → G T = massive T

/-- **I2, the limit `d → 4`**, uniformly for `T ≥ 0`. -/
def DimLimit : Prop := TendstoUniformlyOn massiveAt massive toFour (Ici 0)

/-! ### Relations and orders near `d = 4` -/

/-- **The relation `R` holds near `d = 4`, locally uniformly in `T > 0` outside `S`**: for `d` in
`Dims` close to `4` and `T` close to `T₀`, for each `T₀ > 0` that is not in `S`. The denominators of
the coefficients have zeros `T` that move with `d` and tend to points of `S` for `d → 4`, so the
identities are not stated for all `d` and `T`. -/
def Near (S : Finset ℝ) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ T₀, 0 < T₀ → T₀ ∉ S → ∀ᶠ p : ℝ × ℝ in toFour ×ˢ 𝓝 T₀, R p.1 p.2

/-- `f` tends to zero for `d → 4`, locally uniformly in `T > 0` outside `S`. -/
def Small (S : Finset ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ T₀, 0 < T₀ → T₀ ∉ S → Tendsto (fun p : ℝ × ℝ => f p.1 p.2) (toFour ×ˢ 𝓝 T₀) (𝓝 0)

/-- **The order in `d - 4`**: `f` is bounded by a constant times `(d - 4) ^ k` for `d → 4`, locally
uniformly in `T > 0` outside `S`. The order `k` is an integer; it is negative for a pole. -/
def BigO (S : Finset ℝ) (k : ℤ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ T₀, 0 < T₀ → T₀ ∉ S → ∃ K, ∀ᶠ p : ℝ × ℝ in toFour ×ˢ 𝓝 T₀, |f p.1 p.2| ≤ K * (p.1 - 4) ^ k

theorem Near.of_forall {S : Finset ℝ} {R : ℝ → ℝ → Prop} (h : ∀ d ∈ Dims, ∀ T, 0 < T → R d T) :
    Near S R :=
  fun _ h0 _ => (toFour_dims.prod_mk (lt_mem_nhds h0)).mono fun p hp => h p.1 hp.1 p.2 hp.2

theorem Near.and {S : Finset ℝ} {R R' : ℝ → ℝ → Prop} (h : Near S R) (h' : Near S R') :
    Near S fun d T => R d T ∧ R' d T :=
  fun T₀ h0 h1 => (h T₀ h0 h1).and (h' T₀ h0 h1)

theorem Near.mono {S : Finset ℝ} {R R' : ℝ → ℝ → Prop} (h : Near S R)
    (e : ∀ d T, R d T → R' d T) : Near S R' :=
  fun T₀ h0 h1 => (h T₀ h0 h1).mono fun p => e p.1 p.2

/-- A relation near `d = 4` holds, for fixed `d`, also at all points near `T`. So an identity
between functions of `T` can be differentiated. -/
theorem Near.eventually {S : Finset ℝ} {R : ℝ → ℝ → Prop} (h : Near S R) :
    Near S fun d T => ∀ᶠ t in 𝓝 T, R d t :=
  fun T₀ h0 h1 => by
    obtain ⟨P, hP, T, hT, e⟩ := Filter.eventually_prod_iff.1 (h T₀ h0 h1)
    exact (hP.prod_mk (eventually_eventually_nhds.2 hT)).mono fun p hp =>
      hp.2.mono fun t ht => e hp.1 ht

theorem toFour_pos (T₀ : ℝ) : ∀ᶠ p : ℝ × ℝ in toFour ×ˢ 𝓝 T₀, 0 < p.1 - 4 :=
  (toFour_dims.prod_inl _).mono fun _ h => sub_pos.2 h.1

theorem tendsto_sub_four (T₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => p.1 - 4) (toFour ×ˢ 𝓝 T₀) (𝓝 0) := by
  have h : Tendsto (fun d : ℝ => d - 4) toFour (𝓝 0) := by
    have h1 : Tendsto (fun d : ℝ => d - 4) (𝓝 4) (𝓝 (4 - 4)) := tendsto_id.sub_const 4
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  exact h.comp tendsto_fst

section Orders
variable {S : Finset ℝ} {f g : ℝ → ℝ → ℝ} {k l : ℤ}

theorem Small.add (hf : Small S f) (hg : Small S g) : Small S fun d T => f d T + g d T :=
  fun T₀ h0 h1 => by simpa using (hf T₀ h0 h1).add (hg T₀ h0 h1)

theorem Small.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ → ℝ} (hf : ∀ i ∈ s, Small S (f i)) :
    Small S fun d T => ∑ i ∈ s, f i d T :=
  fun T₀ h0 h1 => by simpa using tendsto_finsetSum s fun i hi => hf i hi T₀ h0 h1

theorem BigO.mul (hf : BigO S k f) (hg : BigO S l g) : BigO S (k + l) fun d T => f d T * g d T :=
  fun T₀ h0 h1 => by
    obtain ⟨K, hK⟩ := hf T₀ h0 h1
    obtain ⟨L, hL⟩ := hg T₀ h0 h1
    refine ⟨K * L, ?_⟩
    filter_upwards [hK, hL, toFour_pos T₀] with p e1 e2 e3
    rw [abs_mul, zpow_add₀ e3.ne']
    exact (mul_le_mul e1 e2 (abs_nonneg _) ((abs_nonneg _).trans e1)).trans_eq (by ring)

/-- A function of positive order is small. -/
theorem BigO.small (hf : BigO S k f) (hk : 0 < k) : Small S f := fun T₀ h0 h1 => by
  obtain ⟨K, hK⟩ := hf T₀ h0 h1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  have h2 : Tendsto (fun p : ℝ × ℝ => K * (p.1 - 4) ^ (n : ℤ)) (toFour ×ˢ 𝓝 T₀) (𝓝 0) := by
    have h3 := ((tendsto_sub_four T₀).pow n).const_mul K
    rw [zero_pow (by omega), mul_zero] at h3
    simpa only [zpow_natCast] using h3
  exact squeeze_zero_norm' hK h2

/-- A coefficient that is small of the order `k` times a function with a pole of the order `k`. -/
theorem Small.mul_bigO {k : ℕ} (hf : Small S fun d T => f d T * (d - 4) ^ (-(k : ℤ)))
    (hg : BigO S (-(k : ℤ)) g) : Small S fun d T => f d T * g d T := fun T₀ h0 h1 => by
  obtain ⟨K, hK⟩ := hg T₀ h0 h1
  have h2 := (hf T₀ h0 h1).norm.mul_const K
  rw [norm_zero, zero_mul] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hK, toFour_pos T₀] with p e1 e3
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (zpow_pos e3 _).le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (e1.trans_eq (mul_comm _ _)) (norm_nonneg _)

end Orders

/-! ### Values of labels -/

/-- **The value of a packed label** of the problem `P` in the dimension `d`, at the squared photon
mass `T`. The problem has three loop momenta and the external square `-1`. Products of integrals
with fewer loops are labels of sectors whose lines split. -/
def labelVal (P : Prob) (d T : ℝ) (κ : ℕ) : ℝ := (P.value d T κ).re

/-- **A linear combination of values** with coefficients that depend on `d` and `T`. -/
abbrev Comb : Type := List ((ℝ → ℝ → ℝ) × ℕ)

/-- The value of a linear combination. -/
def Comb.val (E : Comb) (P : Prob) (d T : ℝ) : ℝ :=
  (E.map fun t => t.1 d T * labelVal P d T t.2).sum

/-- The factor `setEConst` for real `d`. It is not a rational function, so it is kept outside of all
coefficients. -/
def vertexNorm (d : ℝ) : ℝ := (setEConst d).re

/-- **I3, the vertex as a combination of values**: the bare parts of the families, each photon
massive in turn, and the counterterms. It holds for `d` close to `4`; for other `d` the integral in
`massiveAt` need not converge. The single terms are values, not convergent integrals. -/
def Labelled (P : Prob) (E : Comb) : Prop :=
  ∀ᶠ d in toFour, ∀ T, 0 < T → massiveAt d T = vertexNorm d * E.val P d T

/-- **I4, all labels have values.** -/
def Valued (P : Prob) : Prop :=
  ∀ k < P.secs.length, ∀ d ∈ Dims, ∀ T, 0 < T →
    ((P.sec k).form P.L T).Valued (P.sec k).lines d (P.sq T)

/-- **I4, the derivative of a value in the squared mass `T`**: each line with the constant `a + b T`
gives `-b n` times the value with the power `n` raised. The external square must not depend on `T`,
`P.s₁ = 0`. -/
def MassSlope (P : Prob) : Prop :=
  ∀ k < P.secs.length, ∀ d ∈ Dims, ∀ T, 0 < T →
    ∀ n, QED.DimReg.GaussForm.Off (P.sec k).lines n →
      HasDerivAt (fun t : ℝ => P.val d t k n)
        (-∑ h : Fin ((P.sec k).N + (P.sec k).M),
          (((P.sec k).var h).b * n h : ℂ) * P.val d T k (n + Pi.single h 1)) T

/-- The relations of one sector as a cut certificate uses them: the number of the sector, the
templates, the sectors of zeros, the rows and the bounds of a certificate. -/
structure SecRel where
  /-- The number of the sector. -/
  k : ℕ
  /-- The templates of the relations. -/
  rels : List Term
  /-- The sets of lines without which a label vanishes. -/
  zs : List ℕ
  /-- The rows: a template and a label each. -/
  rows : Tree
  /-- The rows are used from this number on. -/
  i₀ : ℕ
  /-- The rows are used below this number. -/
  R : ℕ

/-- **I4, the relations of a sector** in the form in which a certificate uses them, with the
variables `T`, `d - 4` and `1`. They hold for the values with the sign `(-1) ^ (n₀ + ... + n₈)`
(`secVal`), and each template only at the labels of its own rows: a symmetry equates two labels. -/
def RelationsOf (P : Prob) (Z : SecRel) : Prop :=
  ∀ d ∈ Dims, ∀ T : ℝ, 0 < T →
    Solves Z.rels Z.zs Z.rows Z.i₀ Z.R (secVal P d T Z.k) (T : ℂ) ((d : ℂ) - 4) 1

/-- **I4, further relations**: combinations that vanish, for instance changes of the loop momenta
between two sectors. -/
def Relations (P : Prob) (L : List Comb) : Prop :=
  ∀ E ∈ L, ∀ d ∈ Dims, ∀ T, 0 < T → E.val P d T = 0

/-- **I5, the orders of the poles**: the value of the label `u.1` has a pole of order at most `u.2`
at `d = 4`, locally uniformly for `T > 0`, without exceptions. -/
def Poles (P : Prob) (O : List (ℕ × ℕ)) : Prop :=
  ∀ u ∈ O, BigO ∅ (-(u.2 : ℤ)) fun d T => labelVal P d T u.1

/-- **I5, the masters that are no single labels**: the combination `u.1` has a pole of order at most
`u.2` at `d = 4`, locally uniformly for `T > 0`. This does not follow from `Poles`: the single
labels have poles of higher order, which cancel because of the values of integrals without a
massive photon and of the tadpoles. -/
def MixedPoles (P : Prob) (M : List (Comb × ℕ)) : Prop :=
  ∀ u ∈ M, BigO ∅ (-(u.2 : ℤ)) fun d T => u.1.val P d T

/-! ### The closed system -/

/-- **The data of the reduction.** The masters are `m` combinations `key` of values, with poles of
the orders `order` at `d = 4`. Most of them are single labels; the others are finite combinations of
labels with poles (`MixedPoles`). `row` are their coefficients in `massiveAt d / vertexNorm d`, and
`D` is the matrix of their derivatives. There are `n` combinations `C` of the masters, the one with
the number `i₀` is `massiveAt d`; `B` is the matrix of the system for them, `R` the remainder in
terms of the masters, and `A` the limit of `B`. The coefficients `C` of the master `a` have poles of
order at most `depth a`. The rows `ℓ`, with the limit `ℓ₀`, give combinations of the functions in
which only masters without a massive photon occur; `q` are their coefficients. The row `far` has
constant coefficients; it is a condition for `T → ∞`. The finite set `bad` contains the points
`T > 0` that are excluded in the identities, `sing` those where `A` is singular. -/
structure Reduction where
  m : ℕ
  n : ℕ
  J : ℕ
  key : Fin m → Comb
  order : Fin m → ℕ
  i₀ : Fin n
  depth : Fin m → ℕ
  bad : Finset ℝ
  sing : Finset ℝ
  row : ℝ → ℝ → Fin m → ℝ
  D : ℝ → ℝ → Fin m → Fin m → ℝ
  C : ℝ → ℝ → Fin n → Fin m → ℝ
  B : ℝ → ℝ → Fin n → Fin n → ℝ
  R : ℝ → ℝ → Fin n → Fin m → ℝ
  A : ℝ → Fin n → Fin n → ℝ
  ℓ : ℝ → ℝ → Fin J → Fin n → ℝ
  ℓ₀ : ℝ → Fin J → Fin n → ℝ
  q : ℝ → ℝ → Fin J → Fin m → ℝ
  far : Fin n → ℝ

namespace Reduction

variable (Q : Reduction) (P : Prob)

/-- The values of the masters. -/
def mast (d T : ℝ) (a : Fin Q.m) : ℝ := (Q.key a).val P d T

/-- **The vertex in terms of the masters**, up to a remainder that tends to zero: the certificates
are identities modulo a power of `d - 4`. -/
def Parts : Prop :=
  Small Q.bad fun d T => massiveAt d T - vertexNorm d * ∑ a, Q.row d T a * Q.mast P d T a

/-- The remainder in the derivative of the master `a`. -/
def slopeRest (d T : ℝ) (a : Fin Q.m) : ℝ :=
  deriv (fun t => Q.mast P d t a) T - ∑ b, Q.D d T a b * Q.mast P d T b

/-- **The derivatives of the masters**, up to a remainder of the order `depth a + 1`. -/
def Slopes : Prop :=
  (Near Q.bad fun d T => ∀ a, DifferentiableAt ℝ (fun t => Q.mast P d t a) T) ∧
    ∀ a, BigO Q.bad (Q.depth a + 1) fun d T => Q.slopeRest P d T a

/-- **The orders of the poles of the masters.** -/
def MasterPoles : Prop := ∀ a, BigO Q.bad (-(Q.order a : ℤ)) fun d T => Q.mast P d T a

/-- **The row `i₀`** has the coefficients of the vertex, up to terms that are small also after
multiplication with the masters. A finite check for rational functions, as the next six. -/
def FirstRow : Prop :=
  ∀ a, Small Q.bad fun d T => (Q.C d T Q.i₀ a - Q.row d T a) * (d - 4) ^ (-(Q.order a : ℤ))

/-- **The poles of the coefficients** of the master `a` have the order at most `depth a`. -/
def Shallow : Prop := ∀ i a, BigO Q.bad (-(Q.depth a : ℤ)) fun d T => Q.C d T i a

/-- **The identities between the coefficients**, `C' + C D = B C + R`. -/
def Closed : Prop :=
  Near Q.bad fun d T => ∀ i a, HasDerivAt (fun t => Q.C d t i a)
    (∑ j, Q.B d T i j * Q.C d T j a + Q.R d T i a - ∑ b, Q.C d T i b * Q.D d T b a) T

/-- **The remainder is small**: its coefficients vanish at `d = 4` to a higher order than the poles
of the masters. -/
def SmallRest : Prop :=
  ∀ i a, Small Q.bad fun d T => Q.R d T i a * (d - 4) ^ (-(Q.order a : ℤ))

/-- **The limit of the matrix**, which is analytic outside `sing`. -/
def MatrixLimit : Prop :=
  (∀ i j, AnalyticOnNhd ℝ (fun T => Q.A T i j) (Ioi 0 \ Q.sing)) ∧
    ∀ i j, ∀ T₀, 0 < T₀ → T₀ ∉ Q.bad →
    Tendsto (fun p : ℝ × ℝ => Q.B p.1 p.2 i j) (toFour ×ˢ 𝓝 T₀) (𝓝 (Q.A T₀ i j))

/-- **The rows are independent** at one point of each interval between the points of `sing`. The
other points of `bad` need no condition, because `A` is analytic there. -/
def Independent : Prop :=
  Q.sing ⊆ Q.bad ∧ ∀ T ∈ Ioi (0 : ℝ) \ Q.sing,
    ∃ T₁, uIcc T T₁ ⊆ Ioi (0 : ℝ) \ Q.sing ∧ Observable Q.A Q.i₀ T₁

/-- **The rows `ℓ`** converge to `ℓ₀`, and applied to the functions they give the combinations `q`
of the masters. -/
def StartRows : Prop :=
  (∀ j i, ∀ T₀, 0 < T₀ → T₀ ∉ Q.bad →
    Tendsto (fun p : ℝ × ℝ => Q.ℓ p.1 p.2 j i) (toFour ×ˢ 𝓝 T₀) (𝓝 (Q.ℓ₀ T₀ j i))) ∧
  ∀ j a, Small Q.bad fun d T =>
    (∑ i, Q.ℓ d T j i * Q.C d T i a - Q.q d T j a) * (d - 4) ^ (-(Q.order a : ℤ))

/-- **I7, the start values**: the limits `w` of the combinations `q`. Only masters without a massive
photon should occur in them; they are reduced to known integrals on the mass shell. -/
def StartLimit (w : ℝ → Fin Q.J → ℝ) : Prop :=
  ∀ j, ∀ T₀, 0 < T₀ → T₀ ∉ Q.bad →
    Tendsto (fun p : ℝ × ℝ => vertexNorm p.1 * ∑ a, Q.q p.1 p.2 j a * Q.mast P p.1 p.2 a)
      (toFour ×ˢ 𝓝 T₀) (𝓝 (w T₀ j))

/-- **I7, the start row at infinity**: a combination `far` of the functions, with constant
coefficients, that tends to zero for `T → ∞` in the limit `d → 4`. The limit in `d` is taken first,
for each `T`. In the combination the masters without a massive photon cancel. The other terms need
not tend to zero one by one: `log T` can cancel between masters. The estimate is therefore made
after a relation between masters is used, see the row for group III in the contract. -/
def FarLimit : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ᶠ d in toFour,
    |∑ a, (∑ i, Q.far i * Q.C d T i a) * Q.mast P d T a| ≤ ε

/-- The combinations of the masters. -/
def comb (d T : ℝ) (i : Fin Q.n) : ℝ := vertexNorm d * ∑ a, Q.C d T i a * Q.mast P d T a

/-- The remainder of the system. -/
def rest (d T : ℝ) (i : Fin Q.n) : ℝ :=
  vertexNorm d * (∑ a, Q.R d T i a * Q.mast P d T a + ∑ a, Q.C d T i a * Q.slopeRest P d T a)

/-- **The solutions that are admitted**: `F` solves the limit system for `T > 0` outside `sing`,
its component `i₀` is a function `g` that is analytic for `T > 0`, continuous at `0` with the known
value there, and tends to zero for `T → ∞`; it is holomorphic for `Re T > 0`, and the integral
that gives the coefficient converges. The rows `ℓ` have the values `w`, and the row `far` tends to
zero for `T → ∞`. Nothing is assumed about the other components of `F`: at the points of `sing` and
at `0` they inherit their behaviour from `g`, because they are combinations of the derivatives of
`g` (`Independent`). -/
structure Admissible (w : ℝ → Fin Q.J → ℝ) (F : ℝ → Fin Q.n → ℝ) (g : ℝ → ℝ) : Prop where
  deriv : ∀ T, 0 < T → T ∉ Q.sing → HasDerivAt F (fun i => ∑ j, Q.A T i j * F T j) T
  first : ∀ T, 0 < T → T ∉ Q.sing → F T Q.i₀ = g T
  start : ∀ j, ∀ T, 0 < T → T ∉ Q.bad → ∑ i, Q.ℓ₀ T j i * F T i = w T j
  far : Tendsto (fun T => ∑ i, Q.far i * F T i) atTop (𝓝 0)
  continuousOn : ContinuousOn g (Ici 0)
  analytic : AnalyticOnNhd ℝ g (Ioi 0)
  tendsto : Tendsto g atTop (𝓝 0)
  zero : g 0 = 3 * QED.ThreeLoop.a1SixSetE
  holo : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | 0 < z.re} ∧ ∀ T : ℝ, 0 < T → G T = g T
  integrable : IntegrableOn (fun v => rho v * g (4 / (1 - v ^ 2))) (Ioo 0 1)

/-- **I7, the conditions fix the solution**: enclosures of an admitted solution at some points `T`,
with the centres `u.2.1` and the radius `u.2.2`. -/
def Boxes (w : ℝ → Fin Q.J → ℝ) (L : List (ℝ × (Fin Q.n → ℝ) × ℝ)) : Prop :=
  ∀ F g, Q.Admissible w F g → ∀ u ∈ L, ∀ i, |F u.1 i - u.2.1 i| ≤ u.2.2

/-- **I8, the enclosure of the integral** from the enclosures at some points. -/
def Quadrature (w : ℝ → Fin Q.J → ℝ) (L : List (ℝ × (Fin Q.n → ℝ) × ℝ)) (v ε : ℝ) : Prop :=
  ∀ F g, Q.Admissible w F g → (∀ u ∈ L, ∀ i, |F u.1 i - u.2.1 i| ≤ u.2.2) →
    |(∫ y in Ioo (0 : ℝ) 1, rho y * g (4 / (1 - y ^ 2))) - v| ≤ ε

/-- **The numbers**: the integral of an admitted solution. This is a statement about the data `Q`
and the start values `w`, without reference to diagrams. -/
def Numbers (w : ℝ → Fin Q.J → ℝ) (v ε : ℝ) : Prop :=
  ∀ F g, Q.Admissible w F g →
    |(∫ y in Ioo (0 : ℝ) 1, rho y * g (4 / (1 - y ^ 2))) - v| ≤ ε

theorem numbers_of_boxes {Q : Reduction} {w : ℝ → Fin Q.J → ℝ} {L : List (ℝ × (Fin Q.n → ℝ) × ℝ)}
    {v ε : ℝ} (h1 : Q.Boxes w L) (h2 : Q.Quadrature w L v ε) : Q.Numbers w v ε :=
  fun F g h => h2 F g h (h1 F g h)

end Reduction

/-- **I5, the certificates**, as an implication: the vertex as the combination `E`, the relations of
the sectors, the further relations `L`, the derivatives, the orders `O` of the poles of labels and
the orders `M` of the poles of combinations give the vertex and the derivatives of the masters in
terms of the masters. The proof is a finite check of identities between polynomials, modulo a power
of `d - 4`. -/
def Certificates (Q : Reduction) (P : Prob) (E : Comb) (Z : List SecRel)
    (L : List Comb) (O : List (ℕ × ℕ)) (M : List (Comb × ℕ)) : Prop :=
  Labelled P E → (∀ z ∈ Z, RelationsOf P z) → Relations P L → MassSlope P →
    Poles P O → MixedPoles P M → Q.Parts P ∧ Q.Slopes P ∧ Q.MasterPoles P

/-! ### The chain -/

theorem vertexNorm_tendsto (T₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => vertexNorm p.1) (toFour ×ˢ 𝓝 T₀) (𝓝 (vertexNorm 4)) := by
  have h : ContinuousAt vertexNorm 4 := by
    have h1 : ContinuousAt setEConst ((4 : ℝ) : ℂ) := by
      simpa using QED.ThreeLoopE.SetEShp.continuousAt_setEConst
    exact Complex.continuous_re.continuousAt.comp
      (h1.comp (f := fun d : ℝ => (d : ℂ)) Complex.continuous_ofReal.continuousAt)
  exact (h.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_fst

theorem Small.norm_mul {S : Finset ℝ} {f : ℝ → ℝ → ℝ} (hf : Small S f) :
    Small S fun d T => vertexNorm d * f d T :=
  fun T₀ h0 h1 => by simpa using (vertexNorm_tendsto T₀).mul (hf T₀ h0 h1)

/-- The locally uniform convergence from the joint limit in `d` and `T`. -/
theorem locally_of_tendsto {G : Type*} [PseudoMetricSpace G] {S : Finset ℝ} {f : ℝ → ℝ → G}
    {f₀ : ℝ → G} (h0 : ContinuousOn f₀ (Ioi 0 \ S))
    (h : ∀ T₀, 0 < T₀ → T₀ ∉ S →
      Tendsto (fun p : ℝ × ℝ => f p.1 p.2) (toFour ×ˢ 𝓝 T₀) (𝓝 (f₀ T₀))) :
    TendstoLocallyUniformlyOn f f₀ toFour (Ioi 0 \ S) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro T hT
  have h1 : Tendsto (fun p : ℝ × ℝ => f₀ p.2) (toFour ×ˢ 𝓝[Ioi 0 \ S] T) (𝓝 (f₀ T)) :=
    Tendsto.comp (h0 T hT) tendsto_snd
  have h2 := (h T hT.1 hT.2).mono_left
    (Filter.prod_mono (le_refl toFour) (nhdsWithin_le_nhds (s := Ioi 0 \ (S : Set ℝ))))
  exact (h1.prodMk_nhds h2).mono_right (nhds_le_uniformity _)

namespace Reduction

variable {Q : Reduction} {P : Prob}

/-- The combination number `i₀` is the vertex in the dimension `d`, up to a small remainder. -/
theorem comb_first (h2 : Q.Parts P) (h3 : Q.FirstRow) (h4 : Q.MasterPoles P) :
    Small Q.bad fun d T => Q.comb P d T Q.i₀ - massiveAt d T := by
  have h5 : Small Q.bad fun d T => vertexNorm d *
      ∑ a, (Q.C d T Q.i₀ a - Q.row d T a) * Q.mast P d T a :=
    (Small.sum fun a _ => (h3 a).mul_bigO (h4 a)).norm_mul
  intro T₀ h0 h1
  have h6 := (h5 T₀ h0 h1).sub (h2 T₀ h0 h1)
  rw [sub_zero] at h6
  refine h6.congr fun p => ?_
  simp only [comb, sub_mul, Finset.sum_sub_distrib, mul_sub]
  ring

/-- **The system in the dimension `d`.** -/
theorem comb_deriv (h1 : Q.Slopes P) (h2 : Q.Closed) : Near Q.bad fun d T =>
    HasDerivAt (Q.comb P d) (fun i => ∑ j, Q.B d T i j * Q.comb P d T j + Q.rest P d T i) T := by
  refine (h1.1.and h2).mono fun d T ⟨h1, h2⟩ => hasDerivAt_pi.mpr fun i => ?_
  refine ((HasDerivAt.fun_sum fun a _ => (h2 i a).mul (h1 a).hasDerivAt).const_mul
    (vertexNorm d)).congr_deriv ?_
  have e1 (a : Fin Q.m) : deriv (fun t => Q.mast P d t a) T =
      Q.slopeRest P d T a + ∑ b, Q.D d T a b * Q.mast P d T b := by rw [slopeRest]; ring
  have e2 : ∑ a, Q.C d T i a * ∑ b, Q.D d T a b * Q.mast P d T b =
      ∑ a, (∑ b, Q.C d T i b * Q.D d T b a) * Q.mast P d T a := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e3 : ∑ j, Q.B d T i j * Q.comb P d T j =
      vertexNorm d * ∑ a, (∑ j, Q.B d T i j * Q.C d T j a) * Q.mast P d T a := by
    simp only [comb, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e1]
  rw [e3, rest, ← mul_add]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib, add_mul, sub_mul, Finset.sum_sub_distrib, e2]
  ring

/-- The remainder tends to zero. -/
theorem rest_small (h0 : Q.Slopes P) (h1 : Q.MasterPoles P) (h2 : Q.Shallow) (h3 : Q.SmallRest)
    (i : Fin Q.n) : Small Q.bad fun d T => Q.rest P d T i := by
  refine Small.norm_mul (Small.add (Small.sum fun a _ => (h3 i a).mul_bigO (h1 a))
    (Small.sum fun a _ => ?_))
  exact ((h2 i a).mul (h0.2 a)).small (by omega)

/-- **The limit system.** The combinations converge to a solution of the limit system whose
component `i₀` is the vertex with one massive photon in four dimensions. It exists outside `sing`;
the other points of `bad` are removable. The rows `ℓ` have the start values `w`, and the row `far`
tends to zero for `T → ∞`. -/
theorem exists_solution {w : ℝ → Fin Q.J → ℝ} (hD : Dispersion) (hH : MassiveHolo)
    (h0 : MassiveRegular) (h1 : DimLimit) (h2 : Q.Parts P) (h3 : Q.Slopes P) (h4 : Q.MasterPoles P)
    (h5 : Q.FirstRow) (h6 : Q.Shallow) (h7 : Q.Closed) (h8 : Q.SmallRest) (h9 : Q.MatrixLimit)
    (h10 : Q.Independent) (h11 : Q.StartRows)
    (h12 : Q.StartLimit P w) (h13 : Q.FarLimit P) : ∃ F, Q.Admissible w F massive := by
  have hO : IsOpen (Ioi (0 : ℝ) \ Q.bad) := isOpen_Ioi.sdiff Q.bad.finite_toSet.isClosed
  have hcont : ContinuousOn massive (Ioi 0 \ Q.bad) :=
    h0.continuousOn.mono fun T hT => le_of_lt hT.1
  have hO' : IsOpen (Ioi (0 : ℝ) \ Q.sing) := isOpen_Ioi.sdiff Q.sing.finite_toSet.isClosed
  have hs : (Ioi (0 : ℝ) \ Q.sing) \ Q.bad = Ioi (0 : ℝ) \ Q.bad := by
    ext T
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => h.2 (h10.1 h')⟩, h.2⟩⟩
  have hA : ContinuousOn Q.A (Ioi 0 \ Q.bad) := continuousOn_pi.2 fun i => continuousOn_pi.2
    fun j => (h9.1 i j).continuousOn.mono fun T hT => ⟨hT.1, fun h => hT.2 (h10.1 h)⟩
  have hp : ∀ T ∈ Ioi (0 : ℝ) \ Q.bad,
      ∃ T₁, uIcc T T₁ ⊆ Ioi (0 : ℝ) \ Q.bad ∧ Observable Q.A Q.i₀ T₁ := fun T hT => by
    have := exists_observable_sdiff hO' Q.bad h9.1 h10.2 (s := T) (by rw [hs]; exact hT)
    rwa [hs] at this
  have hB : TendstoLocallyUniformlyOn Q.B Q.A toFour (Ioi 0 \ Q.bad) :=
    locally_of_tendsto hA fun T₀ e0 e1 =>
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h9.2 i j T₀ e0 e1
  have hr : TendstoLocallyUniformlyOn (Q.rest P) 0 toFour (Ioi 0 \ Q.bad) :=
    locally_of_tendsto continuousOn_const fun T₀ e0 e1 =>
      tendsto_pi_nhds.2 fun i => rest_small h3 h4 h6 h8 i T₀ e0 e1
  have hU : TendstoLocallyUniformlyOn (fun d T => Q.comb P d T Q.i₀) massive toFour
      (Ioi 0 \ Q.bad) := by
    refine locally_of_tendsto hcont fun T₀ e0 e1 => ?_
    have e2 : Tendsto (fun p : ℝ × ℝ => massiveAt p.1 p.2) (toFour ×ˢ 𝓝 T₀) (𝓝 (massive T₀)) := by
      have e3 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1
        (h1.tendstoLocallyUniformlyOn.mono (Ioi_subset_Ici_self (a := (0 : ℝ)))) T₀ e0
      rw [isOpen_Ioi.nhdsWithin_eq e0] at e3
      have e4 : Tendsto (fun p : ℝ × ℝ => massive p.2) (toFour ×ˢ 𝓝 T₀) (𝓝 (massive T₀)) :=
        (h0.analytic T₀ e0).continuousAt.tendsto.comp tendsto_snd
      exact (Uniform.tendsto_congr e3).1 e4
    have e5 := (comb_first h2 h5 h4 T₀ e0 e1).add e2
    rw [zero_add] at e5
    exact e5.congr fun p => by ring
  obtain ⟨F, f1, f2, f3⟩ := open_limit_local hO (fun T hT => comb_deriv h3 h7 T hT.1 hT.2) hB hA hr
    hU hp
  obtain ⟨G, g1, g2⟩ := exists_extension_of_analytic (S := Q.bad) (S' := Q.sing) isOpen_Ioi h9.1
    f1 f2 h0.analytic h10.2
  refine ⟨G, fun T e0 e1 => (g1 T ⟨e0, e1⟩).1, fun T e0 e1 => (g1 T ⟨e0, e1⟩).2,
    fun j T e0 e1 => ?_, ?_, h0.continuousOn, h0.analytic, h0.tendsto, h0.zero, hH, hD.1⟩
  swap
  · -- the row at infinity
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hv : 0 < |vertexNorm 4| + 1 := by positivity
    filter_upwards [h13 (ε / 2 / (|vertexNorm 4| + 1)) (by positivity), eventually_gt_atTop 0,
      eventually_gt_atTop (∑ x ∈ Q.bad, |x|)] with T e1 e2 e3
    have e4 : T ∉ Q.bad := fun h => absurd
      ((le_abs_self T).trans (Finset.single_le_sum (fun x _ => abs_nonneg x) h)) (not_le.2 e3)
    have e5 : Tendsto (fun d => ∑ i, Q.far i * Q.comb P d T i) toFour
        (𝓝 (∑ i, Q.far i * F T i)) := tendsto_finsetSum _ fun i _ =>
      tendsto_const_nhds.mul (tendsto_pi_nhds.1 (f3.tendsto_at ⟨e2, e4⟩) i)
    have e6 : ∀ᶠ d in toFour, |vertexNorm d| ≤ |vertexNorm 4| + 1 := by
      have := ((vertexNorm_tendsto T).comp (tendsto_id.prodMk tendsto_const_nhds)).abs
      exact (this.eventually (gt_mem_nhds (lt_add_one _))).mono fun d h => le_of_lt h
    have e7 : |∑ i, Q.far i * F T i| ≤ ε / 2 := by
      refine le_of_tendsto e5.abs ?_
      filter_upwards [e1, e6] with d k1 k2
      have k3 : ∑ i, Q.far i * Q.comb P d T i =
          vertexNorm d * ∑ a, (∑ i, Q.far i * Q.C d T i a) * Q.mast P d T a := by
        simp only [comb, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [k3, abs_mul]
      calc _ ≤ (|vertexNorm 4| + 1) * (ε / 2 / (|vertexNorm 4| + 1)) :=
            mul_le_mul k2 k1 (abs_nonneg _) hv.le
        _ = ε / 2 := by field_simp
    rw [Real.dist_eq, sub_zero, Finset.sum_congr rfl fun i _ => by rw [g2 T ⟨e2, e4⟩]]
    linarith
  rw [g2 T ⟨e0, e1⟩]
  -- the start rows
  have hT : Tendsto (fun d : ℝ => (d, T)) toFour (toFour ×ˢ 𝓝 T) :=
    tendsto_id.prodMk tendsto_const_nhds
  have e2 : Tendsto (fun d => ∑ i, Q.ℓ d T j i * Q.comb P d T i) toFour
      (𝓝 (∑ i, Q.ℓ₀ T j i * F T i)) :=
    tendsto_finsetSum _ fun i _ =>
      ((h11.1 j i T e0 e1).comp hT).mul (tendsto_pi_nhds.1 (f3.tendsto_at ⟨e0, e1⟩) i)
  have e3 : Small Q.bad fun d T => vertexNorm d *
      ∑ a, (∑ i, Q.ℓ d T j i * Q.C d T i a - Q.q d T j a) * Q.mast P d T a :=
    (Small.sum fun a _ => (h11.2 j a).mul_bigO (h4 a)).norm_mul
  have e4 := ((e3 T e0 e1).add (h12 j T e0 e1)).comp hT
  rw [zero_add] at e4
  refine tendsto_nhds_unique e2 (e4.congr fun d => ?_)
  simp only [Function.comp_apply, comb, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.mul_sum, mul_sub, sub_add_cancel]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Reduction

/-- **The decimals of group III from the propositions of this file.** Only `hN` contains the
numerical value; it is a statement about the data `Q` and `w`. -/
theorem decimals {P : Prob} {Q : Reduction} {w : ℝ → Fin Q.J → ℝ} {v ε : ℝ} (h1 : Dispersion)
    (hH : MassiveHolo) (h2 : MassiveRegular) (h3 : DimLimit) (hP : Q.Parts P) (hS : Q.Slopes P)
    (hm : Q.MasterPoles P) (hF : Q.FirstRow) (hs : Q.Shallow) (hC : Q.Closed) (hR : Q.SmallRest)
    (hA : Q.MatrixLimit) (hi : Q.Independent) (hr : Q.StartRows) (hw : Q.StartLimit P w)
    (hf : Q.FarLimit P) (hN : Q.Numbers w v ε) :
    |coefficientIII - v| ≤ ε := by
  obtain ⟨F, hF⟩ := Reduction.exists_solution h1 hH h2 h3 hP hS hm hF hs hC hR hA hi hr hw hf
  rw [h1.2]
  exact hN F massive hF

/-- **`N` decimals of group III from the packets of the proof**: the vertex as a combination of
values, the relations and the orders of the poles, the certificates, the finite checks for the data
`Q`, the start values and the enclosures. -/
theorem decimals_of_packets {P : Prob} {Q : Reduction} {E : Comb}
    {Z : List SecRel} {L : List Comb} {O : List (ℕ × ℕ)} {M : List (Comb × ℕ)}
    {w : ℝ → Fin Q.J → ℝ}
    {X : List (ℝ × (Fin Q.n → ℝ) × ℝ)} {v : ℝ} {N : ℕ} (h1 : Dispersion)
    (hH : MassiveHolo) (h2 : MassiveRegular) (h3 : DimLimit) (hE : Labelled P E)
    (hZ : ∀ z ∈ Z, RelationsOf P z) (hL : Relations P L) (hS : MassSlope P) (hO : Poles P O)
    (hM : MixedPoles P M) (hc : Certificates Q P E Z L O M) (hF : Q.FirstRow) (hs : Q.Shallow)
    (hC : Q.Closed) (hR : Q.SmallRest) (hA : Q.MatrixLimit) (hi : Q.Independent) (hr : Q.StartRows)
    (hw : Q.StartLimit P w) (hf : Q.FarLimit P) (hB : Q.Boxes w X)
    (hN : Q.Quadrature w X v (10 ^ (-(N : ℤ)))) :
    |coefficientIII - v| ≤ 10 ^ (-(N : ℤ)) := by
  obtain ⟨c1, c2, c3⟩ := hc hE hZ hL hS hO hM
  exact decimals h1 hH h2 h3 c1 c2 c3 hF hs hC hR hA hi hr hw hf (Reduction.numbers_of_boxes hB hN)

end

end QED.FourLoop.SetThree.Num
end
