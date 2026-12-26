/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.DispProduct

/-!
# A degree bound for finite combinations of spectral densities

Only small positive prescriptions, and the spacelike value at zero,
are used. A fresh one-loop insertion increases the polynomial degree
by at most one before the additional tensor contraction.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
namespace QED.ChainPilot.Dispersion
noncomputable section


def Same (F G : Scalar) : Prop :=
  (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s, F ε s = G ε s) ∧
  (∀ s, 0 ≤ s → F 0 s = G 0 s)

inductive Series (m : ℝ) (n : ℕ) : Scalar → Prop
| atom {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (d : Density m μ) (r : ℕ) {j : ℕ} (hj : j ≤ n) : Series m n (power (d.val r) j)
| add {F G} : Series m n F → Series m n G → Series m n (fun ε s => F ε s + G ε s)
| scale {F} {c : ℝ → ℂ} : AtZero c → Series m n F → Series m n (fun ε s => c ε * F ε s)
| congr {F G} : Series m n F → Same F G → Series m n G

variable {m m' : ℝ} {n k : ℕ} {F G : Scalar}

theorem Same.left (h : Same F G) (A : Scalar) :
    Same (fun ε s => A ε s * F ε s) (fun ε s => A ε s * G ε s) :=
  ⟨fun ε he ht s => congrArg _ (h.1 ε he ht s),fun s hs => congrArg _ (h.2 s hs)⟩

theorem Same.right (h : Same F G) (A : Scalar) :
    Same (fun ε s => F ε s * A ε s) (fun ε s => G ε s * A ε s) :=
  ⟨fun ε he ht s => congrArg (· * A ε s) (h.1 ε he ht s),
    fun s hs => congrArg (· * A 0 s) (h.2 s hs)⟩

theorem Series.mono (h : Series m n F) (hk : n ≤ k) : Series m k F := by
  induction h with
  | atom d r hj => exact atom d r (hj.trans hk)
  | add _ _ i j => exact i.add j
  | scale hc _ i => exact scale hc i
  | congr _ he i => exact i.congr he

theorem Series.shift (h : Series m n F) : Series m (n+1) (fun ε s => (s:ℂ) * F ε s) := by
  induction h with
  | atom d r hj =>
    have hh := atom d r (Nat.succ_le_succ hj)
    unfold power at hh ⊢
    simpa only [pow_succ',mul_assoc] using hh
  | add _ _ i j => simpa only [mul_add] using i.add j
  | @scale F c hc _ i =>
    convert scale hc i using 1
    funext ε s
    ring
  | congr _ he i => exact i.congr (he.left (fun _ s => s))

theorem Series.times (h : Series m n F) (c : ℂ) : Series m n (fun ε s => c * F ε s) :=
  scale (c:=fun _ => c) tendsto_const_nhds h

theorem Series.neg (h : Series m n F) : Series m n (fun ε s => -F ε s) := by
  simpa using h.times (-1)

theorem Series.sub (h : Series m n F) (g : Series m n G) : Series m n (fun ε s => F ε s-G ε s) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

def point (m : ℝ) : Density m (Measure.dirac (0:ℝ)) where
  M _ := m
  x _ := 1/2
  w _ _ := 1
  mass := measurable_const
  arg := measurable_const
  lo := .of_forall fun _ => le_rfl
  mem := .of_forall fun _ => by norm_num
  majorant := ⟨_,integrable_const 1,fun _ _ _ => ⟨aestronglyMeasurable_const,by simp⟩⟩
  lim := .of_forall fun _ => tendsto_const_nhds

theorem Series.one : Series m n (fun _ _ => 1) := by
  have hh := atom (point m) 0 (Nat.zero_le n)
  unfold power Density.val at hh
  simpa [Density.line,point] using hh

theorem Series.zero : Series m n (fun _ _ => 0) := by
  simpa using (one (m:=m) (n:=n)).times 0

theorem Series.at_zero (hm : 0 < m) (h : Series m n F) {s : ℝ} (hs : 0 ≤ s) :
    AtZero fun ε => F ε s := by
  induction h with
  | atom d r _ => exact (d.tendsto r hm hs).const_mul _
  | add _ _ i j => exact i.add j
  | scale hc _ i => exact hc.mul i
  | congr _ h i =>
    dsimp only [AtZero]
    rw [← h.2 s hs]
    exact i.congr' (ev_pos_le_one.mono fun ε ht => h.1 ε ht.1 ht.2 s)

def fromSlot (h : m ≤ m') (a : Slot m') : Density m Spectral.ν where
  M _ := a.mass
  x := X
  w _ := a.coef
  mass := measurable_const
  arg := by unfold X;fun_prop
  lo := .of_forall fun _ => h.trans a.lower
  mem := ae_interval.mono fun _ hx => x_open hx
  majorant := ⟨_,((coef_cont a).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).norm,fun _ _ _ => ⟨(coef_cont a).measurable.aestronglyMeasurable,
      .of_forall fun _ => le_rfl⟩⟩
  lim := .of_forall fun _ => tendsto_const_nhds

theorem slot_eq (h : m ≤ m') (a : Slot m') (ε s : ℝ) :
    a.fn ε s = (s:ℂ) * (fromSlot h a).val 1 ε s := by
  unfold Slot.fn Density.val
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => by
    simp only [Slot.line,Density.line,fromSlot,den,pow_one]; ring)

theorem Series.slot (hm : 0 < m) (h : m ≤ m') (a : Slot m') (hf : Series m n F) :
    Series m (n+1) (fun ε s => F ε s * a.fn ε s) := by
  induction hf with
  | @atom Ω inst μ finite d r j hj =>
    refine (atom (d.fuse (fromSlot h a) r) (r+1) (Nat.succ_le_succ hj)).congr ⟨?_,?_⟩
    · intro ε he hl s
      dsimp only [power]
      rw [d.product _ r he hl,slot_eq h,pow_succ]
      ring
    · intro s hs
      dsimp only [power]
      rw [d.val_mul _ r hm hs,slot_eq h,pow_succ]
      ring
  | add _ _ i j => simpa only [add_mul] using i.add j
  | scale hc _ i => simpa only [mul_assoc] using scale hc i
  | congr _ he i => exact i.congr (he.right _)

theorem Series.bubble (hm : 0 < m) (h : m ≤ m') (hf : Series m n F) (hg : Built m' 1 G) :
    Series m (n+1) (fun ε s => F ε s * G ε s) := by
  induction hg with
  | @base r a hr =>
    interval_cases r
    · simpa [packet] using hf.mono (Nat.le_succ _)
    · simpa [packet] using hf.slot hm h (a 0)
  | add _ _ i j => simpa only [mul_add] using i.add j
  | @scale G c hc _ i =>
    convert scale hc i using 1
    funext ε s
    ring
end
end QED.ChainPilot.Dispersion
end
