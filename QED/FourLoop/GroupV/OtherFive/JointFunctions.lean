/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointLayout
public import QED.FourLoop.GroupV.SetValue

/-!
# Reading a path function on the shell

One list of triples gives both the row away from the shell and its
coefficients on the shell. Each triple gives a label, a power of z
and a signed integer multiplier. A numerator of degree r contributes
the divisor 2^r to both readings.
-/

open Finset Filter Topology
open QED.DimReg.GaussCert
open QED.Algebra.CompactCert (dgt)
open QED.Algebra.RowCert (Poly)
open QED.FourLoop.SetThree.Num (toFour)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- The same seed test for ordinary functions and functions with numerators of either degree. -/
def seedTest (κ : ℕ) : Bool :=
  Nat.blt (κ / 16 ^ 14) 17 && (List.range 14).all fun a =>
    Nat.ble 1 (dgt κ a) && Nat.ble (dgt κ a) 14 && (Nat.blt a 11 || Nat.ble (dgt κ a) 6)

/-- A successful test gives both the seed and the membership needed in the shell sum. -/
theorem seedTest_sound {κ : ℕ} (h : seedTest κ = true) :
    (∃ k : Fin 17, prob.Seed 14 k κ) ∧ κ ∈ hostLabels := by
  simp only [seedTest, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    Nat.blt_eq, Nat.ble_eq] at h
  refine ⟨⟨⟨_, h.1⟩, rfl, fun a ha => (h.2 a ha).1, fun a ha h1 => ?_⟩,
    mem_hostLabels.2 ⟨h.1, fun a ha h1 => (h.2 a ha).2.resolve_left (not_lt.2 h1)⟩⟩
  rw [sec_N ⟨_, h.1⟩] at h1
  exact (h.2 a ha).2.resolve_left (not_lt.2 h1)

/-- The host expansions of the functions and the tests of their packed labels. -/
structure Family (n : ℕ) where
  terms : Fin n → List (ℕ × ℕ × ℤ)
  power : Fin n → ℕ
  tests : ∀ i, (terms i).all (fun u => seedTest u.1) = true

namespace Family

variable {n : ℕ} (D : Family n)

/-- The division needed to recover the actual scalar products. -/
def den (i : Fin n) : ℕ := 2 ^ D.power i

/-- The unscaled row, with coefficients depending on z. -/
def side (i : Fin n) : QED.Algebra.RowCert.Side :=
  (D.terms i).map fun u => (u.1, [(u.2.1, 0, u.2.2)])

/-- The label coefficient at z = 1, with the division already applied. -/
def q (i : Fin n) (y : ℕ) : ℚ :=
  ((D.terms i).map fun u => if u.1 = y then (u.2.2 : ℚ) else 0).sum / D.den i

/-- The real part of the normalized combination in the limit in the dimension. -/
noncomputable def value (t : ℝ) (i : Fin n) : ℝ :=
  limUnder toFour fun d => (Path.sideVal (D.side i) d (1 - t)).re / D.den i

/-- The limit on the mass shell is required for every final integral. -/
def OnShell (i : Fin n) : Prop :=
  ∃ L : ℝ, Tendsto (fun d => Path.sideVal (D.side i) d 1 / D.den i) toFour (𝓝 (L : ℂ))

/-- The data of the path require no choice of a solution of the equations. -/
noncomputable def family : PathFamily n where
  fn := D.side
  dn := D.den
  pos _ := Nat.pow_pos (by decide)
  seed i u hu := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact (seedTest_sound (List.all_eq_true.1 (D.tests i) v hv)).1
  G := D.value
  lim _ _ _ _ h := h.limUnder_eq

/-- Sum all triples with each label before evaluating that label. -/
private theorem sum_labels (l : List (ℕ × ℕ × ℤ)) (K : Finset ℕ)
    (hK : ∀ u ∈ l, u.1 ∈ K) (v : ℕ → ℂ) :
    ∑ y ∈ K, (((l.map fun u => if u.1 = y then (u.2.2 : ℚ) else 0).sum : ℚ) : ℂ) *
      v y = (l.map fun u => (u.2.2 : ℂ) * v u.1).sum := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul, sum_add_distrib]
    rw [ih fun z hz => hK z (List.mem_cons_of_mem _ hz)]
    rw [sum_eq_single_of_mem u.1 (hK u List.mem_cons_self) fun y _ h => by
      rw [ite_eq_right (Ne.symm h)]; simp]
    simp

/-- The two ways of reading the same triples agree on the mass shell. -/
theorem sum_shell (i : Fin n) (d : ℝ) :
    ∑ y ∈ hostLabels, (D.q i y : ℂ) * Relations.val d y =
      Path.sideVal (D.side i) d 1 / D.den i := by
  have hK : ∀ u ∈ D.terms i, u.1 ∈ hostLabels := fun u hu =>
    (seedTest_sound (List.all_eq_true.1 (D.tests i) u hu)).2
  simp only [q, Rat.cast_div, div_mul_eq_mul_div, ← sum_div, Rat.cast_natCast]
  rw [sum_labels (D.terms i) hostLabels hK (Relations.val d)]
  refine congrArg (fun a : ℂ => a / D.den i) ?_
  rw [Path.sideVal, side, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  simp [Relations.val, Path.pv, Poly.eval]

/-- A complex shell limit identifies the value used by the numerical row. -/
theorem tendsto_final {i : Fin n} (h : D.OnShell i) :
    Tendsto (fun d => ∑ y ∈ hostLabels, (D.q i y : ℂ) * Relations.val d y)
      toFour (𝓝 (D.value 0 i : ℂ)) := by
  obtain ⟨L, hL⟩ := h
  have hv : D.value 0 i = L := by
    have h := (Complex.continuous_re.tendsto _).comp hL
    apply Filter.Tendsto.limUnder_eq
    simpa only [Function.comp_def, Complex.div_natCast_re, Complex.ofReal_re, sub_zero] using h
  rw [hv]
  exact hL.congr fun d => (D.sum_shell i d).symm

/-- A certificate for a raw integral can supply its normalized shell limit. -/
theorem onShell_of_integral {i : Fin n} {X : ℝ → ℂ} {L : ℝ}
    (h : ∀ᶠ d in toFour, Path.sideVal (D.side i) d 1 = X d)
    (hX : Tendsto X toFour (𝓝 (L : ℂ))) : D.OnShell i := by
  refine ⟨L / D.den i, ?_⟩
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  exact (hX.div_const (D.den i : ℂ)).congr' (h.mono fun _ hd =>
    congrArg (fun z : ℂ => z / D.den i) hd.symm)

end Family

/-- The coefficients of a finite readout have no negative powers by construction. -/
def coefficient (c : ℕ → ℕ → ℚ) (k : ℕ) (j : ℤ) : ℚ :=
  if j < 0 then 0 else c k j.toNat

/-- All 283 shell values, even when the coefficient of order zero vanishes. -/
def Shell {n : ℕ} (D : Family n) (f : Fin 857 → Fin n) : Prop :=
  ∀ k ∈ range 283, D.OnShell (f (shellSlot k))

/-- The single readout of the relation table in terms of the functions on the shell. -/
noncomputable def readout {n : ℕ} (D : Family n) (f : Fin 857 → Fin n)
    (c : ℕ → ℕ → ℚ) (h : Shell D f) : FinalIntegrals D.family where
  I := range 283
  q k := D.q (f (shellSlot k))
  cof := coefficient c
  loc k := f (shellSlot k)
  neg _ _ _ hj := ite_eq_left hj
  shell k hk := ⟨_, D.tendsto_final (h k hk), fun _ => rfl⟩

end QED.FourLoop.GroupV.OtherFive
