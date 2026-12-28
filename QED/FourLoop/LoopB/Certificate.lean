/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Limit
public import QED.Algebra.RowCert.Used
public import QED.FourLoop.LoopB.Poles
public import QED.FourLoop.LoopB.Rows

/-!
# Reductions for the eight families from certificates by rows

A table `tab` has the relations between the values of the labels: integration by parts, moves
between sectors, and symmetries. Each of them has to satisfy `OpOne` (for `t = 1`) or `OpFree` (for
every `t > 0`). Two tables with this property are joined with `Tab.nd`. If a certificate by rows
with this table is accepted, then its blocks `l`, a target and master integrals, satisfy an
identity modulo a power of `d - 4`.

* `reduction_one`: at `t = 1`, for all irrational `d > 0`;
* `reduction_free`: for all irrational `d > 0` and all `t > 0`.

The remainder has integer polynomials as coefficients, which do not depend on `d` and `t`. Each of
its labels belongs to one of the families and has numerators with powers at most `0` (`RemLab`),
and it is the seed of a row of the certificate or a label of the blocks (`Rem`). Such a label has
at `d = 4` a pole of order at most `4`. If the common denominator has there a zero of order `r`
and the certificate works modulo `(d - 4)^E` with `r + 4 < E`, then the target minus the
combination of the master integrals, divided by the common denominator, tends to zero for `d → 4`:

* `limit_one`: at `t = 1`;
* `limit_free`: locally uniformly in `t > 0`.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open Filter Topology
open QED.Algebra.RowCert
open QED.DimReg.GaussCert hiding Tab
open QED.Algebra.CompactCert (dgt)
open QED.DimReg.TwoLoopSESector (Irr)

/-- The label belongs to one of the eight families, and the powers of its numerators are at most
`0`. -/
def RemLab (L : ℕ) : Prop := L / 16 ^ 14 < 8 ∧ ∀ a < 14, 11 ≤ a → dgt L a ≤ 6

/-- All labels of the blocks belong to the eight families: the digits are at most `14`, and those
of the numerators at most `6`. -/
def labsOk (l : List (ℕ × Side)) : Bool :=
  l.all fun b => b.2.all fun u => Nat.blt (Nat.div u.1 (Nat.pow 16 14)) 8 &&
    (List.range 14).all fun a => Nat.ble (Nat.mod (Nat.div u.1 (Nat.pow 16 a)) 16)
      (bif Nat.ble 11 a then 6 else 14)

theorem labsOk_sound {l : List (ℕ × Side)} (h : labsOk l = true) {b : ℕ × Side} (hb : b ∈ l)
    {u : ℕ × Poly} (hu : u ∈ b.2) : Lab u.1 := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h b hb) u hu
  rw [Bool.and_eq_true, List.all_eq_true] at h1
  have h2 : ∀ a < 14, dgt u.1 a ≤ bif Nat.ble 11 a then 6 else 14 := fun a ha =>
    Nat.le_of_ble_eq_true (h1.2 a (List.mem_range.2 ha))
  refine ⟨Nat.le_of_ble_eq_true h1.1, fun a ha => (h2 a ha).trans ?_, fun a ha h3 => ?_⟩
  · cases Nat.ble 11 a <;> decide
  · have h4 := h2 a ha
    rwa [Nat.ble_eq_true_of_le h3] at h4

theorem remLab_of_lab {L : ℕ} (h : Lab L) : RemLab L := ⟨h.fam, h.num⟩

variable {tab : Tab} {P : QED.Algebra.RowCert.Box} {l : ℕ → List (ℕ × Side)} {m n : ℕ}
  {r : ℕ → List (List Row)} {s : ℕ → R}

/-- The system of a table for the labels of the eight families. -/
noncomputable abbrev sys (tab : Tab) : Sys := tab.sys zeroLab (16 ^ 14)

/-- **The conditions for one relation of a table at `t = 1`**: the terms fit into the box, the
seeds are labels of the families, and the relation holds. -/
def OpOne (P : QED.Algebra.RowCert.Box) (ok : ℕ → Bool) (T : ℕ → Terms) : Prop :=
  OpFitsAt (16 ^ 14) P Lab ok T ∧ (∀ κ, ok κ = true → RemLab κ) ∧ ∀ d : ℝ, Irr d → 0 < d →
    OpSound (16 ^ 14) (prob.packVal 14 d 1) 1 ((d : ℂ) - 4) ok T

/-- **The conditions for one relation of a table for every `t > 0`.** -/
def OpFree (P : QED.Algebra.RowCert.Box) (ok : ℕ → Bool) (T : ℕ → Terms) : Prop :=
  OpFitsAt (16 ^ 14) P Lab ok T ∧ (∀ κ, ok κ = true → RemLab κ) ∧
    ∀ d t : ℝ, Irr d → 0 < d → 0 < t →
      OpSound (16 ^ 14) (prob.packVal 14 d t) (t : ℂ) ((d : ℂ) - 4) ok T

/-- A relation for every `t > 0` can be used at `t = 1`. -/
theorem OpFree.one {ok : ℕ → Bool} {T : ℕ → Terms} (h : OpFree P ok T) : OpOne P ok T :=
  ⟨h.1, h.2.1, fun d hd h0 => by simpa using h.2.2 d 1 hd h0 one_pos⟩

theorem _root_.QED.Algebra.RowCert.Tab.All.imp {A B : (ℕ → Bool) → (ℕ → Terms) → Prop}
    (hAB : ∀ ok T, A ok T → B ok T) : ∀ {t : Tab}, t.All A → t.All B
  | .nil, _ => trivial
  | .leaf _ _, h => hAB _ _ h
  | .nd _ _, h => ⟨h.1.imp hAB, h.2.imp hAB⟩

theorem fitsAt_of (h : tab.All (OpFitsAt (16 ^ 14) P Lab)) : (sys tab).FitsAt P Lab :=
  ⟨fun o κ ho => (Tab.fitsAt h o κ ho).1, fun o κ ho => (Tab.fitsAt h o κ ho).2⟩

/-- **Reductions at `t = 1`.** -/
theorem reduction_one (h : Checks P (sys tab) l m n r s) (hA : tab.All (OpOne P))
    (hl : ∀ i < m, labsOk (l i) = true) :
    ∃ f : ℕ →₀ Pol2, (∀ L ∈ f.support, Rem (sys tab) l m r L) ∧ ∀ d : ℝ, Irr d → 0 < d →
      ∑ i ∈ Finset.range m, sidesVal P (prob.packVal 14 d 1) 1 ((d : ℂ) - 4) (l i) =
        ((d : ℂ) - 4) ^ P.E * f.sum fun L p => ev 1 ((d : ℂ) - 4) p * prob.packVal 14 d 1 L := by
  obtain ⟨f, h1, h2⟩ := h.reduction_seeds (Ω := {d : ℝ // Irr d ∧ 0 < d})
    (fitsAt_of (hA.imp fun _ _ h => h.1))
    (fun i hi _ hb _ hu => labsOk_sound (hl i hi) hb hu)
    (I := fun ω => prob.packVal 14 ω 1) (x := fun _ => 1) (y := fun ω => ((ω : ℝ) : ℂ) - 4)
    fun ω => Tab.sound (hA.imp fun _ _ h => h.2.2 ω ω.2.1 ω.2.2) fun L hL hz =>
      zeroLab_eq ω.2.1 ω.2.2 one_pos hL hz
  exact ⟨f, h1, fun d hd h0 => h2 ⟨d, hd, h0⟩⟩

/-- **Reductions for every `t > 0`.** The first variable of the polynomials is `t`. -/
theorem reduction_free (h : Checks P (sys tab) l m n r s) (hA : tab.All (OpFree P))
    (hl : ∀ i < m, labsOk (l i) = true) :
    ∃ f : ℕ →₀ Pol2, (∀ L ∈ f.support, Rem (sys tab) l m r L) ∧
      ∀ d t : ℝ, Irr d → 0 < d → 0 < t →
        ∑ i ∈ Finset.range m, sidesVal P (prob.packVal 14 d t) (t : ℂ) ((d : ℂ) - 4) (l i) =
          ((d : ℂ) - 4) ^ P.E *
            f.sum fun L p => ev (t : ℂ) ((d : ℂ) - 4) p * prob.packVal 14 d t L := by
  obtain ⟨f, h1, h2⟩ := h.reduction_seeds (Ω := {w : ℝ × ℝ // Irr w.1 ∧ 0 < w.1 ∧ 0 < w.2})
    (fitsAt_of (hA.imp fun _ _ h => h.1))
    (fun i hi _ hb _ hu => labsOk_sound (hl i hi) hb hu)
    (I := fun ω => prob.packVal 14 ω.1.1 ω.1.2) (x := fun ω => (ω.1.2 : ℂ))
    (y := fun ω => (ω.1.1 : ℂ) - 4)
    fun ω => Tab.sound (hA.imp fun _ _ h => h.2.2 _ _ ω.2.1 ω.2.2.1 ω.2.2.2) fun L hL hz =>
      zeroLab_eq ω.2.1 ω.2.2.1 ω.2.2.2 hL hz
  exact ⟨f, h1, fun d t hd h0 ht => h2 ⟨(d, t), hd, h0, ht⟩⟩

/-- **The labels of the remainder** satisfy the hypothesis `RemLab` of the bound for the poles at
`d = 4`. The seeds of the rows are tested by the certificate, the labels of the blocks by
`labsOk`. -/
theorem remLab_of_rem (hT : ∀ o κ, tab.cond o κ = true → RemLab κ)
    (hl : ∀ i < m, labsOk (l i) = true) {L : ℕ} (hL : Rem (sys tab) l m r L) : RemLab L := by
  rcases hL with ⟨o, -, ho, -⟩ | ⟨i, hi, b, hb, u, hu, rfl⟩
  · exact hT _ _ ho
  · exact remLab_of_lab (labsOk_sound (hl i hi) hb hu)

/-! ### The limit `d → 4` -/

variable {g z : ℕ} {u : ℕ → Side} {ms : ℕ → List (ℕ × ℕ)}

theorem sum_blocks (P : QED.Algebra.RowCert.Box) (I : ℕ → ℂ) (x y : ℂ) (g : ℕ) (u : ℕ → Side)
    (ms : ℕ → List (ℕ × ℕ)) (m : ℕ) :
    ∑ i ∈ Finset.range m, sidesVal P I x y (blocks g (u i) (ms i)) =
      ev x y (P.pol g) * ∑ i ∈ Finset.range m, sideVal I x y (u i) -
        ∑ i ∈ Finset.range m, mastersVal P I x y (ms i) := by
  simp only [sidesVal_blocks, Finset.sum_sub_distrib, Finset.mul_sum]

theorem tendsto_sub_four {l : Filter ℝ} (hl : l ≤ 𝓝 4) :
    Tendsto (fun d : ℝ => (d : ℂ) - 4) l (𝓝 0) := by
  simpa using ((Complex.continuous_ofReal.tendsto 4).mono_left hl).sub_const 4

theorem irr_sub_four {d : ℝ} (hd : Irr d) : (d : ℂ) - 4 ≠ 0 := fun h =>
  hd 4 (by exact_mod_cast sub_eq_zero.1 h)

/-- **The reduction at `t = 1` for `d → 4`.** The common denominator, read off from `g`, has at
`d = 4` a zero of order `z`, and `z + 4 < E`. Then the target is the combination of the master
integrals divided by the common denominator, up to a term that tends to zero. -/
theorem limit_one (h : Checks P (sys tab) (fun i => blocks g (u i) (ms i)) m n r s)
    (hA : tab.All (OpOne P)) (hl : ∀ i < m, labsOk (blocks g (u i) (ms i)) = true)
    (hz : P.low z g = true) (hg : ∑ i ∈ Finset.range P.D, P.digit g i z ≠ 0) (hE : z + 4 < P.E)
    {L : Filter ℝ} (hL : L ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in L, Irr d) :
    Tendsto (fun d : ℝ =>
      ∑ i ∈ Finset.range m, sideVal (prob.packVal 14 d 1) 1 ((d : ℂ) - 4) (u i) -
        (∑ i ∈ Finset.range m, mastersVal P (prob.packVal 14 d 1) 1 ((d : ℂ) - 4) (ms i)) /
          ev 1 ((d : ℂ) - 4) (P.pol g)) L (𝓝 0) := by
  obtain ⟨f, h1, h2⟩ := reduction_one h hA hl
  refine tendsto_sub_div (I := fun d => prob.packVal 14 d 1) (f := f) (x := fun _ => 1)
    (Box.low_sound hz) ?_ hE tendsto_const_nhds (tendsto_sub_four hL)
    (hi.mono fun d => irr_sub_four) (fun M hM => ?_) ?_
  · rw [Box.eval_coeff (by omega)]
    simpa using (by exact_mod_cast hg : ((∑ i ∈ Finset.range P.D, P.digit g i z : ℤ) : ℂ) ≠ 0)
  · obtain ⟨h3, h4⟩ := remLab_of_rem (Tab.seeds (hA.imp fun _ _ h => h.2.1)) hl (h1 M hM)
    exact packPole_at h3 h4 hL hi one_pos
  · filter_upwards [hi, hL (lt_mem_nhds (by norm_num : (0 : ℝ) < 4))] with d hd h0
    rw [← sum_blocks, h2 d hd h0]

/-- **The reduction for `d → 4`, locally uniformly in `t > 0`.** The common denominator, read off
from `g`, has the order `z` in `d - 4`, and its coefficient of `(d - 4)^z` does not vanish at
`t₀`. -/
theorem limit_free (h : Checks P (sys tab) (fun i => blocks g (u i) (ms i)) m n r s)
    (hA : tab.All (OpFree P)) (hl : ∀ i < m, labsOk (blocks g (u i) (ms i)) = true)
    (hz : P.low z g = true) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hg : ∑ i ∈ Finset.range P.D, (P.digit g i z : ℂ) * (t₀ : ℂ) ^ i ≠ 0) (hE : z + 4 < P.E)
    {L : Filter ℝ} (hL : L ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in L, Irr d) :
    Tendsto (fun w : ℝ × ℝ =>
      ∑ i ∈ Finset.range m,
        sideVal (prob.packVal 14 w.1 w.2) (w.2 : ℂ) ((w.1 : ℂ) - 4) (u i) -
        (∑ i ∈ Finset.range m,
          mastersVal P (prob.packVal 14 w.1 w.2) (w.2 : ℂ) ((w.1 : ℂ) - 4) (ms i)) /
          ev (w.2 : ℂ) ((w.1 : ℂ) - 4) (P.pol g)) (L ×ˢ 𝓝 t₀) (𝓝 0) := by
  obtain ⟨f, h1, h2⟩ := reduction_free h hA hl
  have hi' : ∀ᶠ w : ℝ × ℝ in L ×ˢ 𝓝 t₀, Irr w.1 := tendsto_fst.eventually hi
  refine tendsto_sub_div (I := fun w : ℝ × ℝ => prob.packVal 14 w.1 w.2) (f := f)
    (Box.low_sound hz) (x₀ := (t₀ : ℂ)) ?_ hE
    ((Complex.continuous_ofReal.tendsto t₀).comp tendsto_snd)
    ((tendsto_sub_four hL).comp tendsto_fst)
    (hi'.mono fun w => irr_sub_four) (fun M hM => ?_) ?_
  · rwa [Box.eval_coeff (by omega)]
  · obtain ⟨h3, h4⟩ := remLab_of_rem (Tab.seeds (hA.imp fun _ _ h => h.2.1)) hl (h1 M hM)
    exact packPole h3 h4 hL hi ht₀
  · filter_upwards [hi', tendsto_fst.eventually (hL (lt_mem_nhds (by norm_num : (0 : ℝ) < 4))),
      tendsto_snd.eventually (lt_mem_nhds ht₀)] with w hd h0 ht
    rw [← sum_blocks, h2 w.1 w.2 hd h0 ht]

end QED.FourLoop.LoopB.Families
