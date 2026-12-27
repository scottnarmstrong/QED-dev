/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphHost
public import QED.FourLoop.Groups.LabelsL

/-!
# From the rows of the campaign table to a sum over hosts

`RowsAre j H es xs`: the rows of the list `es` with the label `j` are the graphs of the hosts `H x`
for `x` in `xs`, in order, and the momenta of the hosts are a routing of them (`Routed`).

`raw_eq_sum`: if this holds for the rows with seven, eight and nine vertices, if there are no other
rows with the label `j`, and if the lists together contain every index once, then the amplitude with
the label `j` is the sum of the amplitudes of all hosts `H x`.
-/

@[expose] public section

open QED.WickModel
open QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop
open QED.OrderNine.Campaign.Ledger (roster)
open Complex

namespace QED.FourLoop.Ring

variable {N : ℕ} {ι : Type} {j : Job} {H : ι → Host}

/-- The rows of `es` with the label `j` are the graphs of the listed hosts, in order. -/
def RowsAre (j : Job) (H : ι → Host) (es : List (Entry N)) (xs : List ι) : Prop :=
  List.Forall₂ (fun e x => Routed e (H x)) (es.filter fun r => decide (r.job = j)) xs

theorem RowsAre.append {es es' : List (Entry N)} {xs xs' : List ι} (p : RowsAre j H es xs)
    (q : RowsAre j H es' xs') : RowsAre j H (es ++ es') (xs ++ xs') := by
  unfold RowsAre at p q ⊢
  rw [List.filter_append]
  exact List.rel_append p q

theorem RowsAre.sum {es : List (Entry N)} {xs : List ι} (h : RowsAre j H es xs) (P : Params)
    (D : Ct) (p' p : Momentum) (α β μ : Fin 4) :
    ((es.filter fun r => decide (r.job = j)).map fun e =>
      (e.sign : ℂ) * Graded.contractionValue P (flavors P) D e.row.rep e.row.grad
        (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)).sum =
      (xs.map fun x => jointEnergyFirstIntegral (H x).l (raw P D (H x) p' p (α, β, μ))).sum := by
  unfold RowsAre at h
  generalize es.filter (fun r => decide (r.job = j)) = l at h ⊢
  induction h with
  | nil => rfl
  | cons a _ ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih,
      a.value P D p' p (α, β, μ)]

theorem RowsAre.exists_routed {es : List (Entry N)} {xs : List ι} (h : RowsAre j H es xs) {x : ι}
    (hx : x ∈ xs) : ∃ e : Entry N, Routed e (H x) := by
  unfold RowsAre at h
  generalize es.filter (fun r => decide (r.job = j)) = l at h
  induction h with
  | nil => cases hx
  | cons a _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, a⟩
    · exact ih hx

/-- If the rows with seven, eight and nine vertices give every host, each host is the graph of a
row. -/
theorem exists_routed {l₇ l₈ l₉ : List ι}
    (h₇ : RowsAre j H (roster.rows 7) l₇) (h₈ : RowsAre j H (roster.rows 8) l₈)
    (h₉ : RowsAre j H (roster.rows 9) l₉) {x : ι} (hx : x ∈ l₇ ++ l₈ ++ l₉) :
    ∃ N, ∃ e : Entry N, Routed e (H x) := by
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact ⟨7, h₇.exists_routed hx⟩
    · exact ⟨8, h₈.exists_routed hx⟩
  · exact ⟨9, h₉.exists_routed hx⟩

/-- **The amplitude with the label `j` as a sum over hosts.** -/
theorem raw_eq_sum [Fintype ι] [DecidableEq ι] (hj : j ≠ .unassigned) (hv : j ≠ .V)
    {l₇ l₈ l₉ : List ι}
    (h0 : ∀ n ∈ Finset.range 7, ((roster.rows n).all fun r => !decide (r.job = j)))
    (h₇ : RowsAre j H (roster.rows 7) l₇) (h₈ : RowsAre j H (roster.rows 8) l₈)
    (h₉ : RowsAre j H (roster.rows 9) l₉)
    (hl : (l₇ ++ l₈ ++ l₉).Nodup ∧ ∀ x : ι, x ∈ l₇ ++ l₈ ++ l₉) :
    Campaign.raw (lookup roster) j = ∑ x, graphAmplitude (H x) := by
  rw [by_rows roster hj hv]
  funext P D p' p ε μ
  ext α β
  have hs : (∑ x, graphAmplitude (H x)) P D p' p ε μ α β =
      ∑ x, graphAmplitude (H x) P D p' p ε μ α β := by
    simp only [Finset.sum_apply, Matrix.sum_apply]
  rw [hs]
  simp only [signed, graphAmplitude, Matrix.of_apply]
  rw [← Finset.mul_sum]
  refine congrArg _ ?_
  have hn (n : ℕ) (hn : n ∈ Finset.range 7) : (only roster j).rows n = [] := by
    change (roster.rows n).filter _ = []
    rw [List.filter_eq_nil_iff]
    intro r hr
    simpa using List.all_eq_true.mp (h0 n hn) r hr
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero fun n h => by rw [hn n h]; rfl, zero_add]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h₇.sum { P with ε } D p' p α β μ)
    (h₈.sum { P with ε } D p' p α β μ)) (h₉.sum { P with ε } D p' p α β μ)).trans ?_
  rw [← List.sum_append, ← List.sum_append, ← List.map_append, ← List.map_append,
    ← List.sum_toFinset _ hl.1]
  exact Finset.sum_congr (Finset.eq_univ_iff_forall.mpr fun x => List.mem_toFinset.mpr (hl.2 x))
    fun _ _ => rfl

/-! ### The indices of the graphs -/

/-- The graphs of IV(d): the order of the loop and the place of the external photon. -/
abbrev hostD (x : Fin 6 × Fin 3) : Host := graphD x.1 x.2

/-- The graphs of IV(b): the order of the loop and the internal photon or the counterterm. -/
abbrev hostB : Fin 6 × (Fin 10 ⊕ Fin 4 ⊕ Fin 4) → Host
  | (i, .inl a) => chordB i a
  | (i, .inr (.inl v)) => currentB i v
  | (i, .inr (.inr v)) => massB i v

/-- The graphs of IV(c): the order of the loop and the internal photon or the counterterm. -/
abbrev hostC : Fin 6 × (Fin 8 ⊕ Fin 3 ⊕ Fin 2) → Host
  | (i, .inl a) => chordC i a
  | (i, .inr (.inl v)) => currentC i v
  | (i, .inr (.inr v)) => massC i v

theorem sum_hostD : ∑ x, graphAmplitude (hostD x) = amplitudeIVd := Fintype.sum_prod_type _

theorem sum_hostB : ∑ x, graphAmplitude (hostB x) = amplitudeIVb := by
  rw [Fintype.sum_prod_type, amplitudeIVb]
  simp only [Fintype.sum_sum_type]

theorem sum_hostC : ∑ x, graphAmplitude (hostC x) = amplitudeIVc := by
  rw [Fintype.sum_prod_type, amplitudeIVc]
  simp only [Fintype.sum_sum_type]

end QED.FourLoop.Ring

end
