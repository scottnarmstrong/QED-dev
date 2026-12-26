/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenCuts

/-!
# Integral lifting for interval columns with arbitrary additional unit rows
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
namespace Intervals
variable {J : Type}

abbrev Label (n : ℕ) (J : Type) := Fin n ⊕ J
variable (l u : J → Fin (n+1))
def rows [DecidableEq J] : Label n J → J → ℤ :=
  Sum.elim (fun t c => tube (l c) (u c) t.castSucc) fun j c => if j = c then 1 else 0

def pref (w : Label n J → ℤ) (v : Fin (n+1)) :=
  ∑ i : Fin n, if i.castSucc < v then w (.inl i) else 0

theorem pref_zero (w : Label n J → ℤ) : pref w 0 = 0 := by simp [pref]

theorem step (w : Label n J → ℤ) (t : Fin n) :
    pref w t.succ = pref w t.castSucc + w (.inl t) := by
  have he (i : Fin n) :
      (if i.castSucc < t.succ then w (.inl i) else 0) =
      (if i.castSucc < t.castSucc then w (.inl i) else 0) + (if i=t then w (.inl i) else 0) := by
    simp only [Fin.lt_def,Fin.val_succ,Fin.val_castSucc,← Fin.val_inj]
    split_ifs <;> omega
  simp only [pref,he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

theorem applied [Fintype J] [DecidableEq J] (hu : ∀ c, l c ≤ u c) (w : Label n J → ℤ) (c : J) :
    (∑ i, w i * rows l u i c) = pref w (u c) - pref w (l c) + w (.inr c) := by
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [pref,pref,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hu c
    simp only [rows,Sum.elim_inl,tube]
    split_ifs <;> omega
  · simp [rows]

/-- Round only the partial sums. A chord with no selected unit row then
has the required integer increment automatically. -/
def rounded (w : Label n J → ℤ) (d : ℤ) (x : J → ℤ) : Label n J → ℤ :=
  Sum.elim (fun i => pref w i.succ / d - pref w i.castSucc / d)
    (fun c => x c - (pref w (u c) / d - pref w (l c) / d))

theorem pref_rounded (w : Label n J → ℤ) (d : ℤ) (x : J → ℤ) (v : Fin (n+1)) :
    pref (rounded l u w d x) v = pref w v / d := by
  induction v using Fin.induction with
  | zero => simp [pref_zero]
  | succ i ih =>
    rw [step,ih]
    simp only [rounded,Sum.elim_inl]
    abel

theorem lift [Fintype J] [DecidableEq J] (hu : ∀ c, l c ≤ u c) (w : Label n J → ℤ) {d : ℤ} (hd : d ≠ 0) (x : J → ℤ)
    (hw : ∀ c, ∑ i, w i * rows l u i c = d * x c) :
    (∀ i, w i = 0 → rounded l u w d x i = 0) ∧
    (∀ c, ∑ i, rounded l u w d x i * rows l u i c = x c) := by
  constructor
  · rintro (t|c) hi
    · simp [rounded,step,hi]
    · have ht := hw c
      rw [applied l u hu,hi,add_zero] at ht
      have he : pref w (u c) = pref w (l c) + d * x c := by omega
      simp only [rounded,Sum.elim_inr,he,Int.add_mul_ediv_left _ _ hd]
      abel
  · intro c
    rw [applied l u hu,pref_rounded,pref_rounded]
    simp only [rounded,Sum.elim_inr]
    abel

end Intervals

end
end QED.OpenCatalogue.Routing
end
