/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenPower

/-!
# A common Wick shift for all positions on an open electron line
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
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

structure Safe (Q : Params) (b : Fin L → ℝ) : Prop where
  mass : 0 < Q.m
  down : ∀ j, b j < 0
  low : ∀ j, -b j < Q.mγ
  high : ∀ j, -b j < Q.Λ
  total : -Q.m < ∑ j, b j

def tilt (Q : Params) (L : ℕ) : ℝ := min (min Q.mγ Q.Λ) (Q.m / ((L:ℝ) + 1)) / 2

theorem tilt_safe (Q : Params) (hm : 0 < Q.m) (hg : 0 < Q.mγ) (hu : 0 < Q.Λ) (L : ℕ) :
    Safe Q (fun _ : Fin L => -tilt Q L) := by
  have ht : 0 < tilt Q L := by unfold tilt; positivity
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ : (2 * tilt Q L ≤ Q.mγ ∧ 2 * tilt Q L ≤ Q.Λ) ∧
      2 * tilt Q L ≤ Q.m / ((L:ℝ) + 1) := by
    rw [← le_min_iff,← le_min_iff,tilt]
    exact le_of_eq (by ring)
  refine ⟨hm,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith,?_⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hk := (le_div_iff₀ (by positivity)).mp h₃
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) ht.le]

namespace Standard
variable (h : Standard C) (d : Fin L ≃ PhotonLine C) (O : OpenData C L)

include h

theorem covered (f : FermionLine C) : ∃ j, row d (.inl f) j = 1 := by
  obtain ⟨i,rfl⟩ := h.bij.2 f
  have hc := (irreducible h.hk (by omega) h.std).mp h.one
  obtain ⟨a,ha,he⟩ := hc i.castSucc (by simp)
  rcases h.coverage d a with rfl|⟨j,rfl|rfl⟩
  · simp [h.ext_in] at he
  · rw [apply_inr_photonLine] at he
    have hb : i.castSucc < (d j).head.1 := by simpa using he
    exact ⟨j,by simp [row,tube,h.head_at,ha,hb]⟩
  · rw [apply_inr_head] at he
    have hb : i.castSucc < (d j).1.1 := by simpa using he
    exact (lt_irrefl _ (lt_of_le_of_lt ha (hb.trans (h.ordered (d j))))).elim

theorem open_gap (Q : Params) (side : Fin n → Bool) {b : Fin L → ℝ}
    (ho : O.phot = d) (hb : Safe Q b) : (projLines O Q (row d) side).Gap b := by
  rintro (i|⟨j,t⟩)
  · simp only [ProjLines.off,projLines,Sum.elim_inl,restMomentum,Matrix.cons_val_zero]
    let w := fun c => (row d (.inl (O.line i)) c:ℝ) * b c
    have hw (c) : b c ≤ w c ∧ w c ≤ 0 := by
      have := (hb.down c).le
      simp only [w,row,tube]
      split_ifs <;> simp [this]
    have hu : -Q.m < ∑ c, w c :=
      hb.total.trans_le (Finset.sum_le_sum fun c _ => (hw c).1)
    have hv : ∑ c, w c < 0 := by
      obtain ⟨j,hj⟩ := h.covered d (O.line i)
      refine Finset.sum_neg' (fun c _ => (hw c).2) ⟨j,Finset.mem_univ _,?_⟩
      simpa [w,hj] using hb.down j
    change ((∑ c, w c) + Q.m)^2 < _
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  · simp only [ProjLines.off,projLines,Sum.elim_inr,ho,photon_row,apply_ite (Int.cast : ℤ → ℝ),
      Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
      ↓reduceIte,Pi.zero_apply,add_zero]
    rw [← neg_sq]
    exact pow_lt_pow_left₀ (by split_ifs; exact hb.high j; exact hb.low j)
      (neg_nonneg.mpr (hb.down j).le) (by decide)

end Standard

end
end QED.OpenCatalogue.Routing
end
