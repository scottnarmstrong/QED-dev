/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphKernel
public import QED.FourLoop.SetFour.GraphDifference

/-!
# The difference of two loop masses as a sum of rational integrands

For one flavour the integral over the momentum of a loop with four vertices diverges
logarithmically. So the electron loop is subtracted from the loop of each flavour, one line at a
time (`GraphDifference`). Here this is done for the kernel of a graph at complex loop momenta, with
the result in the form of `Integrand`:

* `loopKer`: the kernel of a graph with arbitrary matrices for the lines of the loop;
* `piece`: the loop with the mass `m` before the line `s`, the mass `M` after it, and at `s` one of
  the two parts of the difference of the propagators;
* `hostKer_sub`: the difference of two kernels is the sum of the pieces;
* `pieceIntegrand`: a piece as an `Integrand`, for a graph which has five bases when the line `s`
  counts twice, and `loopKer_piece`: its entries;
* `Integrand.addLine`: one scalar denominator more on any line;
* `gap_piece`, `Integrand.gap_addLine`: the admissible shifts of the energies are those of the
  graph.
-/

@[expose] public section

open QED.WickModel QED.PowerCounting
open QED.OrderNine
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Linear realize)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.Algebra.DiracTrace (slashV)
open QED.ChainProof.RepsIntBB (cv dotC slashC numC denC epC phC)

open QED.ChainProof.SetECtProj
open Complex MeasureTheory

namespace QED.FourLoop.Ring

/-! ### The difference of two loops of any length -/

/-- The lines before `s` from `S'`, the line `s` from `Δ`, the lines after `s` from `S`. -/
def splice {n : ℕ} (S S' Δ : Fin n → Mat) (s j : Fin n) : Mat :=
  if j < s then S' j else if j = s then Δ j else S j

theorem ringProd_succ {n : ℕ} (N S : Fin (n + 1) → Mat) : ringProd N S =
    N 0 * S 0 * ringProd (fun j => N j.succ) fun j => S j.succ := by
  simp [ringProd, List.ofFn_succ]

/-- **The difference of two loops**, one line at a time. The differences of the lines are sums of
parts. -/
theorem ringProd_splice {κ : Type*} [Fintype κ] : ∀ (n : ℕ) (N S S' : Fin n → Mat)
    (Δ : κ → Fin n → Mat), (∀ j, S j - S' j = ∑ k, Δ k j) →
    ringProd N S - ringProd N S' = ∑ s, ∑ k, ringProd N (splice S S' (Δ k) s)
  | 0, _, _, _, _, _ => by simp [ringProd]
  | n + 1, N, S, S', Δ, h => by
    have ih := ringProd_splice n (fun j => N j.succ) (fun j => S j.succ) (fun j => S' j.succ)
      (fun k j => Δ k j.succ) fun j => h j.succ
    have h0 (k : κ) : ringProd N (splice S S' (Δ k) 0) =
        N 0 * Δ k 0 * ringProd (fun j => N j.succ) fun j => S j.succ := by
      rw [ringProd_succ]
      simp [splice, Fin.succ_ne_zero]
    have h1 (k : κ) (s : Fin n) : ringProd N (splice S S' (Δ k) s.succ) =
        N 0 * S' 0 * ringProd (fun j => N j.succ)
          (splice (fun j => S j.succ) (fun j => S' j.succ) (fun j => Δ k j.succ) s) := by
      rw [ringProd_succ]
      refine congrArg₂ (· * ·) (by simp [splice]) (congrArg _ (funext fun j => ?_))
      simp only [splice, Fin.succ_lt_succ_iff, Fin.succ_inj]
    rw [Fin.sum_univ_succ]
    simp only [h0, h1, ← Finset.mul_sum, ← Finset.sum_mul, ← ih, ← h]
    rw [ringProd_succ N S, ringProd_succ N S']
    noncomm_ring

/-! ### The kernel with arbitrary matrices for the loop -/

section Kernel

variable (H : Host) (X : Params) (ε : ℝ) (v : Fin H.l → Fin 4 → ℂ) (p' p : Fin 4 → ℝ)

/-- The kernel `hostKer` with the matrices `E` for the lines of the loop. -/
noncomputable def loopKer (E : Fin (H.c + 1) → Mat) (μ : Id) : Mat :=
  Mixed.norm H.l • ∑ d : Fin H.b → Id,
    ((ringProd (fun j => siteK X.e μ d (H.ringRule j)) E).trace *
      ∏ j, (1 / I) * phC X.mγ X.Λ ε (momC p' p v (H.light j)) (tipIndex d (H.start j))
        (tipIndex d (H.stop j))) •
    lineProd H.m (fun j => siteK X.e μ d (H.rule j))
      fun j => (1 / I) • epC X.m ε (momC p' p v (H.electron j))

/-- The propagators of the loop. -/
noncomputable def loopProp (M : ℝ) (j : Fin (H.c + 1)) : Mat :=
  (1 / I) • epC M ε (momC p' p v (H.ring j))

theorem hostKer_eq_loopKer (M : ℝ) (μ : Id) :
    hostKer H X M ε v p' p μ = loopKer H X ε v p' p (loopProp H ε v p' p M) μ := rfl

/-- The two parts of the difference of the propagators with the masses `M` and `m`. -/
noncomputable def jump (m M : ℝ) (two : Bool) (j : Fin (H.c + 1)) : Mat :=
  let k := momC p' p v (H.ring j)
  if two then (((m ^ 2 - M ^ 2 : ℝ) : ℂ) * (denC M ε k)⁻¹) • loopProp H ε v p' p m j
  else ((1 / I) * ((M - m : ℝ) : ℂ) * (denC M ε k)⁻¹) • 1

/-- **A piece of the difference** of two loops. -/
noncomputable def piece (m M : ℝ) (s : Fin (H.c + 1)) (two : Bool) : Fin (H.c + 1) → Mat :=
  splice (loopProp H ε v p' p M) (loopProp H ε v p' p m) (jump H ε v p' p m M two) s

variable {H X ε v p' p}

theorem loopProp_sub {m M : ℝ} {j : Fin (H.c + 1)} (h : denC M ε (momC p' p v (H.ring j)) ≠ 0)
    (h' : denC m ε (momC p' p v (H.ring j)) ≠ 0) :
    loopProp H ε v p' p M j - loopProp H ε v p' p m j =
      ∑ two, jump H ε v p' p m M two j := by
  rw [Fintype.sum_bool]
  simp only [jump, loopProp, epC, numC, ite_true, Bool.false_eq_true, ite_false]
  have e : ((m ^ 2 - M ^ 2 : ℝ) : ℂ) = denC m ε (momC p' p v (H.ring j)) -
      denC M ε (momC p' p v (H.ring j)) := by
    simp only [denC]
    push_cast
    ring
  rw [e]
  generalize denC M ε (momC p' p v (H.ring j)) = x at h ⊢
  generalize denC m ε (momC p' p v (H.ring j)) = y at h' ⊢
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The difference of the kernels for two loop masses** is the sum of the pieces, where no
denominator of the loop vanishes. -/
theorem hostKer_sub {m M : ℝ} (h : ∀ j, denC M ε (momC p' p v (H.ring j)) ≠ 0)
    (h' : ∀ j, denC m ε (momC p' p v (H.ring j)) ≠ 0) (μ : Id) :
    hostKer H X M ε v p' p μ - hostKer H X m ε v p' p μ =
      ∑ s, ∑ two, loopKer H X ε v p' p (piece H ε v p' p m M s two) μ := by
  have e (N : Fin (H.c + 1) → Mat) := congrArg Matrix.trace
    (ringProd_splice _ N _ _ (jump H ε v p' p m M) fun j => loopProp_sub (h j) (h' j))
  simp only [Matrix.trace_sub, Matrix.trace_sum] at e
  simp only [hostKer_eq_loopKer, loopKer, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_smul,
    ← sub_mul, e, ← Finset.smul_sum]
  congr 1
  simp only [Finset.sum_mul, Finset.sum_smul, piece]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

/-- The sum over the flavours as a sum of pieces, if the coefficients have the sum zero. -/
theorem sum_hostKer {F : Type*} [Fintype F] {c : F → ℂ} (hc : ∑ f, c f = 0) {m : ℝ} {M : F → ℝ}
    (h : ∀ f j, denC (M f) ε (momC p' p v (H.ring j)) ≠ 0)
    (h' : ∀ j, denC m ε (momC p' p v (H.ring j)) ≠ 0) (μ α β : Id) :
    ∑ f, c f * hostKer H X (M f) ε v p' p μ α β =
      ∑ f, ∑ s, ∑ two, c f * loopKer H X ε v p' p (piece H ε v p' p m (M f) s two) μ α β := by
  have e (f : F) : hostKer H X (M f) ε v p' p μ α β = hostKer H X m ε v p' p μ α β +
      ∑ s, ∑ two, loopKer H X ε v p' p (piece H ε v p' p m (M f) s two) μ α β := by
    have := congrFun (congrFun (hostKer_sub (X := X) (h f) h' μ) α) β
    simp only [Matrix.sub_apply, Matrix.sum_apply] at this
    rw [← this]
    ring
  rw [Finset.sum_congr rfl fun f _ => congrArg (c f * ·) (e f)]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hc, zero_mul, zero_add,
    Finset.mul_sum]

end Kernel

/-! ### The numerators -/

section Numer

variable {L : ℕ} {ι : Type*} [Fintype ι] {S : ProjLines L ι} {a : Fin 3}

/-- The numerator of an electron line with the momentum of the denominator `x`. -/
noncomputable def lineNum (S : ProjLines L ι) (a : Fin 3) (t : ℂ) (w : Fin L → Fin 4 → ℂ)
    (A : ℝ) (x : ι) : Mat := (-(1 / I)) • slashV (S.qx a t w x) + ((1 / I) * A) • 1

theorem numer_loop {m c : ℕ} [DecidableEq ι] {δ : Type*} [Fintype δ] (K : ℂ) (A : ℝ)
    (R : δ → Fin c → Mat) (z : δ → ℂ) (N : δ → Fin (m + 1) → Mat)
    {E : ℂ → (Fin L → Fin 4 → ℂ) → Fin c → Mat} {e : Fin c → ι → ℕ}
    (hE : ∀ s, S.NumerM a (fun t w => E t w s) (e s)) (g : Fin m → ι) (i j : Fin 4) :
    S.Numer a (fun t w => K * ∑ d, ((ringProd (R d) (E t w)).trace * z d) *
      lineProd m (N d) (fun s => lineNum S a t w A (g s)) i j)
      (∑ s, e s + ∑ s, Pi.single (g s) 1) := by
  refine (ProjLines.Numer.sum _ fun d => ?_).const_mul _
  have h1 := numer_trace (numerM_ring (S := S) (a := a) c
    (fun s => ProjLines.NumerM.const (R d s)) hE)
  have h2 := numerM_line (S := S) (a := a) m (fun s => ProjLines.NumerM.const (N d s))
    (fun s => ProjLines.NumerM.slash (-(1 / I)) ((1 / I) * A) (g s)) i j
  exact ((h1.mul (ProjLines.Numer.const (z d))).mul h2).mono (le_of_eq (by rw [add_zero]))

end Numer

/-- The denominators of a piece. -/
abbrev PieceIx (H : Host) : Bool → Type
  | false => Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool
  | true => (Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool) ⊕ Unit

instance (H : Host) : ∀ two, Fintype (PieceIx H two)
  | false => inferInstanceAs (Fintype (Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool))
  | true => inferInstanceAs (Fintype ((Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool) ⊕ Unit))

noncomputable def pieceLines (H : Host) (s : Fin (H.c + 1)) (m M μ Λ : ℝ) :
    (two : Bool) → ProjLines H.l (PieceIx H two)
  | false => firstLines H s m M μ Λ
  | true => secondLines H s m M μ Λ

def pieceDeg (H : Host) (s : Fin (H.c + 1)) : (two : Bool) → PieceIx H two → ℕ
  | false => firstDeg H s
  | true => Sum.elim (hostDeg H) fun _ => 0

/-- The numerators of the lines of the loop. The momenta are those of `hostLines`, which do not
depend on the masses. -/
noncomputable def pieceNum (H : Host) (X : Params) (M : ℝ) (s : Fin (H.c + 1)) (two : Bool)
    (a : Fin 3) (t : ℂ) (w : Fin H.l → Fin 4 → ℂ) : Fin (H.c + 1) → Mat :=
  let N := fun A j => lineNum (hostLines H X.m M X.mγ X.Λ) a t w A (.inr (.inl j))
  splice (N M) (N X.m) (fun j => if two then ((X.m ^ 2 - M ^ 2 : ℝ) : ℂ) • N X.m j
    else ((1 / I) * ((M - X.m : ℝ) : ℂ)) • 1) s

/-- The numerator of an entry with the matrices `E` for the lines of the loop. -/
noncomputable def loopNum (H : Host) (X : Params) (a : Fin 3) (μ i j : Fin 4) (t : ℂ)
    (w : Fin H.l → Fin 4 → ℂ) (E : Fin (H.c + 1) → Mat) : ℂ :=
  let S := hostLines H X.m X.m X.mγ X.Λ
  Mixed.norm H.l * ∑ d : Fin H.b → Id,
    ((ringProd (fun s => siteK X.e μ d (H.ringRule s)) E).trace *
      ∏ s : Fin H.w, (1 / I) *
        ((Minkowski.metric (tipIndex d (H.start s)) (tipIndex d (H.stop s)) : ℂ) *
          ((X.Λ : ℂ) ^ 2 - (X.mγ : ℂ) ^ 2))) *
    lineProd H.m (fun s => siteK X.e μ d (H.rule s)) (fun s => lineNum S a t w X.m (.inl s)) i j

section

variable (H : Host) (X : Params) (M : ℝ) (s : Fin (H.c + 1)) (a : Fin 3)

theorem lineNum_first (M' : ℝ) (t : ℂ) (w : Fin H.l → Fin 4 → ℂ) (A : ℝ) (x) :
    lineNum (hostLines H X.m M' X.mγ X.Λ) a t w A x =
      lineNum (firstLines H s X.m M X.mγ X.Λ) a t w A x := rfl

theorem lineNum_second (M' : ℝ) (t : ℂ) (w : Fin H.l → Fin 4 → ℂ) (A : ℝ) (x) :
    lineNum (hostLines H X.m M' X.mγ X.Λ) a t w A x =
      lineNum (secondLines H s X.m M X.mγ X.Λ) a t w A (.inl x) := rfl

theorem numerM_lineNum {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ProjLines L ι)
    (A : ℝ) (x : ι) : S.NumerM a (fun t w => lineNum S a t w A x) (Pi.single x 1) :=
  ProjLines.NumerM.slash _ _ x

theorem numerM_first (r : Fin (H.c + 1)) : (firstLines H s X.m M X.mγ X.Λ).NumerM a
    (fun t w => pieceNum H X M s false a t w r)
      (if r = s then 0 else Pi.single (.inr (.inl r)) 1) := by
  rcases lt_trichotomy r s with h | h | h
  · simp only [pieceNum, splice, h, ite_true, h.ne, ite_false, lineNum_first H X M s]
    exact numerM_lineNum a _ _ _
  · subst h
    simp only [pieceNum, splice, lt_irrefl, ite_true, ite_false, Bool.false_eq_true]
    exact ProjLines.NumerM.const _
  · simp only [pieceNum, splice, h.not_gt, h.ne', ite_false, lineNum_first H X M s]
    exact numerM_lineNum a _ _ _

theorem numerM_second (r : Fin (H.c + 1)) : (secondLines H s X.m M X.mγ X.Λ).NumerM a
    (fun t w => pieceNum H X M s true a t w r) (Pi.single (.inl (.inr (.inl r))) 1) := by
  rcases lt_trichotomy r s with h | h | h
  · simp only [pieceNum, splice, h, ite_true, lineNum_second H X M s]
    exact numerM_lineNum a _ _ _
  · subst h
    simp only [pieceNum, splice, lt_irrefl, ite_true, ite_false, lineNum_second H X M r]
    intro i j
    exact (numerM_lineNum a _ X.m _ i j).const_mul _
  · simp only [pieceNum, splice, h.not_gt, h.ne', ite_false, lineNum_second H X M s]
    exact numerM_lineNum a _ _ _

theorem deg_first (x) : (∑ r : Fin (H.c + 1), (if r = s then 0 else Pi.single (.inr (.inl r)) 1) +
    ∑ r : Fin H.m, Pi.single (.inl r) 1 :
      Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool → ℕ) x = firstDeg H s x := by
  have e (r : Fin (H.c + 1)) (y : Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool) :
      (if r = s then 0 else Pi.single (.inr (.inl r)) 1 :
        Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool → ℕ) y =
          if y = .inr (.inl r) then (if r = s then 0 else 1) else 0 := by
    by_cases h : r = s <;> simp [h, Pi.single_apply]
  simp only [Pi.add_apply, Finset.sum_apply, e, Pi.single_apply]
  rcases x with x | x | x <;> simp [firstDeg]

theorem deg_second (x) : (∑ r : Fin (H.c + 1), Pi.single (.inl (.inr (.inl r))) 1 +
    ∑ r : Fin H.m, Pi.single (.inl (.inl r)) 1 :
      (Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool) ⊕ Unit → ℕ) x =
        (Sum.elim (hostDeg H) fun _ => 0) x := by
  simp only [Pi.add_apply, Finset.sum_apply, Pi.single_apply]
  rcases x with (x | x | x) | x <;> simp [hostDeg]

theorem numer_first (μ i j : Fin 4) : (firstLines H s X.m M X.mγ X.Λ).Numer a
    (fun t w => loopNum H X a μ i j t w (pieceNum H X M s false a t w)) (firstDeg H s) := by
  simp only [loopNum, lineNum_first H X M s]
  exact (numer_loop _ X.m _ _ _ (numerM_first H X M s a) (fun r => .inl r) i j).mono
    fun x => (deg_first H s x).le

theorem numer_second (μ i j : Fin 4) : (secondLines H s X.m M X.mγ X.Λ).Numer a
    (fun t w => loopNum H X a μ i j t w (pieceNum H X M s true a t w))
      (Sum.elim (hostDeg H) fun _ => 0) := by
  simp only [loopNum, lineNum_second H X M s]
  exact (numer_loop _ X.m _ _ _ (numerM_second H X M s a) (fun r => .inl (.inl r)) i j).mono
    fun x => (deg_second H x).le

theorem numer_piece (two : Bool) (μ i j : Fin 4) :
    (pieceLines H s X.m M X.mγ X.Λ two).Numer a
      (fun t w => loopNum H X a μ i j t w (pieceNum H X M s two a t w)) (pieceDeg H s two) :=
  match two with
  | false => numer_first H X M s a μ i j
  | true => numer_second H X M s a μ i j

end

theorem powerCount_piece {H : Host} {s : Fin (H.c + 1)}
    (h : Packed (lineRow H) (decaysAt H 1 s)) (m M μ Λ : ℝ) :
    ∀ two, (pieceLines H s m M μ Λ two).PowerCount (pieceDeg H s two)
  | false => powerCount_firstLines h m M μ Λ
  | true => powerCount_secondLines h m M μ Λ

/-- **A piece of the difference as an integrand.** -/
noncomputable def pieceIntegrand (H : Host) (X : Params) (M : ℝ) (s : Fin (H.c + 1)) (two : Bool)
    (h : Packed (lineRow H) (decaysAt H 1 s)) : Integrand where
  L := H.l
  ι := PieceIx H two
  lines := pieceLines H s X.m M X.mγ X.Λ two
  deg := pieceDeg H s two
  num a μ i j t w := loopNum H X a μ i j t w (pieceNum H X M s two a t w)
  numer a := numer_piece H X M s a two
  power := powerCount_piece h _ _ _ _ two

theorem gap_piece {H : Host} {s : Fin (H.c + 1)} {m M μ Λ : ℝ} {b : Fin H.l → ℝ}
    (h : (hostLines H m M μ Λ).Gap b) (h' : (hostLines H m m μ Λ).Gap b) :
    ∀ two, (pieceLines H s m M μ Λ two).Gap b := by
  have h1 : (firstLines H s m M μ Λ).Gap b := by
    rintro (j | j | j)
    · exact h (.inl j)
    · change _ < loopMass s m M j ^ 2
      unfold loopMass
      split_ifs
      · exact h' (.inr (.inl j))
      · exact h (.inr (.inl j))
    · exact h (.inr (.inr j))
  rintro (_ | _)
  · exact h1
  · rintro (j | j)
    · exact h1 j
    · exact h' (.inr (.inl s))

/-! ### The entries of a piece -/

section Entry

variable {H : Host} {X : Params} {ε : ℝ} {a : Fin 3} {t : ℝ} {v : Fin H.l → Fin 4 → ℂ}

theorem momC_open (M : ℝ) (r : Fin H.m) :
    momC
        (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
        (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a) v
        (H.electron r) =
    (hostLines H X.m M X.mγ X.Λ).qx a t v (.inl r) := by
  rw [qx_hostLines]
  simp [denLine, lineMomentum, Fin.append_left]

theorem momC_ring (M : ℝ) (r : Fin (H.c + 1)) :
    momC
        (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
        (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a) v
        (H.ring r) =
    (hostLines H X.m M X.mγ X.Λ).qx a t v (.inr (.inl r)) := by
  rw [qx_hostLines]
  simp [denLine, loopLine, lineMomentum, Fin.append_left, Fin.append_right]

theorem momC_light (M : ℝ) (r : Fin H.w) (b : Bool) :
    momC
        (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
        (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a) v
        (H.light r) =
    (hostLines H X.m M X.mγ X.Λ).qx a t v (.inr (.inr (r, b))) := by
  rw [qx_hostLines]
  simp [denLine, lineMomentum, Fin.append_right]

theorem propagator_eq_lineNum (S : ProjLines H.l (Fin H.m ⊕ Fin (H.c + 1) ⊕ Fin H.w × Bool)) (A : ℝ)
    (x) :
    (1 / I) • epC A ε (S.qx a t v x) =
      (denC A ε (S.qx a t v x))⁻¹ • lineNum S a t v A x := by
  rw [epC, numC, smul_comm]
  congr 1
  change (1 / I) • ((A : ℂ) • 1 - slashV (S.qx a t v x)) = _
  rw [lineNum]
  module

/-- **The kernel with matrices `z j • N j` for the loop** is the numerator `loopNum` over the
denominators of the open electron and of the photons. -/
theorem loopKer_eq (hγ : ∀ r b, (hostLines H X.m X.m X.mγ X.Λ).den a ε t v (.inr (.inr (r, b))) ≠ 0)
    (z : Fin (H.c + 1) → ℂ) (N : Fin (H.c + 1) → Mat) (μ i j : Fin 4) :
    loopKer H X ε v
        (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
        (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a)
        (fun r => z r • N r) μ i j =
      loopNum H X a μ i j t v N * ((∏ r, z r) *
        ((∏ r : Fin H.m, ((hostLines H X.m X.m X.mγ X.Λ).den a ε t v (.inl r))⁻¹) *
          ∏ r : Fin H.w × Bool,
            ((hostLines H X.m X.m X.mγ X.Λ).den a ε t v (.inr (.inr r)))⁻¹)) := by
  set S := hostLines H X.m X.m X.mγ X.Λ
  have hph (s : Fin H.w) (i j : Id) : phC X.mγ X.Λ ε
      (momC
          (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
          (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a) v
        (H.light s)) i j =
      ((Minkowski.metric i j : ℂ) * ((X.Λ : ℂ) ^ 2 - (X.mγ : ℂ) ^ 2)) *
        ∏ b : Bool, (S.den a ε t v (.inr (.inr (s, b))))⁻¹ := by
    have h1 := hγ s false
    have h2 := hγ s true
    have h3 : S.den a ε t v (.inr (.inr (s, false))) =
        denC X.mγ ε
          (momC
              (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
              (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a) v
            (H.light s)) := by
      rw [momC_light X.m s false]; rfl
    have h4 : S.den a ε t v (.inr (.inr (s, true))) =
        denC X.Λ ε
          (momC
              (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
              (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a) v
            (H.light s)) := by
      rw [momC_light X.m s true]; rfl
    rw [h3] at h1
    rw [h4] at h2
    rw [Fintype.prod_bool, h3, h4, phC]
    field_simp
    simp only [denC]
    ring
  have hl (d) : lineProd H.m (fun s => siteK X.e μ d (H.rule s))
      (fun s => (1 / I) • epC X.m ε
        (momC
            (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
            (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a) v
          (H.electron s))) =
      (∏ s, (S.den a ε t v (.inl s))⁻¹) • lineProd H.m (fun s => siteK X.e μ d (H.rule s))
        fun s => lineNum S a t v X.m (.inl s) := by
    rw [← lineProd_smul']
    congr 1
    funext s
    rw [momC_open X.m]
    exact propagator_eq_lineNum S X.m (.inl s)
  unfold loopKer
  simp only [ringProd_smul, hl, hph, Matrix.smul_apply, Matrix.sum_apply, Matrix.trace_smul,
    smul_eq_mul, loopNum, Fintype.prod_prod_type, Finset.mul_sum, Finset.sum_mul,
    Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem loopProp_eq (M A : ℝ) (r : Fin (H.c + 1)) :
    loopProp H ε v
        (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
        (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a) A r =
    (denC A ε
      (momC
          (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
          (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a) v
        (H.ring r)))⁻¹ •
      lineNum (hostLines H X.m M X.mγ X.Λ) a t v A (.inr (.inl r)) := by
  rw [loopProp, momC_ring M]
  exact propagator_eq_lineNum _ A _

theorem den_first (M : ℝ) (s r : Fin (H.c + 1)) :
    (firstLines H s X.m M X.mγ X.Λ).den a ε t v (.inr (.inl r)) =
      denC (loopMass s X.m M r) ε
        (momC
            (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
            (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a) v
          (H.ring r)) := by
  rw [momC_ring X.m]
  rfl

theorem loopKer_first (M : ℝ) (s : Fin (H.c + 1))
    (hD : ∀ x, (firstLines H s X.m M X.mγ X.Λ).den a ε t v x ≠ 0) (μ i j : Fin 4) :
    loopKer H X ε v
        (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
        (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a)
        (piece H ε v
            (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
            (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a)
          X.m M s false) μ i j =
      (firstLines H s X.m M X.mγ X.Λ).ratF a
        (fun t w => loopNum H X a μ i j t w (pieceNum H X M s false a t w)) ε t v := by
  have e : piece H ε v
      (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
      (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a)
      X.m M s false = fun r =>
      ((firstLines H s X.m M X.mγ X.Λ).den a ε t v (.inr (.inl r)))⁻¹ •
        pieceNum H X M s false a t v r := by
    funext r
    rw [den_first]
    rcases lt_trichotomy r s with h | h | h
    · simp only [piece, pieceNum, splice, loopMass, h, ite_true]
      exact loopProp_eq M X.m r
    · subst h
      simp only [piece, pieceNum, splice, loopMass, jump, lt_irrefl, ite_true, ite_false,
        Bool.false_eq_true, smul_smul]
      congr 1
      ring
    · simp only [piece, pieceNum, splice, loopMass, h.not_gt, h.ne', ite_false]
      exact loopProp_eq M M r
  rw [e, loopKer_eq (fun r b => hD (.inr (.inr (r, b))))]
  simp only [ProjLines.ratF, Fintype.prod_sum_type]
  change _ * (_ * (_ * _)) = _ * (_ * (_ * _))
  congr 1
  exact mul_left_comm ..

theorem loopKer_second (M : ℝ) (s : Fin (H.c + 1))
    (hD : ∀ x, (secondLines H s X.m M X.mγ X.Λ).den a ε t v x ≠ 0) (μ i j : Fin 4) :
    loopKer H X ε v
        (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
        (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a)
        (piece H ε v
            (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
            (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a)
          X.m M s true) μ i j =
      (secondLines H s X.m M X.mγ X.Λ).ratF a
        (fun t w => loopNum H X a μ i j t w (pieceNum H X M s true a t w)) ε t v := by
  set y := (denC X.m ε
    (momC
        (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
        (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a) v
      (H.ring s)))⁻¹
  have hy : ((secondLines H s X.m M X.mγ X.Λ).den a ε t v (.inr ()))⁻¹ = y := by
    simp only [y]
    rw [momC_ring X.m]
    rfl
  have e : piece H ε v
      (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
      (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a)
      X.m M s true = fun r =>
      (((firstLines H s X.m M X.mγ X.Λ).den a ε t v (.inr (.inl r)))⁻¹ *
        if r = s then y else 1) • pieceNum H X M s true a t v r := by
    funext r
    rw [den_first]
    rcases lt_trichotomy r s with h | h | h
    · simp only [piece, pieceNum, splice, loopMass, h, h.ne, ite_true, ite_false, mul_one]
      exact loopProp_eq M X.m r
    · subst h
      simp only [piece, pieceNum, splice, loopMass, jump, lt_irrefl, ite_true, ite_false]
      rw [loopProp_eq M X.m r, smul_smul, smul_smul]
      congr 1
      ring
    · simp only [piece, pieceNum, splice, loopMass, h.not_gt, h.ne', ite_false, mul_one]
      exact loopProp_eq M M r
  have hu (f : Unit → ℂ) : ∏ y, f y = f () := by simp
  rw [e, loopKer_eq (fun r b => hD (.inl (.inr (.inr (r, b))))), Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ s, ite_eq_left (Finset.mem_univ s)]
  simp only [ProjLines.ratF, Fintype.prod_sum_type, hu, hy]
  set A := ∏ r, ((firstLines H s X.m M X.mγ X.Λ).den a ε t v (.inr (.inl r)))⁻¹
  set B := ∏ r, ((hostLines H X.m X.m X.mγ X.Λ).den a ε t v (.inl r))⁻¹
  set C := ∏ r, ((hostLines H X.m X.m X.mγ X.Λ).den a ε t v (.inr (.inr r)))⁻¹
  change _ * ((A * y) * (B * C)) = _ * ((B * (A * C)) * y)
  congr 1
  ring

/-- **The entries of a piece**, where no denominator vanishes. -/
theorem loopKer_piece (M : ℝ) (s : Fin (H.c + 1)) (h : Packed (lineRow H) (decaysAt H 1 s)) :
    ∀ two, (∀ x, (pieceLines H s X.m M X.mγ X.Λ two).den a ε t v x ≠ 0) → ∀ μ i j : Fin 4,
      loopKer H X ε v
          (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
          (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a)
          (piece H ε v
              (restMomentum X.m + (t / 2) • ChainProof.SetECtNumLink.axis a)
              (restMomentum X.m - (t / 2) • ChainProof.SetECtNumLink.axis a)
            X.m M s two) μ i j =
        (pieceIntegrand H X M s two h).entry a μ i j ε t v
  | false => loopKer_first M s
  | true => loopKer_second M s

end Entry

/-! ### One scalar denominator more -/

namespace Integrand

/-- The denominators of `S` and one more, on the line `x` with the mass `A`. -/
def _root_.QED.ChainProof.SetECtProj.ProjLines.addLine {L : ℕ} {ι : Type*} (S : ProjLines L ι)
    (x : ι) (A : ℝ) : ProjLines L (ι ⊕ Unit) where
  row := Sum.elim S.row fun _ => S.row x
  q := Sum.elim S.q fun _ => S.q x
  c := Sum.elim S.c fun _ => S.c x
  M := Sum.elim S.M fun _ => A

/-- **One scalar denominator more** does not harm the power counting. -/
noncomputable def addLine (F : Integrand) (x : F.ι) (A : ℝ) : Integrand where
  L := F.L
  ι := F.ι ⊕ Unit
  lines := F.lines.addLine x A
  deg := Sum.elim F.deg fun _ => 0
  num := F.num
  numer a μ i j := by
    obtain ⟨h, C, hC, hg⟩ := F.numer a μ i j
    refine ⟨h, C, hC, fun t w ht => (hg t w ht).trans_eq ?_⟩
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, pow_zero, Finset.prod_const_one,
      mul_one]
    rfl
  power := by
    have key {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
        [BorelSpace E] [SecondCountableTopology E] {ν : Measure (Fin F.L → E)}
        (h : Integrable (F.lines.maj F.deg (E := E)) ν) :
        Integrable ((F.lines.addLine x A).maj (Sum.elim F.deg fun _ => 0) (E := E)) ν := by
      have e (ℓ : Fin F.L → E) : (F.lines.addLine x A).maj (Sum.elim F.deg fun _ => 0) ℓ =
          ((1 + ‖rowv (F.lines.row x) ℓ‖) ^ 2)⁻¹ * F.lines.maj F.deg ℓ := by
        simp only [ProjLines.maj, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, pow_zero,
          one_mul, Finset.univ_unique, Finset.prod_singleton, ProjLines.addLine]
        rw [mul_comm]
      have hc : Continuous fun ℓ : Fin F.L → E => ((1 + ‖rowv (F.lines.row x) ℓ‖) ^ 2)⁻¹ := by
        have h0 : Continuous fun ℓ : Fin F.L → E => (1 + ‖rowv (F.lines.row x) ℓ‖) ^ 2 :=
          (continuous_const.add (continuous_rowv _).norm).pow 2
        refine h0.inv₀ fun ℓ => ?_
        have := norm_nonneg (rowv (F.lines.row x) ℓ)
        positivity
      refine (h.bdd_mul (c := 1) hc.aestronglyMeasurable (.of_forall fun ℓ => ?_)).congr
        (.of_forall fun ℓ => (e ℓ).symm)
      rw [Real.norm_of_nonneg (by positivity)]
      refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
      linarith [norm_nonneg (rowv (F.lines.row x) ℓ)]
    exact ⟨key F.power.1, key F.power.2⟩

theorem entry_addLine (F : Integrand) (x : F.ι) (a : Fin 3) (μ i j : Fin 4) (ε : ℝ) (t : ℂ)
    (w : Fin F.L → Fin 4 → ℂ) : (F.addLine x (F.lines.M x)).entry a μ i j ε t w =
      (F.lines.den a ε t w x)⁻¹ * F.entry a μ i j ε t w := by
  simp only [entry, ProjLines.ratF]
  change F.num a μ i j t w * (∏ y : F.ι ⊕ Unit,
    ((F.lines.addLine x (F.lines.M x)).den a ε t w y)⁻¹) = _
  rw [Fintype.prod_sum_type, show ∀ f : Unit → ℂ, ∏ y, f y = f () from fun f => by simp]
  change _ * ((∏ y, (F.lines.den a ε t w y)⁻¹) * (F.lines.den a ε t w x)⁻¹) = _
  ring

theorem gap_addLine {F : Integrand} {x : F.ι} {b : Fin F.L → ℝ} (h : F.lines.Gap b) :
    (F.addLine x (F.lines.M x)).lines.Gap b := by
  rintro (y | y)
  · exact h y
  · exact h x

end Integrand

end QED.FourLoop.Ring

end
