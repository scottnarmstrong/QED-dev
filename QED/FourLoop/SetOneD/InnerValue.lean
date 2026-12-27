/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerFubini
public import QED.FourLoop.SetOneD.InnerTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The integral of a subtraction term over the electron parameters

* `piece_term`: from the form of a subtraction term (`TermForm`) to its piece;
* `Valued`: a function of the parameters of the lines is integrable and has a given integral;
* `Valued.mark`, `Valued.wave`, `Valued.vertex`: the factor of an inner loop with one photon;
* `term_valued`: the integral of the piece of a subtraction term.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable {N p q : ℕ}

/-! ### Integrals over the squared external momentum -/

theorem second_integral (W : Loop) (s : ℝ) :
    IntervalIntegrable (fun u => (s - u) * W.second u) volume 0 s ∧
      ∫ u in (0 : ℝ)..s, (s - u) * W.second u = 8 * W.part s := by
  have hc : Continuous (iteratedDeriv 2 (expCurve (massRate W.word W.photon W.line)
      (pairsCoeff W.word W.table W.photon W.line))) :=
    (curve_smooth _ _).continuous_iteratedDeriv 2 (by simp)
  constructor
  · refine Continuous.intervalIntegrable ?_ 0 s
    unfold Loop.second
    fun_prop
  · rw [Loop.part, loopPart, expRest_integral, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Loop.second]
    ring

theorem loops_integral (L : List (ℝ × Loop)) (s : ℝ) :
    IntervalIntegrable (fun u => (s - u) * (L.map fun W => W.1 * W.2.second u).sum) volume 0 s ∧
      ∫ u in (0 : ℝ)..s, (s - u) * (L.map fun W => W.1 * W.2.second u).sum =
        8 * (L.map fun W => W.1 * W.2.part s).sum := by
  induction L with
  | nil => simp
  | cons W L ih =>
    obtain ⟨i1, e1⟩ := second_integral W.2 s
    obtain ⟨i2, e2⟩ := ih
    have e : (fun u => (s - u) * ((W :: L).map fun W => W.1 * W.2.second u).sum) = fun u =>
        W.1 * ((s - u) * W.2.second u) + (s - u) * (L.map fun W => W.1 * W.2.second u).sum := by
      funext u
      simp only [List.map_cons, List.sum_cons]
      ring
    rw [e]
    refine ⟨(i1.const_mul W.1).add i2, ?_⟩
    rw [intervalIntegral.integral_add (i1.const_mul W.1) i2, intervalIntegral.integral_const_mul,
      e1, e2]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- **The piece of a subtraction term** is the sum of its weights times the loops without their
terms of order zero and one, divided by `s`. -/
theorem piece_term {S : Data} {k : ℕ} {T : Term} (h : TermForm S k T)
    {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {s : ℝ} (hs : 0 < s) :
    piece (only S k) s p = T.sum (fun W => W.part s) p / s := by
  have e : ∫ u in (0 : ℝ)..s, (s - u) * ((only S k).dens 4 (nine p √u)).re =
      8 * T.sum (fun W => W.part s) p := by
    rw [Term.sum, mul_left_comm, ← (loops_integral _ s).2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (.of_forall fun u hu => ?_)
    rw [uIoc_of_le hs.le] at hu
    rw [h p hp √u (Real.sqrt_pos.mpr hu.1), Real.sq_sqrt hu.1.le, Term.sum]
    ring
  rw [piece, e, mul_div_mul_left _ _ (by norm_num)]

/-! ### Functions with a given integral -/

/-- The function `f` of the parameters of `n` lines is integrable and its integral is `v`. -/
def Valued {n : ℕ} (f : (Fin n → ℝ) → ℝ) (v : ℝ) : Prop :=
  IntegrableOn f (posT n) ∧ ∫ α in posT n, f α = v

namespace Valued

variable {f g H : (Fin N → ℝ) → ℝ} {W : (Fin p → ℝ) → ℝ} {G : (Fin q → ℝ) → ℝ} {v w u : ℝ}

theorem of_integrable (h : IntegrableOn f (posT N)) : Valued f (∫ α in posT N, f α) := ⟨h, rfl⟩

theorem congr (h : Valued f v) (e : ∀ α, g α = f α) : Valued g v := by
  rwa [funext e]

theorem value (h : Valued f v) (e : v = w) : Valued f w := e ▸ h

theorem add (hf : Valued f v) (hg : Valued g w) : Valued (fun α => f α + g α) (v + w) :=
  ⟨Integrable.add hf.1 hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

/-- The weight `W` of the lines `a`, times a function of the other lines `c`. -/
theorem block (hG : Valued G v) (hW : Valued W w) (a : Fin p → Fin N) (c : Fin q → Fin N)
    (hb : Function.Bijective (Sum.elim a c)) :
    Valued (fun α => W (fun i => α (a i)) * G (fun i => α (c i))) (w * v) := by
  have h := block_product (Equiv.ofBijective _ hb) hW.1 hG.1
  rw [hW.2, hG.2] at h
  exact h

/-- The factor of a self-energy with the photon `u` and the line `a`, in front of a loop with a
mass insertion. -/
theorem mark (hG : Valued G v) (hu : 0 < u) (a : Fin N) (c : Fin q → Fin N)
    (hb : Function.Bijective (Sum.elim ![a] c)) (e : ∀ α, H α = G fun i => α (c i)) :
    Valued (fun α => markWeight u (α a) * H α) (-3 / u * v) :=
  (hG.block (markBlock_integral hu) ![a] c hb).congr fun α => by rw [e]; rfl

/-- The factor of a self-energy with the photon `u` and the line `a`, in front of the derivative of
a loop. -/
theorem wave (hG : Valued G v) (hu : 0 < u) (a : Fin N) (c : Fin q → Fin N)
    (hb : Function.Bijective (Sum.elim ![a] c)) (e : ∀ α, H α = G fun i => α (c i)) :
    Valued (fun α => waveWeight u (α a) * H α) (1 / u * v) :=
  (hG.block (waveBlock_integral hu) ![a] c hb).congr fun α => by rw [e]; rfl

/-- The factor of a vertex with the photon `u` and the lines `a` and `b`. -/
theorem vertex (hG : Valued G v) (hu : 0 < u) (a b : Fin N) (c : Fin q → Fin N)
    (hb : Function.Bijective (Sum.elim ![a, b] c)) (e : ∀ α, H α = G fun i => α (c i)) :
    Valued (fun α => vertexWeight u (α a + α b) * H α) (1 / u * v) :=
  (hG.block (verBlock_integral hu) ![a, b] c hb).congr fun α => by rw [e]; rfl

end Valued

/-- The derivative of a loop in the line `j`, with the parameter of the line `k` added to it. -/
theorem LineDeriv.valued {j : Fin q} {G G' : (Fin q → ℝ) → ℝ} (h : LineDeriv j G G')
    (k : Fin (q + 1)) : Valued (fun β => G' (Electron.merged k j β)) (-∫ β in posT q, G β) :=
  merged_integral h k

/-- **The integral of the piece of a subtraction term.** -/
theorem term_valued {S : Data} {k : ℕ} {T : Term} (h : TermForm S k T) {t : ℝ × ℝ}
    (ht : t ∈ quadrant) {s v : ℝ} (hs : 0 < s)
    (hv : Valued (fun α => ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part s).sum) v) :
    IntegrableOn (fun α => piece (only S k) s (t, α)) (posT 6) ∧
      pieceInt (only S k) t s = Real.exp (-T.inside t.1 t.2) * v / s := by
  have e : ∀ α ∈ posT 6, Real.exp (-T.inside t.1 t.2) *
      ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part s).sum / s = piece (only S k) s (t, α) :=
    fun α hα => (piece_term h (p := (t, α)) ⟨ht, hα⟩ hs).symm
  constructor
  · exact IntegrableOn.congr_fun ((hv.1.const_mul _).div_const s) e (measurableSet_posT 6)
  · rw [pieceInt, ← setIntegral_congr_fun (measurableSet_posT 6) e, integral_div,
      integral_const_mul, hv.2]

end

end QED.FourLoop.QuenchedLoop.Electron
end
