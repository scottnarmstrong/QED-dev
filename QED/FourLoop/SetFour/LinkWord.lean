/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkMild
public import QED.ChainProof.SetDWardParamWardExpansion
public import QED.ChainProof.SetDWardParamWordLimit
import QED.ChainProof.SetDWardParamWordBounds
import QED.Integration.LoopWickGrowth

/-!
# The words of the light-by-light diagrams on the path of the rotation

In the light-by-light diagrams the derivative with respect to the external momentum gives a finite
sum of products of nine lines, or of ten if a denominator is differentiated (`sdParamWordKernel`).
Here the three photon lines are separated from the electron lines. `Word.part` is the product of the
electron lines, defined for complex momenta. It is in the class `Tilt` along `shellRoute`
(`Word.tilt_part`), and so are the photon lines (`tilt_pole`, `tilt_photC`). The product of all
lines is integrable (`Word.fair`).
-/

@[expose] public section

open Complex MeasureTheory Filter Set MvPolynomial
open scoped Topology

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.TwoLoop.PauliZero (restMomentum boostMomentum)
open QED.ChainPilot.KS (Physical)
open QED.WickModel (Params)
open QED.Integration.LoopParam

/-- The discrete data of a word: the orientation of the loop, the place of the external photon, the
line that is differentiated and how, and the spin indices of the lines. -/
structure Word where
  o : Bool
  g : Fin 3
  masked : Bool
  mode : Option Bool
  j : Fin 4
  rs : Fin 9 → Fin 4 × Fin 4

/-- The complex momentum of the line `i`. -/
noncomputable def lineC (o : Bool) (g : Fin 3) (p q : Fin 4 → ℝ) (i : Fin 9) (w : CLoops) :
    Fin 4 → ℂ := lc (sdParamRows o g i) (sdParamOffsets g p q i) w

theorem lineC_cv (o : Bool) (g : Fin 3) (p q : Fin 4 → ℝ) (i : Fin 9) (ℓ : Fin 3 → Fin 4 → ℝ) :
    lineC o g p q i (fun s => cv (ℓ s)) =
      cv (lineMomentum (sdParamAlpha o g) (sdParamOffsets g p q) i ℓ) := by
  rw [lineC, lc_cv]
  congr 1

/-- The complex momenta of the three photons. -/
noncomputable def photonC (q : Fin 4 → ℝ) (i : Fin 3) (w : CLoops) : Fin 4 → ℂ :=
  lc ((![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] : Fin 3 → Fin 3 → ℤ) i)
    ((![0, 0, -q] : Fin 3 → Fin 4 → ℝ) i) w

theorem lineC_photon (o : Bool) (g : Fin 3) (p q : Fin 4 → ℝ) (i : Fin 3) (w : CLoops) :
    lineC o g p q (i.castAdd 6) w = photonC q i w := by
  fin_cases i <;> rfl

/-- The product of the electron lines of a word at complex momenta. -/
noncomputable def Word.part (W : Word) (m M ε : ℝ) (p q v : Fin 4 → ℝ) (w : CLoops) : ℂ :=
  (∏ i : Fin 6, eval (lineC W.o W.g p q (i.natAdd 3) w)
      (sdParamWordPoly m M v W.masked W.g W.mode W.j W.rs (i.natAdd 3)) *
    (denC (![m, m, M, M, M, M] i) ε (lineC W.o W.g p q (i.natAdd 3) w))⁻¹) *
  if W.mode = some true then (denC M ε (lineC W.o W.g p q (W.j.natAdd 5) w))⁻¹ else 1

theorem lineDenom_eq (o : Bool) (g : Fin 3) (p q : Fin 4 → ℝ) (mass : Fin 9 → ℝ) (ε : ℝ)
    (i : Fin 9) (ℓ : Fin 3 → Fin 4 → ℝ) :
    lineDenom (sdParamAlpha o g) (sdParamOffsets g p q) mass ε i ℓ =
      denC (mass i) ε (lineC o g p q i fun s => cv (ℓ s)) := by
  rw [lineC_cv, denC_cv]
  rfl

/-- **The word at real momenta**: the electron lines times three simple poles. -/
theorem Word.kernel_eq (W : Word) (γ : Fin 3 → ℝ) (m M ε : ℝ) (p q v : Fin 4 → ℝ) (K : ℂ)
    (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdParamWordKernel W.o W.g γ m M ε p q v W.masked W.mode W.j W.rs K ℓ =
      K * W.part m M ε p q v (fun s => cv (ℓ s)) *
        ∏ i, (denC (γ i) ε (photonC q i fun s => cv (ℓ s)))⁻¹ := by
  have hP (i : Fin 3) : sdParamWordPoly m M v W.masked W.g W.mode W.j W.rs (i.castAdd 6) = 1 := by
    fin_cases i <;> rfl
  have hγ (i : Fin 3) : sdParamMasses γ m M (i.castAdd 6) = γ i := by fin_cases i <;> rfl
  have hm (i : Fin 6) : sdParamMasses γ m M (i.natAdd 3) = ![m, m, M, M, M, M] i := by
    fin_cases i <;> rfl
  have hM : sdParamMasses γ m M (W.j.natAdd 5) = M := by
    generalize W.j = j
    fin_cases j <;> rfl
  have hc (i : Fin 9) : (fun μ => (lineMomentum (sdParamAlpha W.o W.g)
      (sdParamOffsets W.g p q) i ℓ μ : ℂ)) = lineC W.o W.g p q i fun s => cv (ℓ s) :=
    (lineC_cv _ _ _ _ _ _).symm
  unfold sdParamWordKernel Word.part
  simp only [sd_productPoly_eval_real, hc, lineDenom_eq, hM]
  rw [Fin.prod_univ_add (a := 3) (b := 6), Fin.prod_univ_add (a := 3) (b := 6)]
  simp only [hP, hγ, hm, lineC_photon, map_one, Finset.prod_const_one, one_mul,
    Finset.prod_mul_distrib]
  ring

/-! ### The class of the lines -/

section Class

variable {X : Params} {M : ℝ}

theorem offset_eq (g : Fin 3) (p q : Fin 4 → ℝ) (i : Fin 6) :
    sdParamOffsets g p q (i.natAdd 3) =
      (![1, 1, 0, 0, 0, 0] : Fin 6 → ℝ) i • p + (Fin.addCases (m := 2) (n := 4)
        (motive := fun _ => ℝ) (fun _ => 1) (fun i => if (sdSlots g i).2 then 1 else 0) i) • q := by
  fin_cases i
  all_goals simp [sdParamOffsets, Fin.addCases]

theorem class_row (o : Bool) (g : Fin 3) (i : Fin 9) :
    sdParamRows o g i = sdWardRows o (sdParamClass g i) ∨
      sdParamRows o g i = -sdWardRows o (sdParamClass g i) := by
  unfold sdParamRows
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

/-- The offsets of the electron lines at the canonical pair of momenta. -/
theorem electron_ray (o : Bool) (g : Fin 3) (i : Fin 6) :
    Ray (shellRoute X) (sdWardRows o) (sdParamClass g (i.natAdd 3))
      (sdParamRows o g (i.natAdd 3)) fun ω =>
        sdParamOffsets g (restMomentum X.m) (shellQ X.m ω.1.2) (i.natAdd 3) := by
  simp only [offset_eq]
  exact ray_shell (class_row o g _) _ _

theorem electron_safe (h : Physical X) (hM : X.m ≤ M) (o : Bool) (g : Fin 3) (i : Fin 6) :
    Safe (shellRoute X) (sdParamRows o g (i.natAdd 3)) (fun ω =>
      sdParamOffsets g (restMomentum X.m) (shellQ X.m ω.1.2) (i.natAdd 3))
        (![X.m, X.m, M, M, M, M] i) := by
  have hr : ∀ (o : Bool) (g : Fin 3) (i : Fin 4),
      |sdParamRows o g ((i.natAdd 2 : Fin 6).natAdd 3) 0| ≤ 1 := by decide +kernel
  have hr' : ∀ (o : Bool) (g : Fin 3) (i : Fin 2),
      sdParamRows o g ((i.castAdd 4 : Fin 6).natAdd 3) 0 = -1 := by decide +kernel
  have hs (i : Fin 4) : |(if (sdSlots g i).2 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  simp only [offset_eq]
  revert i
  refine Fin.addCases (m := 2) (n := 4) (fun i => ?_) fun i => ?_
  · have := safe_open (r := sdParamRows o g ((i.castAdd 4).natAdd 3)) h
      (hr' o g i) le_rfl
    fin_cases i <;> exact this
  · have := safe_loop (r := sdParamRows o g ((i.natAdd 2).natAdd 3)) h
      (hr o g i) (hs i) hM
    fin_cases i <;> exact this

/-- The exponents of the electron lines of a word on the six momenta of the diagrams. -/
def Word.expo (W : Word) : Fin 6 → ℕ :=
  (∑ i : Fin 6, Pi.single (sdParamClass W.g (i.natAdd 3))
    (2 - sdParamWordDegree W.masked W.g W.mode W.j (i.natAdd 3))) +
  if W.mode = some true then Pi.single (sdParamClass W.g (W.j.natAdd 5)) 2 else 0

theorem polynomial_growth (P : MvPolynomial (Fin 4) ℂ) {d : ℕ} (hd : P.totalDegree ≤ d) :
    ∃ C, 0 ≤ C ∧ ∀ k : Fin 4 → ℂ, ‖eval k P‖ ≤ C * (1 + ‖k‖) ^ d := by
  refine ⟨∑ e ∈ P.support, ‖P.coeff e‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun k => ?_⟩
  have h1 : 1 ≤ 1 + ‖k‖ := le_add_of_nonneg_right (norm_nonneg k)
  refine (QED.Integration.LoopWick.norm_eval_le_loopWick P h1 fun i => (norm_le_pi_norm k i).trans
    (le_add_of_nonneg_left zero_le_one)).trans ?_
  gcongr

theorem polynomial_diff (P : MvPolynomial (Fin 4) ℂ) :
    Differentiable ℂ fun k : Fin 4 → ℂ => eval k P := by
  simp only [eval_eq]
  fun_prop

/-- **The electron lines of a word** on the path of the rotation. -/
theorem Word.tilt_part (h : Physical X) (hM : X.m ≤ M) (W : Word) (v : Fin 4 → ℝ) :
    Tilt (shellRoute X) (sdWardRows W.o) W.expo fun ω w =>
      W.part X.m M ω.1.1 (restMomentum X.m) (shellQ X.m ω.1.2) v w := by
  refine Tilt.mul (Tilt.prod Finset.univ fun i _ => ?_) ?_
  · obtain ⟨C, hC, hb⟩ := polynomial_growth
      (sdParamWordPoly X.m M v W.masked W.g W.mode W.j W.rs (i.natAdd 3))
      (sd_paramWordPoly_degree X.m M v W.masked W.g W.mode W.j W.rs (i.natAdd 3))
    exact Tilt.line (electron_ray W.o W.g i) (electron_safe h hM W.o W.g i) (polynomial_diff _)
      (sd_paramWordDegree_le_two _ _ _ _ _) hC hb
  · split_ifs
    · have e : (W.j.natAdd 5 : Fin 9) = ((W.j.natAdd 2 : Fin 6).natAdd 3 : Fin 9) := by
        generalize W.j = j
        fin_cases j <;> rfl
      have hs := electron_safe h hM W.o W.g (W.j.natAdd 2)
      have eM : (![X.m, X.m, M, M, M, M] : Fin 6 → ℝ) (W.j.natAdd 2) = M := by
        generalize W.j = j
        fin_cases j <;> rfl
      rw [eM] at hs
      rw [e]
      exact Tilt.inv (electron_ray W.o W.g (W.j.natAdd 2)) hs
    · exact Tilt.const 1

/-! ### The photon lines -/

/-- The row of the photon `i` among the six momenta. -/
def photonRow (i : Fin 3) : Fin 6 := i.castAdd 3

theorem photon_ray (o : Bool) (i : Fin 3) :
    Ray (shellRoute X) (sdWardRows o) (photonRow i)
      ((![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] : Fin 3 → Fin 3 → ℤ) i) fun ω =>
        (![0, 0, -shellQ X.m ω.1.2] : Fin 3 → Fin 4 → ℝ) i := by
  have h := ray_shell (X := X) (a := sdWardRows o) (j := photonRow i)
    (r := (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] : Fin 3 → Fin 3 → ℤ) i)
    (.inl (by revert o i; decide +kernel)) 0 ((![0, 0, -1] : Fin 3 → ℝ) i)
  convert h using 2 with ω
  fin_cases i <;> simp [shellLine]

theorem photon_safe (h : Physical X) (hM : X.mγ / 2 ≤ M) (i : Fin 3) :
    Safe (shellRoute X) ((![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] : Fin 3 → Fin 3 → ℤ) i) (fun ω =>
      (![0, 0, -shellQ X.m ω.1.2] : Fin 3 → Fin 4 → ℝ) i) M := by
  have hs := safe_photon (y := (![0, 0, -1] : Fin 3 → ℝ) i)
    (r := (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] : Fin 3 → Fin 3 → ℤ) i) h
    (by fin_cases i <;> simp) hM
  convert hs using 2 with ω
  fin_cases i <;> simp [shellLine]

/-- A photon line with the mass `M`. -/
theorem tilt_pole (h : Physical X) (hM : X.mγ / 2 ≤ M) (o : Bool) (i : Fin 3) :
    Tilt (shellRoute X) (sdWardRows o) (Pi.single (photonRow i) 2) fun ω w =>
      (denC M ω.1.1 (photonC (shellQ X.m ω.1.2) i w))⁻¹ :=
  Tilt.inv (photon_ray o i) (photon_safe h hM i)

/-- A regulated photon line. -/
theorem tilt_photC (h : Physical X) (o : Bool) (i : Fin 3) :
    Tilt (shellRoute X) (sdWardRows o) (Pi.single (photonRow i) 2) fun ω w =>
      photC X ω.1.1 (dotC (photonC (shellQ X.m ω.1.2) i w) (photonC (shellQ X.m ω.1.2) i w)) :=
  have hγ := h.hγ
  have hL := h.hL
  (tilt_pole h (by linarith) o i).sub (tilt_pole h (by linarith) o i)

/-- A bounded holomorphic function of the square of the photon momentum. -/
theorem tilt_photon_mild {Φ : ℝ → ℂ → ℂ} (h : Physical X) (hΦ : Mild ((X.mγ / 2) ^ 2) Φ)
    (o : Bool) (i : Fin 3) :
    Tilt (shellRoute X) (sdWardRows o) 0 fun ω w =>
      Φ ω.1.1 (dotC (photonC (shellQ X.m ω.1.2) i w) (photonC (shellQ X.m ω.1.2) i w)) :=
  Tilt.mild (photon_ray o i) (photon_safe h le_rfl i) hΦ

/-- The exponents of three photon lines. -/
def photonExpo : Fin 6 → ℕ := ∑ i : Fin 3, Pi.single (photonRow i) 2

/-- **The product of all lines of a word is integrable.** -/
theorem Word.fair (W : Word) (hW : W.mode = none → W.masked = true) :
    Fair (sdWardRows W.o) (W.expo + photonExpo) := by
  refine fair_of_third ?_
  obtain ⟨o, g, masked, mode, j, rs⟩ := W
  have hn : ∀ (g : Fin 3) (j : Fin 4) (x : Fin 6),
      mergeE (sdParamClass g) (fun i => 2 - sdParamWordDegree true g none j i) x ≤
        (Word.expo ⟨true, g, true, none, j, fun _ => 0⟩ + photonExpo) x := by decide +kernel
  have hs : ∀ (masked : Bool) (g : Fin 3) (j : Fin 4) (x : Fin 6),
      mergeE (sdParamClass g) (fun i => 2 - sdParamWordDegree masked g (some false) j i) x ≤
        (Word.expo ⟨true, g, masked, some false, j, fun _ => 0⟩ + photonExpo) x := by
    decide +kernel
  have ht : ∀ (masked : Bool) (g : Fin 3) (j : Fin 4) (x : Fin 6),
      mergeE (sdParamRepeat (sdParamClass g) j) (fun i => 2 -
        Fin.snoc (α := fun _ : Fin 10 => ℕ) (sdParamWordDegree masked g (some true) j) 0 i) x ≤
        (Word.expo ⟨true, g, masked, some true, j, fun _ => 0⟩ + photonExpo) x := by
    decide +kernel
  rcases mode with _ | _ | _
  · obtain rfl : masked = true := hW rfl
    exact (sd_paramBasis_wordCurrent o g j).mono_e fun x => Nat.mul_le_mul_right 3 (hn g j x)
  · exact (sd_paramBasis_wordNumerator o masked g j).mono_e fun x =>
      Nat.mul_le_mul_right 3 (hs masked g j x)
  · exact (sd_paramBasis_wordDenominator o masked g j).mono_e fun x =>
      Nat.mul_le_mul_right 3 (ht masked g j x)

end Class

end QED.FourLoop.Link

end
