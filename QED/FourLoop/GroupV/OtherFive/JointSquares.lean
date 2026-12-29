/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointEnds
public import QED.FourLoop.GroupV.OtherFive.JointSectors
public import QED.FourLoop.Ends.SquareShell
public import QED.FourLoop.Ends.SquareFar
public import QED.FourLoop.Ends.SquareExplicit

/-!
# A full endpoint certificate for a squared numerator

The checked raw label has numerator `(2 v.w)^2`. Its expansion, limit,
derivatives and explicit bound all use the same divisor four.
-/

open QED.DimReg
open QED.DimReg.GaussCert hiding labOk
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.Ends

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- A certificate for a finite function with a power bound at infinity. -/
theorem endpoint_of_limits {n : ℕ} {D : Family n} {i : Fin n}
    {P : Prob} {k K κ : ℕ} {p q : ℤ} {r s : ℝ} {F : ℝ → ℝ} {b : ℕ}
    (x : Expansion (D.side i) P K κ)
    (below : P.Below k fun z => z < 1) (hK : (P.sec k).K = K) (hk : κ / 16 ^ K = k)
    (digits : ∀ a < K, (P.sec k).N ≤ a → dgt κ a ≤ 6)
    (hF : ∀ t : ℝ, 0 ≤ t → IsLim P K κ F t)
    (hp : 0 ≤ p) (hr : (p : ℝ) / 16 ≤ r) (hs : (q : ℝ) / 16 ≤ s)
    (val : ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |F t - F 0| ≤ C * t ^ r)
    (der : ∀ j : ℕ, j ≠ 0 → ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |theta^[j] F t| ≤ C * t ^ r)
    (far : ∀ j : ℕ, ∃ C, ∀ t : ℝ, 8 < t → |theta^[j] F t| ≤ C * t ^ (-s))
    (bound : ∀ t : ℝ, 0 ≤ t → |F t| ≤ (b : ℝ) * max 1 |1 - t| ^ D.power i) :
    Endpoint D i true p 0 (some 0) q 0 (b / (D.den i : ℚ)) where
  regular := x.regular below hK hk digits (fun t ht => hF t ht.le)
  shell _ := x.onShell (hF 0 le_rfl)
  zero := x.zeroRate hF hp hr val der
  infinity := x.infinityRate (fun t ht => hF t ht.le) hs far
  bound := x.bound hF bound

/-- The digit 4 of the doubled numerator and the neutral digits 6 give the
degree condition needed for holomorphic extension. -/
theorem square_digits {S : Sec} {L R κ : ℕ} {e : Lab}
    (h : squareOk S L R κ e = true) : ∀ a < S.N + S.M, S.N ≤ a → dgt κ a ≤ 6 := by
  obtain ⟨b, _, hlines, _⟩ := squareOk_data h
  obtain ⟨_, _, hb, hrest, _⟩ := squareLines_num hlines
  intro a ha hn
  by_cases h : a = b
  · rw [h, hb]; decide
  · have ha' := hrest (a - S.N) (by omega) (by omega)
    rw [Nat.add_sub_of_le hn] at ha'
    exact ha'.le

/-- One of the 17 squared functions, from its existing shell, far and bound tests
and the expansion in the seventeen hosts. The two integer rates are chosen
conservatively for the numerical row. -/
theorem endpoint_square {n : ℕ} {D : Family n} {i : Fin n} (power : D.power i = 2)
    {L : ℕ} {secs : List Sec} {k K : ℕ} {δ : ℤ} {R : ℕ} {e : Lab} {c : FastLab NumSquare}
    (fam : Fam L secs k K δ R c.key)
    (x : Expansion (D.side i) ⟨L, 0, -1, secs⟩ K c.key)
    (shell : squareOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R c.key e = true)
    (up : 0 < e.up) (small : e.up ≤ e.den)
    (noext : (⟨L, -1, 0, secs.map (noExt L)⟩ : Prob).Shell k 0 δ)
    {den speed b : ℕ} {cr cv cw : List (ℕ × List (ℕ × ℤ))}
    (far : farSquare ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R c.key den speed b cr cv cw = true)
    {t d : ℕ} (hd : 0 < d) (ht : t ≤ 2 * d)
    (bound : squareBoundOk ⟨L, -1, 0, secs⟩ K k t d c = true)
    {p q : ℤ} (hp : 0 ≤ p) (hr : (p : ℝ) / 16 ≤ (e.up : ℝ) / e.den)
    (hs : (q : ℝ) / 16 ≤ (speed : ℝ) / den) :
    Endpoint D i true p 0 (some 0) q 0 (c.B / (4 : ℚ)) := by
  obtain ⟨F, hF, _, hv, hder⟩ := exists_shell_rate_square L secs k K δ R c.key e fam shell up small
  have hf := far_rate_square L secs k K δ R c.key den speed b cr cv cw fam noext far
  have hb := abs_le_square L secs k K δ R e t d c fam shell hd ht bound F hF
  have digits : ∀ a < K, ((⟨L, 0, -1, secs⟩ : Prob).sec k).N ≤ a → dgt c.key a ≤ 6 :=
    fun a ha => square_digits shell a (ha.trans_eq fam.hK.symm)
  have hn : (D.den i : ℚ) = 4 := by rw [Family.den, power]; norm_num
  rw [← hn]
  exact endpoint_of_limits x (below_of_fam fam) fam.hK fam.hk digits hF hp hr hs hv hder
    (hf F fun t ht => hF t ht.le) (by rw [power]; exact hb)

end QED.FourLoop.GroupV.OtherFive
