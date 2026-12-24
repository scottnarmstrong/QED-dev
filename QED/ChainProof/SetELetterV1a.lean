/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterMassVal
public import QED.ChainProof.SetELetterMir
public import QED.ChainProof.SetELetterV1aNum

/-!
# The mass insertions of f3b and f3g on one massive two-loop block

The letters `A:os` of f3b and f3g have the numerators `F3b.AosG0` (powers `2, 2, 3` of the lines)
and `F3g.AosG0` (powers `2, 3, 2`). Two integrations by parts for each raise the powers to
`3, 3, 3`, the powers of the form factor with one mass insertion.

* `uN`: the numerator with the powers `3, 3, 3`, symmetric under the mirror.
* `massVal_uN`: its value is `4` times the sum of the values of f3b, of f3b with the photons
  exchanged, and of f3g, for every pair of photon parameters.

The polynomials are computed in `SetELetterV1aNum`; the kernel checks the certificate.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj.V1a

/-- The certificate for the value `4 W`: two integrations by parts for each family. -/
noncomputable def certOf (W : CPoly) : LetterCert where
  data := uN
  kNum := [([], 4)]
  kDen := [([], 1)]
  value := W
  prim := [(0, p0), (1, p1), (2, p2)]
  mult := []

/-- `wN` is the sum of the numerators of f3b, of its mirror and of f3g. -/
theorem wN_eq : CPoly.eqv wN (F3b.AosG0 ++ (mirP F3b.AosG0 ++ F3g.AosG0)) = true := by
  decide +kernel

/-- **Control**: without the mirrored part of f3b the value is another one. -/
theorem wN_control : CPoly.eqv wN (F3b.AosG0 ++ F3g.AosG0) = false := by decide +kernel

/-- The parameters of the packed check. -/
def par : Pack.Par := ⟨[4, 4, 4, 1, 1, 8, 8, 13, 13, 9, 10], [2, 2, 2, 0, 0, 5, 5, 10, 10, 6, 8],
  1170, 34⟩

/-- **The kernel accepts the certificate.** -/
theorem cert_check : (certOf wN).packedCheck par (massTwoTab crossMom) = true := by decide +kernel

/-- **The mass insertions of f3b and f3g** with the powers `3, 3, 3`, for every pair of photon
parameters. -/
theorem massVal_uN {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    massVal crossMom uN d a b = 4 * (massVal crossMom F3b.AosG0 d a b +
      massVal crossMom F3b.AosG0 d b a + massVal crossMom F3g.AosG0 d a b) := by
  have hq : massOK crossMom = true := by decide
  have h1 := massVal_cert (C := certOf wN) cert_check (massOK_iff hq) hd.le ha hb
    (fun _ => 1) (mem_orth.2 fun _ => one_pos) (by simp [certOf, CPoly.eval, Mono.eval])
  have h2 (P Q : CPoly) : massVal crossMom (P ++ Q) d a b =
      massVal crossMom P d a b + massVal crossMom Q d a b := by
    rw [massVal_comb hq (N := P ++ Q) (P₁ := P) (P₂ := Q) (c₁ := [([], 1)]) (c₂ := [([], 1)])
      (fun v => by simp [CPoly.eval_append, CPoly.eval_cons, CPoly.eval_nil, Mono.eval])
      (by decide) (by decide) hd ha hb]
    simp [CPoly.eval, Mono.eval]
  rw [massVal_mir (by decide +kernel) d a b]
  have h3 : massVal crossMom wN d a b = massVal crossMom F3b.AosG0 d a b +
      (massVal crossMom (mirP F3b.AosG0) d a b + massVal crossMom F3g.AosG0 d a b) := by
    rw [← h2, ← h2]
    simp only [massVal, CPoly.eval_of_eqv wN_eq]
  refine h1.trans ?_
  change _ / _ * massVal crossMom wN d a b = _
  rw [h3]
  simp [certOf, CPoly.eval, Mono.eval]
  ring

end QED.ChainProof.SetECrossMaj.V1a
