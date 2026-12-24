/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterMassVal
public import QED.ChainProof.SetELetterV1bNum
public import QED.ChainProof.SetELetterV1bMul
public import QED.ChainProof.SetELetterOk
public import QED.ChainProof.SetECtV1

/-!
# The mass insertions of f3j and f3h and the form factor of f2b

On the massive two-loop block of f2b with the lines `x₀` (outer) and `x₁` (inner):

* `jN` is the mass insertion of the self-energy of f3j, with the powers `3, 3` of the lines;
* `hN` is that of f3h, with the powers `4, 2`;
* `v1bN` is `12` times the form factor with one mass insertion, with the powers `4, 3`
  (`ctTwoB_V1`).

`massVal_v1bN`: the integral of `v1bN` is `-6` times that of `jN` minus `8` times that of `hN`, for
every pair of photon parameters. The primitives are `2 jN` in `x₀` and `4 hN` in `x₁`: each raises
the power of one line by one.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj.V1b

/-- The momenta of the two lines. -/
def q : List (ℤ × ℤ) := [(1, 0), (1, 1)]

/-- **The certificate.** The multipliers are those of one relation between the atoms,
`R₀₀ S₁ = R₀₁ (S₀ - 1)`, which is a combination of the relations of the table. The packed check
needs the terms of `v1bN` in order. -/
def cert : LetterCert where
  data := CPoly.norm v1bN
  kNum := [([], -1)]
  kDen := [([], 1)]
  value := CPoly.smul 6 jN ++ CPoly.smul 8 hN
  prim := [(0, CPoly.smul 2 jN), (1, CPoly.smul 4 hN)]
  mult := [[],
    CPoly.mul muN [([0, 0, 0, 0, 0, 0, 0, 0, 2], 1), ([0, 0, 0, 0, 1, 1], -1)],
    CPoly.mul muN [([0, 0, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 0, 0, 1, 1], -1)],
    CPoly.mul muN [([0, 0, 0, 0, 1], -1), ([0, 0, 0, 0, 1, 0, 0, 1], 1)],
    CPoly.mul muN [([0, 0, 0, 0, 0, 0, 1, 0, 1], -1)],
    CPoly.mul muN [([0, 0, 0, 0, 1, 0, 1], 1)]]

/-- The parameters of the packed check. -/
def par : Pack.Par := ⟨[5, 4, 2, 2, 7, 6, 8, 12, 8, 10], [3, 2, 0, 0, 4, 3, 5, 9, 5, 8], 960, 35⟩

/-- **The kernel accepts the certificate.** -/
theorem cert_check : cert.packedCheck par (massTwoTab q) = true := by decide +kernel

/-- The certificate with one changed coefficient. -/
def certBad : LetterCert :=
  ⟨CPoly.add [([3, 2], 1)] cert.data, cert.kNum, cert.kDen, cert.value, cert.prim, cert.mult⟩

/-- **Control**: with one changed coefficient the check fails. -/
theorem cert_control : (!certBad.packedCheck par (massTwoTab q)) = true := by decide +kernel

/-- **The mass insertions of f3j and f3h are the form factor with one mass insertion**, part f2b,
for every pair of photon parameters. -/
theorem massVal_v1bN {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    massVal q v1bN d a b = -(6 * massVal q jN d a b + 8 * massVal q hN d a b) := by
  have h1 := massVal_cert (C := cert) cert_check (massOK_iff (q := q) (by decide)) hd.le ha hb
    (fun _ => 1) (mem_orth.2 fun _ => one_pos) (by simp [cert, CPoly.eval, Mono.eval])
  have h2 := massVal_comb (q := q) (N := cert.value) (P₁ := jN) (P₂ := hN) (c₁ := [([], 6)])
    (c₂ := [([], 8)]) (by decide) (fun v => by
      change (CPoly.smul 6 jN ++ CPoly.smul 8 hN).eval v = _
      rw [CPoly.eval_append, CPoly.eval_smul, CPoly.eval_smul]
      simp only [CPoly.eval_cons, CPoly.eval_nil, Mono.eval]
      push_cast
      ring)
    (by decide) (by decide) hd ha hb
  have h3 : massVal q cert.data d a b = massVal q v1bN d a b := by
    unfold massVal
    simp only [cert, CPoly.eval_norm]
  rw [h2, h3] at h1
  simp only [cert] at h1
  rw [h1]
  simp [CPoly.eval, Mono.eval]

end QED.ChainProof.SetECrossMaj.V1b
