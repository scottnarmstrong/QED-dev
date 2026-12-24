# Set (e): the ten bridges to the LR masters, and their sum

Packets P5 and P5b, 2026-12-24. The file name is that of the pilot's cost notes, which this summary
replaces. All theorems below build without warnings and use only `propext`, `Classical.choice`,
`Quot.sound`. All are **conditional**: their hypotheses are properties of the dimensionally
regularized integrals, and no value function of a whole family is defined in Lean yet. The offline
scripts are not in the repository.

## 1. Common form

Every family `f3X` has nine propagators. `I` are values of its integrals, `J` values of the
integrals of `f3c`, the family with the Laporta-Remiddi (LR) routing. The bridge says

  `Σ (target of f3X) · I  =  Σⱼ (nⱼ(d) / Q(d)) · J(LRⱼ)`

where the target is the projected combination `Y - (d - 1)² T₁` of the diagrams and `LRⱼ` are the
corner labels `f3cLRIj` (`SetEBridgeSym.lean`). `f3c` alone has a term in `I₁`
(`f3cLRI1 J`, a combination of four labels), so it needs no further theorem for uniformity.

| family | `Q` | coefficients | LR masters |
| --- | --- | --- | --- |
| a | `f3aDen` | `f3aBridgeLR` | 18 16 15 14 10 12 7 13 3 8 |
| b | `f3bDen` | `f3bBridgeLR` | 16 18 14 10 12 7 15 |
| c | `f3cBridgeDen` | `f3cBridgeLR`, `f3cBridgeI1` | 2 … 18 (16 corners) and 1 |
| d | `f3dDen` | `f3dBridgeLR` | 16 18 14 10 12 7 15 17 6 9 5 4 2 13 8 |
| e | `f3bDen` | `f3bBridgeLR` | as b |
| f | `f3dDen` | `f3dBridgeLR` | as d |
| g | `f3gDen` | `f3gBridgeLR` | 17 14 18 12 6 16 15 |
| h | `f3hDen` | `f3hBridgeLR` | 16 14 10 18 |
| i | `f3iBridgeDen` = `6(d-2) f3iDen` | `f3iBridgeLR` | 16 14 10 18 17 12 4 13 |
| j | `f3jDen` | `f3jBridgeLR` | 17 14 16 18 |

## 2. The ten theorems

### f3a — `QED/ThreeLoopE/SetEBridgeF3a.lean`

```lean
theorem f3a_bridge_of_den {K : Type*} [Field K] [CharZero K] (d : K)
    (hq : Poly.eval d f3aDen ≠ 0)
    (I : (Fin f3a.nProp → ℤ) → K → K) (J : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3a.IBPHolds I d) (hz : f3a.ZeroSectors I d)
    (hs : ∀ e ∈ f3aSyms, f3a.SymHoldsAt I d e.1 e.2.1)
    (hn : ∀ e ∈ f3aRels,
      LinComb.eval (fun l => I (toVec f3a.nProp l) d) d e.1 = 0)
    (hx : f3aCrossHold I J d) :
    (f3aTarget.map fun t => Poly.eval d t.2 * I (toVec f3a.nProp t.1) d).sum =
      (f3aBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3aDen * J (toVec f3c.nProp m.1) d).sum
```

### f3b — `QED/ThreeLoopE/SetEBridgeF3b.lean`

```lean
theorem f3b_bridge_of_den {K : Type*} [Field K] [CharZero K] (d : K)
    (hq : Poly.eval d f3bDen ≠ 0)
    (I : (Fin f3b.nProp → ℤ) → K → K) (J : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3b.IBPHolds I d) (hz : f3b.ZeroSectors I d)
    (hs : ∀ e ∈ f3bSyms, f3b.SymHoldsAt I d e.1 e.2.1)
    (hx : f3bCrossHold I J d) :
    (f3bTarget.map fun t => Poly.eval d t.2 * I (toVec f3b.nProp t.1) d).sum =
      (f3bBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3bDen * J (toVec f3c.nProp m.1) d).sum
```

### f3c — `QED/ThreeLoopE/SetEBridge.lean`

```lean
theorem f3c_bridge_of_den {K : Type*} [Field K] [CharZero K] (d : K)
    (hd : Poly.eval d f3cBridgeQ ≠ 0) (I : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3c.IBPHolds I d) (hz : f3c.ZeroSectors I d) (hs : f3cSymsHold I d)
    (hn : f3cSymNHolds I d) :
    (f3cTarget.map fun t => Poly.eval d t.2 * I (toVec f3c.nProp t.1) d).sum =
      (f3cBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3cBridgeDen * I (toVec f3c.nProp m.1) d).sum +
        Poly.eval d f3cBridgeI1 / Poly.eval d f3cBridgeDen * f3cLRI1 I d
```

### f3d — `QED/ThreeLoopE/SetEBridgeF3d.lean`

```lean
theorem f3d_bridge_of_den {K : Type*} [Field K] [CharZero K] (d : K)
    (hq : Poly.eval d f3dDen ≠ 0)
    (I : (Fin f3d.nProp → ℤ) → K → K) (J : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3d.IBPHolds I d) (hz : f3d.ZeroSectors I d)
    (hs : ∀ e ∈ f3dSyms, f3d.SymHoldsAt I d e.1 e.2.1)
    (hx : f3dCrossHold I J d) :
    (f3dTarget.map fun t => Poly.eval d t.2 * I (toVec f3d.nProp t.1) d).sum =
      (f3dBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3dDen * J (toVec f3c.nProp m.1) d).sum
```

### f3e — `QED/ThreeLoopE/SetEBridgeF3e.lean`

```lean
theorem f3e_bridge_of_den {K : Type*} [Field K] [CharZero K] (d : K)
    (hq : Poly.eval d f3bDen ≠ 0)
    (I : (Fin f3e.nProp → ℤ) → K → K) (Ib : (Fin f3b.nProp → ℤ) → K → K)
    (J : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3b.IBPHolds Ib d) (hz : f3b.ZeroSectors Ib d)
    (hs : ∀ e ∈ f3bSyms, f3b.SymHoldsAt Ib d e.1 e.2.1)
    (hx : f3bCrossHold Ib J d) (hm : f3eMirrorHold I Ib d) :
    (f3eTarget.map fun t => Poly.eval d t.2 * I (toVec f3e.nProp t.1) d).sum =
      (f3bBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3bDen * J (toVec f3c.nProp m.1) d).sum
```

### f3f — `QED/ThreeLoopE/SetEBridgeF3f.lean`

```lean
theorem f3f_bridge_of_den {K : Type*} [Field K] [CharZero K] (d : K)
    (hq : Poly.eval d f3dDen ≠ 0)
    (I : (Fin f3f.nProp → ℤ) → K → K) (Ib : (Fin f3d.nProp → ℤ) → K → K)
    (J : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3d.IBPHolds Ib d) (hz : f3d.ZeroSectors Ib d)
    (hs : ∀ e ∈ f3dSyms, f3d.SymHoldsAt Ib d e.1 e.2.1)
    (hx : f3dCrossHold Ib J d) (hm : f3fMirrorHold I Ib d) :
    (f3fTarget.map fun t => Poly.eval d t.2 * I (toVec f3f.nProp t.1) d).sum =
      (f3dBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3dDen * J (toVec f3c.nProp m.1) d).sum
```

### f3g — `QED/ThreeLoopE/SetEBridgeF3g.lean`

```lean
theorem f3g_bridge_of_den {K : Type*} [Field K] [CharZero K] (d : K)
    (hq : Poly.eval d f3gDen ≠ 0)
    (I : (Fin f3g.nProp → ℤ) → K → K) (J : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3g.IBPHolds I d) (hz : f3g.ZeroSectors I d)
    (hs : ∀ e ∈ f3gSyms, f3g.SymHoldsAt I d e.1 e.2.1)
    (hn : ∀ e ∈ f3gRels,
      LinComb.eval (fun l => I (toVec f3g.nProp l) d) d e.1 = 0)
    (hx : f3gCrossHold I J d) :
    (f3gTarget.map fun t => Poly.eval d t.2 * I (toVec f3g.nProp t.1) d).sum =
      (f3gBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3gDen * J (toVec f3c.nProp m.1) d).sum
```

### f3h — `QED/ThreeLoopE/SetEBridgeF3h.lean`

```lean
theorem f3h_bridge_of_den {K : Type*} [Field K] [CharZero K] (d : K)
    (hq : Poly.eval d f3hDen ≠ 0)
    (I : (Fin f3h.nProp → ℤ) → K → K) (J : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3h.IBPHolds I d) (hz : f3h.ZeroSectors I d)
    (hs : ∀ e ∈ f3hSyms, f3h.SymHoldsAt I d e.1 e.2.1) (hx : f3hCrossHold I J d) :
    (f3hTarget.map fun t => Poly.eval d t.2 * I (toVec f3h.nProp t.1) d).sum =
      (f3hBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3hDen * J (toVec f3c.nProp m.1) d).sum
```

### f3i — `QED/ThreeLoopE/SetEBridgeF3i.lean`

```lean
theorem f3i_bridge_of_den {K : Type*} [Field K] [CharZero K] (d : K)
    (hq : Poly.eval d f3iDen ≠ 0) (hqx : Poly.eval d f3cXDen ≠ 0)
    (I : (Fin f3i.nProp → ℤ) → K → K) (J : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3i.IBPHolds I d) (hz : f3i.ZeroSectors I d)
    (hs : ∀ e ∈ f3iSyms, f3i.SymHoldsAt I d e.1 e.2.1)
    (hx : f3iCrossHold I J d) (hxn : f3iNumHold I J d)
    (hJ : f3c.IBPHolds J d) (hJz : f3c.ZeroSectors J d) (hJs : f3cSymsHold J d)
    (hJn : f3cSymNHolds J d) (hJp : f3cPermNHolds J d) :
    (f3iTarget.map fun t => Poly.eval d t.2 * I (toVec f3i.nProp t.1) d).sum =
      (f3iBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3iBridgeDen * J (toVec f3c.nProp m.1) d).sum
```

### f3j — `QED/ThreeLoopE/SetEBridgeF3j.lean`

```lean
theorem f3j_bridge_of_den {K : Type*} [Field K] (d : K) (hq : Poly.eval d f3jDen ≠ 0)
    (I : (Fin f3j.nProp → ℤ) → K → K) (J : (Fin f3c.nProp → ℤ) → K → K)
    (hI : f3j.IBPHolds I d) (hz : f3j.ZeroSectors I d) (hx : f3jCrossHold I J d) :
    (f3jTarget.map fun t => Poly.eval d t.2 * I (toVec f3j.nProp t.1) d).sum =
      (f3jBridgeLR.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3jDen * J (toVec f3c.nProp m.1) d).sum
```
## 3. Hypotheses: what the kernel checks and what is still to be supplied

"Checked on integrands" means: the change of loop momenta `k ↦ A k + b p` is written in Lean and
the kernel verifies, from the two family files, that it carries one integrand onto the other
(`bridgeLineMaps_sound`, `bridgeRel_sound`, `bridgePerm_sound` in `SetEBridgeMaps.lean` say what
the checks mean). The **equality of the two values** is still a hypothesis in every case: it is the
invariance of the dimensionally regularized integral under a unimodular change of variables.

| hypothesis | families | checked on integrands |
| --- | --- | --- |
| cross identities of corner masters (`f3XCrossHold`) | a b d g h i j | yes: `f3XToLRMaps_check` (j added by P5b) |
| numerator master of f3i (`f3iNumHold`) | i | yes: `f3iNumMaps_check` |
| three permutations in f3c (`f3cPermNHolds`) | i | yes: `f3cPermNRels_check` |
| mirror identities (`f3eMirrorHold`, `f3fMirrorHold`) | e f | yes: `f3eMirror_check`, `f3fMirror_check` |
| `f3aSyms` (14), `f3bSyms` (5), `f3dSyms` (21), `f3gSyms` (2), `f3hSyms` (1), `f3iSyms` (7) | a b d e f g h i | **no** |
| numerator relations `f3aRels` (6), `f3gRels` (3) | a g | **no** |
| `f3cSymsHold` (28), `f3cSymNHolds` | c i | **no** (substitutions written in the docstring of `f3cSyms`) |
| `IBPHolds`, `ZeroSectors` | all | not substitutions: to be supplied with the integrals |

The unchecked relabellings come from the offline generators. An elimination outside Lean, with its
own IBP relations and relabellings, reproduces the reductions of a, b, d, g (four values of `d`),
h and i (two values). For all ten families, the sum of section 4 is a further consistency check.

The denominator conditions hold for all `d = 4 - 2ε` with `ε ≠ 0` small
(`setEBridge_eventually_ne_zero`, one polynomial `setEBridgeQ` for all ten).

## 4. The sum (`QED/ThreeLoopE/SetEBridgeSum.lean`, data in `SetEBridgeSumData.lean`)

With `d = 4 - 2ε`, `cⱼ(ε) = setECoeffIj ε`:

  `Σ_f V_f(d) + C(d) = 512 (d-1)(d-2) Σⱼ cⱼ(ε) J(LRⱼ)(d)`.

`V_f` are the ten target values and `C(d) = setEBridgeCt J d` is three explicit rational functions
times `J(I₁₅)`, `J(I₁₆)`, `J(I₁₈)`. The ten families alone give the other fourteen coefficients
exactly; they do **not** give those of `I₁₅, I₁₆, I₁₈`. The identity of coefficients is one
`decide +kernel` over `ℤ[d]` (`setEBridgeClaim_check`). It was first verified offline as a
polynomial identity (`gen_sum.py`).

`SetEBridgeHyps d …` collects the hypotheses of section 3 at `d`. `SetEMasterValues M g J ε` says
`J(LRⱼ)(4-2ε) = sⱼ g Mⱼ(ε)` with `s = -1` for `I₁, I₈, I₉, I₁₀, I₁₈` and `+1` otherwise.

```lean
theorem setEBridge_sum (ε : ℂ) (hQ : Poly.eval (4 - 2 * ε) setEBridgeQ ≠ 0)
    {Ia : (Fin f3a.nProp → ℤ) → ℂ → ℂ} {Ib : (Fin f3b.nProp → ℤ) → ℂ → ℂ}
    {Id : (Fin f3d.nProp → ℤ) → ℂ → ℂ} {Ie : (Fin f3e.nProp → ℤ) → ℂ → ℂ}
    {If : (Fin f3f.nProp → ℤ) → ℂ → ℂ} {Ig : (Fin f3g.nProp → ℤ) → ℂ → ℂ}
    {Ih : (Fin f3h.nProp → ℤ) → ℂ → ℂ} {Ii : (Fin f3i.nProp → ℤ) → ℂ → ℂ}
    {Ij : (Fin f3j.nProp → ℤ) → ℂ → ℂ} {J : (Fin f3c.nProp → ℤ) → ℂ → ℂ}
    (h : SetEBridgeHyps (4 - 2 * ε) Ia Ib Id Ie If Ig Ih Ii Ij J) :
    (∑ f, setEFamilyValues Ia Ib Id Ie If Ig Ih Ii Ij J (4 - 2 * ε) f)
        + setEBridgeCt J (4 - 2 * ε)
      = 512 * (3 - 2 * ε) * (2 - 2 * ε) * setESurveyValue J ε
```

```lean
theorem setEBridge_sum_combination (ε : ℂ) (hQ : Poly.eval (4 - 2 * ε) setEBridgeQ ≠ 0)
    {Ia : (Fin f3a.nProp → ℤ) → ℂ → ℂ} {Ib : (Fin f3b.nProp → ℤ) → ℂ → ℂ}
    {Id : (Fin f3d.nProp → ℤ) → ℂ → ℂ} {Ie : (Fin f3e.nProp → ℤ) → ℂ → ℂ}
    {If : (Fin f3f.nProp → ℤ) → ℂ → ℂ} {Ig : (Fin f3g.nProp → ℤ) → ℂ → ℂ}
    {Ih : (Fin f3h.nProp → ℤ) → ℂ → ℂ} {Ii : (Fin f3i.nProp → ℤ) → ℂ → ℂ}
    {Ij : (Fin f3j.nProp → ℤ) → ℂ → ℂ} {J : (Fin f3c.nProp → ℤ) → ℂ → ℂ}
    (h : SetEBridgeHyps (4 - 2 * ε) Ia Ib Id Ie If Ig Ih Ii Ij J)
    {M : SetEMasters} {g : ℂ} (hM : SetEMasterValues M g J ε) :
    (∑ f, setEFamilyValues Ia Ib Id Ie If Ig Ih Ii Ij J (4 - 2 * ε) f)
        + setEBridgeCt J (4 - 2 * ε)
      = 512 * (3 - 2 * ε) * (2 - 2 * ε) * (g * setECombination M ε)
```
## 5. What remains for `hasm` of `tendsto_sum_a1SixSetE_of_families`

`setEBridge_assembly` concludes `hasm` with `N ε = N₀ ε · g ε`:

```lean
theorem setEBridge_assembly {l : Filter ℂ} (hl : l ≤ 𝓝[≠] (0 : ℂ))
    {Ia : (Fin f3a.nProp → ℤ) → ℂ → ℂ} {Ib : (Fin f3b.nProp → ℤ) → ℂ → ℂ}
    {Id : (Fin f3d.nProp → ℤ) → ℂ → ℂ} {Ie : (Fin f3e.nProp → ℤ) → ℂ → ℂ}
    {If : (Fin f3f.nProp → ℤ) → ℂ → ℂ} {Ig : (Fin f3g.nProp → ℤ) → ℂ → ℂ}
    {Ih : (Fin f3h.nProp → ℤ) → ℂ → ℂ} {Ii : (Fin f3i.nProp → ℤ) → ℂ → ℂ}
    {Ij : (Fin f3j.nProp → ℤ) → ℂ → ℂ} {J : (Fin f3c.nProp → ℤ) → ℂ → ℂ}
    {M : SetEMasters} {g N₀ ct : ℂ → ℂ} {dr : Fin 10 → ℂ → ℂ}
    (hB : ∀ᶠ ε in l, SetEBridgeHyps (4 - 2 * ε) Ia Ib Id Ie If Ig Ih Ii Ij J)
    (hM : ∀ᶠ ε in l, SetEMasterValues M (g ε) J ε)
    (hct : ∀ᶠ ε in l, ct ε = setEBridgeCt J (4 - 2 * ε))
    (hdr : ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) =
      N₀ ε * ((∑ f, setEFamilyValues Ia Ib Id Ie If Ig Ih Ii Ij J (4 - 2 * ε) f) + ct ε)
        / (512 * (3 - 2 * ε) * (2 - 2 * ε))) :
    ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) = (N₀ ε * g ε) * setECombination M ε
```
To use it, each of the following has to be supplied. None is proved.

1. **Value functions** `Ia, …, Ij, J` of the ten dimensionally regularized families satisfying
   `SetEBridgeHyps` on a filter `l`. `f3cI6`, `f3cI7` (`SetEF3cValDef.lean`) are values of `f3c`
   only at labels nonpositive off six lines; they are not such a `J`.
2. **Master values** `SetEMasterValues setEPhysicalMasters (Γ(1+ε)³) J ε`. Identifications of the
   form `Mⱼ = f3cNormalized J LRⱼ` exist, under line-value hypotheses on `J`, for `I₆, I₇`
   (`SetEMastersPhysicalCert.lean`), `I₁₂, I₁₄, I₁₆, I₁₈` (`SetEMastersPhysicalShared.lean`),
   `I₁₀, I₁₇` (`SetEF3cI10.lean`, `SetEF3cI17.lean`). Missing: `I₁, I₂, I₃, I₄, I₅, I₈, I₉, I₁₃,
   I₁₅`. The existing ones hold for nonreal `ε`, so take `l = 𝓝[{ε | ε.im ≠ 0}] 0`, which is
   allowed (`l ≤ 𝓝[≠] 0`).
3. **Counterterms** (`hct`): the dimensionally regularized counterterm graphs of set (e), with
   on-shell constants, sum to `setEBridgeCt J d`. Checked offline at six values of `d`
   (`SETE-COUNTERTERMS.md`, rerun against the Lean coefficient lists by P5b). A Lean proof needs
   the factorization of each graph into a tadpole times a one- or two-loop integral, the reductions
   of `SetECertF1a*`, `F2a*`, `F2b*`, the on-shell constants and the graph multiplicities. The
   purely algebraic part is perhaps 300 lines (a guess, not measured).
4. **Family values** (`hdr`): `dr f` is not yet defined. The assembly needs
   `Σ_f dr f(d) = N₀ (Σ_f V_f + C) / (512 (d-1)(d-2))`, that is the trace and `g - 2` projection of
   each family's diagrams in `d` dimensions onto its target, with `N₀ = (4π)^{3ε}`
   (`SETE-NORMALIZATION.md`, offline). The trace identities in Lean are four-dimensional.
5. `N = N₀ g = (4π)^{3ε} Γ(1+ε)³` is continuous at `0` with `N 0 = 1` (elementary, not stated).

Consistency of the hypotheses with arbitrary master values: offline, the sixteen LR corners and the
numerator label of `I₁` are linearly independent in `f3c` modulo IBP relations and all relabellings
(rank 17 of 17 at `d = 17/5, 29/7`), so `SetEMasterValues` does not contradict the relations
assumed on `J`.

## 6. Costs

The bridges a, b, d, g, h, j and e, f are short files (80 to 160 lines) that build in seconds.
The f3i bridge is about 400 lines. `SetEBridgeSum.lean` is about 670 lines, of which the sixteen
per-coefficient lemmas are about 150, plus about 350 lines of generated data; it builds in about
two minutes.
