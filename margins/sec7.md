## 7. Pilot family

**Recommendation: f3j (the triple rainbow).** Ranking, by data size, number of terms and structure:

| rank | family | for | against |
|---|---|---|---|
| 1 | f3j | 6 lines, 306 labels at d = 4, order 6; target complete over ℤ[d]; margins checked at generic d; nested rainbow, so it extends the ladder pilot | 12 terms, soft terms, auxiliary line parameter |
| 2 | f3c | only 3 terms, no nesting, no soft region | 8 lines, 2658 labels, order 8; scaleless completion needed; crossed two-loop blocks |
| 3 | f3d (f3f by mirror) | 6 terms, no soft region | 8 lines, 2260 labels; completion needed |
| 4 | f3g | 7 lines, 928 labels, 8 terms | completion needed; soft term |
| 5 | f3i | 7 lines, 695 labels | 12 terms, 116 rays |
| 6 | f3a | no soft region | 8 lines, 2694 labels, 8 terms |
| 7 | f3b (f3e by mirror) | 7 lines, 820 labels | 18 terms |
| 8 | f3h | smallest data (248 labels) | mass term and two-order soft term; do last |

Two sizes drive the Lean cost. Fully expanded in the α, the numerator `U^n E[N]` has at most 33,649
monomials at order 6 on 6 lines, but up to 2.6 million at order 8 on 8 lines (a priori bounds, not
counts). The 8-line families need nested block coordinates or the moment recursion, not expansion.

f3j does not measure that cost. If f3j succeeds, f3c should be the second measurement before any
wide launch.

**Consequence of the soft terms [A].** UV face values converge for Re d < 4 and soft ones for
Re d > 4, so f3b, f3e, f3g, f3h, f3i and f3j need the auxiliary line parameter of the ladder pilot.
f3a, f3c, f3d and f3f do not: all their terms converge together for d slightly below 4.

### Interface

Notation for f3j: `α : Fin 6 → ℝ`, `ν = (1,1,1,3,3,2)`; `jU`, `jF` the 13- and 25-term polynomials;
`jMean d α` the Gaussian mean `E_α[N]`, a rational function with denominator a power of `jU`;
`jForest` the 12 sets of section 4; `jTerm S d α` the term `T_S`, including `∏ α_i^(ν_i−1)`, its
exponential and its damping; `jReg m Λ α = exp(−m² Σ α_γ) ∏ (1 − exp(−(Λ² − m²) α_γ))` over the three
photons. These are proposed names; none exists yet.

```
def jSub (d : ℂ) (α : Fin 6 → ℝ) : ℂ := ∑ S ∈ jForest, (-1) ^ S.card * jTerm S d α

theorem jSub_dominated : ∃ δ > 0, ∃ g : (Fin 6 → ℝ) → ℝ,
    IntegrableOn g {α | ∀ i, 0 < α i} ∧
    ∀ d : ℂ, ‖d - 4‖ < δ → ∀ α, (∀ i, 0 < α i) → ‖jSub d α‖ ≤ g α
```

Since `0 ≤ jReg ≤ 1` for 0 ≤ m ≤ Λ, the same `g` dominates `jReg m Λ α * jSub 4 α`. Dominated
convergence then gives both limits, `(m, Λ⁻¹) → 0` at d = 4 and `d → 4` without regulator, with the
common value `∫ jSub 4`. The two consumers are:

```
-- DR side (auxiliary line parameter as in LadderBridge.lean)
Σ_t f3jTarget_t(d) · I(t, d) = c(d) · ( ∫ jSub d + Σ_{S ≠ ∅} (-1)^(|S|+1) · jFace S d )
-- model side
(merged f3j model value at m, Λ) = c(4) · ( ∫ jReg m Λ · jSub 4 + Σ_{S ≠ ∅} (-1)^(|S|+1) · jFaceReg S m Λ )
```

### Packets

1. **e6j-data.** `jU`, `jF`, `jMean` in nested block coordinates; the lift of `f3jTarget` to ν; positivity
   of `jF`. *Also prove the pointwise trace identity for f3j* (section 6 shows that it holds).
2. **e6j-forest.** The 12 terms in closed form, with generated leading coefficients checked by the
   kernel, and the equality of leading coefficients at each critical ray.
3. **e6j-dom.** `jSub_dominated`. The product fan of the forest has 36 rays. Prefer the ladder method
   (block coordinates, separated power bounds) to a sector decomposition.
4. **e6j-faces.** Face values in both schemes. The UV and soft blocks factorize; the blocks are
   one-loop or two-loop rainbow.
5. **e6j-residual.** State the residual that f3j passes to the family sum. **Do this on paper first**
   (section 8).

Stop rule: if packet 3 does not close with a separated power bound for the UV terms {1, P, A, PA}
alone, stop and reassess before adding the soft terms.

## 8. Open points and risks

1. **Residual cancellation [O].** The counterterms used here are leading-coefficient (K-type) terms,
   not the on-shell counterterms of the frozen diagrams. They differ by finite parts, which multiply
   lower-order quantities that may themselves be divergent. The claim that all of this cancels over
   the ten families and the counterterm diagrams, as an identity valid in both schemes, was not
   tested. I recommend a short offline packet for it before e6j-dom.
2. **Soft terms contain two-loop objects [A].** The C terms of f3i and f3j multiply a soft factor by
   an on-shell two-loop self-energy block. They are products, but not elementary closed forms like
   the ladder's Beta integrals.
3. **From ray margins to a Lean majorant [A].** Margins give integrability by a toric argument. A Lean
   proof needs explicit bounds; their cost is what the pilot must measure.
4. **Scaleless completions.** Nine families need d-dependent completions (section 5). Their
   existence was checked, and they were computed at d = 6 for four of the nine; coefficients over
   ℤ[d] still have to be generated.
5. **f3h** needs its own design (mass term, two-order soft term). It should not be used to estimate
   the per-family cost.

## 9. Reproduction

Scripts (Python with numpy, scipy, sympy, mpmath, and a small C++ engine) are in the session folder
`the session folder`, which is temporary. To keep them,
copy them to `scripts/numerics/set_e_margins/` (protected, so not done here). `build.sh` compiles the
engine; `data.py` parses the Lean data read-only.

| script | content |
|---|---|
| `t3.py` | section 3 |
| `final.py <family> <bound>`, `final_fo.py` | section 4 and its forests |
| `h4.py` | f3h |
| `os1.py` | shape of the one-loop UV coefficient |
| `trd.py`, `d6.py`, `d6f.py`, `compl.py`, `jd.py` | section 5 |
| `t2.py D`, `dn.py`, `d39.py`, `two.py`, `chk1.py`, `chk2.py`, `real.py` | section 6 |
