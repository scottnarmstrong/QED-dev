# Set (e), route K: who proves `hmodel` and `hDR`

Written 2026-12-24 by the laptop session, against `he6` at `5b1a6fb`. It assigns two limits that
`SetEFam.isFormFactorPair_vertexSetE_pauli_limit_of_families` (`QED/ChainProof/SetEAssemblyLimit.lean` on
`he6`) assumes for each family and that no packet owned (inventory section 8, item 5). It is a work
assignment under D-68, not a new ruling. Nothing below is proved for the actual families.

## Owners

"HE6 session" is the orchestrator of branch `he6`.

| input | content for family f | owner | packet |
|---|---|---|---|
| `hmodel f` | `a f - rm f -> fin f` as (m_gamma, 1/Lambda) -> 0 | HE6 session | `e6<f>-limits`, part M |
| `hDR f` | `dr f - rd f -> fin f` as d -> 4, same `fin f` | HE6 session | `e6<f>-limits`, part D |
| two shared lemmas (below) | the assembly and the dominated limits | HE6 session | `e6-limits-glue`, ready now |
| `hresM`, `hresD` | the sums of `rm f` and of `rd f` tend to one common finite value | HE6 session (Scott, 2026-12-24) | `e6-scheme`, the scheme comparison (D-68.5); not started |

- One packet proves both limits of a family, so that `fin f`, `a f` and the subtracted integrand
  are the same objects on both sides, and `a f` is the one in `FamilyFixedLink P₀ f (a f)`.
- `fin f` is `c(4)` times the integral of the subtracted integrand at d = 4.
- `e6<f>-limits` starts after the domination and face packets of f. **For f3j it is not part of the
  released pilot** (D-68.6: domination only); it is the next f3j packet once the pilot's cost is known.

## What each limit consists of

1. **Interior limit.** Dominated convergence; `interior_limits` below gives both sides from one majorant.
2. **Face identity.** Exact at fixed regulators or fixed d: family value = interior integral + `rm f`
   (or `rd f`). `rm f` holds the face terms *and* the family's share of the counterterm graphs, at the
   on-shell values in D; `rd f` holds the corresponding terms in dimension d.
   On the DR side `dr f` must also satisfy the assembly identity `hasm`.

**The pilot must export slightly more than a bound.** `interior_limits` also needs, for the
subtracted integrand: measurability for d near 4 and continuity in d at 4 for almost every parameter
point. `jSub_dominated` in `SETE-E6P0.md` section 7 states neither.

## Correction to the assembly theorem

The present theorem asks for `hres : ∀ u, ∑ f, res f u = 0`, with one function `res f` of shared units
used in both schemes. The residual study does not support that form: with the counterterms the total is
finite, not zero (at two loops it is -67/3), and the two schemes agree by the argument of
`SETE-RESIDUAL.md` section 9c, not by an identity in independent units. A nonzero common value could be
moved into `fin`, but the relations between the units could not.

Replace `res`, `unit`, `unitDR` and `hres` by two unrelated remainders `rm f`, `rd f` and the two
hypotheses `hresM`, `hresD`. This is weaker: the present hypotheses give it with common value 0.

This also answers inventory section 8, item 2. The 60 forest terms with a soft letter need no
counterterm graph: their sum cancels against the soft part of F1 (`SETE-RESIDUAL.md` sections 7a and
9b.2; offline evidence, with the one-soft faces of f3b, f3e and f3h unchecked at d != 4).

## Shared lemmas

Both compile at the pinned Mathlib with standard axioms only (checked in a scratch file on
2026-12-24; not yet in the library). In the first, `hv` follows from `hasm`, `hM`, `hN`, `hN0` as now.

```lean
open Filter Topology MeasureTheory

theorem tendsto_sum_of_family_limits {ι α β : Type*} [Fintype ι] {p : Filter α} {l : Filter β}
    [l.NeBot] {a rm : ι → α → ℂ} {dr rd : ι → β → ℂ} {fin : ι → ℂ} {c v : ℂ}
    (hmodel : ∀ f, Tendsto (fun r => a f r - rm f r) p (𝓝 (fin f)))
    (hDR : ∀ f, Tendsto (fun ε => dr f ε - rd f ε) l (𝓝 (fin f)))
    (hresM : Tendsto (fun r => ∑ f, rm f r) p (𝓝 c))
    (hresD : Tendsto (fun ε => ∑ f, rd f ε) l (𝓝 c))
    (hv : Tendsto (fun ε => ∑ f, dr f ε) l (𝓝 v)) :
    Tendsto (fun r => ∑ f, a f r) p (𝓝 v) := by
  have h1 := (tendsto_finsetSum Finset.univ fun f _ => hmodel f).add hresM
  have h2 := (tendsto_finsetSum Finset.univ fun f _ => hDR f).add hresD
  simp only [Finset.sum_sub_distrib, sub_add_cancel] at h1 h2
  rwa [tendsto_nhds_unique h2 hv] at h1

/-- One majorant gives both interior limits, with the same value. -/
theorem interior_limits {X α : Type*} [MeasurableSpace X] {μ : Measure X} {p : Filter α}
    [p.IsCountablyGenerated] {J : ℂ → X → ℂ} {R : α → X → ℝ} {g : X → ℝ} (hg : Integrable g μ)
    (hJm : ∀ᶠ d in 𝓝 (4 : ℂ), AEStronglyMeasurable (J d) μ)
    (hdom : ∀ᶠ d in 𝓝 (4 : ℂ), ∀ᵐ x ∂μ, ‖J d x‖ ≤ g x)
    (hcont : ∀ᵐ x ∂μ, ContinuousAt (fun d => J d x) 4)
    (hRm : ∀ᶠ r in p, AEStronglyMeasurable (R r) μ)
    (hR : ∀ᶠ r in p, ∀ᵐ x ∂μ, ‖R r x‖ ≤ 1)
    (hR1 : ∀ᵐ x ∂μ, Tendsto (fun r => R r x) p (𝓝 1)) :
    Tendsto (fun r => ∫ x, (R r x : ℂ) * J 4 x ∂μ) p (𝓝 (∫ x, J 4 x ∂μ)) ∧
      Tendsto (fun d => ∫ x, J d x ∂μ) (𝓝 4) (𝓝 (∫ x, J 4 x ∂μ)) := by
  refine ⟨?_, tendsto_integral_filter_of_dominated_convergence g hJm hdom hg hcont⟩
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
  · filter_upwards [hRm] with r hr
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hr).mul hJm.self_of_nhds
  · filter_upwards [hR] with r hr
    filter_upwards [hr, hdom.self_of_nhds] with x h1 h2
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
  · filter_upwards [hR1] with x hx
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp hx).mul_const (J 4 x)
```
