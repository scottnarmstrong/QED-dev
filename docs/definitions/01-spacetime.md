# Space-time and Dirac matrices

[All definitions](README.md) · [Fields and propagators](02-fields.md)

Use units $c=\hbar=1$. Write $p=(E,\mathbf p)$ for the upper components of momentum, $X=\gamma^\mu p_\mu$, $B=\gamma^0$ and $1_d$ for the identity of dimension $d$. The book abbreviations refer to the editions on the [entry page](README.md).

## D1

**Metric**

[Metric.lean](../../QED/Frozen/Algebra/Metric.lean#L15)

```lean
def metric (μ ν : Fin 4) : ℝ :=
  if μ = ν then (if μ = 0 then -1 else 1) else 0
```

In notation, $g_{\mu\nu}=\operatorname{diag}(-1,1,1,1)$, with zero off the diagonal. Index zero is time.

**Books and conversion.** S (1.8), p. 20 and W (2.3.3), p. 56 use this same metric. PS p. xix and BS p. 3 use $h=-g$. In LL (21.4–5), p. 76, the time gamma matrix squares to $+1$ and the spatial ones to $-1$, so its metric is also $h=-g$.

**Check.** Evaluate entries $(0,0),(1,1),(0,1)$. They are $-1,1,0$. Squaring the matrix gives $1_4$, so its inverse has the same entries.

**Result.** Same.

## D2

**Minkowski product**

[Dot.lean](../../QED/Frozen/Algebra/Dot.lean#L16)

```lean
def dot (p k : Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, metric μ ν * p μ * k ν
```

$$
p\cdot k=g_{\mu\nu}p^\mu k^\nu=-p^0k^0+\mathbf p\cdot\mathbf k.
$$

**Books and conversion.** S (1.12), p. 21 gives the squared interval $Q(p)=-(p^0)^2+\mathbf p^2$. Polarization, $(Q(p+k)-Q(p-k))/4$, gives this bilinear form. PS p. xix and BS p. 3 keep the same upper components but use $h=-g$, so their product is its negative.

**Check.** For $p=(3,1,2,-1)$ and $k=(2,-4,1,1)$ the answer is $-6-4+2-1=-9$. PS gives $9$.

**Result.** Same after change of conventions.

## D3

**Lowering an index**

[Lower.lean](../../QED/Frozen/Algebra/Lower.lean#L16)

```lean
def lower (p : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ ν, metric μ ν * p ν
```

$$
p_\mu=\sum_\nu g_{\mu\nu}p^\nu=(-p^0,p^1,p^2,p^3)_\mu.
$$

**Books and conversion.** S below (1.8), p. 20 lowers with $g$. PS p. xix and BS p. 3 lower with $h=-g$, giving the negative of every lowered component here.

**Check.** Lower $(3,1,2,-1)$ to $(-3,1,2,-1)$. Its contraction with the upper $k$ of D2 is $-9$. Raising with $g^{-1}=g$ recovers $p$.

**Result.** Same after change of conventions.

## D4

**Gamma matrices**

[Gamma.lean](../../QED/Frozen/Algebra/Gamma.lean#L19)

```lean
def gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
  | 1 => !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
  | 2 => !![0, 0, 0, -I; 0, 0, I, 0; 0, I, 0, 0; -I, 0, 0, 0]
  | 3 => !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]
```

With the three Pauli matrices $\sigma_j$ in the usual order,

$$
\gamma^0=B=\begin{pmatrix}0&1_2\\1_2&0\end{pmatrix},\qquad
\gamma^j=\begin{pmatrix}0&\sigma_j\\-\sigma_j&0\end{pmatrix}.
$$

**Books and conversion.** S (36.7–9), p. 227 and PS (3.22, 3.25), pp. 40–41 give these Weyl matrices. W (5.4.5, 5.4.17), pp. 214, 216 uses $\gamma_W^\mu=-i\gamma^\mu$. Thus his anticommutator is $2g^{\mu\nu}1_4$ instead of $-2g^{\mu\nu}1_4$. LL (21.3, 21.20), pp. 76, 79 and BS (7.11), p. 66 use mostly-minus metrics and related bases. For LL's spinor basis conjugate by $B$. For the standard basis of LL and BS conjugate by the unitary matrix

$$
T=\frac1{\sqrt2}\begin{pmatrix}1_2&1_2\\-1_2&1_2\end{pmatrix}.
$$

Then $TBT^\dagger=\operatorname{diag}(1_2,-1_2)$ and $T\gamma^jT^\dagger=\gamma^j$.

**Check.** $(\gamma^0)^2=1_4$, $(\gamma^1)^2=-1_4$, and $\gamma^1\gamma^2=-i\operatorname{diag}(\sigma_3,\sigma_3)$. The Pauli anticommutator gives $\{\gamma^\mu,\gamma^\nu\}=-2g^{\mu\nu}1_4$.

**Result.** Same after change of conventions.

## D5

**Feynman slash**

[Slash.lean](../../QED/Frozen/Algebra/Slash.lean#L19)

```lean
def slash (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ, ((Minkowski.lower p μ : ℝ) : ℂ) • gamma μ
```

$$
X=\gamma^\mu p_\mu=-EB+\sum_{j=1}^3p^j\gamma^j.
$$

**Books and conversion.** S (38.1), p. 240 gives $(X+m)u=0$. PS below (3.67), p. 49 and (3.46), p. 45 uses $X_{PS}=-X$, so $(X_{PS}-m)u=-(X+m)u$. W (5.5.42), p. 225 uses $i\gamma_W^\mu p_\mu=X$. LL (22.4–5), p. 81 and (23.3), p. 84 uses $-UXU^\dagger$ with $U=B$ or $T$. In BS (7.7), p. 64 the electron mode is $\psi^-$, with the operator $m-\hat p=m+TXT^\dagger$. The plane wave $e^{ip\cdot x}$ becomes $e^{-ip\cdot_h x}$ under $h=-g$.

**Check.** The symmetric product $p_\mu p_\nu$ picks out half the anticommutator, giving $X^2=-p^2 1_4$. Thus $(X+m)(m-X)=(p^2+m^2)1_4$. At rest $X=-mB$ so the electron nullspace has equal upper and lower halves.

**Result.** Same after change of conventions.

## D6

**Beta matrix**

† Used for the three-loop magnetic-response or heavy-lepton statements.

[Beta.lean](../../QED/Frozen/Algebra/Beta.lean#L18)

```lean
def beta : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
```

$\beta=B$ interchanges the two halves of a spinor.

**Books and conversion.** S (38.8–9), p. 241 and PS (3.56), p. 47 use $B$. W (5.4.29), p. 218 has $i\gamma_W^0=B$. On W p. 223 the signs in $\beta=-i\gamma^0$ and the middle of (5.5.26) must be plus to agree at rest. In the standard basis use $TBT^\dagger$.

**Check.** $B^2=1_4$, $B^\dagger=B$, and $B(\gamma^\mu)^\dagger B=\gamma^\mu$ for all four indices.

**Result.** Same.

## D7

**Dirac adjoint**

† Used for the three-loop magnetic-response or heavy-lepton statements.

[Bar.lean](../../QED/Frozen/Algebra/Bar.lean#L18)

```lean
def bar (u : Fin 4 → ℂ) : Fin 4 → ℂ := star u ᵥ* beta
```

$$
\bar u=u^\dagger B=(\overline{u_2},\overline{u_3},\overline{u_0},\overline{u_1}).
$$

**Books and conversion.** S (38.7), p. 241, PS (3.56), p. 47 and LL (21.8), p. 77 use this adjoint. In a unitary basis $U$ the matrix becomes $UBU^\dagger$, and $(Uu)^\dagger UBU^\dagger=\bar u U^\dagger$.

**Check.** For $u=(1+i,2,3i,4)^t$, the row is $(-3i,4,1-i,2)$ and $\bar uu=22$.

**Result.** Same.

## D8

**Spin generators of Lorentz transformations**

[LorentzGen.lean](../../QED/Frozen/Algebra/LorentzGen.lean#L19)

```lean
noncomputable def lorentzGen (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (I / 4) • (gamma μ * gamma ν - gamma ν * gamma μ)
```

$$
J^{\mu\nu}=\frac i4[\gamma^\mu,\gamma^\nu].
$$

**Books and conversion.** S (40.3), p. 254 and PS (3.23), p. 40 use $J$ for the spin generators. PS p. 50 uses $\sigma^{\mu\nu}=2J^{\mu\nu}$. W (5.4.6), p. 214 uses $-i[\gamma_W^\mu,\gamma_W^\nu]/4=J^{\mu\nu}$. LL (28.2), p. 102 uses $\sigma_{LL}=-2iUJU^\dagger$ for $U=B$ or $T$.

**Check.** $J^{12}=i\gamma^1\gamma^2/2=\operatorname{diag}(\sigma_3,\sigma_3)/2$, with spin eigenvalues $\pm1/2$.

**Result.** Same after change of conventions.

## D9

**Electron spinors at rest**

† Used for the three-loop magnetic-response or heavy-lepton statements.

[RestSpinor.lean](../../QED/Frozen/Algebra/RestSpinor.lean#L20)

```lean
noncomputable def restSpinor (m : ℝ) : Fin 2 → Fin 4 → ℂ
  | 0 => ![(Real.sqrt m : ℂ), 0, (Real.sqrt m : ℂ), 0]
  | 1 => ![0, (Real.sqrt m : ℂ), 0, (Real.sqrt m : ℂ)]
```

For $m>0$, put $\xi_+=(1,0)^t$, $\xi_-=(0,1)^t$. The two rest spinors are $u_s(0)=\sqrt m\binom{\xi_s}{\xi_s}$, with labels $0,1$ respectively.

**Books and conversion.** S (38.6), p. 240 and PS (3.47), p. 45 give these columns. W (5.5.35), p. 224 divides by $\sqrt{2m}$. LL (23.12), p. 86 gives the standard-basis column $Tu_s(0)=\sqrt{2m}\binom{\xi_s}{0}$.

**Check.** $Bu_s(0)=u_s(0)$, so $(X+m)u_s(0)=0$ at rest. Applying $J^{12}$ gives $\pm u_s(0)/2$ and $\bar u_su_s=2m$.

**Result.** Same after change of conventions, for positive mass.

## D10

**Electron spinors at finite momentum**

† Used for the three-loop magnetic-response or heavy-lepton statements.

[Spinor.lean](../../QED/Frozen/Algebra/Spinor.lean#L21)

```lean
noncomputable def spinor (m : ℝ) (p : Fin 4 → ℝ) (s : Fin 2) : Fin 4 → ℂ :=
  (((Real.sqrt (2 * m * (m + p 0)))⁻¹ : ℝ) : ℂ) •
    ((((m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) - slash p) *ᵥ restSpinor m s)
```

For $E>0$, $m>0$ and $E^2-\mathbf p^2=m^2$,

$$
u_s(p)=\frac{(m1_4-X)u_s(0)}{\sqrt{2m(m+E)}}.
$$

**Books and conversion.** S (38.11–12), p. 241 boosts with rapidity $\sinh\eta=\lvert\mathbf p\rvert/m$. Set $A=\mathbf p\cdot\boldsymbol\sigma$. In blocks the formula gives

$$
u_s(p)=\frac1{\sqrt{2(E+m)}}\binom{((E+m)1_2-A)\xi_s}{((E+m)1_2+A)\xi_s}.
$$

These are S's boost blocks by the half-angle identities $\cosh(\eta/2)=\sqrt{(E+m)/(2m)}$, $\sinh(\eta/2)=\lvert\mathbf p\rvert/\sqrt{2m(E+m)}$. Squaring the two blocks gives $E1_2\mp A$, with positive eigenvalues before squaring. Hence they are the positive matrix square roots in PS (3.50), p. 46. In LL (23.9), p. 85, applying $T$ gives upper block $\sqrt{E+m}\xi_s$ and lower block $A\xi_s/\sqrt{E+m}$. W (5.5.6), p. 221 adds the normalization $1/\sqrt{2E}$ to our spinor. These labels transport rest-frame spin.

**Check.** Multiply by $X+m$: the result is zero by D5. The product of the two Hermitian blocks is $((E+m)^2-\mathbf p^2)/(2(E+m))=m$. Thus $\bar uu=2m$ and the sum of the squares gives $u^\dagger u=2E$.

**Result.** Same after change of conventions on the positive-mass future shell. The spin label specifies transported rest-frame spin.
