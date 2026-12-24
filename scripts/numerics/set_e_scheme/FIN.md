# Numerical test of c: the ten interior integrals

Packet `scheme`, 2026-12-24. Offline numerics, no Lean, no commit.

## 0. Prediction, written before any run

With the definitions of `ASSEMBLY.md` (sections 1 and 4, rule F0; ROUTE 6a, (D1)-(D6)), d = 4, λ = 0, Λ = ∞, fin f = (1/64)∫g_f:

    sharp damping, all ten families:      Σ fin f = a1SixSetE − c       = 0.904979269167 + 1.897759228844 = **2.802738498**
    pilot damping for f3c and f3j:        Σ fin f = a1SixSetE − c_pilot = 0.904979269167 + 4.146881252    = **5.051860522**
    f3c: fin(sharp) − fin(pilot) = E_f3c/64 = +0.515591079;   f3j: fin(sharp) − fin(pilot) = E_f3j/64 = −2.764713103
    two loops: Σ∫g (f2a, f2b, F₂, true insertion) = J₂* = 3.4933378, and J₂* − j₁*F* − a₂* = 0, that is a₂* − J₂* = −9

Target error 0.03. Any later change of a definition is recorded in section "Changes".
