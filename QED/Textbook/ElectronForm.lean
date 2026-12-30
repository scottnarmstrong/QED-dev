/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.MassShell
public import QED.GradedProof.LeptonFamilies.LeptonSplit
public import QED.Frozen.FourLoop.ElectronFlavors

@[expose] public section

open Filter Topology Matrix QED.WickModel QED.Graded QED.PowerCounting
open QED.LeptonFamilies QED.FourLoop
open QED.OrderNine (Regulated Ct)
open QED.Minkowski (dot)
open scoped Classical

namespace QED.GradedProof.Bridge

noncomputable section

private theorem axis_translate (s : ℝ) :
    Curve (fun t => axis (s + t)) := by
  convert Curve.linear (axis s) (![(-1 : ℝ)/2, 1/2, 0, 0] : Vec) using 1
  funext t i
  fin_cases i <;> simp [axis] <;> ring

private theorem analytic_read {F : Vec → Matrix (Fin 4) (Fin 4) ℂ} {s m : ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun t => F (axis (s + t)) i j) 0) :
    AnalyticAt ℝ (coeffA F) s ∧ AnalyticAt ℝ (coeffB m F) s := by
  have ht (M : Matrix (Fin 4) (Fin 4) ℂ) :
      AnalyticAt ℝ (fun t => trace (M * F (axis (s + t)))) 0 := by
    unfold trace
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    change AnalyticAt ℝ (fun t => ∑ j : Fin 4, M i j * F (axis (s + t)) j i) 0
    exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (h j i)
  have hb : AnalyticAt ℝ (fun t => trace (F (axis (s + t)))) 0 := by
    simpa using ht 1
  have ha := (ht (Dirac.slash ray)).mul (analyticAt_const (v := (4 : ℂ)⁻¹))
  have hb := hb.mul (analyticAt_const (v := (4 * (m : ℂ))⁻¹))
  have hshift : AnalyticAt ℝ (fun t : ℝ => t - s) s := analyticAt_id.sub analyticAt_const
  have he : (fun t : ℝ => t - s) s = 0 := sub_self _
  rw [← he] at ha hb
  constructor
  · unfold coeffA
    have h := ha.comp (f := fun t : ℝ => t - s) hshift
    convert h using 1
    funext t
    simp [div_eq_mul_inv]
  · unfold coeffB
    have h := hb.comp (f := fun t : ℝ => t - s) hshift
    convert h using 1
    funext t
    simp [div_eq_mul_inv]

/-- Both invariant coefficients of a lepton self-energy are analytic in the squared momentum
throughout the region below the threshold, including at null momentum. -/
theorem lepton_form_analytic {F : Type} [Fintype F] [DecidableEq F] {P : Params}
    {Φ : Lepton.Flavors F} {D : Counterterms F} {rep : F → F} {k : ℕ}
    (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k) {s : ℝ}
    (hs : -(reach P Φ) ^ 2 < s) :
    AnalyticAt ℝ (coeffA (selfLimit P Φ D k)) s ∧
      AnalyticAt ℝ (coeffB (Φ.mass Φ.openLine) (selfLimit P Φ D k)) s := by
  apply analytic_read
  intro i j
  apply selfLimit_analytic hA hD _ (axis_translate s) i j
  simpa [axis_sq] using hs

private theorem electron_admissible {P : Params} (hp : Regulated P) :
    Admissible P (electronFlavors P) leptonRep :=
  admissible_leptonFlavors hp.hm hp.hγ hp.hΛ hp.h₁ hp.h₂
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) hp.ha hp.hb
    (fun j => j.elim0) (fun j => j.elim0)

/-- The limit of the full order-`e^{2k}` electron self-energy, including its counterterms. -/
def electronSelfEnergy (P : Params) (D : Ct) (k : ℕ) : Vec → Matrix (Fin 4) (Fin 4) ℂ :=
  selfLimit P (electronFlavors P) D k

/-- The coefficient of the slashed momentum in the electron self-energy of order `e^{2k}`. -/
def electronA (P : Params) (D : Ct) (k : ℕ) : ℝ → ℂ :=
  coeffA (electronSelfEnergy P D k)

/-- The coefficient of the mass in the electron self-energy of order `e^{2k}`. -/
def electronB (P : Params) (D : Ct) (k : ℕ) : ℝ → ℂ :=
  coeffB P.m (electronSelfEnergy P D k)

/-- The explicit positive radius `min(m, mγ, Λ)` for the electron form factors. -/
theorem electron_radius_pos {P : Params} (hp : Regulated P) : 0 < lightRadius P :=
  (electron_admissible hp).lightRadius_pos

/-- Below the mass plus the lightest mass, the full electron self-energy of each order through
`e^{6}` has its covariant form as an entrywise limit when the prescription tends to zero,
provided counterterms agree within the flavour block through the three orders. -/
theorem electron_self_energy_limit {P : Params} {D : Ct} (hp : Regulated P)
    (hD : BlockedBelow D leptonRep 3) {k : ℕ} (hk : k ≤ 3)
    {p : Vec} (hs : -(P.m + lightRadius P) ^ 2 < dot p p) :
    electronSelfEnergy P D k p = form P.m (electronA P D k) (electronB P D k) p ∧
    ∀ i j : Fin 4,
      Tendsto (fun ε => selfEnergyPart {P with ε} (electronFlavors P) D (.inl 0) k p i j)
        (𝓝[>] 0) (𝓝 (electronSelfEnergy P D k p i j)) := by
  have hb : BlockedBelow D leptonRep k := fun f n hn => hD f n (by omega)
  exact ⟨selfLimit_form (electron_admissible hp) hb hs,
    selfLimit_tendsto (electron_admissible hp) hb hs⟩

/-- The electron form factors through order `e^{6}` are analytic in the real squared momentum
over the whole region `s > -(m + min(m,mγ,Λ))²`. -/
theorem electron_form_analytic {P : Params} {D : Ct} (hp : Regulated P)
    (hD : BlockedBelow D leptonRep 3) {k : ℕ} (hk : k ≤ 3)
    {s : ℝ} (hs : -(P.m + lightRadius P) ^ 2 < s) :
    AnalyticAt ℝ (electronA P D k) s ∧ AnalyticAt ℝ (electronB P D k) s :=
  lepton_form_analytic (electron_admissible hp)
    (fun f n hn => hD f n (by omega)) hs

/-- Any other form factors giving the same limits agree with the electron form factors
at every squared momentum in the common region of their validity. -/
theorem electron_form_unique {P : Params} {D : Ct} (hp : Regulated P)
    (hD : BlockedBelow D leptonRep 3) {k : ℕ} (hk : k ≤ 3)
    {r : ℝ} {A B : ℝ → ℂ}
    (h : ∀ p : Vec, -(P.m + r) ^ 2 < dot p p → ∀ i j : Fin 4,
      Tendsto (fun ε => selfEnergyPart {P with ε} (electronFlavors P) D (.inl 0) k p i j)
        (𝓝[>] 0) (𝓝 (form P.m A B p i j)))
    {s : ℝ} (h₁ : -(P.m + lightRadius P) ^ 2 < s) (h₂ : -(P.m + r) ^ 2 < s) :
    electronA P D k s = A s ∧ electronB P D k s = B s := by
  apply read_coeffs hp.hm
  ext i j
  exact tendsto_nhds_unique ((electron_self_energy_limit hp hD hk (p := axis s)
    (by rwa [axis_sq])).2 i j)
    (h _ (by rwa [axis_sq]) i j)

end

end QED.GradedProof.Bridge

end
