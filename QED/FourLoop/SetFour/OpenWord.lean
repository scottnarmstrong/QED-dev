/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopFourC
public import QED.FourLoop.SetFour.GraphLaw
public import QED.FourLoop.SetFour.OpenPhoton

/-!
# The graphs of group IV(c) in Euclidean components

The graphs `chordC`, `currentC` and `massC` have the closed loop `fourE` and the same three photons
between the open line and the loop. In Euclidean components, at arbitrary complex momenta and at
every prescription:

* `segE`: the momenta of the four segments of the open line, `p'`, `p' - k₁`, `p' - k₃`, `p`;
* `dressedE`, `wordE`: the segments with the additional photon, and the open line;
* `placeC`: the eight places of the additional photon, counted from the output;
* `rawE_chordC`, `rawE_plain`, `rawE_massC`: the integrands of the graphs without counterterm, of
  the graph without additional photon and of the graphs with a mass insertion;
* `trace_chordE`, `trace_plainE`, `trace_massE`: at rest and with the projector they are the
  integrand of `chordLine`, `electronLine` and `massLine`.
-/

@[expose] public section

open Complex Matrix
open QED.TotalProof.Lbl
open QED.TotalProof.Lbl.Word (phase)
open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id basis realize Linear)
open QED.ChainPilot.Marked (Rule)
open QED.FourLoop.InnerLight (toE realE propAt photonAt sqC propMat_eq light_eq)
open QED.FourLoop.Ring
open QED.FourLoop.LoopB (formE formE_loop formE_in formE_out
  formE_transfer siteE lineProd_smul_smul
  sum_vertices lightE endsFour siteMat_siteK siteMat_lineThree_siteK massAt realE_realize
  openE lineProd_openE trace_openE electronDen_ne den_restE)
open QED.FourLoop.LoopC (fourE ringE_chordC ringE_massC ringE_currentC)

namespace QED.FourLoop.OpenPhoton

/-! ### The open line -/

/-- The momenta of the segments of the open line, counted from the output. -/
def segE (q' q k₁ k₃ : Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ := ![q', q' - k₁, q' - k₃, q]

/-- A segment without the additional photon. The two outer ones carry no propagator. -/
noncomputable def bareE (m : ℝ) (s : ℂ) (κ : Fin 4 → Fin 4 → ℂ) (r : Fin 4) : Mat :=
  if r = 0 ∨ r = 3 then 1 else propAt m s (κ r)

/-- The segment `r` when the additional photon with the index `τ` brings the momentum `l` to the
segments from `i` to `j`. -/
noncomputable def dressedE (m : ℝ) (s : ℂ) (κ : Fin 4 → Fin 4 → ℂ) (l : Fin 4 → ℂ)
    (τ i j r : Fin 4) : Mat :=
  if r < i ∨ j < r then bareE m s κ r else
    (if r = i then bareE m s κ r * gammaE τ else 1) * propAt m s (κ r + l) *
      (if r = j then gammaE τ * bareE m s κ r else 1)

/-- The four segments and the three vertices of the photons of the loop. -/
noncomputable def wordE (S : Fin 4 → Mat) (a : Fin 3 → Fin 4) : Mat :=
  S 0 * gammaE (a 0) * S 1 * gammaE (a 1) * S 2 * gammaE (a 2) * S 3

/-- The places of the additional photon of the graphs `chordC`, counted from the output. -/
def placeC : Fin 8 → Fin 4 × Fin 4 :=
  ![(2, 3), (1, 3), (0, 3), (2, 2), (1, 2), (0, 2), (1, 1), (0, 1)]

theorem chords_eq_places : chords = Finset.univ.image placeC := by decide

theorem placeC_injective : Function.Injective placeC := by decide

/-- The eight graphs are the eight places. -/
theorem sum_placeC {M : Type*} [AddCommMonoid M] (f : Fin 4 × Fin 4 → M) :
    ∑ c, f (placeC c) = ∑ c ∈ chords, f c := by
  rw [chords_eq_places, Finset.sum_image fun x _ y _ h => placeC_injective h]

/-- **The open line with the additional photon** at the place `c`, summed over its index. -/
noncomputable def chordE (m : ℝ) (s : ℂ) (κ : Fin 4 → Fin 4 → ℂ) (l : Fin 4 → ℂ)
    (c : Fin 4 × Fin 4) (a : Fin 3 → Fin 4) : Mat :=
  ∑ τ, wordE (dressedE m s κ l τ c.1 c.2) a

/-- The open line without additional photon. -/
noncomputable def plainE (m : ℝ) (s : ℂ) (κ : Fin 4 → Fin 4 → ℂ) (a : Fin 3 → Fin 4) : Mat :=
  wordE (bareE m s κ) a

/-- The open line with the propagator of the segment `r` doubled. -/
noncomputable def massE (m : ℝ) (s : ℂ) (κ : Fin 4 → Fin 4 → ℂ) (r : Fin 4) (a : Fin 3 → Fin 4) :
    Mat := wordE (fun j => bareE m s κ j * if j = r then bareE m s κ j else 1) a

theorem plainE_eq (m : ℝ) (s : ℂ) (q' q k₁ k₃ : Fin 4 → ℂ) (a : Fin 3 → Fin 4) :
    plainE m s (segE q' q k₁ k₃) a = openE m s q' k₁ k₃ a := by
  simp [plainE, wordE, bareE, segE, openE]

/-! ### The sites and the momenta of the graphs -/

/-- The sites of the open line of `chordC`, from the input. -/
def siteC : Fin 8 → Fin 5 → Rule (4 + 4) :=
  let o : Rule (4 + 4) := .gauge (into 3)
  let e : Rule (4 + 4) := .gauge (away 3)
  let x : Fin 4 → Rule (4 + 4) := fun j => .gauge (into j)
  ![![o, x 2, e, x 1, x 0], ![o, x 2, x 1, e, x 0], ![o, x 2, x 1, x 0, e],
    ![x 2, o, e, x 1, x 0], ![x 2, o, x 1, e, x 0], ![x 2, o, x 1, x 0, e],
    ![x 2, x 1, o, e, x 0], ![x 2, x 1, o, x 0, e]]

theorem chordC_rule : ∀ i c, (chordC i c).rule = siteC c := by decide +kernel

/-- The momenta of the open line of `chordC`, from the input. -/
def momC : Fin 8 → Fin 4 → Linear 4 :=
  let l : Linear 4 := basis (.inl 3)
  let k₀ : Linear 4 := basis (.inr true)
  let k₁ : Linear 4 := basis (.inr true) - basis (.inl 0)
  let k₂ : Linear 4 := basis (.inr true) - (basis (.inl 0) + basis (.inl 1))
  let k₃ : Linear 4 := basis (.inr false)
  ![![k₃ + l, k₂ + l, k₂, k₁], ![k₃ + l, k₂ + l, k₁ + l, k₁], ![k₃ + l, k₂ + l, k₁ + l, k₀ + l],
    ![k₂, k₂ + l, k₂, k₁], ![k₂, k₂ + l, k₁ + l, k₁], ![k₂, k₂ + l, k₁ + l, k₀ + l],
    ![k₂, k₁, k₁ + l, k₁], ![k₂, k₁, k₁ + l, k₀ + l]]

theorem chordC_electron : ∀ i c, (chordC i c).electron = momC c := by decide +kernel

theorem chordC_ends : ∀ i c, Finset.univ.val.map (chordC i c).rule +
    Finset.univ.val.map (chordC i c).ringRule =
      Finset.univ.val.map Rule.gauge + Multiset.replicate 0 .kinetic := by decide +kernel

theorem chordC_transfer : ∀ i c j,
    (chordC i c).ring j (.inr false) = -(chordC i c).ring j (.inr true) := by decide +kernel

theorem massC_ends : ∀ i v, Finset.univ.val.map (massC i v).rule +
    Finset.univ.val.map (massC i v).ringRule =
      Finset.univ.val.map Rule.gauge + Multiset.replicate 1 .kinetic := by decide +kernel

theorem massC_transfer : ∀ i v j,
    (massC i v).ring j (.inr false) = -(massC i v).ring j (.inr true) := by decide +kernel

theorem plain_ends : ∀ i, Finset.univ.val.map (plain i).rule +
    Finset.univ.val.map (plain i).ringRule =
      Finset.univ.val.map Rule.gauge + Multiset.replicate 0 .kinetic := by decide +kernel

theorem plain_electron : ∀ i, (plain i).electron =
    ![basis (.inr true) - (basis (.inl 0) + basis (.inl 1)),
      basis (.inr true) - basis (.inl 0)] := by decide +kernel

/-- The sites of the open line of `massC`, from the input. -/
def siteM : Fin 2 → Fin 4 → Rule (3 + 3) :=
  ![![.gauge (into 2), .kinetic, .gauge (into 1), .gauge (into 0)],
    ![.gauge (into 2), .gauge (into 1), .kinetic, .gauge (into 0)]]

theorem massC_rule : ∀ i v, (massC i v).rule = siteM v := by decide +kernel

/-- The momenta of the open line of `massC`, from the input. -/
def momM : Fin 2 → Fin 3 → Linear 3 :=
  let k₁ : Linear 3 := basis (.inr true) - basis (.inl 0)
  let k₂ : Linear 3 := basis (.inr true) - (basis (.inl 0) + basis (.inl 1))
  ![![k₂, k₂, k₁], ![k₂, k₁, k₁]]

theorem massC_electron : ∀ i v, (massC i v).electron = momM v := by decide +kernel

/-- The segment with the mass insertion of the graph `massC i v`. -/
def segM : Fin 2 → Fin 4 := ![2, 1]

/-! ### The open line of a graph -/

theorem siteE_into {w : ℕ} (μ : Fin 4) (ν : Fin w → Fin 4) (j : Fin w) :
    siteE μ (Fin.append ν ν) (.gauge (into j)) = gammaE (ν j) :=
  congrArg gammaE (Fin.append_right ν ν j)

theorem siteE_away {w : ℕ} (μ : Fin 4) (ν : Fin w → Fin 4) (j : Fin w) :
    siteE μ (Fin.append ν ν) (.gauge (away j)) = gammaE (ν j) :=
  congrArg gammaE (Fin.append_left ν ν j)

private theorem lineProd_four (N : Fin 5 → Mat) (S : Fin 4 → Mat) : lineProd 4 N S =
    N 4 * S 3 * (N 3 * S 2 * (N 2 * S 1 * (N 1 * S 0 * N 0))) := rfl

private theorem lineProd_three (N : Fin 4 → Mat) (S : Fin 3 → Mat) : lineProd 3 N S =
    N 3 * S 2 * (N 2 * S 1 * (N 1 * S 0 * N 0)) := rfl

/-- **The open line of `chordC`** is `wordE` with the additional photon at the place `placeC`. -/
theorem lineProd_chordC (c : Fin 8) (m : ℝ) (s : ℂ) (q' q : Fin 4 → ℂ) (z : Fin 4 → Fin 4 → ℂ)
    (μ : Fin 4) (ν : Fin 4 → Fin 4) :
    lineProd 4 (fun j => siteE μ (Fin.append ν ν) (siteC c j))
      (fun j => propAt m s (formE q' q z (momC c j))) =
        wordE (dressedE m s (segE q' q (z 0) (z 0 + z 1)) (z 3) (ν 3) (placeC c).1 (placeC c).2)
          fun j => ν j.castSucc := by
  rw [lineProd_four]
  fin_cases c <;>
    simp [siteC, momC, placeC, wordE, dressedE, bareE, segE, siteE_into, siteE_away, map_add,
      map_sub, formE_loop, formE_in, formE_out, Matrix.mul_assoc]

/-- **The open line of `massC`.** -/
theorem lineProd_massC (v : Fin 2) (m : ℝ) (s : ℂ) (q' q : Fin 4 → ℂ) (z : Fin 3 → Fin 4 → ℂ)
    (μ : Fin 4) (a : Fin 3 → Fin 4) :
    lineProd 3 (fun j => siteE μ (Fin.append a a) (siteM v j))
      (fun j => propAt m s (formE q' q z (momM v j))) =
        massE m s (segE q' q (z 0) (z 0 + z 1)) (segM v) a := by
  have h0 : Fin.append a a (3 : Fin 6) = a 0 := Fin.append_right a a 0
  have h1 : Fin.append a a (4 : Fin 6) = a 1 := Fin.append_right a a 1
  have h2 : Fin.append a a (5 : Fin 6) = a 2 := Fin.append_right a a 2
  rw [lineProd_three]
  fin_cases v <;>
    simp [siteM, momM, segM, massE, wordE, bareE, segE, h0, h1, h2, siteE, map_add,
      map_sub, formE_loop, formE_out, Matrix.mul_assoc]

/-! ### The sums over the Lorentz indices -/

/-- **A graph of IV(c) without counterterm**, summed over the Lorentz indices of the photon ends. -/
theorem sum_chordC (e m M μ₀ Λ ε : ℝ) (s s' : ℂ) (q' q : Fin 4 → ℂ) (z : Fin 4 → Fin 4 → ℂ)
    (μ α β : Fin 4) (i : Fin 6) (c : Fin 8) :
    ∑ d : Fin (4 + 4) → Id,
      lineProd 4 (fun j => siteK e μ d (siteC c j))
        (fun j => (1 / I) • propAt m s (formE q' q z ((chordC i c).electron j))) α β *
      (ringProd (fun j => siteK e μ d ((chordC i c).ringRule j))
        fun j => (1 / I) • propAt M s' (formE q' q z ((chordC i c).ring j))).trace *
      ∏ j, (1 / I) * ((Minkowski.metric (d (j.castAdd 4)) (d (j.natAdd 4)) : ℂ) *
        photonAt μ₀ Λ ε (sqC (formE q' q z (threeAndOne j)))) =
      I * e ^ 9 * phase μ * (photonAt μ₀ Λ ε (sqC (z 3)) *
        lightE μ₀ Λ ε (q' - q) (z 0) (z 0 + z 1) * ∑ a : Fin 3 → Fin 4,
          chordE m s (segE q' q (z 0) (z 0 + z 1)) (z 3) (placeC c) a α β *
            fourE i M s' (q' - q) (z 0) (z 0 + z 1) (z 2) a μ) := by
  have h1 (j : Fin 4) : formE q' q z ((chordC i c).electron j) = formE q' q z (momC c j) :=
    congrArg _ (congrFun (chordC_electron i c) j)
  have h2 (j : Fin 4) : formE q' q z ((chordC i c).ring j) =
      formE (q' - q) 0 z ((chordC i c).ring j) := formE_transfer q' q z (chordC_transfer i c j)
  have h3 : ∏ j, photonAt μ₀ Λ ε (sqC (formE q' q z (threeAndOne j))) =
      photonAt μ₀ Λ ε (sqC (z 3)) * lightE μ₀ Λ ε (q' - q) (z 0) (z 0 + z 1) := by
    rw [Fin.prod_univ_four, lightE]
    simp only [threeAndOne, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
      formE_loop, formE_in, formE_out]
    rw [add_sub_cancel_left, sub_add_eq_sub_sub]
    ring
  have he : Finset.univ.val.map (siteC c) + Finset.univ.val.map (chordC i c).ringRule =
      Finset.univ.val.map Rule.gauge + Multiset.replicate 0 .kinetic :=
    chordC_rule i c ▸ chordC_ends i c
  refine (sum_vertices he e μ α β _ _ _).trans ?_
  rw [h3]
  simp only [h1, h2]
  have h4 : (I * e : ℂ) ^ (4 + 4 + 1) * (1 / I) ^ (4 + (3 + 1) + 4) = I * e ^ 9 := by
    rw [one_div, inv_pow, mul_pow]
    have h : I ^ (4 + 4 + 1) = I := by rw [show 4 + 4 + 1 = 4 * 2 + 1 from rfl, pow_succ, pow_mul,
      I_pow_four, one_pow, one_mul]
    have h' : I ^ (4 + (3 + 1) + 4) = 1 := by rw [show 4 + (3 + 1) + 4 = 4 * 3 from rfl, pow_mul,
      I_pow_four, one_pow]
    rw [h, h', inv_one, mul_one]
  rw [h4]
  refine congrArg _ (congrArg _ ?_)
  rw [← (Fin.snocEquiv fun _ : Fin 4 => Id).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [chordE, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h5 : (Fin.snoc a ν : Fin 4 → Fin 4) = ![a 0, a 1, a 2, ν] := by
    funext j; fin_cases j <;> rfl
  have h6 := lineProd_chordC c m s q' q z μ (Fin.snoc a ν : Fin 4 → Fin 4)
  simp only [Fin.snoc_castSucc] at h6
  rw [show (Fin.snoc a ν : Fin 4 → Fin 4) 3 = ν from Fin.snoc_last ..] at h6
  have h7 := ringE_chordC i c M s' (q' - q) z a ν μ
  rw [endsFour, ← h5] at h7
  exact congrArg₂ (· * ·) (congrFun (congrFun h6 α) β) h7

private theorem photons_three (μ₀ Λ ε : ℝ) (q' q : Fin 4 → ℂ) (z : Fin 3 → Fin 4 → ℂ) :
    ∏ j, photonAt μ₀ Λ ε (sqC (formE q' q z (threeMomenta j))) =
      lightE μ₀ Λ ε (q' - q) (z 0) (z 0 + z 1) := by
  rw [Fin.prod_univ_three, lightE]
  simp only [threeMomenta, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
    formE_loop, formE_in, formE_out]
  rw [add_sub_cancel_left, sub_add_eq_sub_sub]

/-- **A graph with a mass insertion on the open line**, summed over the Lorentz indices. -/
theorem sum_massC (e m M μ₀ Λ ε : ℝ) (s s' : ℂ) (q' q : Fin 4 → ℂ) (z : Fin 3 → Fin 4 → ℂ)
    (μ α β : Fin 4) (i : Fin 6) (v : Fin 2) :
    ∑ d : Fin (3 + 3) → Id,
      lineProd 3 (fun j => siteK e μ d (siteM v j))
        (fun j => (1 / I) • propAt m s (formE q' q z ((massC i v).electron j))) α β *
      (ringProd (fun j => siteK e μ d ((massC i v).ringRule j))
        fun j => (1 / I) • propAt M s' (formE q' q z ((massC i v).ring j))).trace *
      ∏ j, (1 / I) * ((Minkowski.metric (d (j.castAdd 3)) (d (j.natAdd 3)) : ℂ) *
        photonAt μ₀ Λ ε (sqC (formE q' q z (threeMomenta j)))) =
      I * e ^ 7 * phase μ * (lightE μ₀ Λ ε (q' - q) (z 0) (z 0 + z 1) *
        ∑ a : Fin 3 → Fin 4, massE m s (segE q' q (z 0) (z 0 + z 1)) (segM v) a α β *
          fourE i M s' (q' - q) (z 0) (z 0 + z 1) (z 2) a μ) := by
  have h1 (j : Fin 3) : formE q' q z ((massC i v).electron j) = formE q' q z (momM v j) :=
    congrArg _ (congrFun (massC_electron i v) j)
  have h2 (j : Fin 4) : formE q' q z ((massC i v).ring j) =
      formE (q' - q) 0 z ((massC i v).ring j) := formE_transfer q' q z (massC_transfer i v j)
  have he : Finset.univ.val.map (siteM v) + Finset.univ.val.map (massC i v).ringRule =
      Finset.univ.val.map Rule.gauge + Multiset.replicate 1 .kinetic :=
    massC_rule i v ▸ massC_ends i v
  refine (sum_vertices he e μ α β _ _ _).trans ?_
  rw [photons_three]
  simp only [h1, h2]
  have h4 : (I * e : ℂ) ^ (3 + 3 + 1) * (1 / I) ^ (3 + (3 + 1) + 3) = I * e ^ 7 := by
    rw [one_div, inv_pow, mul_pow]
    have h : I ^ (3 + 3 + 1) = -I := by rw [show 3 + 3 + 1 = 4 + 3 from rfl, pow_add,
      I_pow_four, one_mul, I_pow_three]
    have h' : I ^ (3 + (3 + 1) + 3) = -1 := by rw [show 3 + (3 + 1) + 3 = 4 * 2 + 2 from rfl,
      pow_add, pow_mul, I_pow_four, one_pow, one_mul, I_sq]
    rw [h, h']
    ring
  rw [h4]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun a _ => ?_))
  exact congrArg₂ (· * ·) (congrFun (congrFun (lineProd_massC v m s q' q z μ a) α) β)
    (ringE_massC i v M s' (q' - q) z a μ)

theorem plain_transfer : ∀ i j,
    (plain i).ring j (.inr false) = -(plain i).ring j (.inr true) := by decide +kernel

/-- **The graph without additional photon**, summed over the Lorentz indices. -/
theorem sum_plain (e m M μ₀ Λ ε : ℝ) (s s' : ℂ) (q' q : Fin 4 → ℂ) (z : Fin 3 → Fin 4 → ℂ)
    (μ α β : Fin 4) (i : Fin 6) :
    ∑ d : Fin (3 + 3) → Id,
      lineProd 2 (fun j => siteK e μ d (lineThree id j))
        (fun j => (1 / I) • propAt m s (formE q' q z ((plain i).electron j))) α β *
      (ringProd (fun j => siteK e μ d ((plain i).ringRule j))
        fun j => (1 / I) • propAt M s' (formE q' q z ((plain i).ring j))).trace *
      ∏ j, (1 / I) * ((Minkowski.metric (d (j.castAdd 3)) (d (j.natAdd 3)) : ℂ) *
        photonAt μ₀ Λ ε (sqC (formE q' q z (threeMomenta j)))) =
      -(e : ℂ) ^ 7 * phase μ * (lightE μ₀ Λ ε (q' - q) (z 0) (z 0 + z 1) *
        ∑ a : Fin 3 → Fin 4, plainE m s (segE q' q (z 0) (z 0 + z 1)) a α β *
          fourE i M s' (q' - q) (z 0) (z 0 + z 1) (z 2) a μ) := by
  have h1 (j : Fin 2) : propAt m s (formE q' q z ((plain i).electron j)) =
      (![propAt m s (q' - (z 0 + z 1)), propAt m s (q' - z 0)] : Fin 2 → Mat) j := by
    rw [plain_electron]
    fin_cases j <;> simp [map_sub, map_add, formE_loop, formE_out]
  have h2 (j : Fin 4) : formE q' q z ((plain i).ring j) =
      formE (q' - q) 0 z ((plain i).ring j) := formE_transfer q' q z (plain_transfer i j)
  refine (sum_vertices (plain_ends i) e μ α β _ _ _).trans ?_
  rw [photons_three]
  simp only [h1, h2]
  have h4 : (I * e : ℂ) ^ (3 + 3 + 1) * (1 / I) ^ (2 + (3 + 1) + 3) = -(e : ℂ) ^ 7 := by
    rw [one_div, inv_pow, mul_pow]
    have h : I ^ (3 + 3 + 1) = -I := by rw [show 3 + 3 + 1 = 4 + 3 from rfl, pow_add,
      I_pow_four, one_mul, I_pow_three]
    have h' : I ^ (2 + (3 + 1) + 3) = I := by rw [show 2 + (3 + 1) + 3 = 4 * 2 + 1 from rfl,
      pow_succ, pow_mul, I_pow_four, one_pow, one_mul]
    rw [h, h', inv_I]
    linear_combination (e : ℂ) ^ 7 * I_sq
  rw [h4]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun a _ => ?_))
  rw [plainE_eq, ← lineProd_openE id m s q' (z 0) (z 0 + z 1) μ a fun j => rfl]
  exact congrArg _ (ringE_currentC i 0 M s' (q' - q) z a μ)

/-! ### The integrands at real momenta -/

private theorem sum_flavors {J : Type*} [Fintype J] (co : Fields → ℂ)
    (A : J → ℂ) (B : J → Fields → ℂ) (G : J → ℂ) {X : Type*} [Fintype X] (C L : ℂ) (O : X → ℂ)
    (R : Fields → X → ℂ) (h : ∀ f, ∑ d, A d * B d f * G d = C * (L * ∑ a, O a * R f a)) (y : ℂ) :
    ∑ d, y * A d * (-∑ f, co f * B d f) * G d =
      -(y * C) * (L * ∑ a, O a * ∑ f, co f * R f a) := by
  have h1 : ∑ d, y * A d * (-∑ f, co f * B d f) * G d =
      -(y * ∑ f, co f * ∑ d, A d * B d f * G d) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ => by ring)
  rw [h1, neg_mul, neg_inj]
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => by ring

theorem siteC_gauge : ∀ c j, ∃ a, siteC c j = .gauge a := by decide +kernel

theorem loopFour_gauge {n : ℕ} (e : Fin 3 → Fin n) (i : Fin 6) (j : Fin 4) :
    ∃ a, loopFour e i j = .gauge a := by
  fin_cases j <;> exact ⟨_, rfl⟩

theorem siteMat_loopFour (P : Params) (D : Ct) (f : Fields) {n : ℕ} (e : Fin 3 → Fin n)
    (μ : Id) (d : Fin (n + n) → Id) (k : Momentum) (i : Fin 6) (j : Fin 4) :
    siteMat P D f μ d k (loopFour e i j) = siteK P.e μ d (loopFour e i j) := by
  obtain ⟨a, h⟩ := loopFour_gauge e i j
  rw [h, siteMat_siteK]

/-- **The integrand of a graph of IV(c) without counterterm** in Euclidean components. -/
theorem rawE_chordC (P : Params) (D : Ct) (p' p : Momentum) (μ α β : Fin 4)
    (ℓ : Fin 4 → Momentum) (i : Fin 6) (c : Fin 8) :
    let z := fun j => realE (ℓ j)
    raw P D (chordC i c) p' p (α, β, μ) ℓ =
      -(I * (P.e : ℂ) ^ 9 / (2 * Real.pi) ^ 16) * phase μ * (photonAt P.mγ P.Λ P.ε (sqC (z 3)) *
        lightE P.mγ P.Λ P.ε (realE p' - realE p) (z 0) (z 0 + z 1) * ∑ a : Fin 3 → Fin 4,
          chordE P.m (massAt P.m P.ε) (segE (realE p') (realE p) (z 0) (z 0 + z 1)) (z 3)
            (placeC c) a α β * ∑ f, ((flavors P).coeff f : ℂ) * fourE i ((flavors P).mass f)
              (massAt ((flavors P).mass f) P.ε) (realE p' - realE p) (z 0) (z 0 + z 1) (z 2)
                a μ) := by
  intro z
  refine (raw_wordHost ..).trans ?_
  have hr (d : Fin (4 + 4) → Id) (k : Momentum) (j : Fin 5) :
      siteMat P D (.inl 0) μ d k (withEnds (lineThree (Fin.castSucc (n := 3))) (endsC c)
        (.gauge (into 3)) (.gauge (away 3)) j) = siteK P.e μ d (siteC c j) := by
    have h := congrFun (chordC_rule i c) j
    change siteMat P D (.inl 0) μ d k ((chordC i c).rule j) = _
    rw [h]
    obtain ⟨a, ha⟩ := siteC_gauge c j
    rw [ha, siteMat_siteK]
  simp only [light_eq, propMat_eq, realE_realize, siteMat_loopFour, hr]
  have h (f : Fields) := sum_chordC P.e P.m ((flavors P).mass f) P.mγ P.Λ P.ε (massAt P.m P.ε)
    (massAt ((flavors P).mass f) P.ε) (realE p') (realE p) z μ α β i c
  have h' := sum_flavors (fun f => ((flavors P).coeff f : ℂ)) _ _ _ _ _ _ _ h 1
  simp only [one_mul] at h'
  refine (congrArg _ h').trans ?_
  rw [Mixed.norm]
  push_cast
  ring

/-- **The integrand of the graph without additional photon** in Euclidean components. -/
theorem rawE_plain (P : Params) (D : Ct) (p' p : Momentum) (μ α β : Fin 4)
    (ℓ : Fin 3 → Momentum) (i : Fin 6) :
    let z := fun j => realE (ℓ j)
    raw P D (plain i) p' p (α, β, μ) ℓ =
      ((P.e : ℂ) ^ 7 / (2 * Real.pi) ^ 12) * phase μ *
        (lightE P.mγ P.Λ P.ε (realE p' - realE p) (z 0) (z 0 + z 1) * ∑ a : Fin 3 → Fin 4,
          plainE P.m (massAt P.m P.ε) (segE (realE p') (realE p) (z 0) (z 0 + z 1)) a α β *
            ∑ f, ((flavors P).coeff f : ℂ) * fourE i ((flavors P).mass f)
              (massAt ((flavors P).mass f) P.ε) (realE p' - realE p) (z 0) (z 0 + z 1) (z 2)
                a μ) := by
  intro z
  refine (raw_wordHost ..).trans ?_
  simp only [light_eq, propMat_eq, realE_realize, siteMat_lineThree_siteK, siteMat_loopFour]
  have h (f : Fields) := sum_plain P.e P.m ((flavors P).mass f) P.mγ P.Λ P.ε (massAt P.m P.ε)
    (massAt ((flavors P).mass f) P.ε) (realE p') (realE p) z μ α β i
  have h' := sum_flavors (fun f => ((flavors P).coeff f : ℂ)) _ _ _ _ _ _ _ h 1
  simp only [one_mul] at h'
  refine (congrArg _ h').trans ?_
  rw [Mixed.norm]
  push_cast
  ring

theorem siteM_kinetic : ∀ v j, siteM v j = .kinetic ∧ j = v.castSucc.succ ∨
    (∃ a, siteM v j = .gauge a) ∧ j ≠ v.castSucc.succ := by decide +kernel

/-- **The integrand of a graph with the unit mass counterterm** on the open line, in Euclidean
components. The insertion is proportional to the mass of the electron. -/
theorem rawE_massC (P : Params) (p' p : Momentum) (μ α β : Fin 4)
    (ℓ : Fin 3 → Momentum) (i : Fin 6) (v : Fin 2) :
    let z := fun j => realE (ℓ j)
    raw P QuenchedLoop.Rows.unitMass (massC i v) p' p (α, β, μ) ℓ =
      -((P.e : ℂ) ^ 9 / (2 * Real.pi) ^ 12) * P.m * phase μ *
        (lightE P.mγ P.Λ P.ε (realE p' - realE p) (z 0) (z 0 + z 1) * ∑ a : Fin 3 → Fin 4,
          massE P.m (massAt P.m P.ε) (segE (realE p') (realE p) (z 0) (z 0 + z 1)) (segM v)
            a α β * ∑ f, ((flavors P).coeff f : ℂ) * fourE i ((flavors P).mass f)
              (massAt ((flavors P).mass f) P.ε) (realE p' - realE p) (z 0) (z 0 + z 1) (z 2)
                a μ) := by
  intro z
  refine (raw_wordHost ..).trans ?_
  let t : ℂ := -I * ((P.e ^ 2 * P.m : ℝ) : ℂ)
  have hr (d : Fin (3 + 3) → Id) (S : Fin 3 → Mat) (k : Fin 4 → Momentum) :
      lineProd 3 (fun j => siteMat P QuenchedLoop.Rows.unitMass (.inl 0) μ d (k j)
        (withMass (lineThree id) v.castSucc j)) S α β =
          t * lineProd 3 (fun j => siteK P.e μ d (siteM v j)) S α β := by
    have h1 (j : Fin 4) : siteMat P QuenchedLoop.Rows.unitMass (.inl 0) μ d (k j)
        (withMass (lineThree id) v.castSucc j) =
          (if j = v.castSucc.succ then t else 1) • siteK P.e μ d (siteM v j) := by
      have h := congrFun (massC_rule i v) j
      change siteMat P QuenchedLoop.Rows.unitMass (.inl 0) μ d (k j) ((massC i v).rule j) = _
      rw [h]
      rcases siteM_kinetic v j with ⟨h, h'⟩ | ⟨⟨a, h⟩, h'⟩
      · rw [h, ite_eq_left h', siteK]
        have hf : (flavors P).mass (.inl 0) = P.m := rfl
        ext x y
        simp [hf, siteMat, Marked.openNode, TwoLoop.Insertion.fermionCtMatrix,
          QuenchedLoop.Rows.unitMass, t, mul_assoc]
      · rw [h, ite_eq_right h', one_smul, siteMat_siteK]
    have h2 := lineProd_smul_smul (fun j : Fin 4 => if j = v.castSucc.succ then t else 1) 1
      (fun j => siteK P.e μ d (siteM v j)) S
    simp only [one_smul, one_pow, mul_one, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h2
    simp only [h1]
    rw [h2, Matrix.smul_apply, smul_eq_mul]
  simp only [light_eq, propMat_eq, realE_realize, siteMat_loopFour, hr]
  have h (f : Fields) := sum_massC P.e P.m ((flavors P).mass f) P.mγ P.Λ P.ε (massAt P.m P.ε)
    (massAt ((flavors P).mass f) P.ε) (realE p') (realE p) z μ α β i v
  refine (congrArg _ (sum_flavors (fun f => ((flavors P).coeff f : ℂ)) _ _ _ _ _ _ _ h t)).trans ?_
  rw [Mixed.norm]
  push_cast
  generalize lightE P.mγ P.Λ P.ε _ _ _ * _ = R
  simp only [t]
  push_cast
  linear_combination ((P.e : ℂ) ^ 9 * P.m * phase μ * R * ((2 * (Real.pi : ℂ)) ^ 12)⁻¹) * I_sq

/-! ### The open line at rest with the projector -/

/-- The segments at rest. -/
theorem segE_rest (y : ℝ) (k₁ k₃ : E4) (r : Fin 4) :
    segE (restE y) (restE y) (castE k₁) (castE k₃) r = restE y - castE (segment k₁ k₃ r) := by
  have h : castE (0 : E4) = 0 := by funext μ; simp [castE]
  fin_cases r <;> simp [segE, segment, h]

theorem propAt_rest (k : E4) : propAt 1 (massAt 1 0) (restE 1 - castE k) = lineProp k := by
  rw [propAt, den_restE, lineProp]

theorem bareE_rest (k₁ k₃ : E4) (r : Fin 4) :
    bareE 1 (massAt 1 0) (segE (restE 1) (restE 1) (castE k₁) (castE k₃)) r =
      bare (segment k₁ k₃) r := by
  rw [bareE, segE_rest, propAt_rest, bare]

/-- The momentum `l` of the additional photon in the graph is `-l` in the definition. -/
theorem dressedE_rest (k₁ k₃ l : E4) (ν i j r : Fin 4) :
    dressedE 1 (massAt 1 0) (segE (restE 1) (restE 1) (castE k₁) (castE k₃)) (-castE l) ν i j r =
      dressed (segment k₁ k₃) l ν i j r := by
  have h : restE 1 - castE (segment k₁ k₃ r) + -castE l =
      restE 1 - castE (segment k₁ k₃ r + l) := by
    funext μ
    simp only [castE, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    push_cast
    ring
  rw [dressedE, bareE_rest, segE_rest, h, propAt_rest, dressed]

theorem trace_wordE (S : Fin 4 → Mat) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    (wordE S a * pauliE 1 u ρ).trace = lineWord S a u ρ := rfl

/-- **The open line with the additional photon at rest**: the integrand of `chordLine`. -/
theorem trace_chordE (k₁ k₃ l : E4) (c : Fin 4 × Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    (chordE 1 (massAt 1 0) (segE (restE 1) (restE 1) (castE k₁) (castE k₃)) (-castE l) c a *
      pauliE 1 u ρ).trace =
        ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ := by
  rw [chordE, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [trace_wordE]
  exact congrArg (lineWord · a u ρ) (funext fun r => dressedE_rest k₁ k₃ l ν c.1 c.2 r)

/-- **The open line without additional photon at rest** is `electronLine`. -/
theorem trace_plainE (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    (plainE 1 (massAt 1 0) (segE (restE 1) (restE 1) (castE k₁) (castE k₃)) a *
      pauliE 1 u ρ).trace = electronLine 1 k₁ k₃ a u ρ := by
  rw [plainE_eq, trace_openE]

/-- **The open line with a mass insertion at rest**: the two graphs give `massLine`. -/
theorem trace_massE (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ∑ v, (massE 1 (massAt 1 0) (segE (restE 1) (restE 1) (castE k₁) (castE k₃)) (segM v) a *
      pauliE 1 u ρ).trace = massLine k₁ k₃ a u ρ := by
  have h (r : Fin 4) : (massE 1 (massAt 1 0) (segE (restE 1) (restE 1) (castE k₁) (castE k₃)) r a *
      pauliE 1 u ρ).trace = lineWord (fun j => bare (segment k₁ k₃) j *
        if j = r then bare (segment k₁ k₃) j else 1) a u ρ := by
    rw [massE, trace_wordE]
    simp only [bareE_rest]
  simp only [h, massLine, Fin.sum_univ_two]
  rw [Finset.sum_pair (by decide), add_comm]
  rfl

end QED.FourLoop.OpenPhoton

end
