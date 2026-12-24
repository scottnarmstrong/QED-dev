/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtNumLinkOne
public import QED.ChainProof.SetCLinkIntOne

/-!
# The one-loop counterterm graphs and their numerators

For each one-loop class of counterterm graphs: `value_*` writes the graded value of the graph as
the integral of `linkIntegrand`, in the routing `rowU`, `extU` (the loop momentum runs along the
electron line), at the open-line parameters with the counterterms of the level of the graph;
`link_*` identifies the soft Pauli projection of this integrand at `ε = 0`, with loop momentum
`m ℓ`, as `linkOneK Q ℓ` times the numerator `seCt…` at the photon momentum `-ℓ`.

* level `1`: `repS2`, `repS3`, `repS4` ↔ `seCtOneG 2, 1, 0`; `repS0`, `repS1` ↔ `seCtOneF 1, 0`;
* level `0`: `seOneGG`, `seOneGF`, `seOneFF`.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel QED.TwoLoop.Enumeration
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.ChainProof.SetECtLine

namespace QED.ChainProof.SetECtNumLink

open QED.ChainProof.SetEEnum QED.ChainProof.SetCLink

/-! ### The routing -/

/-- The loop momentum runs along the electron line; `σ = ±1` on the photon line. -/
def rowU {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (σ : ℤ) (f : Line C)
    (_ : Fin 1) : ℤ :=
  match f with
  | .inl _ => 1
  | .inr _ => σ

/-- `p'` on the lines with `b`, `p` on the other electron lines. -/
def extU {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (b : FermionLine C → Bool)
    (f : Line C) : Fin 2 → ℤ :=
  match f with
  | .inl f => if b f then ![0, 1] else ![1, 0]
  | .inr _ => ![0, 0]

theorem det_rowU {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (e : Fin 1 → Line C) (_ : Function.Injective e)
    (_ : ∀ r, IsChord (e r)) : IsUnit (Matrix.of fun r s => rowU C σ (e r) s).det := by
  rw [Matrix.det_fin_one, Matrix.of_apply, Int.isUnit_iff]
  rcases e 0 with _ | _
  · exact .inl rfl
  · exact hσ

/-- The fermion line that enters the vertex after the external photon vertex `x`, for vertices
numbered from the incoming end. -/
def aft {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (x : Fin N)
    (f : FermionLine C) : Bool := decide (x < f.1.1)

/-- The same for vertices numbered from the outgoing end. -/
def aftR {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (x : Fin N)
    (f : FermionLine C) : Bool := decide (f.1.1 < x)

/-! ### Level `1`: `gaugeCt` -/

/-- The three graphs with a level-`1` `gaugeCt` at the vertex `v` in incoming-to-outgoing order. -/
def oneGKind (v : Fin 3) : Fin 3 → Wick.VertexKind := ![kS4, kS3, kS2] v

/-- `repS4`, `repS3`, `repS2`. -/
def oneG : (v : Fin 3) → Contraction 1 1 (oneGKind v)
  | 0 => repS4
  | 1 => repS3
  | 2 => repS2

theorem oneG_ne : ∀ v t, oneGKind v t ≠ .photonCt := by decide

theorem oneG_slots : ∀ v t, 0 < (oneGKind v t).photonSlots := by decide

/-- The open-line data of `oneG v`. -/
def openG (v : Fin 3) : OpenData (oneG v) 1 where
  ord := Fin.revPerm
  line i := ⟨⟨i.succ.rev, oneG_ne v _⟩, by revert v i; decide +kernel⟩
  phot _ := ⟨⟨0, ⟨0, oneG_slots v 0⟩⟩, by revert v; decide +kernel⟩
  x0 := ⟨1, ⟨0, oneG_slots v 1⟩⟩
  tag _ := 0
  hκ := oneG_ne v
  h0 := by revert v; decide
  hcyc := by revert v; decide +kernel
  hline := by revert v; decide +kernel
  hhead _ := rfl
  htail := by revert v; decide +kernel
  hout := by revert v; decide +kernel
  hin := by revert v; decide +kernel
  hphot := by revert v; decide +kernel
  hx0 := by revert v; decide +kernel
  hslot := by revert v; decide +kernel
  htail' := by revert v; decide +kernel
  hhead' := by revert v; decide +kernel
  hcov := by revert v; decide +kernel

theorem inflow_rowG : ∀ v t s, inflowZ (oneG v) (fun f => rowU (oneG v) 1 f s) t = 0 := by
  decide +kernel

theorem inflow_extG : ∀ v t r, inflowZ (oneG v) (fun f => extU (oneG v) (aftR _ 1) f r) t +
    extZ (oneG v) t r = 0 := by decide +kernel

theorem loopCount_oneG : ∀ v, loopCount (oneG v) = 1 := by
  simp only [loopCount_eq_card]
  decide +kernel

/-- **The level-`n` value of the graphs with one `gaugeCt`.** -/
theorem value_oneG (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (v : Fin 3) (n : ℕ) (p' p : Fin 4 → ℝ) (μ i j : Fin 4) :
    SetCPauli.clsVal P Φ D (oneG v) (fun _ => n) p' p μ i j =
      QED.TwoLoop.jointEnergyFirstIntegral 1 fun ℓ =>
        linkIntegrand (ctParamsLevel P Φ D n) (oneG v) (rowU _ 1) (extU _ (aftR _ 1)) ℓ
          p' p μ i j :=
  clsVal_eq_integral P Φ D _ (openG v).hcyc n (loopCount_oneG v) (inflow_rowG v) (inflow_extG v)
    (det_rowU _ (.inl rfl)) p' p μ i j

/-- **`repS4`, `repS3`, `repS2` have the numerators `seCtOneG 0, 1, 2`.** -/
theorem link_oneG (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (v : Fin 3) (ℓ : Fin 4 → ℝ)
    (hk : dotV (cx ℓ) (cx ℓ) ≠ 0) (hD : dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0) :
    linkProj Q.m (linkIntegrand Q (oneG v) (rowU _ 1) (extU _ (aftR _ 1)) fun _ => Q.m • ℓ) =
      linkOneK Q ℓ * seCtOneG v Q.δ₁ (cx (-ℓ)) := by
  have R : OneRoute (openG v) (rowU _ 1) (extU _ (aftR _ 1)) fun i => decide (i = 1) :=
    ⟨by revert v; decide +kernel, rfl, fun _ => rfl, .inl rfl⟩
  refine (link_one_zero R (by clear R; revert v; decide +kernel) Q hm hε ℓ hk hD
    (Function.update 1 v (Q.δ₁ : ℂ)) fun i => ?_).trans ?_
  · fin_cases v <;> fin_cases i <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
  · simp [seCtOneG, seCtOne, seCtSlot]

/-! ### Level `1`: `fermionCt` -/

/-- The two graphs with a level-`1` `fermionCt` on the line `l` in incoming-to-outgoing order. -/
def oneFKind (l : Fin 2) : Fin 4 → Wick.VertexKind := ![kS1, kS0] l

/-- `repS1`, `repS0`. -/
def oneF : (l : Fin 2) → Contraction 1 1 (oneFKind l)
  | 0 => repS1
  | 1 => repS0

theorem oneF_ne : ∀ l t, oneFKind l t ≠ .photonCt := by decide

theorem oneF_slots : ∀ l (t : Fin 3),
    0 < (oneFKind l (![0, ![1, 2] l, 3] t)).photonSlots := by decide

/-- The open-line data of `oneF l`. -/
def openF (l : Fin 2) : OpenData (oneF l) 1 where
  ord := Fin.revPerm
  line i := ⟨⟨i.succ.rev, oneF_ne l _⟩, by revert l i; decide +kernel⟩
  phot _ := ⟨⟨0, ⟨0, oneF_slots l 0⟩⟩, by revert l; decide +kernel⟩
  x0 := ⟨![1, 2] l, ⟨0, oneF_slots l 1⟩⟩
  tag _ := 0
  hκ := oneF_ne l
  h0 := by revert l; decide
  hcyc := by revert l; decide +kernel
  hline := by revert l; decide +kernel
  hhead _ := rfl
  htail := by revert l; decide +kernel
  hout := by revert l; decide +kernel
  hin := by revert l; decide +kernel
  hphot := by revert l; decide +kernel
  hx0 := by revert l; decide +kernel
  hslot := by revert l; decide +kernel
  htail' := by revert l; decide +kernel
  hhead' := by revert l; decide +kernel
  hcov := by revert l; decide +kernel

theorem inflow_rowF : ∀ l t s, inflowZ (oneF l) (fun f => rowU (oneF l) 1 f s) t = 0 := by
  decide +kernel

theorem inflow_extF : ∀ l t r, inflowZ (oneF l)
    (fun f => extU (oneF l) (aftR _ (![1, 2] l)) f r) t + extZ (oneF l) t r = 0 := by
  decide +kernel

theorem loopCount_oneF : ∀ l, loopCount (oneF l) = 1 := by
  simp only [loopCount_eq_card]
  decide +kernel

/-- **The level-`n` value of the graphs with one `fermionCt`.** -/
theorem value_oneF (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (l : Fin 2) (n : ℕ) (p' p : Fin 4 → ℝ) (μ i j : Fin 4) :
    SetCPauli.clsVal P Φ D (oneF l) (fun _ => n) p' p μ i j =
      QED.TwoLoop.jointEnergyFirstIntegral 1 fun ℓ =>
        linkIntegrand (ctParamsLevel P Φ D n) (oneF l) (rowU _ 1) (extU _ (aftR _ (![1, 2] l))) ℓ
          p' p μ i j :=
  clsVal_eq_integral P Φ D _ (openF l).hcyc n (loopCount_oneF l) (inflow_rowF l) (inflow_extF l)
    (det_rowU _ (.inl rfl)) p' p μ i j

/-- **`repS1`, `repS0` have the numerators `seCtOneF 0, 1`.** -/
theorem link_oneF (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (l : Fin 2) (ℓ : Fin 4 → ℝ)
    (hk : dotV (cx ℓ) (cx ℓ) ≠ 0) (hD : dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0) :
    linkProj Q.m (linkIntegrand Q (oneF l) (rowU _ 1) (extU _ (aftR _ (![1, 2] l)))
        fun _ => Q.m • ℓ) =
      linkOneK Q ℓ * seCtOneF l Q.δ₂ Q.δm (cx (-ℓ)) := by
  have R : OneRoute (openF l) (rowU _ 1) (extU _ (aftR _ (![1, 2] l)))
      fun i => decide (l.predAbove i = 1) :=
    ⟨by revert l; decide +kernel, rfl, fun _ => rfl, .inl rfl⟩
  exact link_one_insert l R (by clear R; revert l; decide +kernel)
    (by clear R; revert l; decide +kernel) Q hm hε ℓ hk hD 1
    fun i => .inl ⟨by clear R; revert l i; decide +kernel, rfl⟩

/-! ### Level `0`: two `gaugeCt` -/

/-- The open-line data of `seOneGG v`. -/
def openGG (v : Fin 3) : OpenData (seOneGG v) 1 where
  ord := 1
  line i := ⟨⟨i.succ, seKGG_ne v _⟩, by revert v i; decide +kernel⟩
  phot _ := ⟨seSlotGG v 0, by revert v; decide +kernel⟩
  x0 := seSlotGG v 1
  tag _ := 0
  hκ := seKGG_ne v
  h0 := by revert v; decide
  hcyc := by revert v; decide +kernel
  hline := by revert v; decide +kernel
  hhead _ := rfl
  htail := by revert v; decide +kernel
  hout := by revert v; decide +kernel
  hin := by revert v; decide +kernel
  hphot := by revert v; decide +kernel
  hx0 := by revert v; decide +kernel
  hslot := by revert v; decide +kernel
  htail' := by revert v; decide +kernel
  hhead' := by revert v; decide +kernel
  hcov := by revert v; decide +kernel

theorem inflow_rowGG : ∀ v t s, inflowZ (seOneGG v) (fun f => rowU _ (-1) f s) t = 0 := by
  decide +kernel

theorem inflow_extGG : ∀ v t r, inflowZ (seOneGG v) (fun f => extU _ (aft _ 1) f r) t +
    extZ (seOneGG v) t r = 0 := by decide +kernel

theorem loopCount_seOneGG : ∀ v, loopCount (seOneGG v) = 1 := by
  simp only [loopCount_eq_card]
  decide +kernel

/-- **The value of `seOneGG v`.** -/
theorem value_seOneGG (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (v : Fin 3) (n : ℕ) (p' p : Fin 4 → ℝ) (μ i j : Fin 4) :
    SetCPauli.clsVal P Φ D (seOneGG v) (fun _ => n) p' p μ i j =
      QED.TwoLoop.jointEnergyFirstIntegral 1 fun ℓ =>
        linkIntegrand (ctParamsLevel P Φ D n) (seOneGG v) (rowU _ (-1)) (extU _ (aft _ 1)) ℓ
          p' p μ i j :=
  clsVal_eq_integral P Φ D _ (openGG v).hcyc n (loopCount_seOneGG v) (inflow_rowGG v)
    (inflow_extGG v) (det_rowU _ (.inr rfl)) p' p μ i j

/-- **`seOneGG v` has the numerator `seCtOneGG v`.** -/
theorem link_seOneGG (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (v : Fin 3) (ℓ : Fin 4 → ℝ)
    (hk : dotV (cx ℓ) (cx ℓ) ≠ 0) (hD : dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0) :
    linkProj Q.m (linkIntegrand Q (seOneGG v) (rowU _ (-1)) (extU _ (aft _ 1))
        fun _ => Q.m • ℓ) =
      linkOneK Q ℓ * seCtOneGG v Q.δ₁ (cx (-ℓ)) := by
  have R : OneRoute (openGG v) (rowU _ (-1)) (extU _ (aft _ 1)) fun i => decide (i = 1) :=
    ⟨by revert v; decide +kernel, rfl, fun _ => rfl, .inr rfl⟩
  refine (link_one_zero R (by clear R; revert v; decide +kernel) Q hm hε ℓ hk hD
    (Function.update (fun _ => (Q.δ₁ : ℂ)) v 1) fun i => ?_).trans ?_
  · fin_cases v <;> fin_cases i <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
  · simp [seCtOneGG, seCtOne, seCtSlot]

/-! ### Level `0`: `gaugeCt` and `fermionCt` -/

/-- The open-line data of `seOneGF v l`. -/
def openGF (v : Fin 3) (l : Fin 2) : OpenData (seOneGF v l) 1 where
  ord := 1
  line i := ⟨⟨i.succ, seKGF_ne v l _⟩, by revert v l i; decide +kernel⟩
  phot _ := ⟨seSlotGF v l 0, by revert v l; decide +kernel⟩
  x0 := seSlotGF v l 1
  tag _ := 0
  hκ := seKGF_ne v l
  h0 := by revert v l; decide
  hcyc := by revert v l; decide +kernel
  hline := by revert v l; decide +kernel
  hhead _ := rfl
  htail := by revert v l; decide +kernel
  hout := by revert v l; decide +kernel
  hin := by revert v l; decide +kernel
  hphot := by revert v l; decide +kernel
  hx0 := by revert v l; decide +kernel
  hslot := by revert v l; decide +kernel
  htail' := by revert v l; decide +kernel
  hhead' := by revert v l; decide +kernel
  hcov := by revert v l; decide +kernel

theorem inflow_rowGF : ∀ v l t s, inflowZ (seOneGF v l) (fun f => rowU _ (-1) f s) t = 0 := by
  decide +kernel

theorem inflow_extGF : ∀ v l t r, inflowZ (seOneGF v l)
    (fun f => extU _ (aft _ ((seIns1 l).succAbove 1)) f r) t + extZ (seOneGF v l) t r = 0 := by
  decide +kernel

theorem loopCount_seOneGF : ∀ v l, loopCount (seOneGF v l) = 1 := by
  simp only [loopCount_eq_card]
  decide +kernel

/-- **The value of `seOneGF v l`.** -/
theorem value_seOneGF (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (v : Fin 3) (l : Fin 2) (n : ℕ) (p' p : Fin 4 → ℝ)
    (μ i j : Fin 4) :
    SetCPauli.clsVal P Φ D (seOneGF v l) (fun _ => n) p' p μ i j =
      QED.TwoLoop.jointEnergyFirstIntegral 1 fun ℓ =>
        linkIntegrand (ctParamsLevel P Φ D n) (seOneGF v l) (rowU _ (-1))
          (extU _ (aft _ ((seIns1 l).succAbove 1))) ℓ p' p μ i j :=
  clsVal_eq_integral P Φ D _ (openGF v l).hcyc n (loopCount_seOneGF v l) (inflow_rowGF v l)
    (inflow_extGF v l) (det_rowU _ (.inr rfl)) p' p μ i j

/-- **`seOneGF v l` has the numerator `seCtOneGF v l`.** -/
theorem link_seOneGF (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (v : Fin 3) (l : Fin 2)
    (ℓ : Fin 4 → ℝ) (hk : dotV (cx ℓ) (cx ℓ) ≠ 0)
    (hD : dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0) :
    linkProj Q.m (linkIntegrand Q (seOneGF v l) (rowU _ (-1))
        (extU _ (aft _ ((seIns1 l).succAbove 1))) fun _ => Q.m • ℓ) =
      linkOneK Q ℓ * seCtOneGF v l Q.δ₁ Q.δ₂ Q.δm (cx (-ℓ)) := by
  have R : OneRoute (openGF v l) (rowU _ (-1)) (extU _ (aft _ ((seIns1 l).succAbove 1)))
      fun i => decide (l.predAbove i = 1) :=
    ⟨by revert v l; decide +kernel, rfl, fun _ => rfl, .inr rfl⟩
  refine link_one_insert l R (by clear R; revert v l; decide +kernel)
    (by clear R; revert v l; decide +kernel) Q hm hε ℓ hk hD
    (Function.update 1 v (Q.δ₁ : ℂ)) fun i => ?_
  fin_cases v <;> fin_cases l <;> fin_cases i <;>
    first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩

/-! ### Level `0`: two `fermionCt` -/

/-- The open-line data of `seOneFF m`. -/
def openFF (m : Fin 3) : OpenData (seOneFF m) 1 where
  ord := 1
  line := lineOne m
  phot := photOne m
  x0 := seSlotFF m 1
  tag _ := 0
  hκ := seKFF_ne m
  h0 := by revert m; decide
  hcyc := cycle_seOneFF m
  hline := lineOne_bijective m
  hhead _ := rfl
  htail := lineOne_tail m
  hout := out_seOneFF m
  hin := in_seOneFF m
  hphot := photOne_bijective m
  hx0 := by revert m; decide +kernel
  hslot := by revert m; decide +kernel
  htail' := by revert m; decide +kernel
  hhead' := by revert m; decide +kernel
  hcov := by revert m; decide +kernel

/-- **The value of `seOneFF m`.** -/
theorem value_seOneFF' (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (m : Fin 3) (n : ℕ) (p' p : Fin 4 → ℝ) (μ i j : Fin 4) :
    SetCPauli.clsVal P Φ D (seOneFF m) (fun _ => n) p' p μ i j =
      QED.TwoLoop.jointEnergyFirstIntegral 1 fun ℓ =>
        linkIntegrand (ctParamsLevel P Φ D n) (seOneFF m) rowOne extOne ℓ p' p μ i j :=
  clsVal_eq_integral P Φ D _ (cycle_seOneFF m) n (loopCount_seOneFF m) (inflowZ_rowOne m)
    (inflowZ_extOne m) (det_rowOne m) p' p μ i j

/-- **`seOneFF m` has the numerator `seCtOneFF m`.** -/
theorem link_seOneFF (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (m : Fin 3) (ℓ : Fin 4 → ℝ)
    (hk : dotV (cx ℓ) (cx ℓ) ≠ 0) (hD : dotV (cx (restU + ℓ)) (cx (restU + ℓ)) + 1 ≠ 0) :
    linkProj Q.m (linkIntegrand Q (seOneFF m) rowOne extOne fun _ => Q.m • ℓ) =
      linkOneK Q ℓ * seCtOneFF m Q.δ₂ Q.δm (cx (-ℓ)) := by
  have R : OneRoute (openFF m) rowOne extOne
      fun i => decide ((![3, 2, 1] m : Fin 5) ≤ i.castSucc) :=
    ⟨by revert m; decide +kernel, rfl, fun _ => rfl, .inr rfl⟩
  exact link_one_two m R (by clear R; revert m; decide +kernel) (fun _ => rfl) Q hm hε ℓ hk hD

end QED.ChainProof.SetECtNumLink

end
