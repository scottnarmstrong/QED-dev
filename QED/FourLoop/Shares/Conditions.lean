/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Definitions
public import QED.FourLoop.Statement.LevelMove
public import QED.FourLoop.Statement.LevelSolver
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The conditions on a selected family are affine in the level-two counterterms

For a selection of one-particle irreducible graphs that contains every one-vertex graph, a change of
the level-`2` counterterms changes the selected parts of orders `6` and `7` by the tree graphs only.
Hence the on-shell value and slope and the zero-transfer charge of the selected family move as for
the full one-particle irreducible parts.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.Graded QED.GradedProof QED.GradedProof.GEx2
open QED.WickModel (Params Contraction IsOnePI fermionSign)
open QED.Numerical.Level
namespace QED.FourLoop.Shares
noncomputable section
open scoped Classical

/-- A selection of contractions with given external fields. -/
abbrev Selection (nf na : ℕ) :=
  ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → Prop

/-- Only one-particle irreducible graphs are selected, and all those with one vertex are. -/
structure Proper {nf na : ℕ} (Sel : Selection nf na) : Prop where
  irreducible : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
    Sel C g → IsOnePI C
  tree : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
    IsOnePI C → N = 1 → Sel C g

variable {F : Type} [Fintype F] [DecidableEq F] {nf na N : ℕ}

/-- A graph of order `6` or `7` that reads level `2` has one vertex. -/
def OnlyTrees (nf na j : ℕ) : Prop :=
  ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ), IsOnePI C →
    Active κ j → N = 1

theorem trees_self : OnlyTrees 1 0 0 := by
  intro N κ C _ h
  obtain ⟨⟨t⟩,ho⟩ := h
  refine eq_one_of_grading_ne_zero_se (κ:=κ) (g:=fun _ => 1)
    (fun hh => one_ne_zero (congrFun hh t)) ?_
  rw [one_sum (by omega) t]
  omega

theorem trees_vertex : OnlyTrees 1 1 1 := by
  intro N κ C hc h
  obtain ⟨⟨t⟩,ho⟩ := h
  refine eq_one_of_level (κ:=κ) (g:=fun _ => 1)
    (fun hh => one_ne_zero (congrFun hh t)) ?_ C hc
  rw [one_sum (by omega) t]
  omega

theorem difference {Sel : Selection nf na} (hs : Proper Sel) {j : ℕ} (hj : j ≤ 1)
    (ht : OnlyTrees nf na j) (P : Params) (Φ : Lepton.Flavors F) {D E : Counterterms F}
    (h : Agree D E 2) (po pi : Fin nf → Fin 4 → ℝ) (q : Fin na → Fin 4 → ℝ)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    selectedPart P Φ D nf na Sel (6+j) po pi q a b μ -
        selectedPart P Φ E nf na Sel (6+j) po pi q a b μ =
      onePIPart P Φ D nf na (6+j) po pi q a b μ - onePIPart P Φ E nf na (6+j) po pi q a b μ := by
  simp only [onePIPart,selectedPart,← Finset.sum_sub_distrib,← mul_sub]
  refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => ?_)
  have ho := (Finset.mem_filter.mp hg).2
  by_cases hl : ∀ t, g t < 2
  · have hz (C : Contraction nf na κ) : contractionValue P Φ D C g po pi q a b μ -
        contractionValue P Φ E C g po pi q a b μ = 0 :=
      sub_eq_zero.mpr (row_low P Φ D E C po pi q a b μ h g hl)
    simp only [hz,mul_zero,Finset.sum_const_zero]
  · push Not at hl
    obtain ⟨t,hu⟩ := hl
    have ha := (top hj (k:=2) (by omega) t hu).1
    rw [Finset.filter_congr fun C _ =>
      ⟨hs.irreducible C g,fun hc => hs.tree C g hc (ht C hc ha)⟩]

variable {P : Params} {Φ : Lepton.Flavors F} {D E : Counterterms F} {f : F} {s a c : ℝ}

/-- Real shell value `s` and slope `a` of a selected self-energy of order `e⁶`. -/
def SelfReading (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (Sel : Selection 1 0)
    (f : F) (s a : ℝ) : Prop :=
  ∃ r > 0, ∃ A B : ℝ → ℂ,
    (∀ p : Fin 4 → ℝ, -(Φ.mass f + r) ^ 2 < Minkowski.dot p p → ∀ α β : Fin 4,
      Tendsto (fun ε : ℝ => selfEnergySelPart { P with ε := ε } Φ D Sel f 3 p α β) (𝓝[>] 0)
        (𝓝 ((A (Minkowski.dot p p) • Dirac.slash p
          + (B (Minkowski.dot p p) * Φ.mass f) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) α β))) ∧
    A (-Φ.mass f ^ 2) * ((-Φ.mass f : ℝ) : ℂ) + B (-Φ.mass f ^ 2) * Φ.mass f = s ∧
    HasDerivAt (shellFun A B (Φ.mass f)) (a:ℂ) (-Φ.mass f)

/-- Zero-transfer charge `c` of a selected vertex of order `e⁷`. -/
def ChargeReading (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (Sel : Selection 1 1)
    (f : F) (c : ℝ) : Prop :=
  ∀ p : Fin 4 → ℝ, Minkowski.dot p p = -Φ.mass f ^ 2 → 0 < p 0 → ∀ (μ : Fin 4)
    (u w : Fin 4 → ℂ), Dirac.slash p *ᵥ u = -((Φ.mass f : ℂ) • u) →
    w ᵥ* Dirac.slash p = -((Φ.mass f : ℂ) • w) →
    Tendsto (fun ε : ℝ => w ⬝ᵥ (familyVertex { P with ε := ε } { Φ with openLine := f } D Sel 7
      p p μ *ᵥ u)) (𝓝[>] 0) (𝓝 ((c : ℂ) * (w ⬝ᵥ (Dirac.gamma μ *ᵥ u))))

theorem self_zero {Sel : Selection 1 0} :
    SelfReading P Φ D Sel f 0 0 ↔ IsOnShellSelAt P Φ D Sel f 3 := by
  simp only [SelfReading,IsOnShellSelAt,Complex.ofReal_zero]
  exact Iff.rfl

theorem charge_zero {Sel : Selection 1 1} :
    ChargeReading P Φ D Sel f 0 ↔ IsChargeNormalizedSelAt P Φ D Sel f 3 := by
  simp only [ChargeReading,IsChargeNormalizedSelAt,Complex.ofReal_zero,zero_mul]

/-- The limit determines the two readings. -/
theorem self_unique {Sel : Selection 1 0} (hm : 0 < Φ.mass f) {s' a' : ℝ}
    (h : SelfReading P Φ D Sel f s a) (h' : SelfReading P Φ D Sel f s' a') : s = s' ∧ a = a' := by
  obtain ⟨r,hr,A,B,hl,hv,hd⟩ := h
  obtain ⟨r',hr',A',B',hl',hv',hd'⟩ := h'
  have he := eventuallyEq_of_tendsto hm hr hr' hl hl'
  have hx := he.self_of_nhds
  have hc : Tendsto (fun z : ℝ => -z^2) (𝓝 (-Φ.mass f)) (𝓝 (-Φ.mass f^2)) := by
    have hu : Continuous fun z : ℝ => -z^2 := by fun_prop
    simpa only [neg_sq] using hu.tendsto (-Φ.mass f)
  have hz : shellFun A B (Φ.mass f) =ᶠ[𝓝 (-Φ.mass f)] shellFun A' B' (Φ.mass f) :=
    (hc.eventually he).mono fun z h => by simp only [shellFun,h.1,h.2]
  rw [hx.1,hx.2] at hv
  exact ⟨Complex.ofReal_injective (hv.symm.trans hv'),
    Complex.ofReal_injective (hd.unique (hd'.congr_of_eventuallyEq hz))⟩

theorem charge_unique {Sel : Selection 1 1} (hm : 0 < Φ.mass f) {c' : ℝ}
    (h : ChargeReading P Φ D Sel f c) (h' : ChargeReading P Φ D Sel f c') : c = c' := by
  set p : Fin 4 → ℝ := Pi.single 0 (Φ.mass f)
  have hp : Minkowski.dot p p = -Φ.mass f ^ 2 := by simp [p,Minkowski.dot_eq]; ring
  have hp0 : 0 < p 0 := by simp [p,hm]
  obtain ⟨u,w,hu,hw,hne⟩ := OneLoop.VertexLimit.exists_sandwich_gamma_zero_ne_zero hm hp hp0
  exact Complex.ofReal_injective (mul_right_cancel₀ hne
    (tendsto_nhds_unique (h p hp hp0 0 u w hu hw) (h' p hp hp0 0 u w hu hw)))

/-- A change of the level-`2` coefficients moves the two self-energy readings affinely. -/
theorem SelfReading.move {Sel : Selection 1 0} (hs : Proper Sel)
    (h : SelfReading P Φ D Sel f s a) (he : Agree E D 2) {x y : ℝ}
    (hx : x = P.e^6 * (E.d₂ f 2 - D.d₂ f 2)) (hy : y = P.e^6 * (E.dm f 2 - D.dm f 2)) :
    SelfReading P Φ E Sel f (s + x * Φ.mass f - y * Φ.mass f) (a-x) := by
  obtain ⟨r,hr,A,B,hlim,hv,hd⟩ := h
  set M := Φ.mass f
  let A' : ℝ → ℂ := fun q => A q - x
  let B' : ℝ → ℂ := fun q => B q - y
  have hSig : ∀ ε p α β, selfEnergySelPart { P with ε := ε } Φ E Sel f 3 p α β =
      selfEnergySelPart { P with ε := ε } Φ D Sel f 3 p α β -
        ((x : ℂ) • Dirac.slash p + ((y * M : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) α β := by
    intro ε p α β
    have h0 := self_plus (k:=1) { P with ε := ε } Φ E D he f p α β
    have h1 := difference hs (j:=0) (by decide) trees_self { P with ε := ε }
      { Φ with openLine := f } he ![p] ![p] ![] ![α] ![β] ![]
    rw [hx,hy]
    simp only [fermionTree,selfEnergyPart,selfEnergySelPart,Matrix.of_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,M,Nat.reduceAdd,Nat.reduceMul,Nat.add_zero] at h0 h1 ⊢
    push_cast at h0 ⊢
    linear_combination h0 + (1/I) * h1
  refine ⟨r,hr,A',B',?_,?_,?_⟩
  · intro p hp α β
    have ht := (hlim p hp α β).sub (tendsto_const_nhds (x :=
      ((x : ℂ) • Dirac.slash p + ((y * M : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) α β))
    simp only [← hSig] at ht
    convert ht using 2
    simp only [A',B',Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · simp only [A',B']
    push_cast
    rw [← hv]
    push_cast
    ring
  · have hu : shellFun A' B' M = fun z => shellFun A B M z - ((x : ℂ) * z + (y*M:ℝ)) := by
      funext z
      simp only [shellFun,A',B']
      push_cast
      ring
    rw [hu, Complex.ofReal_sub]
    refine hd.sub ?_
    simpa using ((hasDerivAt_id (-M)).ofReal_comp.const_mul (x : ℂ)).add_const
      (((y * M : ℝ) : ℂ))

theorem ChargeReading.move {Sel : Selection 1 1} (hs : Proper Sel)
    (h : ChargeReading P Φ D Sel f c) (he : Agree E D 2) :
    ChargeReading P Φ E Sel f (c + P.e^7 * (E.d₁ f 2 - D.d₁ f 2)) := by
  intro p hp hp0 μ u w hu hw
  let x := P.e^7 * (E.d₁ f 2 - D.d₁ f 2)
  have ht := (h p hp hp0 μ u w hu hw).add (tendsto_const_nhds (x :=
    (x:ℂ) * (w ⬝ᵥ (Dirac.gamma μ *ᵥ u))))
  have hm (ε : ℝ) : familyVertex { P with ε := ε } { Φ with openLine := f } E Sel 7 p p μ =
      familyVertex { P with ε := ε } { Φ with openLine := f } D Sel 7 p p μ +
        (x:ℂ) • Dirac.gamma μ := by
    ext i j
    have h0 := congrFun (congrFun (vertex_add (k:=1) { P with ε := ε } Φ E D he f p p μ) i) j
    have h1 := difference hs (j:=1) le_rfl trees_vertex { P with ε := ε }
      { Φ with openLine := f } he (fun _ => p) (fun _ => p) (fun _ => p-p)
      (fun _ => i) (fun _ => j) (fun _ => μ)
    simp only [vertexPart,familyVertex,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,Nat.reduceAdd,Nat.reduceMul,x] at h0 h1 ⊢
    linear_combination h0 + (1/I) * h1
  simp only [hm,Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  convert ht using 2
  rw [ofReal_add,add_mul]

/-- The two conditions of a share, for arbitrary selections. -/
def Share (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (S : Selection 1 0)
    (V : Selection 1 1) (s : ℝ × ℝ × ℝ) : Prop :=
  IsOnShellSelAt P Φ (D.withLevel 2 (fun _ => s) (D.d₃ 2)) S Φ.openLine 3 ∧
    IsChargeNormalizedSelAt P Φ (D.withLevel 2 (fun _ => s) (D.d₃ 2)) V Φ.openLine 3

/-- **The share conditions are three affine equations** in the readings at vanishing level two. -/
theorem share_iff {S : Selection 1 0} {V : Selection 1 1} (hs : Proper S) (hv : Proper V)
    (hm : 0 < Φ.mass Φ.openLine) (h : SelfReading P Φ (cleared D 2) S Φ.openLine s a)
    (h' : ChargeReading P Φ (cleared D 2) V Φ.openLine c) (x : ℝ × ℝ × ℝ) :
    Share P Φ D S V x ↔
      (P.e^6 * x.2.1 = a ∧ P.e^6 * x.2.2 * Φ.mass Φ.openLine = s + a * Φ.mass Φ.openLine) ∧
        c + P.e^7 * x.1 = 0 := by
  have he : Agree (D.withLevel 2 (fun _ => x) (D.d₃ 2)) (cleared D 2) 2 :=
    below_trans (below D 2 (fun _ => x,D.d₃ 2)) (below_symm (below D 2 0))
  have h₁ := h.move hs he (x:=P.e^6*x.2.1) (y:=P.e^6*x.2.2)
    (by simp [cleared,replaceAt,Counterterms.withLevel])
    (by simp [cleared,replaceAt,Counterterms.withLevel])
  have h₂ : ChargeReading P Φ (D.withLevel 2 (fun _ => x) (D.d₃ 2)) V Φ.openLine
      (c + P.e^7 * x.1) := by
    simpa [cleared,replaceAt,Counterterms.withLevel] using h'.move hv he
  unfold Share
  rw [← self_zero,← charge_zero]
  refine and_congr ⟨fun hh => ?_,fun hh => ?_⟩ ⟨fun hh => ?_,fun hh => ?_⟩
  · obtain ⟨hu,hw⟩ := self_unique hm h₁ hh
    exact ⟨by linear_combination -hw,by linear_combination -hu - Φ.mass Φ.openLine * hw⟩
  · have e₁ : s + P.e^6*x.2.1 * Φ.mass Φ.openLine - P.e^6*x.2.2 * Φ.mass Φ.openLine = 0 := by
      linear_combination -hh.2 + Φ.mass Φ.openLine * hh.1
    rwa [e₁,hh.1,sub_self] at h₁
  · exact charge_unique hm h₂ hh
  · rwa [hh] at h₂

/-- **Existence and uniqueness of a share** from the readings of the family. -/
theorem exists_unique {S : Selection 1 0} {V : Selection 1 1} (hs : Proper S) (hv : Proper V)
    (hp : P.e ≠ 0) (hm : 0 < Φ.mass Φ.openLine)
    (h : SelfReading P Φ (cleared D 2) S Φ.openLine s a)
    (h' : ChargeReading P Φ (cleared D 2) V Φ.openLine c) :
    ∃! x : ℝ × ℝ × ℝ, Share P Φ D S V x := by
  have h₆ : P.e^6 ≠ 0 := pow_ne_zero _ hp
  have h₇ : P.e^7 ≠ 0 := pow_ne_zero _ hp
  have hM := hm.ne'
  refine ⟨(-c/P.e^7,a/P.e^6,(s+a*Φ.mass Φ.openLine)/(P.e^6*Φ.mass Φ.openLine)),
    (share_iff hs hv hm h h' _).mpr ⟨⟨by field_simp,by field_simp⟩,by field_simp; ring⟩,?_⟩
  rintro ⟨x,y,z⟩ hx
  obtain ⟨⟨hy,hz⟩,hc⟩ := (share_iff hs hv hm h h' _).mp hx
  simp only at hy hz hc
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp <;> linarith

end
end QED.FourLoop.Shares
end
