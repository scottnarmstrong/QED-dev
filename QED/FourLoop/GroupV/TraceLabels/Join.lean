/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.Places
public import QED.FourLoop.GroupV.TraceLabels.Monomials
public import QED.FourLoop.GroupV.TargetCoefficients

/-!
# From the runs and the sums to the stored target

* `FactorRun`, `WordRun`, `PartRun`: the result of a run, for the labels as units;
* `HasValue`: a list of labels with coefficients has a given value; `RunHasValue`: the same for the
  coefficients of a run;
* `factor_run`, `words_run`, `part_run`: the value of a run as a factor or as a sum of terms;
* `val_step`: a product with one more factor; `val_of_sum`: the table of a sum;
* `isStoredSum_of_hosts`: **the terms of all hosts add up to the stored target**.
-/

@[expose] public section

open Finset QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.LineTrace hiding Point
open QED.FourLoop.LineTrace (Point)
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.TraceLabels

noncomputable section

/-- The sums of labels of a host. -/
abbrev HostLabels : Type := LabelSum labelCount

/-- A real number as a sum of labels. -/
abbrev scalar (d : ℝ) : HostLabels := algebraMap ℝ HostLabels d

/-! ### What the runs give -/

/-- **The result of the run of a factor.** -/
structure FactorRun (G : Gram) (num : List (ℕ × ℤ) → ℕ) (l : List (ℤ × List Point))
    (bs : List ℕ) (L : Lay) (T : Target) : Prop where
  fits : L.Fits T
  size : T.size < 2 ^ L.W
  value : ∀ (δ : HostLabels) (u : ℕ → HostLabelsˣ), (l.map fun x => (x.1 : HostLabels) *
    lineValue (dataAt δ u G) num x.2).sum =
    (bs.map (dataAt δ u G).inv).prod * (4 * L.valueAt T δ u)

/-- **The result of the run of a word.** -/
structure WordRun (G : Gram) (num : List (ℕ × ℤ) → ℕ) (l : List (ℤ × List Point))
    (bs : List ℕ) (L : Lay) (T : Target) : Prop where
  fits : L.Fits T
  size : T.size < 2 ^ L.W
  value : ∀ (δ : HostLabels) (u : ℕ → HostLabelsˣ), (l.map fun x => (x.1 : HostLabels) *
    reading (dataAt δ u G) num x.2).sum =
    (bs.map (dataAt δ u G).inv).prod * (4 * L.valueAt T δ u)

/-- **The result of the run of a part of a word.** -/
structure PartRun (G : Gram) (num : List (ℕ × ℤ) → ℕ) (m : ℤ) (v : List Point)
    (p : Bool × List ℕ) (bs : List ℕ) (L : Lay) (T : Target) : Prop where
  fits : L.Fits T
  size : T.size < 2 ^ L.W
  value : ∀ (δ : HostLabels) (u : ℕ → HostLabelsˣ), (m : HostLabels) * partValue (dataAt δ u G) num
    v p.1 p.2 =
    (bs.map (dataAt δ u G).inv).prod * (4 * L.valueAt T δ u)

/-- The numbers of the lines matter only at the lines of the word. -/
theorem PartRun.num {G : Gram} {num num' : List (ℕ × ℤ) → ℕ} {m : ℤ} {v : List Point}
    {p : Bool × List ℕ} {bs : List ℕ} {L : Lay} {T : Target} (h : PartRun G num' m v p bs L T)
    (ha : agree num' num v = true) (hp : ∀ g ∈ p.2, g < v.length - 1) :
    PartRun G num m v p bs L T :=
  ⟨h.fits, h.size, fun δ u => by rw [← partValue_num _ ha p.1 hp]; exact h.value δ u⟩

/-! ### Values -/

/-- The list `A` has the value `q • P`. -/
def HasValue (d : ℝ) (A : List (ℕ × List ℤ)) (q : ℚ) (P : HostLabels) : Prop :=
  listAt (zVar labelCount) (scalar (d - 4)) A = (q : ℝ) • P

/-- The coefficients `T` with the monomial `b` have the value `c • P`. -/
def RunHasValue (d : ℝ) (L : Lay) (T : Target) (b : ℕ → ℕ) (c : ℚ) (P : HostLabels) : Prop :=
  (monomial b : HostLabels) * L.valueAt T (scalar d) runUnits = (c : ℝ) • P

private theorem two_pow_smul (n : ℕ) (P : HostLabels) : ((2 : ℝ) ^ n) • P = 2 ^ n * P := by
  rw [Algebra.smul_def, map_pow, map_ofNat]

private theorem runHasValue_of {d : ℝ} {L : Lay} {T : Target} {ph base : List ℕ} {t : ℕ}
    {P : HostLabels}
    (h : 2 ^ t * P = 4 * 2 ^ base.length * (monomial (baseExponents ph base) : HostLabels) *
        L.valueAt T (scalar d) runUnits) :
    RunHasValue d L T (baseExponents ph base) (2 ^ t / (4 * 2 ^ base.length)) P := by
  have h1 : ((2 : ℝ) ^ (base.length + 2)) • ((monomial (baseExponents ph base) : HostLabels) *
      L.valueAt T (scalar d) runUnits) = ((2 : ℝ) ^ t) • P := by
    rw [two_pow_smul, two_pow_smul, h]; ring
  have h2 : ((2 : ℝ) ^ (base.length + 2)) ≠ 0 := by positivity
  rw [RunHasValue, ← inv_smul_smul₀ h2 (_ * _), h1, smul_smul]
  congr 1
  push_cast
  rw [pow_add]
  field_simp
  norm_num

/-- The list with the single term `1` has the value `1`. -/
theorem val_one (d : ℝ) :
    HasValue d [(28823037615171174, [1])] 1 1 := by
      rw [HasValue, listAt_one, Rat.cast_one, one_smul]

/-- A list multiplied by an integer. -/
theorem HasValue.scale {d : ℝ} {A : List (ℕ × List ℤ)} {q : ℚ} {P : HostLabels}
    (h : HasValue d A q P) (o : ℤ) :
    HasValue d (A.map fun e => (e.1, scaleL o e.2)) (o * q) P := by
  have h1 : listAt (zVar labelCount) (scalar (d - 4)) (A.map fun e => (e.1, scaleL o e.2)) =
      (o : HostLabels) * listAt (zVar labelCount) (scalar (d - 4)) A := by
    rw [listAt, listAt, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    rw [Function.comp_apply, polyAt_scaleL, mul_assoc]
  rw [HasValue, h1, h, ← map_intCast (algebraMap ℝ HostLabels), ← Algebra.smul_def, smul_smul]
  push_cast
  rfl

/-- **A product with one more factor.** -/
theorem val_step {d : ℝ} {f : Fam} {L : Lay} {b : ℕ → ℕ} {r : List ℕ} {κ : ℕ} {q c : ℚ}
    {P Q : HostLabels} (hf : f.Of L b r κ) (ho : f.Ok) (hE : L.low ≤ f.E) (hA : HasValue d f.A q Q)
    (hT : RunHasValue d L f.T b c P) {q' : ℚ} (hq : q' = 2 ^ (f.E - L.low) * q * c) :
    HasValue d f.list q' (Q * P) := by
  have h1 : scalar (d - 4) + 4 = scalar d := by
    rw [scalar, scalar, map_sub, map_ofNat, sub_add_cancel]
  have h3 := Fam.value (two labelCount) (zVar labelCount) hf (two_val labelCount) ho hE
    (scalar (d - 4))
  rw [h1] at h3
  have h4 : ((2 : ℝ) ^ (f.E - L.low)) • (((q : ℝ) • Q) * ((c : ℝ) • P)) = (q' : ℝ) • (Q * P) := by
    rw [smul_mul_smul_comm, smul_smul, hq]
    push_cast
    ring_nf
  rw [HasValue, h3, ← h4, ← hA, ← hT, two_pow_smul, monomial]
  ring

/-! ### Runs as factors and terms of a host -/

variable {mask : Fin 7 → Finset Photon} {D : Fin 5 → Fin 5 → MvPolynomial (Fin (4 + 7 + 3)) ℝ}
  {G : Gram} {num : List (ℕ × ℤ) → ℕ} {d : ℝ}

/-- The finite test that `ph` are the photons of `v₀` and `bs` are numbers of labels. -/
def monoOk (v₀ : List (Word.Point 4)) (ph bs : List ℕ) : Bool :=
  decide (∀ i : Fin 4, Word.Point.photon i ∈ v₀ ↔ i.val ∈ ph) && decide (∀ i ∈ ph,
    i < 4) && decide (∀ j ∈ bs, j < 14)

private theorem runHasValue_of_monoOk {v₀ : List (Word.Point 4)} {ph bs : List ℕ}
    (h : monoOk v₀ ph bs = true) {L : Lay} {T : Target} {X P : HostLabels} {t : ℕ}
    (hX : X = (bs.map (dataAt (scalar d) runUnits G).inv).prod *
        (4 * L.valueAt T (scalar d) runUnits))
    (hP : P = ((1 / 2 : ℝ) ^ t) • (photonMonomial (q := 7) 3 v₀ * X)) :
    RunHasValue d L T (baseExponents ph bs) (2 ^ t / (4 * 2 ^ bs.length)) P := by
  simp only [monoOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 : monomial (baseExponents ph bs) = monomial (fun i => if i ∈ ph then 1 else 0) *
    monomial fun i => bs.count i := monomial_add _ _
  refine runHasValue_of ?_
  rw [hP, ← two_pow_smul, smul_smul, ← mul_pow, show (2 * (1 / 2) : ℝ) = 1 by norm_num, one_pow,
    one_smul, hX, photonMonomial_eq v₀ ph h.1.1 h.1.2, inv_prod_eq _ _ h.2, h2, Units.val_mul]
  ring

/-- **A factor of a term from its run.** -/
theorem factor_run (hm : Matches mask D (dataAt (scalar d) runUnits G) num d)
    (hi : Function.Injective mask) {x : ReadingFactor} {n : ℕ} {v₀ : List (Word.Point 4)}
    (hx : FactorFits mask x n v₀) {l : List (ℤ × List Point)} (hl : l.Perm (linesOf 1 x))
    {ph bs : List ℕ} (hb : monoOk v₀ ph bs = true) {L : Lay} {T : Target}
    (hr : FactorRun G num l bs L T) :
    RunHasValue d L T (baseExponents ph bs) (2 ^ ReadingFactor.twos x n / (4 * 2 ^ bs.length))
      (factorLabels mask D d x) :=
  runHasValue_of_monoOk hb (hr.value _ _) (factorLabels_places hm hi hx hl)

/-- **The terms of a word from its run.** -/
theorem words_run (hm : Matches mask D (dataAt (scalar d) runUnits G) num d)
    (hi : Function.Injective mask) {ks : List (ℤ × List Photon × ℕ)} {n : ℕ}
    {v₀ : List (Word.Point 4)} (hx : ∀ k ∈ ks, FactorFits mask (.vertex true k.2.1 k.2.2 0 0) n v₀)
    {l : List (ℤ × List Point)}
    (hl : l.Perm (ks.flatMap fun k => linesOf k.1 (.vertex true k.2.1 k.2.2 0 0)))
    {num' : List (ℕ × ℤ) → ℕ} (hn : (l.all fun y => agree num' num y.2) = true) {ph bs : List ℕ}
    (hb : monoOk v₀ ph bs = true) {L : Lay} {T : Target} (hr : WordRun G num' l bs L T) :
    RunHasValue d L T (baseExponents ph bs) (2 ^ (n + 2) / (4 * 2 ^ bs.length)) (ks.map fun k =>
      termLabels mask D d (bare k.1 k.2.1 k.2.2)).sum :=
  runHasValue_of_monoOk hb (hr.value _ _) (terms_of_run hm hi hx hl hn)

/-- The contribution of a part of the word `v` with the weight `m`. -/
def partLabels (d : ℝ) (G : Gram) (num : List (ℕ × ℤ) → ℕ) (n : ℕ)
    (v₀ : List (Word.Point 4)) (m : ℤ) (v : List Point) (p : Bool × List ℕ) :
    HostLabels :=
  ((1 / 2 : ℝ) ^ (n + 2)) • (photonMonomial (q := 7) 3 v₀ * ((m : HostLabels) *
    partValue (dataAt (scalar d) runUnits G) num v p.1 p.2))

/-- **The contribution of a part of a word from its run.** -/
theorem part_run {n : ℕ} {v₀ : List (Word.Point 4)} {ph bs : List ℕ}
    (hb : monoOk v₀ ph bs = true) {m : ℤ} {v : List Point} {p : Bool × List ℕ} {L : Lay}
    {T : Target} (hr : PartRun G num m v p bs L T) :
    RunHasValue d L T (baseExponents ph bs) (2 ^ (n + 2) / (4 * 2 ^ bs.length)) (partLabels d G num
      n v₀ m v p) :=
  runHasValue_of_monoOk hb (hr.value _ _) rfl

/-- **The parts of a word add up to its term.** -/
theorem parts_sum (hm : Matches mask D (dataAt (scalar d) runUnits G) num d)
    (hi : Function.Injective mask) {m : ℤ} {w : List Photon} {a n : ℕ} {v₀ : List (Word.Point 4)}
    (hx : FactorFits mask (.vertex true w a 0 0) n v₀) {v : List Point}
    (hl : linesOf m (.vertex true w a 0 0) = [(m, v)]) {ps : List (Bool × List ℕ)}
    (hp : partsOk v ps = true) :
    (ps.map (partLabels d G num n v₀ m v)).sum = termLabels mask D d (bare m w a) := by
  have h1 := terms_places hm hi (ks := [(m, w, a)]) (n := n) (v₀ := v₀) (by simpa using hx) (l :=
    [(m, v)]) (by simp [hl])
  have h2 := reading_of_parts (dataAt (scalar d) runUnits G) (num := num) m hp _ fun p _ => rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
  rw [h1, h2, ← List.sum_map_mul_left, List.smul_sum, List.map_map]
  rfl

/-! ### Products -/

/-- The list `A` has the value of the product of the factors `xs`, times `q`. -/
def HasProductValue (mask : Fin 7 → Finset Photon)
    (D : Fin 5 → Fin 5 → MvPolynomial (Fin (4 + 7 + 3)) ℝ) (d : ℝ) (A : List (ℕ × List ℤ)) (q : ℚ)
    (xs : List ReadingFactor) : Prop := HasValue d A q (xs.map (factorLabels mask D d)).prod

/-- The empty product. -/
theorem pval_nil : HasProductValue mask D d [(28823037615171174, [1])] 1 [] := val_one d

/-- A product multiplied by an integer. -/
theorem HasProductValue.scale {A : List (ℕ × List ℤ)} {q : ℚ} {xs : List ReadingFactor}
    (h : HasProductValue mask D d A q xs) (o : ℤ) :
    HasProductValue mask D d (A.map fun e => (e.1, scaleL o e.2)) (o * q) xs := HasValue.scale h o

/-- **A product of factors with one more factor.** -/
theorem pval_step {f : Fam} {L : Lay} {b : ℕ → ℕ} {r : List ℕ} {κ : ℕ} {q c : ℚ}
    {xs : List ReadingFactor} {x : ReadingFactor} (hf : f.Of L b r κ) (ho : f.Ok) (hE : L.low ≤ f.E)
    (hA : HasProductValue mask D d f.A q xs)
    (hT : RunHasValue d L f.T b c (factorLabels mask D d x)) {q' : ℚ}
    (hq : q' = 2 ^ (f.E - L.low) * q * c) :
    HasProductValue mask D d f.list q' (xs ++ [x]) := by
  have h1 := val_step hf ho hE hA hT hq
  rwa [HasProductValue, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- **A term from the product of its factors**, in any order. -/
theorem HasProductValue.term {A : List (ℕ × List ℤ)} {q q' c : ℚ}
    {xs ys : List ReadingFactor} (h : HasProductValue mask D d A q xs) (hp : xs.Perm ys)
    (hq : q = q' * (c * (ys.map ReadingFactor.ratUnit).prod)) :
    HasValue d A q' (termLabels mask D d (c, ys)) := by
  have h1 := (hp.map (factorLabels mask D d)).prod_eq
  rw [HasProductValue, HasValue, h1] at h
  rw [HasValue, termLabels, smul_smul, h, hq]
  push_cast
  rfl

/-! ### Kernel sums -/

/-- The bounds of a family of a kernel sum from the run of its coefficients. -/
theorem fam_fits {f : Fam} {L : Lay} (h : L.Fits f.T) (hs : f.T.size < 2 ^ L.W)
    (hn : f.n = L.a) (hW : f.W = L.W) :
    f.Fits :=
  ⟨by rw [hn]; exact h.dim, by rw [hW]; exact hs⟩

/-- The value of a table from the sums for each label. -/
private theorem val_of_labels {m : ℕ} {fs : List Fam} {tab : List (ℕ × List ℤ)} (hm : m ≠ 0)
    (h2 : ∀ (y : ℕ) (x : HostLabels), (m : HostLabels) * polyAt (atLabel tab y) x =
        polyAt (atLabel (fs.flatMap Fam.list) y) x)
    {q : ℚ} {Ps : List HostLabels} (h5 : List.Forall₂ (fun f P => HasValue d f.list q P) fs Ps) :
    HasValue d tab (q / m) Ps.sum := by
  have h3 := listAt_of_labels (zVar labelCount) (scalar (d - 4)) fun y => h2 y (scalar (d - 4))
  have h4 : listAt (zVar labelCount) (scalar (d - 4)) (fs.flatMap Fam.list) = (q : ℝ) • Ps.sum := by
    rw [listAt_flatMap]
    clear * - h5
    induction h5 with
    | nil => simp
    | cons h _ ih => rw [List.map_cons, List.sum_cons, List.sum_cons, smul_add, h, ih]
  have h5 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [h4, ← map_natCast (algebraMap ℝ HostLabels), ← Algebra.smul_def] at h3
  rw [HasValue, ← inv_smul_smul₀ h5 (listAt _ _ _), h3, smul_smul]
  congr 1
  push_cast
  field_simp

/-- **The table of a kernel sum.** If each family has the value `q` times its part, the table has
the value `q / m` times the sum of the parts. -/
theorem val_of_sum {W N D' m : ℕ} (hW : 0 < W) (hN : N % 2 = 1) (hD : W * (D' + 1) < N)
    {fs : List Fam} {tab : List (ℕ × List ℤ)} (hf : ∀ f ∈ fs, f.Fits)
    (hn : ∀ p ∈ fs, ∀ e ∈ p.A, e.2.length + p.n ≤ D') (ht : ∀ e ∈ tab, e.2.length ≤ D' + 1)
    (hs : (fs.map Fam.bound).sum + m * (tab.map fun e => sizeL e.2).sum < 2 ^ W)
    (h : sumCheck (2 ^ N - 1) (2 ^ W) m fs tab = true) (hm : m ≠ 0) {q : ℚ} {Ps : List HostLabels}
    (hP : (∀ f ∈ fs, f.Ok) → List.Forall₂ (fun f P => HasValue d f.list q P) fs Ps) :
    HasValue d tab (q / m) Ps.sum := by
  obtain ⟨h1, h2⟩ := sum_of_check hW hN hD hf hn ht hs h
  exact val_of_labels hm (fun y x => h2 y x) (hP h1)

/-! ### The host -/

/-- The labels as units, as a homomorphism. -/
def labHom : Multiplicative (Fin labelCount → ℤ) →* HostLabelsˣ :=
  (AddMonoidAlgebra.of ℝ (Fin labelCount → ℤ)).toHomUnits

private theorem labHom_val (e : Fin labelCount → ℤ) :
    ((labHom (.ofAdd e) : HostLabelsˣ) : HostLabels) = labelMonomial e := rfl

private theorem zVar_hom (i : ℕ) :
    zVar labelCount i = labHom (.ofAdd fun a => if a.val = i then 1 else 0) := Units.ext rfl

private theorem lab_val (y : ℕ) :
    (lab (zVar labelCount) y : HostLabels) = labelMonomial (labelPowers y) := by
  have h1 : lab (zVar labelCount) y = ∏ i ∈ range 14,
      labHom (.ofAdd (((digitAt y i : ℤ) - 6) • fun a : Fin labelCount =>
      if a.val = i then 1 else 0)) := by
    have h0 (f : ℕ → HostLabelsˣ) (n : ℕ) : ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, prod_range_succ,
          List.map_singleton, List.prod_singleton]
    rw [← h0]
    exact congrArg List.prod (List.map_congr_left fun i _ => by rw [zVar_hom, ← map_zpow,
      ofAdd_zsmul])
  have h2 : (∑ i ∈ range 14, (((digitAt y i : ℤ) - 6) • fun a : Fin labelCount =>
      if a.val = i then (1 : ℤ) else 0)) = labelPowers y := by
    funext a
    rw [Finset.sum_apply, sum_eq_single_of_mem a.val (mem_range.2 a.2)]
    · simp [labelPowers, digitAt, QED.Algebra.CompactCert.dgt]
    · intro i _ hi
      simp [hi.symm]
  rw [h1, ← map_prod, ← ofAdd_sum, h2, labHom_val]

private theorem polyAt_scalar (c : List ℤ) (x : ℝ) :
    polyAt c (scalar x) = scalar (realPolynomial c x) := by
  induction c with
  | nil => exact (map_zero _).symm
  | cons a c ih =>
    change (a : HostLabels) + scalar x * polyAt c (scalar x) = scalar (a + x * realPolynomial c x)
    rw [ih, scalar, scalar, scalar, map_add, map_mul, map_intCast]

/-- **The sum of the terms of a host is the stored target**, if the stored rows have this value
with the factor `16`. -/
theorem host_value (B : TargetRows.Data) (k : Fin 17) {S : HostLabels}
    (h : HasValue d (B.rows k) 16 S) :
    S = targetOnHost hostLabels B.coefficientsOf (fun _ => [1]) k d := by
  have h1 : listAt (zVar labelCount) (scalar (d - 4)) (B.rows k) =
      (16 : ℝ) • targetOnHost hostLabels B.coefficientsOf (fun _ => [1]) k d := by
    rw [B.targetOnHost_eq, listAt, List.smul_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
    rw [Function.comp_apply, polyAt_scalar, lab_val, ← Algebra.smul_def, smul_smul]
    congr 1
    ring
  rw [HasValue, h1] at h
  have h2 : ((16 : ℚ) : ℝ) = 16 := by norm_num
  rw [h2] at h
  exact (smul_right_injective _ (by norm_num : (16 : ℝ) ≠ 0) h).symm

private theorem rowNumbers_length (l : List ℕ) :
    (TargetRows.rowNumbers l).length ≤ 32 * l.length := by
  have h1 (c : List ℕ) (r : List ℕ) :
      (List.rec (motive := fun _ => List ℕ) r (fun r _ ih' =>
        bif Nat.beq r 0 then ih' else r :: ih') c).length ≤ c.length + r.length := by
    induction c with
    | nil => simp
    | cons a c ih =>
      change (bif Nat.beq a 0 then _ else _ : List ℕ).length ≤ _
      cases Nat.beq a 0 <;> simp only [Bool.cond_true, Bool.cond_false, List.length_cons] <;> omega
  induction l with
  | nil => simp [TargetRows.rowNumbers]
  | cons s l ih =>
    refine (h1 (TargetRows.chunkRows s) (TargetRows.rowNumbers l)).trans ?_
    have : (TargetRows.chunkRows s).length = 32 := rfl
    rw [this, List.length_cons]
    omega

/-- **The rows of a host from a kernel sum**; `n` bounds the number of the chunks. -/
theorem val_of_rows {W N D' m n : ℕ} (hW : 0 < W) (hN : N % 2 = 1) (hD : W * (D' + 1) < N)
    (hD6 : 6 ≤ D') {fs : List Fam} {l : List ℕ} (hf : ∀ f ∈ fs, f.Fits)
    (hn : ∀ p ∈ fs, ∀ e ∈ p.A, e.2.length + p.n ≤ D') (hl : l.length ≤ n)
    (hs : (fs.map Fam.bound).sum + m * (32 * n * (7 * 2 ^ 23)) < 2 ^ W)
    (h : sumRows (2 ^ N - 1) (2 ^ W) m fs (TargetRows.rowNumbers l) = true) (hm : m ≠ 0) {q : ℚ}
    {Ps : List HostLabels}
    (hP : (∀ f ∈ fs, f.Ok) → List.Forall₂ (fun f P => HasValue d f.list q P) fs Ps) :
    HasValue d ((TargetRows.rowNumbers l).map TargetRows.labelledCoefficients) (q / m) Ps.sum := by
  have h3 : (TargetRows.rowNumbers l).length ≤ 32 * n :=
    (rowNumbers_length l).trans (Nat.mul_le_mul_left _ hl)
  obtain ⟨h1, h2⟩ := sum_of_rows hW hN hD hf hn hD6
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)) _)
      hs) h
  exact val_of_labels hm (fun y x => h2 y x) (hP h1)

/-! ### The terms of a host -/

/-- The terms of a host may be summed in any order. -/
theorem host_terms {C : List (Fin 17 × ReadingTerm)} {k : Fin 17} {l : List ReadingTerm}
    (h : ((C.filter fun κ => κ.1 = k).map Prod.snd).Perm l) (d : ℝ) :
    ((C.filter fun κ => κ.1 = k).map fun κ => termLabels (hostPhotons κ.1)
      (hostDots κ.1) d κ.2).sum =
      (l.map (termLabels (hostPhotons k) (hostDots k) d)).sum := by
  rw [← (h.map _).sum_eq, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun κ hκ => ?_)
  have h1 : κ.1 = k := of_decide_eq_true (List.mem_filter.1 hκ).2
  rw [Function.comp_apply, h1]

/-- The sum over groups is the sum over all their members. -/
theorem groups_sum (f : ReadingTerm → HostLabels) (gs : List (List ReadingTerm)) :
    (gs.map fun g => (g.map f).sum).sum = (gs.flatten.map f).sum := by
  rw [List.map_flatten, List.sum_flatten, List.map_map]
  rfl

/-- **The test of the stored target from the sums of the hosts.** A host without terms and without
rows needs no sum. -/
theorem isStoredSum_of_hosts {C : List (Fin 17 × ReadingTerm)} {B : TargetRows.Data}
    (h : ∀ k : Fin 17, (C.filter (fun κ => κ.1 = k) = [] ∧ B.B k = []) ∨ ∀ d : ℝ,
      ((C.filter fun κ => κ.1 = k).map fun κ =>
        termLabels (hostPhotons κ.1) (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels B.coefficientsOf (fun _ => [1]) k d) :
    IsStoredSum hostPhotons hostDots C (targetOnHost hostLabels B.coefficientsOf fun _ => [1]) := by
  intro d k
  obtain ⟨h1, h2⟩ | h := h k
  · rw [h1, B.targetOnHost_eq, TargetRows.Data.rows, h2]
    rfl
  · exact h d

end

end QED.FourLoop.GroupV.TraceLabels

end
