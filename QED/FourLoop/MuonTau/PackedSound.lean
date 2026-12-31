module

public import QED.FourLoop.MuonTau.PackedWeights
public import QED.Numerics.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Soundness of packing the two positive spectral sums into one natural number -/

@[expose] public section

namespace QED.FourLoop.MuonTau

/-- The fixed-point spectral scale. -/
def packedScale : ℕ := 2 ^ 192 * 2 ^ 192

/-- Separation between the two spectral lanes. -/
def packedLane : ℕ := (2 ^ 200) ^ 4

/-- A balanced tree of spectral nodes, carrying the two scaled weights and scaled threshold. -/
inductive SpectralTree where
  | leaf (j : ℤ) (a p q : ℕ)
  | branch (l r : SpectralTree)

namespace SpectralTree

/-- Evaluate the packed sum using one integer reciprocal per leaf. -/
def packed (u : ℕ) : SpectralTree → ℕ
  | .leaf _ a p q => (p + packedLane * q) * (packedScale * packedScale / (a + u))
  | .branch l r => packed u l + packed u r

/-- Evaluate the first lane separately. -/
def first (u : ℕ) : SpectralTree → ℕ
  | .leaf _ a p _ => p * (packedScale * packedScale / (a + u))
  | .branch l r => first u l + first u r

/-- Evaluate the second lane separately. -/
def second (u : ℕ) : SpectralTree → ℕ
  | .leaf _ a _ q => q * (packedScale * packedScale / (a + u))
  | .branch l r => second u l + second u r

/-- The number of summands. -/
def size : SpectralTree → ℕ
  | .leaf _ _ _ _ => 1
  | .branch l r => size l + size r

/-- Each positive weight is at most one in fixed-point units and thresholds exceed one. -/
def Valid : SpectralTree → Prop
  | .leaf _ a p q => packedScale ≤ a ∧ p ≤ packedScale ∧ q ≤ packedScale
  | .branch l r => Valid l ∧ Valid r

/-- The packed computation equals the sum of its two lanes. -/
theorem packed_eq (u : ℕ) (t : SpectralTree) : t.packed u = t.first u + packedLane * t.second u := by
  induction t with
  | leaf j a p q => simp only [packed, first, second]; ring
  | branch l r hl hr => simp only [packed, first, second, hl, hr]; ring

private theorem inv_le_scale {u a : ℕ} (h : packedScale ≤ a) :
    packedScale * packedScale / (a + u) ≤ packedScale := by
  have hp : 0 < packedScale := by unfold packedScale; positivity
  apply Nat.div_le_of_le_mul
  exact Nat.mul_le_mul_right _ (h.trans (Nat.le_add_right _ _))

/-- A uniform bound on the first separate lane. -/
theorem first_le (u : ℕ) {t : SpectralTree} (h : t.Valid) : t.first u ≤ t.size * (packedScale * packedScale) := by
  induction t with
  | leaf j a p q =>
    have hv : packedScale ≤ a ∧ p ≤ packedScale ∧ q ≤ packedScale := h
    simp only [first, size, one_mul]
    exact Nat.mul_le_mul hv.2.1 (inv_le_scale hv.1)
  | branch l r hl hr =>
    have hv : l.Valid ∧ r.Valid := h
    simp only [first, size, Nat.add_mul]
    exact Nat.add_le_add (hl hv.1) (hr hv.2)

/-- The first lane can be extracted by remainder if the bound excludes carry. -/
theorem mod_eq_first {t : SpectralTree} (h : t.Valid) (hs : t.size * (packedScale * packedScale) < packedLane)
    (u : ℕ) : t.packed u % packedLane = t.first u := by
  rw [packed_eq, Nat.mul_comm packedLane, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt ((first_le u h).trans_lt hs)]

/-- The second lane can be extracted by integer division under the same bound. -/
theorem div_eq_second {t : SpectralTree} (h : t.Valid) (hs : t.size * (packedScale * packedScale) < packedLane)
    (u : ℕ) : t.packed u / packedLane = t.second u := by
  rw [packed_eq, Nat.mul_comm packedLane, Nat.add_mul_div_right _ _ (by unfold packedLane; positivity),
    Nat.div_eq_of_lt ((first_le u h).trans_lt hs), zero_add]

end SpectralTree

/-- A reciprocal rounded down at the spectral scale is within one unit of the exact reciprocal. -/
theorem packed_reciprocal {a u : ℕ} (h : 0 < a + u) :
    let R := packedScale * packedScale / (a + u)
    let x := (a : ℝ) / packedScale + (u : ℝ) / packedScale
    (R : ℝ) / packedScale ≤ x⁻¹ ∧ x⁻¹ - (R : ℝ) / packedScale ≤ 1 / packedScale := by
  dsimp
  have hs : 0 < (packedScale : ℝ) := by unfold packedScale; positivity
  have hd : 0 < (a : ℝ) + u := by exact_mod_cast h
  have he : ((a : ℝ) / packedScale + (u : ℝ) / packedScale)⁻¹ = packedScale / ((a : ℝ) + u) := by
    rw [← add_div, inv_div]
  rw [he]
  have hlow : ((packedScale * packedScale / (a + u) : ℕ) : ℝ) * ((a : ℝ) + u) ≤
      (packedScale : ℝ) * packedScale := by exact_mod_cast Nat.div_mul_le_self (packedScale * packedScale) (a + u)
  have hhi : (packedScale : ℝ) * packedScale <
      (((packedScale * packedScale / (a + u) : ℕ) : ℝ) + 1) * ((a : ℝ) + u) := by
    have hh : (packedScale : ℝ) * packedScale < ((a : ℝ) + u) *
        (((packedScale * packedScale / (a + u) : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (packedScale * packedScale) h
    simpa only [mul_comm ((a : ℝ) + u)] using hh
  constructor
  · rw [div_le_div_iff₀ hs hd]
    exact hlow
  · rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hd hs]
    nlinarith

/-- Real resolvent perturbation bound for positive thresholds and weights. -/
theorem resolvent_perturbation {a a' u u' w w' ε : ℝ}
    (ha : 3 ≤ a) (ha' : 3 ≤ a') (hu : 0 ≤ u) (hu' : 0 ≤ u')
    (hw' : |w'| ≤ 1) (hε : 0 ≤ ε)
    (ea : |a-a'| ≤ ε) (eu : |u-u'| ≤ ε) (ew : |w-w'| ≤ ε) :
    |w/(a+u) - w'/(a'+u')| ≤ ε / 3 + 2*ε/9 := by
  have hd : 0 < a+u := by linarith
  have hd' : 0 < a'+u' := by linarith
  have e : w/(a+u) - w'/(a'+u') = (w-w')/(a+u) + w' * ((a'+u')-(a+u))/((a+u)*(a'+u')) := by
    field_simp
    ring
  have hb : |(a'+u')-(a+u)| ≤ 2*ε := by
    calc _ = |(a'-a)+(u'-u)| := by congr 1; ring
      _ ≤ |a'-a| + |u'-u| := abs_add_le _ _
      _ ≤ 2*ε := by rw [abs_sub_comm a' a, abs_sub_comm u' u]; linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hd']
  have h1 : |w-w'|/(a+u) ≤ ε/3 := div_le_div₀ hε ew (by norm_num) (by linarith)
  have hn : |w'| * |(a'+u')-(a+u)| ≤ 2*ε := by
    calc |w'| * |(a'+u')-(a+u)| ≤ 1 * |(a'+u')-(a+u)| :=
        mul_le_mul_of_nonneg_right hw' (abs_nonneg _)
      _ ≤ 2*ε := by simpa using hb
  have hden : 9 ≤ (a+u)*(a'+u') := by
    nlinarith [mul_nonneg (show 0 ≤ a+u-3 by linarith) (show 0 ≤ a'+u'-3 by linarith)]
  have h2 : |w'| * |(a'+u')-(a+u)|/((a+u)*(a'+u')) ≤ 2*ε/9 :=
    div_le_div₀ (by positivity) hn (by norm_num) hden
  linarith

/-- The rounding of a single scaled resolvent product. -/
theorem packed_leaf_error {A U W : ℕ} {a u w ε : ℝ}
    (ha : 3 ≤ a) (hA : 3 ≤ (A : ℝ) / packedScale)
    (hu : 0 ≤ u) (hW : W ≤ packedScale) (hε : 1 / (packedScale : ℝ) ≤ ε)
    (ea : |a - (A : ℝ) / packedScale| ≤ ε)
    (eu : |u - (U : ℝ) / packedScale| ≤ ε)
    (ew : |w - (W : ℝ) / packedScale| ≤ ε) :
    |w / (a+u) - ((W * (packedScale * packedScale / (A+U)) : ℕ) : ℝ) /
      (packedScale : ℝ)^2| ≤ 2*ε := by
  have hs : 0 < (packedScale : ℝ) := by unfold packedScale; positivity
  have hW' : (W : ℝ) / packedScale ≤ 1 := (div_le_one hs).2 (by exact_mod_cast hW)
  have hW0 : 0 ≤ (W : ℝ) / packedScale := by positivity
  have hε0 : 0 ≤ ε := (by positivity : 0 ≤ 1 / (packedScale : ℝ)).trans hε
  have ha0 : 0 < A + U := by
    by_contra! h
    have hA0 : A = 0 := by omega
    simp [hA0] at hA
    linarith
  have h := packed_reciprocal ha0
  dsimp only at h
  have hround : |(W : ℝ) / packedScale * (((A : ℝ) / packedScale + (U : ℝ) / packedScale)⁻¹ -
      ((packedScale * packedScale / (A + U) : ℕ) : ℝ) / packedScale)| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hW0, abs_of_nonneg (sub_nonneg.mpr h.1)]
    calc _ ≤ 1 * (1 / (packedScale : ℝ)) := mul_le_mul hW' h.2 (sub_nonneg.mpr h.1) (by norm_num)
      _ ≤ ε := by simpa using hε
  have hp := resolvent_perturbation ha hA hu (by positivity : 0 ≤ (U:ℝ)/packedScale)
    (by rw [abs_of_nonneg hW0]; exact hW') hε0 ea eu ew
  push_cast
  have e : w / (a+u) - (W:ℝ) * ((packedScale * packedScale / (A+U) : ℕ):ℝ) /
      (packedScale:ℝ)^2 =
    (w/(a+u) - ((W:ℝ)/packedScale)/((A:ℝ)/packedScale+(U:ℝ)/packedScale)) +
    (W:ℝ)/packedScale * (((A:ℝ)/packedScale+(U:ℝ)/packedScale)⁻¹ -
      ((packedScale*packedScale/(A+U):ℕ):ℝ)/packedScale) := by
    simp only [div_eq_mul_inv, mul_pow, inv_pow]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

namespace SpectralTree

/-- Predicate checked independently at every leaf. -/
def All (P : ℤ → ℕ → ℕ → ℕ → Prop) : SpectralTree → Prop
  | .leaf j a p q => P j a p q
  | .branch l r => All P l ∧ All P r

/-- Grid indices represented in order by the leaves. -/
def indices : SpectralTree → List ℤ
  | .leaf j _ _ _ => [j]
  | .branch l r => indices l ++ indices r

/-- A sum of real values at the leaves. -/
def realSum (f : ℤ → ℝ) : SpectralTree → ℝ
  | .leaf j _ _ _ => f j
  | .branch l r => realSum f l + realSum f r

theorem realSum_eq (f : ℤ → ℝ) (t : SpectralTree) : t.realSum f = (t.indices.map f).sum := by
  induction t with
  | leaf j a p q => simp [realSum, indices]
  | branch l r hl hr => simp [realSum, indices, hl, hr]

/-- Add the per-leaf error charges in the second lane. -/
theorem second_error {t : SpectralTree} {u : ℕ} {f : ℤ → ℝ} {ε : ℝ}
    (h : t.All (fun j a _ q => |f j - ((q * (packedScale*packedScale/(a+u)) : ℕ) : ℝ) /
      (packedScale:ℝ)^2| ≤ ε)) :
    |t.realSum f - (t.second u : ℝ) / (packedScale:ℝ)^2| ≤ t.size * ε := by
  induction t with
  | leaf j a p q => simpa [All,realSum,second,size] using h
  | branch l r hl hr =>
    have hh : l.All _ ∧ r.All _ := h
    simp only [realSum,second,size,Nat.cast_add]
    rw [add_div,add_mul,show l.realSum f + r.realSum f -
      ((l.second u:ℝ)/(packedScale:ℝ)^2 + (r.second u:ℝ)/(packedScale:ℝ)^2) =
        (l.realSum f - (l.second u:ℝ)/(packedScale:ℝ)^2) +
        (r.realSum f - (r.second u:ℝ)/(packedScale:ℝ)^2) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hl hh.1) (hr hh.2))

end SpectralTree

end QED.FourLoop.MuonTau
end
