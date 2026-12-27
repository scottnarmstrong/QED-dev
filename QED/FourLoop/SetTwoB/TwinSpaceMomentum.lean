/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceTame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The monomials of the four graphs are absolutely integrable in the momenta

The exponents of every monomial are read off from the lists of numerators and checked by
evaluation.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Tame
noncomputable section
variable {k : Vec4} {z : Vec4 × Vec4} {a b x y s : ℝ} {l : List (Fin 5)}
  {u₁ u₂ u₃ v₁ v₂ v₃ : ℝ}

/-! ### Exponents of a monomial -/

/-- The number of lengths of the first momentum outside the component along `n`. -/
def first (l : List (Fin 5)) : ℕ := 2 * l.count 0 + l.count 2
/-- The number of lengths of the second momentum outside the component along `n`. -/
def second (l : List (Fin 5)) : ℕ := 2 * l.count 1 + l.count 2

/-- A monomial is bounded by the lengths and the components along `n`. -/
theorem mono_le (l : List (Fin 5)) (z : Vec4 × Vec4) : ‖mono l (letters z)‖ ≤
    2 ^ l.length * ((‖z.1‖ ^ first l * (2 * |z.1 0|) ^ l.count 3) *
      (‖z.2‖ ^ second l * (2 * |z.2 0|) ^ l.count 4)) := by
  induction l with
  | nil => simp [mono, first, second]
  | cons i l h =>
    have h₁ := norm_nonneg z.1
    have h₂ := norm_nonneg z.2
    have h₃ : 0 ≤ 2 * |z.1 0| := by positivity
    have h₄ : 0 ≤ 2 * |z.2 0| := by positivity
    have hc : ‖letters z 2‖ ≤ 2 * (‖z.1‖ * ‖z.2‖) := by
      change ‖((2 * inner ℝ z.1 z.2 : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, norm_mul, Real.norm_two]
      gcongr
      exact norm_inner_le_norm _ _
    have hX : ‖letters z 3‖ = 2 * |z.1 0| := by
      change ‖2 * Complex.I * ((z.1 0 : ℝ) : ℂ)‖ = _
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      simp
    have hY : ‖letters z 4‖ = 2 * |z.2 0| := by
      change ‖2 * Complex.I * ((z.2 0 : ℝ) : ℂ)‖ = _
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      simp
    have hs : ‖letters z 0‖ = ‖z.1‖ ^ 2 := by
      change ‖((‖z.1‖ ^ 2 : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have ht : ‖letters z 1‖ = ‖z.2‖ ^ 2 := by
      change ‖((‖z.2‖ ^ 2 : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have he : mono (i :: l) (letters z) = letters z i * mono l (letters z) := by simp [mono]
    set R := (‖z.1‖ ^ first l * (2 * |z.1 0|) ^ l.count 3) *
      (‖z.2‖ ^ second l * (2 * |z.2 0|) ^ l.count 4) with hR
    have hR₀ : 0 ≤ R := by positivity
    have key {w : ℝ} (hw : ‖letters z i‖ ≤ 2 * w) (h₀ : 0 ≤ w) :
        ‖mono (i :: l) (letters z)‖ ≤ 2 ^ (l.length + 1) * (w * R) := by
      rw [he, norm_mul]
      calc _ ≤ 2 * w * (2 ^ l.length * R) := by gcongr
        _ = _ := by ring
    rw [List.length_cons]
    fin_cases i
    · refine (key (w := ‖z.1‖ ^ 2) (by change ‖letters z 0‖ ≤ _; rw [hs]; nlinarith)
        (by positivity)).trans_eq ?_
      simp [hR, first, second]
      ring
    · refine (key (w := ‖z.2‖ ^ 2) (by change ‖letters z 1‖ ≤ _; rw [ht]; nlinarith)
        (by positivity)).trans_eq ?_
      simp [hR, first, second]
      ring
    · refine (key (w := ‖z.1‖ * ‖z.2‖) hc (by positivity)).trans_eq ?_
      simp [hR, first, second]
      ring
    · refine (key (w := 2 * |z.1 0|) (by change ‖letters z 3‖ ≤ _; rw [hX]; linarith)
        h₃).trans_eq ?_
      simp [hR, first, second]
      ring
    · refine (key (w := 2 * |z.2 0|) (by change ‖letters z 4‖ ≤ _; rw [hY]; linarith)
        h₄).trans_eq ?_
      simp [hR, first, second]
      ring

/-- The decay in the first momentum. -/
def decay₁ (T : Term) (l : List (Fin 5)) : ℕ := 2 * T.i + 4 - (first l + l.count 3)
/-- The decay in the second momentum. -/
def decay₂ (T : Term) (l : List (Fin 5)) : ℕ := 2 * T.j + 4 - (second l + l.count 4)

/-- Sufficient decay at large momenta. -/
def Decays (T : Term) (l : List (Fin 5)) : Prop :=
  first l + l.count 3 ≤ 2 * T.i + 4 ∧ second l + l.count 4 ≤ 2 * T.j + 4 ∧
    10 ≤ decay₁ T l + decay₂ T l + 2 * T.k ∧ 5 ≤ decay₁ T l + decay₂ T l ∧
      5 ≤ decay₁ T l + 2 * T.k ∧ 5 ≤ decay₂ T l + 2 * T.k ∧ l.length ≤ 3

/-- Integrable singularities at small momenta. -/
def Mild (T : Term) (l : List (Fin 5)) : Prop :=
  (2 * T.i - (first l + 2 * l.count 3)) + (2 * T.j - (second l + 2 * l.count 4)) ≤ 4 ∧
    2 * T.k ≤ 4

instance (T : Term) (l : List (Fin 5)) : Decidable (Decays T l) := by
  unfold Decays; infer_instance
instance (T : Term) (l : List (Fin 5)) : Decidable (Mild T l) := by
  unfold Mild; infer_instance

theorem four_mild : ∀ T ∈ ladderTerms ++ selfTerms, ∀ r ∈ T.rows,
    Decays T r.2 ∧ Mild T r.2 := by decide +kernel
theorem five_mild : ∀ T ∈ cornerTerms ++ crossTerms, ∀ r ∈ T.rows,
    Decays T r.2 ∧ Mild T r.2 := by decide +kernel
theorem raw_decays : ∀ T ∈ selfRaw, ∀ r ∈ T.rows, Decays T r.2 := by decide +kernel

/-! ### Photon differences -/

theorem size_sq (k : Vec4) : size k ^ 2 ≤ 2 * (‖k‖ ^ 2 + 1) := by
  unfold size
  nlinarith [sq_nonneg (‖k‖ - 1)]

theorem gap_size (ha : 1 ≤ a) (hx : a ≤ x) (k : Vec4) :
    0 ≤ gap a x (‖k‖ ^ 2) ∧ gap a x (‖k‖ ^ 2) ≤ 4 * (x - a) * (size k ^ 4)⁻¹ := by
  have hs := sq_nonneg ‖k‖
  have h₁ : 0 < ‖k‖ ^ 2 + a := by linarith
  have h₂ : 0 < ‖k‖ ^ 2 + x := by linarith
  have he : gap a x (‖k‖ ^ 2) = (x - a) / ((‖k‖ ^ 2 + a) * (‖k‖ ^ 2 + x)) := by
    rw [gap]
    field_simp
    ring
  have h₀ : 0 ≤ x - a := sub_nonneg.mpr hx
  have hz := size_sq k
  have hp := size_pos k
  refine ⟨by rw [he]; positivity, ?_⟩
  rw [he, div_eq_mul_inv, show 4 * (x - a) * (size k ^ 4)⁻¹ = (x - a) * (size k ^ 4 / 4)⁻¹ by
    rw [inv_div]; ring]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) h₀
  calc size k ^ 4 / 4 = size k ^ 2 / 2 * (size k ^ 2 / 2) := by ring
    _ ≤ (‖k‖ ^ 2 + a) * (‖k‖ ^ 2 + x) := by gcongr <;> linarith

/-! ### Combination of the bounds -/

/-- The powers of two lines at small momenta. -/
theorem caps {c d : ℝ} {m n : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (h : m + n ≤ 4) :
    c ^ m * d ^ n ≤ c ^ 4 + d ^ 4 := by
  have hm : c ^ m * d ^ n ≤ max c d ^ 4 := by
    have h₁ : 1 ≤ max c d := hc.trans (le_max_left _ _)
    calc c ^ m * d ^ n ≤ max c d ^ m * max c d ^ n := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max c d ^ (m + n) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h₁ h
  refine hm.trans ?_
  have h₁ : 0 ≤ c ^ 4 := by positivity
  have h₂ : 0 ≤ d ^ 4 := by positivity
  rcases max_cases c d with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

theorem mix (u₁₀ : 0 ≤ u₁) (u₂₀ : 0 ≤ u₂) (u₃₀ : 0 ≤ u₃) (u₁₁ : u₁ ≤ 1) (u₂₁ : u₂ ≤ 1)
    (u₃₁ : u₃ ≤ 1) (v₁₀ : 0 ≤ v₁) (v₂₀ : 0 ≤ v₂) (v₃₀ : 0 ≤ v₃) :
    (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) * ((2 + v₁ + (2 + v₂)) * (2 + v₃)) ≤
      8 * ((u₁ + v₁) * (u₂ + v₂) + (u₁ + v₁) * (u₃ + v₃) + (u₂ + v₂) * (u₃ + v₃)) := by
  have p₁₂ : u₁ * u₂ ≤ u₁ := mul_le_of_le_one_right u₁₀ u₂₁
  have p₁₃ : u₁ * u₃ ≤ u₁ := mul_le_of_le_one_right u₁₀ u₃₁
  have p₂₃ : u₂ * u₃ ≤ u₂ := mul_le_of_le_one_right u₂₀ u₃₁
  have q₁₂ : u₁ * u₂ ≤ u₂ := mul_le_of_le_one_left u₂₀ u₁₁
  have q₁₃ : u₁ * u₃ ≤ u₃ := mul_le_of_le_one_left u₃₀ u₁₁
  have q₂₃ : u₂ * u₃ ≤ u₃ := mul_le_of_le_one_left u₃₀ u₂₁
  have s₁₂ : u₁ * u₂ ≤ 1 := p₁₂.trans u₁₁
  have s₁₃ : u₁ * u₃ ≤ 1 := p₁₃.trans u₁₁
  have s₂₃ : u₂ * u₃ ≤ 1 := p₂₃.trans u₂₁
  set S := u₁ * u₂ + u₁ * u₃ + u₂ * u₃ with hS
  have a₁ : S * v₃ ≤ (2 * u₁ + u₂) * v₃ := mul_le_mul_of_nonneg_right (by linarith) v₃₀
  have a₁' : S * v₃ ≤ (u₁ + 2 * u₂) * v₃ := mul_le_mul_of_nonneg_right (by linarith) v₃₀
  have a₂ : S * v₁ ≤ (u₂ + 2 * u₃) * v₁ := mul_le_mul_of_nonneg_right (by linarith) v₁₀
  have a₃ : S * v₂ ≤ (u₁ + 2 * u₃) * v₂ := mul_le_mul_of_nonneg_right (by linarith) v₂₀
  have b₁ : S * (v₁ * v₃) ≤ 3 * (v₁ * v₃) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg v₁₀ v₃₀)
  have b₂ : S * (v₂ * v₃) ≤ 3 * (v₂ * v₃) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg v₂₀ v₃₀)
  have c₁ : 0 ≤ u₁ * v₂ := by positivity
  have c₂ : 0 ≤ u₁ * v₃ := by positivity
  have c₃ : 0 ≤ u₂ * v₁ := by positivity
  have c₄ : 0 ≤ u₂ * v₃ := by positivity
  have c₅ : 0 ≤ u₃ * v₁ := by positivity
  have c₆ : 0 ≤ u₃ * v₂ := by positivity
  have c₇ : 0 ≤ v₁ * v₃ := by positivity
  have c₈ : 0 ≤ v₂ * v₃ := by positivity
  have c₉ : 0 ≤ v₁ * v₂ := by positivity
  linear_combination 8 * hS + 2 * a₁ + 2 * a₁' + 2 * a₂ + 2 * a₃ + b₁ + b₂ + 6 * c₁ + 2 * c₂ +
    6 * c₃ +
    2 * c₄ + 4 * c₅ + 4 * c₆ + 5 * c₇ + 5 * c₈ + 8 * c₉

theorem size_inv (k : Vec4) : 0 ≤ (size k ^ 5)⁻¹ ∧ (size k ^ 5)⁻¹ ≤ 1 :=
  ⟨inv_nonneg.mpr (pow_nonneg (size_pos k).le 5),
    inv_le_one_of_one_le₀ (one_le_pow₀ (size_one k))⟩

/-- One propagator with its numerator and its photon. -/
theorem line_quot (hk : k ≠ 0) {i n m : ℕ} (h : n + m ≤ 2 * i + 4) :
    ‖k‖ ^ n * (2 * |k 0|) ^ m * (‖line k‖ ^ i)⁻¹ * (size k ^ 4)⁻¹ ≤
      2 ^ (2 * i + 4 - (n + m) + (n + 2 * m)) *
        (cap k ^ (2 * i - (n + 2 * m)) * (size k ^ (2 * i + 4 - (n + m)))⁻¹) := by
  have hl : 0 < ‖line k‖ ^ i := pow_pos (norm_pos_iff.mpr (line_ne hk)) i
  have hs := size_pos k
  have hb := line_bound hk (P := 2 * i + 4 - (n + m)) (n := n) (m := m) (i := i) (g := 4)
    (E := 2 * i - (n + 2 * m)) (by omega) (by omega)
  set P := 2 * i + 4 - (n + m)
  set E := 2 * i - (n + 2 * m)
  have hP : 0 < size k ^ P := pow_pos hs P
  have h₄ : 0 < size k ^ 4 := pow_pos hs 4
  have key := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (size k ^ P)⁻¹ * (‖line k‖ ^ i)⁻¹ * (size k ^ 4)⁻¹ by positivity)
  calc _ = size k ^ P * (‖k‖ ^ n * (2 * |k 0|) ^ m) *
        ((size k ^ P)⁻¹ * (‖line k‖ ^ i)⁻¹ * (size k ^ 4)⁻¹) := by field_simp
    _ ≤ _ := key
    _ = _ := by field_simp

/-- The propagator of the common line. -/
theorem line_inv (hk : k ≠ 0) (i : ℕ) :
    (‖line k‖ ^ i)⁻¹ ≤ 2 ^ (2 * i) * (cap k ^ (2 * i) * (size k ^ (2 * i))⁻¹) := by
  have hl : 0 < ‖line k‖ ^ i := pow_pos (norm_pos_iff.mpr (line_ne hk)) i
  have hs := size_pos k
  have hb := line_bound hk (P := 2 * i) (n := 0) (m := 0) (i := i) (g := 0) (E := 2 * i)
    (by omega) (by omega)
  have hP : 0 < size k ^ (2 * i) := pow_pos hs _
  have key := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (size k ^ (2 * i))⁻¹ * (‖line k‖ ^ i)⁻¹ by positivity)
  calc _ = size k ^ (2 * i) * (‖k‖ ^ 0 * (2 * |k 0|) ^ 0) *
        ((size k ^ (2 * i))⁻¹ * (‖line k‖ ^ i)⁻¹) := by field_simp
    _ ≤ _ := key
    _ = _ := by field_simp; ring

/-- The integrand of one monomial. -/
def summand (a x b y : ℝ) (T : Term) (l : List (Fin 5)) (z : Vec4 × Vec4) : ℂ :=
  mono l (letters z) / T.den (letters z) * (gap a x (‖z.1‖ ^ 2) * gap b y (‖z.2‖ ^ 2) : ℝ)

theorem summand_le (ha : 1 ≤ a) (hx : a ≤ x) (hb : 1 ≤ b) (hy : b ≤ y) (T : Term)
    (hd : Decays T l) (hm : Mild T l) : ∃ K : ℝ, ∀ z : Vec4 × Vec4, z.1 ≠ 0 → z.2 ≠ 0 →
      z.1 + z.2 ≠ 0 → ‖summand a x b y T l z‖ ≤ K * bulk z := by
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, -⟩ := hd
  obtain ⟨m₁, m₂⟩ := hm
  set K₁ : ℝ := 2 ^ (2 * T.i + 4 - (first l + l.count 3) + (first l + 2 * l.count 3))
  set K₂ : ℝ := 2 ^ (2 * T.j + 4 - (second l + l.count 4) + (second l + 2 * l.count 4))
  refine ⟨2 ^ l.length * (4 * (x - a)) * (4 * (y - b)) * K₁ * K₂ * 2 ^ (2 * T.k) * 8,
    fun z h₁ h₂ h₃ => ?_⟩
  have g₁ := gap_size ha hx z.1
  have g₂ := gap_size hb hy z.2
  have n₁ := line_quot h₁ d₁
  have n₂ := line_quot h₂ d₂
  have n₃ := line_inv h₃ T.k
  have hM := mono_le l z
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx
  have hyb : 0 ≤ y - b := sub_nonneg.mpr hy
  have s₁ := size_one z.1
  have s₂ := size_one z.2
  have s₃ := size_one (z.1 + z.2)
  have c₁ := cap_one z.1
  have c₂ := cap_one z.2
  have c₃ := cap_one (z.1 + z.2)
  have e : ‖summand a x b y T l z‖ = ‖mono l (letters z)‖ * ((‖line z.1‖ ^ T.i)⁻¹ *
      (‖line z.2‖ ^ T.j)⁻¹ * (‖line (z.1 + z.2)‖ ^ T.k)⁻¹) *
        (gap a x (‖z.1‖ ^ 2) * gap b y (‖z.2‖ ^ 2)) := by
    rw [summand, Term.den, lineA_eq, lineB_eq, lineC_eq, norm_mul, norm_div, norm_mul, norm_mul,
      norm_pow, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg g₁.1 g₂.1), div_eq_mul_inv, mul_inv, mul_inv]
  set A := ‖z.1‖ ^ first l * (2 * |z.1 0|) ^ l.count 3
  set B := ‖z.2‖ ^ second l * (2 * |z.2 0|) ^ l.count 4
  set E₁ := cap z.1 ^ (2 * T.i - (first l + 2 * l.count 3))
  set E₂ := cap z.2 ^ (2 * T.j - (second l + 2 * l.count 4))
  set E₃ := cap (z.1 + z.2) ^ (2 * T.k)
  set D₁ := (size z.1 ^ (2 * T.i + 4 - (first l + l.count 3)))⁻¹
  set D₂ := (size z.2 ^ (2 * T.j + 4 - (second l + l.count 4)))⁻¹
  set D₃ := (size (z.1 + z.2) ^ (2 * T.k))⁻¹
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hE : E₁ * E₂ * E₃ ≤ (2 + spike z.1 + (2 + spike z.2)) * (2 + spike (z.1 + z.2)) := by
    have p₁ : E₁ * E₂ ≤ 2 + spike z.1 + (2 + spike z.2) :=
      (caps c₁ c₂ m₁).trans (add_le_add (cap_le _) (cap_le _))
    have p₂ : E₃ ≤ 2 + spike (z.1 + z.2) := (pow_le_pow_right₀ c₃ m₂).trans (cap_le _)
    have q₁ := spike_nn z.1
    have q₂ := spike_nn z.2
    exact mul_le_mul p₁ p₂ (by positivity) (by positivity)
  have hD : D₁ * D₂ * D₃ ≤ (size z.1 ^ 5)⁻¹ * (size z.2 ^ 5)⁻¹ +
      (size z.1 ^ 5)⁻¹ * (size (z.1 + z.2) ^ 5)⁻¹ +
        (size z.2 ^ 5)⁻¹ * (size (z.1 + z.2) ^ 5)⁻¹ := by
    rw [← mul_inv, ← mul_inv]
    exact spread s₁ s₂ s₃ d₃ d₄ d₅ d₆
  have hS : D₁ * D₂ * D₃ * (E₁ * E₂ * E₃) ≤ 8 * bulk z := by
    have i₁ := size_inv z.1
    have i₂ := size_inv z.2
    have i₃ := size_inv (z.1 + z.2)
    refine (mul_le_mul hD hE (by positivity) ?_).trans
      (mix i₁.1 i₂.1 i₃.1 i₁.2 i₂.2 i₃.2 (spike_nn _) (spike_nn _) (spike_nn _))
    exact add_nonneg (add_nonneg (mul_nonneg i₁.1 i₂.1) (mul_nonneg i₁.1 i₃.1))
      (mul_nonneg i₂.1 i₃.1)
  rw [e]
  have r₁ : 0 ≤ (‖line z.1‖ ^ T.i)⁻¹ := by positivity
  have r₂ : 0 ≤ (‖line z.2‖ ^ T.j)⁻¹ := by positivity
  have r₃ : 0 ≤ (‖line (z.1 + z.2)‖ ^ T.k)⁻¹ := by positivity
  have t₁ : 0 ≤ (size z.1 ^ 4)⁻¹ := by positivity
  have t₂ : 0 ≤ (size z.2 ^ 4)⁻¹ := by positivity
  calc _ ≤ 2 ^ l.length * (A * B) * ((‖line z.1‖ ^ T.i)⁻¹ * (‖line z.2‖ ^ T.j)⁻¹ *
        (‖line (z.1 + z.2)‖ ^ T.k)⁻¹) *
          (4 * (x - a) * (size z.1 ^ 4)⁻¹ * (4 * (y - b) * (size z.2 ^ 4)⁻¹)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hM (by positivity))
          (mul_le_mul g₁.2 g₂.2 g₂.1 (by positivity)) (mul_nonneg g₁.1 g₂.1) (by positivity)
    _ = 2 ^ l.length * (4 * (x - a)) * (4 * (y - b)) *
        ((A * (‖line z.1‖ ^ T.i)⁻¹ * (size z.1 ^ 4)⁻¹) *
          (B * (‖line z.2‖ ^ T.j)⁻¹ * (size z.2 ^ 4)⁻¹) * (‖line (z.1 + z.2)‖ ^ T.k)⁻¹) := by
        ring
    _ ≤ 2 ^ l.length * (4 * (x - a)) * (4 * (y - b)) *
        (K₁ * (E₁ * D₁) * (K₂ * (E₂ * D₂)) * (2 ^ (2 * T.k) * (E₃ * D₃))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (mul_le_mul n₁ n₂ (by positivity) (by positivity)) n₃ r₃ (by positivity)
    _ = 2 ^ l.length * (4 * (x - a)) * (4 * (y - b)) * K₁ * K₂ * 2 ^ (2 * T.k) *
        (D₁ * D₂ * D₃ * (E₁ * E₂ * E₃)) := by ring
    _ ≤ 2 ^ l.length * (4 * (x - a)) * (4 * (y - b)) * K₁ * K₂ * 2 ^ (2 * T.k) *
        (8 * bulk z) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

/-! ### Measurability -/

theorem letters_cont (i : Fin 5) : Continuous fun z => letters z i := by
  fin_cases i <;> simp only [letters, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val] <;> fun_prop

theorem mono_cont (l : List (Fin 5)) : Continuous fun z => mono l (letters z) := by
  induction l with
  | nil => simpa [mono] using continuous_const
  | cons i l h =>
    simp only [mono, List.map_cons, List.prod_cons]
    exact (letters_cont i).mul h

theorem den_cont (T : Term) : Continuous fun z => T.den (letters z) := by
  simp only [Term.den, lineA_eq, lineB_eq, lineC_eq]
  exact (((line_cont.comp continuous_fst).pow _).mul ((line_cont.comp continuous_snd).pow _)).mul
    ((line_cont.comp (continuous_fst.add continuous_snd)).pow _)

theorem gap_norm_meas (a x : ℝ) : Measurable fun k : Vec4 => gap a x (‖k‖ ^ 2) := by
  unfold gap
  fun_prop

theorem gaps_meas (a x b y : ℝ) : Measurable fun z : Vec4 × Vec4 =>
    gap a x (‖z.1‖ ^ 2) * gap b y (‖z.2‖ ^ 2) :=
  ((gap_norm_meas a x).comp measurable_fst).mul ((gap_norm_meas b y).comp measurable_snd)

theorem summand_meas (a x b y : ℝ) (T : Term) (l : List (Fin 5)) :
    Measurable (summand a x b y T l) :=
  ((mono_cont l).measurable.div (den_cont T).measurable).mul
    (Complex.measurable_ofReal.comp (gaps_meas a x b y))

/-- Almost everywhere none of the three momenta vanishes. -/
theorem generic : ∀ᵐ z : Vec4 × Vec4, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 + z.2 ≠ 0 := by
  have h : ∀ᵐ k : Vec4, k ≠ 0 := Measure.ae_ne volume 0
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Vec4))
    (ν := (volume : Measure Vec4))).ae h
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Vec4))
    (ν := (volume : Measure Vec4))).ae h
  have h₃ := (measurePreserving_prod_add (volume : Measure Vec4)
    (volume : Measure Vec4)).quasiMeasurePreserving.ae h₂
  filter_upwards [h₁, h₂, h₃] with z a b c using ⟨a, b, c⟩

theorem summand_int (ha : 1 ≤ a) (hx : a ≤ x) (hb : 1 ≤ b) (hy : b ≤ y) (T : Term)
    (hd : Decays T l) (hm : Mild T l) : Integrable (summand a x b y T l) := by
  obtain ⟨K, hK⟩ := summand_le ha hx hb hy T hd hm
  refine (bulk_int.const_mul K).mono' (summand_meas a x b y T l).aestronglyMeasurable ?_
  filter_upwards [generic] with z hz using hK z hz.1 hz.2.1 hz.2.2
end
end Tame

/-- Absolute convergence in the momenta, monomial by monomial. -/
theorem momentumFinite : MomentumFinite := by
  intro a x b y ha hx hb hy T hT r hr
  have h : Tame.Decays T r.2 ∧ Tame.Mild T r.2 := by
    rw [List.append_assoc, List.mem_append] at hT
    exact hT.elim (fun h => Tame.four_mild T h r hr) fun h => Tame.five_mild T h r hr
  exact Tame.summand_int (by linarith) hx (by linarith) hy T h.1 h.2
end QED.ChainPilot.Twin.Space
end
