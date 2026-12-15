module
public import P.TangentMinorCrossIdentity_M43764

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial w_arith.V AbcStatement_1 Corollaries_1.Curves_1

section Defs
variable {F : Type} [Field F] [NumberField F]

def homogeneous_point_condition_1 (a b c x : F) : Prop := ∀ (w : FinitePlace F) (u : F), w 6 = 1 → w c = 1 → w (u ^ 4 * a) ≤ 1 →
  w (u ^ 6 * b) ≤ 1 → w (u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2)) = 1 → w (u ^ 2 * x) ≤ 1

def solution_pairs (a b c : F) : Set (F × F) := {p | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ homogeneous_point_condition_1 a b c p.1}

def weighted_coordinate_sum (a b x : F) : ℝ := logHeight ![x ^ 6, a ^ 3, b ^ 2] / (12 * finrank ℚ F)

def padic_coordinate_eval {R : Type} [CommRing R] (n : ℕ) (φ : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (n + 1), φ.coeff i * x ^ i * y ^ (n - i)

def squarefree_degree_or_succ_eq {k : Type} [Field k] (n : ℕ) (φ : k[X]) : Prop :=
  Squarefree φ ∧ (φ.natDegree = n ∨ φ.natDegree + 1 = n)
end Defs

def absolute_value_condition_32 : Prop := ∃ N : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def absolute_value_bound_condition_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (c : F), c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (solution_pairs a b c).encard ≤ N

def absolute_value_comparison_33 : Prop := ∃ N : ℕ, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b c : F, c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → N < (solution_pairs a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + C * (1 + Real.log |(discr F : ℝ)|)

def absolute_value_height_bound_7 : Prop := ∀ d c : ℕ, c ≠ 0 → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (solution_pairs a b (c : F)).encard ≤ N

def coprime_coordinate_fiber_bound : Prop := ∀ n, 3 ≤ n → ∃ N C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  squarefree_degree_or_succ_eq n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → C * H ^ C < |m| →
    {p : ℤ × ℤ | padic_coordinate_eval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def absolute_value_local_bound : Prop := ∀ n, 3 ≤ n → ∀ φ : ℤ[X], squarefree_degree_or_succ_eq n (φ.map (Int.castRingHom ℚ)) → ∃ N : ℕ,
  ∀ m : ℤ, {p : ℤ × ℤ | padic_coordinate_eval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def absolute_value_global_bound : Prop := ∀ n, 4 ≤ n → ∀ d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (φ : F[X]) (m : F), squarefree_degree_or_succ_eq n φ → m ≠ 0 → {p : F × F | padic_coordinate_eval n φ p.1 p.2 = m}.encard ≤ N

def integer_ring_condition : Prop :=
  ((admissible_error_bound {1} fun C L => C * (1 + L)) → absolute_value_condition_32 ∧ coprime_coordinate_fiber_bound ∧ absolute_value_local_bound) ∧
  ((∀ d, admissible_error_bound {d} fun C L => C * (1 + L)) → absolute_value_bound_condition_17) ∧
  ((admissible_error_bound Set.univ fun C L => C * (1 + L)) → absolute_value_comparison_33) ∧
  ((∀ d, admissible_error_bound {d} fun C L => L + C) → absolute_value_height_bound_7) ∧ (uniform_plane_curve_point_bound → absolute_value_global_bound)

def number_field_absolute_value_condition_4 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (φ : k[X]) (m : k), 0 < n → m ≠ 0 →
  Squarefree φ → 0 < φ.natDegree → ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K) (D : Derivation k K K),
    IsCurveFunctionField k K ∧ IntegralProjectiveFamily (C (C m) * X ^ n - C φ) t y ∧ D t = 1

def absolute_value_normalization_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (φ : k[X]) (m : k)
  (t y : K), 4 ≤ n → m ≠ 0 → squarefree_degree_or_succ_eq n φ → IsCurveFunctionField k K → IntegralProjectiveFamily (C (C m) * X ^ n - C φ) t y →
    2 ≤ prime_matrix_condition_of_siegel_geometry k K

def place_bound_property : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → x ≠ 0 → y ≠ 0 → 3 * x ^ 2 + a ≠ 0 →
    (∀ μ : ℝ, w (y / x) ≤ μ → w ((3 * x ^ 2 + a) / 2 / y) ≤ μ → w (3 * x * y / ((3 * x ^ 2 + a) / 2)) ≤ μ →
      abs_value_bound w 1 (3 * x) (μ ^ 2) ∧ abs_value_bound w 3 (3 * a) (μ ^ 4) ∧ abs_value_bound w 13 (27 * b) (μ ^ 6)) ∧
    (IsNonarchimedean w → w 6 = 1 → w a ≤ 1 → w b ≤ 1 → w x ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      (w y = 1 ∧ (w x = 1 ∨ w (x + 1) = 1)) ∨ (w ((3 * x ^ 2 + a) / 2) = 1 ∧ w (y + 1) = 1))

def padic_coordinate_height_condition : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    0 ≤ weighted_coordinate_sum a b x ∧ ht x + ht y ≤ C * (1 + ht a + ht b + weighted_coordinate_sum a b x) ∧
    (∀ u : F, u ≠ 0 → weighted_coordinate_sum (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = weighted_coordinate_sum a b x) ∧
    ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ C * (1 + weighted_coordinate_sum a b x) ∧
    ∀ (E : Type) [Field E] [NumberField E] (f : F →+* E), weighted_coordinate_sum (f a) (f b) (f x) = weighted_coordinate_sum a b x

def absolute_value_error_condition (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), finrank ℚ F = d → c ≠ 0 →
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) → N < T.encard →
      ∃ p ∈ T, weighted_coordinate_sum a b p.1 ≤ η * (ht a + ht b + ht c + max 0 (err C (Real.log |(discr F : ℝ)|))) + N

def absolute_height_condition_34 : Prop := ∀ n, 3 ≤ n → ∃ C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ), squarefree_degree_or_succ_eq n (φ.map (Int.castRingHom ℚ)) →
  (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ C * H ^ C ∧ ∀ x y : ℤ,
    (IsCoprime x y → ∀ q : ℤ, q ∣ padic_coordinate_eval (n - 1) φ.derivative x y →
      q ∣ padic_coordinate_eval (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ C * H ^ C *
      max |padic_coordinate_eval (n - 1) φ.derivative x y| |padic_coordinate_eval (n - 1) (n • φ - X * φ.derivative) x y|

def exists_small_coprime_solution_of_many : Prop := ∀ n, 3 ≤ n → ∀ r : ℕ, ∃ N : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  squarefree_degree_or_succ_eq n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, padic_coordinate_eval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → N < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ N * H ^ N * |m|

def absolute_bound_at_places : Prop := valuation_absolute_value_comparison_1 → reduced_period_basis_and_differential_laws → dedekind_extension_property → absolute_value_normalization_2
def absolute_value_condition_51 : Prop := IntegralZeroSetBounds → number_field_absolute_value_condition_4 → valuation_comparison_condition_5 → basis_coordinate_space → has_negligible_height.adjoin_specialization_height_bound → place_bound_property →
  padic_coordinate_height_condition → ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → Tow_100 𝒟 err → absolute_value_error_condition 𝒟 err
def number_field_place_condition_5 : Prop := padic_coordinate_height_condition → LocalHeightEstimates → ∀ d, (absolute_value_error_condition {d} fun C L => C * (1 + L)) →
  ∀ (F : Type) [Field F] [NumberField F] (c : F), finrank ℚ F = d → c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (solution_pairs a b c).encard ≤ N
def absolute_value_height_condition_5 : Prop :=
  (∃ N : ℕ, ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (solution_pairs a b 1).encard ≤ N) → absolute_value_condition_32
def absolute_value_height_bound : Prop := padic_coordinate_height_condition → (absolute_value_error_condition Set.univ fun C L => C * (1 + L)) → absolute_value_comparison_33
def archimedean_height_condition : Prop := padic_coordinate_height_condition → LocalHeightEstimates → (∀ d, absolute_value_error_condition {d} fun C L => L + C) → absolute_value_height_bound_7
def absolute_value_comparison_15 : Prop := IntegralZeroSetBounds → number_field_absolute_value_condition_4 → valuation_comparison_condition_5 → basis_coordinate_space → has_negligible_height.adjoin_specialization_height_bound → absolute_height_condition_34 →
  (Tow_100 {1} fun C L => C * (1 + L)) → exists_small_coprime_solution_of_many
def dedekind_height_of_uniformity : Prop := exists_small_coprime_solution_of_many → coprime_coordinate_fiber_bound ∧ absolute_value_local_bound
def nonarchimedean_height_condition : Prop := number_field_absolute_value_condition_4 → absolute_value_normalization_2 → uniform_plane_curve_point_bound → absolute_value_global_bound

end Corollaries_1.Integral
