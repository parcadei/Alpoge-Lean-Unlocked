module
public import P.PadicCoordinateEval_M99718
public import P.NatFunctionGrowthCondition_M78596

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

def integer_parameter_condition_1 (N : ℕ) : Prop := ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def polynomial_growth_condition_6 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F), c ≠ 0 →
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → G 0 < (solution_pairs a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + G (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def growth_function_condition (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (solution_pairs a b c).encard ≤ G (finrank ℚ F + H)

def growth_function_condition_2 (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  squarefree_degree_or_succ_eq n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) →
    {p : ℤ × ℤ | padic_coordinate_eval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + H) ∧
      (G n * H ^ G n < |m| → {p : ℤ × ℤ | padic_coordinate_eval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G n)

def padic_coordinate_fiber_bound_spec (G : ℕ → ℕ) : Prop := ∀ n, 4 ≤ n → ∀ (F : Type) [Field F] [NumberField F] (φ : F[X]) (m : F),
  squarefree_degree_or_succ_eq n φ → m ≠ 0 → {p : F × F | padic_coordinate_eval n φ p.1 p.2 = m}.encard ≤ G (n + finrank ℚ F)

def integral_height_condition_2 : Prop := ∀ G G' : ℕ → ℕ, theta_locus_at 1 G G' →
  (linear_ideal_degree_growth_condition G → integer_parameter_condition_1 (G' 0) ∧ polynomial_growth_condition_6 G' ∧ growth_function_condition_2 G') ∧
    (degree_bound_condition_1 G → growth_function_condition G') ∧ (nat_function_growth_condition_2 G → padic_coordinate_fiber_bound_spec G')

def coordinate_and_rescaled_coefficient_heights : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ht x + ht y ≤ 100 * (1 + ht a + ht b + weighted_coordinate_sum a b x) ∧
      ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ 100 * (1 + weighted_coordinate_sum a b x)

def integral_point_property : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), rational_fiber_card_bound N Q err →
  ∀ (k : ℕ) (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), Q (10 ^ 4 * (k + 1)) (finrank ℚ F) →
    c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) →
    (2 * N (10 ^ 4 * (k + 1)) + 20 : ℕ) < T.encard → ∃ p ∈ T, weighted_coordinate_sum a b p.1 ≤ (ht a + ht b + ht c) / (k + 1) +
      2 * max 0 (err (10 ^ 4 * (k + 1)) (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + 10

def integral_height_condition (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ),
  squarefree_degree_or_succ_eq n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ G n * H ^ G n ∧
    ∀ x y : ℤ, (IsCoprime x y → ∀ q : ℤ, q ∣ padic_coordinate_eval (n - 1) φ.derivative x y →
      q ∣ padic_coordinate_eval (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ G n * H ^ G n *
      max |padic_coordinate_eval (n - 1) φ.derivative x y| |padic_coordinate_eval (n - 1) (n • φ - X * φ.derivative) x y|

def integral_growth_condition_3 (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (r : ℕ) (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  squarefree_degree_or_succ_eq n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, padic_coordinate_eval n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → G (n + r) < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ G (n + r) * H ^ G (n + r) * |m|

def integral_height_condition_10 : Prop := place_bound_property → padic_coordinate_height_condition → coordinate_and_rescaled_coefficient_heights → integral_point_property
def integral_height_condition_12 : Prop := padic_coordinate_height_condition → coordinate_and_rescaled_coefficient_heights → integral_point_property → ∀ G G' : ℕ → ℕ, Lift G G' →
  field_growth_function_condition G → linear_ideal_degree_growth_condition G → integer_parameter_condition_1 (G' 0) ∧ polynomial_growth_condition_6 G'
def integral_point_condition_1 : Prop := padic_coordinate_height_condition → coordinate_and_rescaled_coefficient_heights → integral_point_property → ∀ G G' : ℕ → ℕ, Lift G G' →
  field_growth_function_condition G → degree_bound_condition_1 G → growth_function_condition G'
def integral_solution_condition : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → integral_height_condition G'
def integral_degree_condition : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → integral_height_condition G → linear_ideal_degree_growth_condition G → integral_growth_condition_3 G'
def integral_extension_condition_18 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → integral_growth_condition_3 G → growth_function_condition_2 G'
def integral_uniformity_condition : Prop := number_field_absolute_value_condition_4 → absolute_value_normalization_2 → ∀ G G' : ℕ → ℕ, Lift G G' → nat_function_growth_condition_2 G →
  padic_coordinate_fiber_bound_spec G'

end Corollaries_1.Integral
