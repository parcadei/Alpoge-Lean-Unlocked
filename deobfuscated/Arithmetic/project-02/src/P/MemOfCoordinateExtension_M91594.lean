import P.ExistsCommonHomogeneousDenominator_M02339
import P.ModelLiftingPrinciples_M90662
import P.Bounded_M51105

noncomputable section

open NumberField Height Module Polynomial w_arith.V.EffectiveForm_1

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open DenseRationalPlaceSystem

def four_term_bounds (P : ℕ → ℕ → ℝ → ℝ → Prop) (G : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → P d g (1 / (g + 1)) (G g)

def bound_transfer (P Q : ℕ → ℕ → ℝ → ℝ → Prop) : Prop := ∀ G G', Lift G G' → four_term_bounds P G → four_term_bounds Q G'

def mem_of_coordinate_extension (d : ℕ) : ℝ := 2 ^ (d + 2) ^ 3

def degree_approximation_bound (d : ℕ) (ε B : ℝ) : Prop := ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    is_root_family f α → w (q : K) ≤ eq_pairing_of_step_bounds w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def finite_log_bound : Prop := ∀ (d : ℕ) (f : ℤ[X]), f ≠ 0 → f.natDegree = d →
  |(f.discr : ℝ)| ≤ mem_of_coordinate_extension d * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ mem_of_coordinate_extension d * size f) ∧
    (∀ α : Fin d → ℂ, is_root_family f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ mem_of_coordinate_extension d * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ mem_of_coordinate_extension d * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def vandermonde_linear_factor_bound : Prop := ∀ d : ℕ, 2 ≤ d → ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ mem_of_coordinate_extension d * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def homogeneous_polynomial_condition_1 : Prop := ∀ (d : ℕ) (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ mem_of_coordinate_extension d * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def number_field_polynomial_bound_33 : Prop := bound_transfer vector_height_discriminant_bound root_vector_height_bound
def number_field_polynomial_evaluation : Prop := bound_transfer vector_height_discriminant_bound fun d _ => primitive_tuple_difference_bound_1 d
def number_field_polynomial_interpolation : Prop := bound_transfer root_vector_height_bound fun d _ => degree_approximation_bound d
def number_field_polynomial_generation : Prop := bound_transfer (fun d _ => degree_approximation_bound d) fun d _ => root_distance_height_discriminant_bounds d
def arithmetic_coefficient_bound_4 : Prop := bound_transfer (fun d _ => root_distance_height_discriminant_bounds d) fun d _ => monic_root_distance_upper_bound d
def arithmetic_polynomial_condition_10 : Prop := finite_log_bound → bound_transfer (fun d _ => root_distance_height_discriminant_bounds d) fun d _ ε B => rational_root_approximation_lower_bound d ε B⁻¹
def arithmetic_polynomial_condition_69 : Prop := finite_log_bound → vandermonde_linear_factor_bound →
  bound_transfer (fun d _ => root_distance_height_discriminant_bounds d) fun d _ ε B => 3 ≤ d → coprime_pair_height_bound_of_homogenized_value d ε B
def number_field_polynomial_separation : Prop := finite_log_bound → homogeneous_polynomial_condition_1 →
  bound_transfer (fun d _ ε B => 3 ≤ d → coprime_pair_height_bound_of_homogenized_value d ε B) fun d _ ε B => 3 ≤ d → binary_form_solution_log_bound d ε B
def number_field_polynomial_reduction_10 : Prop := Curves_1.finite_place_weight_support_and_height → Curves_1.number_field_polynomial_bound_2 →
  bound_transfer root_vector_height_bound fun d r ε B => ∀ m, m ∣ d → d < m * (d - 2) → valuation_family_property d m r ε B
def number_field_polynomial_specialization_3 : Prop :=
  bound_transfer (fun d _ ε B => 3 ≤ d → binary_form_solution_log_bound d ε B) fun d _ ε B => 3 ≤ d → ∀ m, 0 < m → binary_form_power_solution_height_bound d m ε B

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
