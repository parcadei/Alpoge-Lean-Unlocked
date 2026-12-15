import P.PointTransferHypotheses_M87404
import P.IteratedGrowthBound_M71186
import P.MvPolynomialRelationCondition_M70657

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2 w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition Real

def finrank_span_aeval_le (a b : ℕ) : ℕ := (b + 2) ^ 2 ^ (10 ^ 5 * (a + 1))
def depth (g : ℕ) : ℕ := tower_1 2 (10 ^ 24 * (g + 2) ^ 2)
def genus_depth_size_bound (g : ℕ) : ℕ := size (depth g + submodule_dimension_bound_of_span (g + 1) 2)
def count_1 (g : ℕ) : ℕ := 2 ^ (genus_depth_size_bound g + 1)
def genus_positive_bound (g : ℕ) : ℕ+ := local_log_height 1 (size (count_1 g + submodule_dimension_bound_of_span (count_1 g) 4))
def rational_family_bound (g : ℕ) : ℕ := tower_1 3 (10 ^ 15 * (iterated_growth_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] (g + 1) (genus_depth_size_bound g) + 1) ^ 5)

def number_field_polynomial_bound_89 : Prop := Pol_100.integral_subfield_condition_1 fun g => (g + 2) ^ 200
def quotient_complexity_of_transcendence_basis : Prop := ∀ (a : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  IsTranscendenceBasis ℚ z → n ≤ a → QuotientComplexityBound a (finrank_span_aeval_le a) z
def bounded_sum_absolute_value_iterate : Prop := ∀ a i, 0 < i → SublatticeShiftAndTailConditions a (finrank_span_aeval_le a)^[i]
def iterated_growth_le_depth_size : Prop := ∀ g, let G := (finrank_span_aeval_le (g + 1))^[99 ^ 9 * (2 * (g + 1) + 1)]
  G^[(2 * G (G g) + 1) * G g] g ≤ size (depth g)
def has_bounded_degree : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F),
  gen x = ⊤ → Specialises_1 x y → ∃ z : FieldValuedPoint K F, (∀ b, x b ∈ z.A) ∧ z.val ∘ x = y ∧ EffectiveHeightBounds.ChartedDeformationData z ∧
    Subfield.closure (z.A : Set K) = ⊤
def number_field_prime_condition_27 : Prop := ∀ e err, exponent_error_bound e err → valuation_error_control (fun g => size (depth g)) genus_positive_bound
  (fun g d => e (g + 1) (genus_depth_size_bound g) d + size (count_1 g + 1)) fun g => err (g + 1) (genus_depth_size_bound g)
def finite_set_log_bound : Prop := ∀ g d, let c := size (depth g) * (size (count_1 g + 1) + Nat.log 2 (genus_positive_bound g) + 3)
  c * rational_family_bound g ≤ genus_bound_2 g ∧ c * degree_growth_bound (g + 1 + d) (genus_depth_size_bound g) ≤ genus_bound_2 (g + d) ∧
    4 * g + 2 ≤ size (depth g) ∧ genus_bound_2 ((g + 2) ^ 2) ≤ genus_degree_bound_3 g

def polynomial_height_condition_33 : Prop := Pol_100.alg_size_arithmetic_closure → Pol_100.exists_bounded_monic_relation_after_scaling → Pol_100.polynomial_specialization_condition_50 → Pol_100.mv_polynomial_relation_condition_2 →
  Pol_100.alg_of_size_of_scaled_root → number_field_polynomial_bound_89
def number_field_polynomial_of_abs_integrality : Prop := absolute_value_integrality_condition_1 → quotient_complexity_of_transcendence_basis
def polynomial_degree_condition_101 : Prop := CoprimeSumHypotheses.siegel_generator_iteration_bounds → number_field_polynomial_bound_89 → quotient_complexity_of_transcendence_basis → Lang_1.specialized_root_height_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] →
  quot_of_size_height_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] → bounded_sum_absolute_value_iterate
def finite_log_bound_of_estimate : Prop := CoprimeSumHypotheses.siegel_generator_iteration_bounds → finite_set_log_bound
def prime_condition_of_bounded_degree : Prop := absolute_value_integral_condition → equivariant_domain_map_of_sized → number_field_polynomial_2.number_field_valuation_condition_174 → LogarithmicHeights_1.adapted_basis_valuation_condition → has_bounded_degree →
  number_field_prime_condition_27
def field_tower_condition_3 : Prop := finite_set_log_bound →
  let e := fun g _ : ℕ => rational_family_bound g + size (count_1 g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => rational_family_bound g * (d * (1 + log d) ^ rational_family_bound g + L) + d
  ((height_bound_with_error e fun g m d L => m * err g d L / d + (4 * g + 2) * log (genus_positive_bound g : ℕ) + 1) → logarithmic_bound_condition_3) ∧
    ((uniform_height_error_bound (fun _ P m f => ∀ i, height_pair_condition P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (genus_positive_bound g : ℕ) + 1)) → genus_log_degree_height_error) ∧
    ((exceptional_or_normalized_height_le_error (fun g _ => genus_bound_2 ((g + 2) ^ 2)) fun g d L => logarithmic_degree_bound (genus_bound_2 ((g + 2) ^ 2)) d L) →
      uniform_error_with_log_degree_bound)
def prime_field_condition_13 : Prop := finite_set_log_bound →
  let e := fun g d : ℕ => degree_growth_bound (g + 1 + d) (genus_depth_size_bound g) + size (count_1 g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => L + degree_growth_bound (g + 1 + d) (genus_depth_size_bound g)
  ((height_bound_with_error e fun g m d L => m * err g d L / d + (4 * g + 2) * log (genus_positive_bound g : ℕ) + 1) → genus_degree_height_condition) ∧
    ((uniform_height_error_bound (fun _ P m f => ∀ i, height_pair_condition P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (genus_positive_bound g : ℕ) + 1)) → number_field_tower_condition_1) ∧
    ((exceptional_or_normalized_height_le_error (fun g => faltings_coset_bound genus_bound_2 ((g + 2) ^ 2)) fun g d L =>
      genus_bound_2 ((g + 2) ^ 2) * (L / d) + genus_bound_2 ((g + 2) ^ 2 + d)) → intermediate_field_condition_3)

end w_arith.LogarithmicHeights_1
