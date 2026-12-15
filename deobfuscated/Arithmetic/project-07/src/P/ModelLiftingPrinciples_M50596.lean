module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.SectorPacking_1
open MvPolynomial w_arith.Deduction_1.BinaryValues_1
open scoped Polynomial

def SectorPacking_1 : Prop := ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
  Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
    f.totalDegree = 2 ∧ ¬ Irrational α

def rational_pair_locus (α : ℝ) : Set (ℚ × ℚ) := {z | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1}

def binary_polynomial_value_condition_2 (f : BinaryPolynomial_1) (α : ℝ) : Prop :=
  0 < α ∧ Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_pair_locus α} (Set.range (Nat.cast : ℕ → ℚ))

def binary_value_or_dyadic_derivation : Prop := ∀ (f : BinaryPolynomial_1) (q : ℚ), 0 < q → 3 ≤ f.totalDegree → binary_value_condition_1 f (rational_pair_locus q) ∨ dyadic_derivation_condition f (rational_pair_locus q)

def signed_polynomial_value_condition : Prop := matrix_family_continuity_condition → Quantitative_1 → binary_value_or_dyadic_derivation

def polynomial_value_bound_3 : Prop := ∀ (f : BinaryPolynomial_1) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → encard_ge_of_short_vector f 1 f.totalDegree a = 0 →
  uniform_number_field_property_2 (rational_approximation_region 1 a) (binary_value_condition_1 f)

def polynomial_value_classification : Prop := weighted_leading_part_asymptotic → polynomial_value_bound_3

def InvariantOrthogonalityConditions : Prop := ∀ (f : BinaryPolynomial_1) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → Irrational a → uniform_number_field_property_2 (rational_approximation_region 1 a) (binary_value_condition_1 f) ∨ complex_realization_condition f

def polynomial_value_estimate_1 : Prop := polynomial_value_bound_3 → polynomial_value_growth_1 → DifferentialCoordinateSystem → polynomial_values_density_condition → polynomial_value_cover → polynomial_values_growth_condition → InvariantOrthogonalityConditions

def polynomial_value_growth_2 : Prop := ∀ (f : BinaryPolynomial_1) (α : ℝ), binary_polynomial_value_condition_2 f α → 3 ≤ f.totalDegree → binary_value_condition_1 f (rational_pair_locus α)

def polynomial_value_range_condition : Prop := homogeneous_polynomial_values_condition → binary_value_or_dyadic_derivation → InvariantOrthogonalityConditions → polynomial_values_condition → polynomial_value_condition_1 → polynomial_values_bound_1 → polynomial_value_growth_2

def polynomial_value_finiteness_1 : Prop := ∀ (f : BinaryPolynomial_1) (α : ℝ), binary_polynomial_value_condition_2 f α → binary_value_condition_1 f (rational_pair_locus α) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
  ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_pair_locus α ∧ val f z = n ∧
    (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def polynomial_value_condition_9 : Prop := curve_value_count_off_sections → polynomial_value_finiteness_1

def polynomial_value_constraint : Prop := ∀ (f : BinaryPolynomial_1) (α : ℝ), binary_polynomial_value_condition_2 f α → f.totalDegree ≤ 2

def polynomial_value_condition : Prop := finite_polynomial_image_avoidance → polynomial_value_growth_2 → polynomial_value_finiteness_1 → polynomial_value_constraint

def TorsionPhasePermutation : Prop := ∀ (f : BinaryPolynomial_1) (α : ℝ), binary_polynomial_value_condition_2 f α → f.totalDegree ≤ 2 → ∃ c p q d e g : ℚ,
  f = C c * (C p * X 0 + C q * X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def polynomial_value_bound_1 : Prop := ∀ α p q : ℝ, 0 < α → 0 < p → 0 < p + q * α → ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
  {z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.Finite ∧
    |({z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.ncard : ℝ) -
      α * R ^ 2 / (2 * p * (p + q * α))| ≤ K * R

def rank_one_valuation_condition : Prop := ∀ (f : BinaryPolynomial_1) (α : ℝ), binary_polynomial_value_condition_2 f α → f.totalDegree ≤ 2 → f.totalDegree = 2 ∧ ¬ Irrational α

def discriminant_bound : Prop := polynomial_values_condition → TorsionPhasePermutation → polynomial_value_bound_1 → rank_one_valuation_condition

def polynomial_value_transform_condition : Prop := polynomial_value_constraint → rank_one_valuation_condition → SectorPacking_1

structure ModelLiftingPrinciples : Prop where
  signed_polynomial_value_condition_holds : signed_polynomial_value_condition
  polynomial_value_classification_holds : polynomial_value_classification
  polynomial_value_estimate_holds : polynomial_value_estimate_1
  polynomial_value_growth_of_auxiliary_bounds : polynomial_value_range_condition
  polynomial_value_finiteness_of_values_condition : polynomial_value_condition_9
  finite_polynomial_property_1 : polynomial_value_condition
  conjugate : TorsionPhasePermutation
  integer_polynomial_property : polynomial_value_bound_1
  discriminant_property : discriminant_bound
  projective_polynomial_property_2 : polynomial_value_transform_condition

theorem ModelLiftingPrinciples.top (n : ModelLiftingPrinciples) (h : BinaryValues_1.ModelLiftingPrinciples) (J : elimination_value) (K : exists_uniform_sharp_mordell_bound) : SectorPacking_1 := by
  have c := h.galois_tower_of_constant_period J
  have d := h.binary_value_growth_condition_holds h.polynomial_values_condition_valid
  have a := h.binary_value_cover_condition_holds h.polynomial_values_condition_valid
  have g := h.submodule_condition_holds c h.rational_block_set h.polynomial_values_condition_holds_1 d
  have subgroup_image_eq_orbit := h.binary_value_global_condition_holds c h.rational_block_set d h.uniform_polynomial_value_condition_holds
  have matrix_transform_bound_mono_1 := h.binary_value_density_condition_holds c h.rational_block_set h.uniform_polynomial_value_condition_holds (h.polynomial_value_control_holds c) h.polynomial_value_bound_holds_1
  have t := h.polynomial_value_lower_bound_holds h.polynomial_values_condition_1 h.transport h.polynomial_value_uniformity_holds_1 h.polynomial_value_bound_holds_2 h.polynomial_complexity g
    (h.polynomial_value_range_bound_holds c h.rational_block_set h.polynomial_values_condition_holds_1 d h.polynomial_value_count_bound_holds h.polynomial_values_hypothesis_holds) subgroup_image_eq_orbit h.polynomial_value_cover_holds matrix_transform_bound_mono_1 h.polynomial_values_pairing_condition_holds
  have s := h.polynomial_value_hypothesis_holds h.polynomial_values_condition_1 h.transport (h.polynomial_value_property_holds_1 h.polynomial_values_condition_valid) t
    (h.polynomial_value_growth_bound_holds h.polynomial_values_condition_1 h.transport h.polynomial_value_uniformity_holds) h.polynomial_value_uniformity_holds_1 h.polynomial_value_bound_holds_2 h.polynomial_values_conjecture_holds
  have m := h.valuation_extension_bound_holds_1 h.polynomial_values_condition_1 a h.binary_polynomial_values_holds h.transport s
    (h.binary_value_region_condition_holds h.polynomial_values_condition_1 (h.binary_value_support_condition_holds a) h.binary_polynomial_values_holds h.laurent_degree_subgroup s)
  have o := (h.polynomial_value_comparison_holds h.transport).1
  exact n.projective_polynomial_property_2 (n.finite_polynomial_property_1 h.polynomial_value_bound_holds_3 (n.polynomial_value_growth_of_auxiliary_bounds h.polynomial_values_condition_1 (n.signed_polynomial_value_condition_holds h.transport m)
    (n.polynomial_value_estimate_holds (n.polynomial_value_classification_holds h.polynomial_values_condition_valid) h.polynomial_complexity g subgroup_image_eq_orbit h.polynomial_value_cover_holds matrix_transform_bound_mono_1) o
    (h.polynomial_value_criterion_holds h.polynomial_values_condition_holds_1 h.valuation_congruence_of_fixed_coordinates (h.binary_value_existence_condition_holds h.polynomial_values_condition_holds)) h.polynomial_values_bound_holds)
    (n.polynomial_value_finiteness_of_values_condition (h.binary_value_reduction_condition_holds K h.polynomial_values_condition_holds_1 h.parameter h.polynomial_height_index)))
    (n.discriminant_property o n.conjugate n.integer_polynomial_property)

end w_arith.Deduction_1.SectorPacking_1
