import P.SharpFixedDegreeOfLogBound_M49067

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
  w_arith.RelativeForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

def log_height_bound_1 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def log_height_bound_2 (d L : ℕ) : ℕ := hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def recursive_bound_with_fourfold_iterate (d n L : ℕ) : ℕ := hei_104 (w_arith.One.degree_cutoff d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def recursive_height_bound (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ recursive_bound_with_fourfold_iterate d n L * (log_height_bound_2 d L + 1) ^ (d + 1) *
      recursive_height_bound d n s (L + log_height_bound_1 d)

def iterated_height_bound (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ recursive_bound_with_fourfold_iterate d n L) (iterated_height_bound d n s (L + log_height_bound_1 d))

def log_bound_mono_2 : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : PointedFieldExtension σ r) (g g' : ℕ), g ≤ g' → 𝓛.Pol_100 g →
  𝓛.Pol_100 g'

def exists_normalized_presentation : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : PointedFieldExtension (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.Pol_100 0 ∧ height_1 c = 1 ∧ ∀ a, coordinate_polynomial_relations 𝓛 c a

def recursive_degree_number_field_log_condition : Prop := ∀ d b : ℕ, b ≤ hom_congruence_of_trace_nondegenerate d 3 b

def number_field_log_condition : Prop := ∀ d b b' : ℕ, b ≤ b' → hom_congruence_of_trace_nondegenerate d 3 b ≤ hom_congruence_of_trace_nondegenerate d 3 b'

def log_height_power_double_exp_bound : Prop := ∀ d L : ℕ, (log_height_bound_2 d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + log_height_bound_1 d)

def logarithmic_height_condition : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.Pol_100 (2 ^ 2 ^ L) → coordinate_polynomial_relations 𝓛 c (projective_coefficient_polynomial k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ exists_large_parameter_threshold x₀ →
  (2 ^ 2 ^ recursive_bound_with_fourfold_iterate d n L : ℕ) * (height_1 c + number_field_bound (2 ^ recursive_bound_with_fourfold_iterate d n L) k) ≤
    ht x₀ →
  ∃ (h_loc_4366 : PointedFieldExtension (Fin d) 0) (c' : h_loc_4366.γ → k), h_loc_4366.s = s ∧ h_loc_4366.Pol_100 (2 ^ 2 ^ (L + log_height_bound_1 d)) ∧
    coordinate_polynomial_relations h_loc_4366 c' (projective_coefficient_polynomial k d x₀) ∧ height_1 c' ≤ ((log_height_bound_2 d L + 1) ^ (d + 1) : ℕ) *
      height_1 c

def height_threshold_contradiction : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.Pol_100 (2 ^ 2 ^ L) → coordinate_polynomial_relations 𝓛 c (projective_coefficient_polynomial k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ exists_large_parameter_threshold x₀ →
  (recursive_height_bound d n s L : ℝ) * (height_1 c + number_field_bound (iterated_height_bound d n s L) k) ≤ ht x₀ → False

def height_threshold_of_radical_gap : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ exists_large_parameter_threshold x₀ ∧ Y < ht x₀

def logarithmic_height_condition_7 : Prop := ∀ r n : ℕ,
  uniform_log_height_bound r n (2 * recursive_height_bound r n r (r + n + 2)) (iterated_height_bound r n r (r + n + 2))

def logarithmic_comparison_condition : Prop := ∀ d n s L : ℕ,
  recursive_height_bound d n s L ≤ 2 ^ 2 ^ (recursive_bound_with_fourfold_iterate d n (L + (s + 1) * log_height_bound_1 d) + s + 2)

def iterated_height_le_exp_recursive_degree : Prop := ∀ d n s L : ℕ, iterated_height_bound d n s L ≤ 2 ^ recursive_bound_with_fourfold_iterate d n (L + s *
  log_height_bound_1 d)

def log_height_principle : Prop := ∀ d n : ℕ, 1 ≤ d →
  recursive_bound_with_fourfold_iterate d n (d + n + 2 + (d + 1) * log_height_bound_1 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def recursive_bound_extensive_of_core : Prop := siegel_generator_iteration_bounds → recursive_degree_number_field_log_condition
def recursive_bound_monotone_of_core : Prop := siegel_generator_iteration_bounds → number_field_log_condition
def logarithmic_growth_condition_2 : Prop := siegel_generator_iteration_bounds → log_height_power_double_exp_bound
def fixed_degree_log_reduction : Prop := number_field_extension_condition_5 → effective_faltings_coset_bound_candidate → number_field_absolute_value_bound_2 → recursive_degree_number_field_log_condition → log_height_power_double_exp_bound →
  log_bound_mono_2 → logarithmic_height_condition
def number_field_log_condition_6 : Prop := number_field_extension_condition_5 → recursive_degree_number_field_log_condition → logarithmic_height_condition → (∀ d, uniform_estimate d (hom_congruence_of_trace_nondegenerate d 3)) →
  generator_and_evaluation_height_bounds → height_threshold_contradiction
def log_height_bound_condition : Prop := number_field_extension_condition_5 → exists_normalized_presentation → log_bound_mono_2 → height_threshold_of_radical_gap →
  height_threshold_contradiction →
  logarithmic_height_condition_7
def uniform_log_bound_condition : Prop := number_field_log_condition → log_height_power_double_exp_bound → logarithmic_comparison_condition
def logarithmic_approximation_condition : Prop := number_field_extension_condition_5 → logarithmic_height_condition_7 → logarithmic_comparison_condition → iterated_height_le_exp_recursive_degree →
  log_height_principle →
  explicit_uniform_log_height_bound

end w_arith.FixedDegree_1
