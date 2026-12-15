module
public import P.FieldRangeLeOfRatiosGenerate_M97185
public import P.MaskedCoefficientConditionOfBounds_M59638

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ResidueMeasureParameters

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p}

def SquareCornerBounds (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : characteristic_locus → 𝓞 L, Loc V₀ ∧ thi_100 (fun o => V₀ o ≠ D.integer_index_set.V none o + u * D.integer_index_set.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.galois_approximation_condition sc D.integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (D.integer_index_set.U γ)) x

def residue_measure_condition_at (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) (x : w.W.M.F) : Prop :=
  w.galois_approximation_condition sc (D.integer_index_set.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.integer_index_set.τ) (some (.inr ()), D.integer_index_set.τ)) D.integer_index_set.V x

end ResidueMeasureParameters

structure UltrascaleBallData_1 (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] (N : ℕ) [NeZero N]
    (Alg_100 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (Alg_100 γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt}
    {p : PadicComplexValuation L} (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p) where
  D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S
  E : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S
  X_eq : E.integer_index_set.X = D.integer_index_set.X
  matrix_eq_period_product : E.Y = D.Y
  initial_scale_eq : E.integer_index_set.T₀ = D.integer_index_set.T₀
  measure_identity_1 : E.ul = D.ul
  arithmetic_measure_identity : E.c₀ = D.c₀
  coefficient_eq_beta_1 : D.integer_index_set.fin_100 = g.β
  coefficient_eq_beta : E.integer_index_set.fin_100 = g.β
  b : ℕ
  b' : ℕ
  node : ∀ a : 𝓞 L, ∃ s : prime_field_alg_closure p.1.P,
    s ^ ((p.1.P : ℕ) ^ b) = p.1.ι (D.integer_index_set.τ • a) ∧ s ^ ((p.1.P : ℕ) ^ b') = p.1.ι (E.integer_index_set.τ • a)
  wide : max (((p.1.P : ℕ) : ℝ) ^ b * D.hi) (((p.1.P : ℕ) : ℝ) ^ b' * E.hi) ≤
    Fintype.card C / 2 * min (((p.1.P : ℕ) : ℝ) ^ b * D.lo) (((p.1.P : ℕ) : ℝ) ^ b' * E.lo)
  exists_uniform_weight_relation : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b' * E.lo) ∨
    ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b * D.lo)
  xs : C → w.W.M.F
  square_corner_bounds : ∀ v, D.SquareCornerBounds (D.ul v) (xs v)
  us : C → w.W.M.F
  square_corner_bounds_1 : ∀ v, E.SquareCornerBounds (D.ul v) (us v)
  residue_test_eq_base : ∀ v, isi_100 (S.dist_le_of_rare_residue_error (xs v)) = isi_100 (S.dist_le_of_rare_residue_error (xs D.c₀))
  residue_test_eq_base_1 : ∀ v, isi_100 (S.dist_le_of_rare_residue_error (us v)) = isi_100 (S.dist_le_of_rare_residue_error (us D.c₀))
  independent_sum_matrix_estimate : ∀ v, matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (xs v)) (S.dist_le_of_rare_residue_error (us v)) = matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (xs D.c₀)) (S.dist_le_of_rare_residue_error (us D.c₀))
  u' : w.W.M.F
  field_condition_at : E.residue_measure_condition_at u'
  v₁ : C
  measure_parameter : ℝ
  parameter_nonneg_3 : 0 ≤ measure_parameter
  bilinear_form_le : matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (us v₁)) (E.ControlledFiberMap E.integer_index_set.X) ≤ E.measure_normalization_constant + measure_parameter
  measure_element : w.W.M.F
  log_growth_bound_1 : w.W.M.F
  matrix_galois_condition : com_125.Field.Quantitative_1.satisfies_masked_bounds w.toMaskedCoefficientBounds (witt_lift_matrix_condition w.W D.integer_index_set.X)
  auxiliary_galois_condition : com_125.Field.Quantitative_1.satisfies_masked_bounds w.toMaskedCoefficientBounds measure_element
  valuation_matrix_bound_6 : com_125.Field.Quantitative_1.satisfies_masked_bounds w.toMaskedCoefficientBounds (witt_lift_matrix_condition w.W D.Y)
  log_exp_bound : com_125.Field.Quantitative_1.satisfies_masked_bounds w.toMaskedCoefficientBounds log_growth_bound_1
  compatible_pair : Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition w.W D.integer_index_set.X) measure_element
  valuation_log_compatible : Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition w.W D.Y) log_growth_bound_1
  weighted_input_at_x : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition w.W D.integer_index_set.X) measure_element (xs D.c₀)
  weighted_output_at_x : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition w.W D.integer_index_set.X) measure_element u'
  weighted_input_at_y : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition w.W D.Y) log_growth_bound_1 (xs D.c₀)
  weighted_matrix_condition_1 : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition w.W D.Y) log_growth_bound_1 u'
  input_form_x_le : matrix_family_bilinear_form (xs D.c₀) (witt_lift_matrix_condition w.W D.integer_index_set.X) ≤ D.measure_constant_1 + measure_parameter
  input_form_y_le : matrix_family_bilinear_form (xs D.c₀) (witt_lift_matrix_condition w.W D.Y) ≤ D.measure_normalization_constant + measure_parameter
  output_form_x_le : matrix_family_bilinear_form u' (witt_lift_matrix_condition w.W D.integer_index_set.X) ≤ E.measure_normalization_constant + measure_parameter
  output_form_y_le : matrix_family_bilinear_form u' (witt_lift_matrix_condition w.W D.Y) ≤ E.measure_constant_1 + measure_parameter
  residue_sq_sub_sq_abs_le : |isi_100 (S.dist_le_of_rare_residue_error u') ^ 2 - isi_100 (S.dist_le_of_rare_residue_error (us D.c₀)) ^ 2| ≤ measure_parameter
  AnalyticActionHypotheses : ℝ
  one_le_action_parameter : 1 ≤ AnalyticActionHypotheses
  exp_factor_le_scale_sq : D.hi ≤ g.β * AnalyticActionHypotheses ∧ E.hi ≤ g.β * AnalyticActionHypotheses
  scaled_endpoints_le : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ g.β * AnalyticActionHypotheses ∧ ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ g.β * AnalyticActionHypotheses
  pow_le : ((p.1.P : ℕ) : ℝ) ^ b ≤ AnalyticActionHypotheses ^ 3 ∧ ((p.1.P : ℕ) : ℝ) ^ b' ≤ AnalyticActionHypotheses ^ 3
  exists_uniform_weight_power_bound : isi_100 (S.dist_le_of_rare_residue_error (xs D.c₀)) ^ 2 ≤ AnalyticActionHypotheses ∧ isi_100 (S.dist_le_of_rare_residue_error (us D.c₀)) ^ 2 ≤ AnalyticActionHypotheses ∧ isi_100 (S.dist_le_of_rare_residue_error u') ^ 2 ≤ AnalyticActionHypotheses
  inv_eta_le : g.η⁻¹ ≤ AnalyticActionHypotheses
  error_le_inv_two_pow : g.η ≤ 1
  logarithmic_expression_le : D.mem_span_variables_of_constant_coeff_zero ≤ AnalyticActionHypotheses ∧ D.measure_normalization_constant ≤ AnalyticActionHypotheses ∧ D.measure_constant_1 ≤ AnalyticActionHypotheses ∧ E.mem_span_variables_of_constant_coeff_zero ≤ AnalyticActionHypotheses ∧ E.measure_normalization_constant ≤ AnalyticActionHypotheses ∧ E.measure_constant_1 ≤ AnalyticActionHypotheses
  action_le_tenth_root : AnalyticActionHypotheses ≤ sc.T ^ ((1 : ℝ) / 10)
  residue_model_values_eq : isi_100 (S.ControlledFiberMap D.integer_index_set.X) ^ 2 ≤ AnalyticActionHypotheses ∧ isi_100 (S.ControlledFiberMap D.Y) ^ 2 ≤ AnalyticActionHypotheses

end ExtendedRiemannHypothesis_1.GaloisAction
