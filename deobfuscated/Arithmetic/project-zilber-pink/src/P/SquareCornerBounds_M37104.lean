module
public import P.SwapIntegerIndices_M55294

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ResidueMeasureParameters

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}

def SquareCornerBounds (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : characteristic_locus → 𝓞 L, Loc V₀ ∧ thi_100 (fun o => V₀ o ≠ D.integer_index_set.V none o + u * D.integer_index_set.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.galois_approximation_condition sc D.integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (D.integer_index_set.U γ)) x

def residue_measure_condition_at (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p) (x : w.W.M.F) : Prop :=
  w.galois_approximation_condition sc (D.integer_index_set.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.integer_index_set.τ) (some (.inr ()), D.integer_index_set.τ)) D.integer_index_set.V x

end ResidueMeasureParameters

structure PairedArithmeticData (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] (N : ℕ) [NeZero N]
    (Alg_100 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (Alg_100 γ)] (C : Type) [Fintype C] [DecidableEq C] (p : PadicComplexValuation L) where
  D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p
  E : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p
  X_eq : E.integer_index_set.X = D.integer_index_set.X
  matrix_eq_period_product : E.Y = D.Y
  initial_scale_eq : E.integer_index_set.T₀ = D.integer_index_set.T₀
  measure_identity_1 : E.ul = D.ul
  arithmetic_measure_identity : E.c₀ = D.c₀
  coefficient_eq_beta_1 : D.integer_index_set.fin_100 = g.β
  measure_eq_2 : ℝ
  hundred_le_parameter : 100 ≤ measure_eq_2
  T_eq : sc.T = measure_eq_2 ^ 30
  B : FilteredNilpotentGenerators
  hB : B.Is fun o => (D.integer_index_set.X o, D.integer_index_set.T₀ o, D.Y o)
  is_degree_bound : FilteredNilpotentGenerators
  hBX : is_degree_bound.Is D.integer_index_set.X
  ternary_matrix : FilteredNilpotentGenerators
  scale_eq : ternary_matrix.Is D.Y
  xs : C → w.W.M.F
  square_corner_bounds : ∀ v, D.SquareCornerBounds (D.ul v) (xs v)
  us : C → w.W.M.F
  square_corner_bounds_1 : ∀ v, E.SquareCornerBounds (D.ul v) (us v)
  u' : w.W.M.F
  field_condition_at : E.residue_measure_condition_at u'
  residue_test_eq_base : ∀ v, isi_100 (w.map_105 p (xs v)) = isi_100 (w.map_105 p (xs D.c₀))
  residue_test_eq_base_1 : ∀ v, isi_100 (w.map_105 p (us v)) = isi_100 (w.map_105 p (us D.c₀))
  independent_sum_matrix_estimate : ∀ v, matrix_family_bilinear_form (w.map_105 p (xs v)) (w.map_105 p (us v)) = matrix_family_bilinear_form (w.map_105 p (xs D.c₀)) (w.map_105 p (us D.c₀))
  residue_value_sq_le : isi_100 (w.map_105 p (xs D.c₀)) ^ 2 ≤ measure_eq_2 ^ 6
  residue_sq_le_sixth_pow : isi_100 (w.map_105 p (us D.c₀)) ^ 2 ≤ measure_eq_2 ^ 6
  residue_size_sq_le_sixth_pow : isi_100 (w.map_105 p u') ^ 2 ≤ measure_eq_2 ^ 6
  uniform_polynomial_criterion_bind : ℝ
  scale_pos_3 : 0 ≤ uniform_polynomial_criterion_bind
  self_le : uniform_polynomial_criterion_bind ≤ measure_eq_2 ^ (-145 : ℤ)
  residue_sq_sub_sq_abs_le : |isi_100 (w.map_105 p u') ^ 2 - isi_100 (w.map_105 p (us D.c₀)) ^ 2| ≤ uniform_polynomial_criterion_bind
  logarithmic_expression_le : isi_100 (w.map_105 p (us D.c₀)) ^ 2 ≤ E.mem_span_variables_of_constant_coeff_zero + uniform_polynomial_criterion_bind
  pow_le_of_scaled_bound : E.mem_span_variables_of_constant_coeff_zero + E.measure_normalization_constant ≤ isi_100 (w.map_105 p (us D.c₀)) ^ 2 + uniform_polynomial_criterion_bind
  residue_pairing_x_le : matrix_family_bilinear_form (w.map_105 p (xs D.c₀)) (D.ControlledFiberMap D.integer_index_set.X) ≤ D.measure_constant_1 + uniform_polynomial_criterion_bind
  residue_pairing_y_le : matrix_family_bilinear_form (w.map_105 p u') (D.ControlledFiberMap D.Y) ≤ E.measure_constant_1 + uniform_polynomial_criterion_bind
  first_parameter : -uniform_polynomial_criterion_bind ≤ matrix_family_bilinear_form (w.map_105 p u') (w.map_105 p (is_degree_bound.exi_106 w.W))
  negY : -(D.measure_normalization_constant + uniform_polynomial_criterion_bind) ≤ matrix_family_bilinear_form (w.map_105 p (xs D.c₀)) (w.map_105 p (ternary_matrix.exi_106 w.W))
  second_parameter : Mri_100.compatible_ring_filtrations (w.map_105 p (B.top w.W)) (w.map_105 p (B.exi_106 w.W))
  third_parameter : Mri_100.compatible_ring_filtrations (w.map_105 p (is_degree_bound.top w.W)) (w.map_105 p (is_degree_bound.exi_106 w.W))
  measure_parameter_eq : Mri_100.compatible_ring_filtrations (w.map_105 p (ternary_matrix.top w.W)) (w.map_105 p (ternary_matrix.exi_106 w.W))
  parameter_eq_3 : Mri_100.weighted_witt_matrix_condition (w.map_105 p (ternary_matrix.top w.W)) (w.map_105 p (ternary_matrix.exi_106 w.W)) (w.map_105 p u')
  scale_eq_2 : Mri_100.weighted_witt_matrix_condition (w.map_105 p (is_degree_bound.top w.W)) (w.map_105 p (is_degree_bound.exi_106 w.W)) (w.map_105 p (xs D.c₀))
  normalized_inverse_measure_le : E.measure_constant_1 ≤ measure_eq_2
  fiber_x_sq_le : isi_100 (D.ControlledFiberMap D.integer_index_set.X) ^ 2 ≤ measure_eq_2
  fiber_y_sq_le : isi_100 (D.ControlledFiberMap D.Y) ^ 2 ≤ measure_eq_2
  exists_uniform_galois_threshold : ∀ q, 2 * ultrascale_ball_index sc g ≤ q →
    (w.res p).valuation_neighborhood_condition E.cur.D.exi_107 OnePoint.infty q ≤ E.measure_scale_4 (6 * E.residue_measure_scale * √sc.T)

namespace PairedArithmeticData

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}
  (S : PairedArithmeticData w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p)

def Φ (v : C) : (w.A.res p.1.P).M.F := w.map_105 p (S.xs v)

def u (v : C) : (w.A.res p.1.P).M.F := w.map_105 p (S.us v)

def global_measure_bound : ℝ := isi_100 (S.Φ S.D.c₀) ^ 2

def number_field_pair_height : ℝ := isi_100 (S.u S.D.c₀) ^ 2

def δ : ℝ≥0 := (S.measure_eq_2 ^ (-40 : ℤ)).toNNReal

def number_field_measure_constant : ℝ := g.β * S.measure_eq_2 ^ (-140 : ℤ)

def coordinate_measure_bounds (ζ : TranscendentalParameter (residue_backward_orbit p.1.P) (w.A.res p.1.P).M) (galois_integral_coordinate HI : ℝ≥0) (mem_span_variables_of_constant_coeff_zero measure_normalization_constant : ℝ) : Prop :=
  ζ.transcendental_parameter_condition ∧ isi_100 ζ ^ 2 ≤ S.global_measure_bound + S.measure_eq_2 ^ (-200 : ℤ) ∧
  (HI : ℝ) * measure_normalization_constant - S.number_field_measure_constant ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (HI • S.E.ControlledFiberMap S.E.Y) ζ - ζ.coefficient_bound_of_algebraic_independence ∧
  (∀ v, (galois_integral_coordinate : ℝ) * mem_span_variables_of_constant_coeff_zero - S.number_field_measure_constant ≤ TranscendentalParameter.estimate_of_single_depth_weight (S.E.field_range_le_of_ratios_generate v) (galois_integral_coordinate • S.E.ControlledFiberMap fun o => (S.E.complex_vector_action v o, S.E.integer_index_set.T₀ o)) ζ) ∧
  (∀ v, ((S.δ * galois_integral_coordinate : ℝ≥0) : ℝ) * S.global_measure_bound - S.number_field_measure_constant ≤ TranscendentalParameter.estimate_of_single_depth_weight (S.E.field_range_le_of_ratios_generate v) ((S.δ * galois_integral_coordinate) • S.Φ v) ζ) ∧
  -(HI : ℝ) * (mem_span_variables_of_constant_coeff_zero + measure_normalization_constant) - S.number_field_measure_constant ≤ HI * matrix_family_bilinear_form ζ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit p.1.P) (w.map_105 p (S.B.exi_106 w.W)))

end PairedArithmeticData

end com_125.Field.Quantitative_1.subspace_bound_condition
