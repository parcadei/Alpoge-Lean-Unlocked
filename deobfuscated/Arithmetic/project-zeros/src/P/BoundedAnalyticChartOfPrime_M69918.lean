module
public import P.WeightedUltrascaleParameters_M05827
public import P.MultiplicityWeightMono_M59553
public import P.ExistsUniformUltrafilterBound_M74842
public import P.GaloisProfileBaseChangeBound_M98304
public import P.ExpIntegerScaleMulLeTwo_M79685
public import P.LargeExponentFiniteMeasureBound_M02685
public import P.PositiveAndScaledBounds_M81030
public import P.WtNonneg_M03723

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.FiniteEntropy_1

structure UltrascaleSizeConditions (c₂ : ℝ) (c : ℕ) (Θ : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ) : Prop where
  hundred_le_theta : 10 ^ 9 ≤ Θ
  nat_abs_le_level_bound : m ≤ sc.n
  exists_group_factorization : NumberFieldApproximationData η f
  valuation_eval_le_one : ∀ ℓ k, f ℓ k ≤ m
  linear_count_le_log_cube : ∀ s ≤ m, e s ≤ e' s
  aeval_sum_eq_zero_iff_coeff : e' 0 = e 0
  bound_eq_trans : Θ ^ c₂ ≤ 2 ^ G
  field_tower_derivation_property_of_uniformity : ∀ s < m, e s + G + 1 ≤ e (s + 1)
  floor : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2
  error_le : ∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ
  total_degree_le : ρ ≤ Θ
  error_nonneg : 0 ≤ E
  error_le_of_box_approximation : E ≤ Θ
  epsilon_le_one_div_hundred : ε ≤ Θ ^ (-c₂)
  offset_nonneg : 0 ≤ o
  valuation_le_one_of_integral_model : o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2
  prime_algebra_of_polynomial_rows : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)
  log_dyadic_lower_bound : ∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)
  lower_scale_ge : 2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo
  lo_le : lo ≤ 3 * Θ
  root_submonoid_le : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  delta_nonneg_1 : 0 ≤ δ
  hundred_le_u_of_scale_separation : 2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U
  zc_nonneg : 0 ≤ zc
  mul_add_le_three_mul : zc ≤ lo
  exists_uniform_prime_thresholds : finite_ball_condition w sc h η m 0 (integer_scale η) lo (U + 30 * Real.log sc.T) zc
  env : RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card Λ * (m + 1))
  step_bound : (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)

def measure_threshold_1 (Θ : ℝ) : ℝ≥0 := (Θ ^ (-(10 : ℝ))).toNNReal
def bounded_analytic_chart_of_prime (extension_set_of_finset : ℕ) (Θ : ℝ) : ℕ := ⌈(Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20⌉₊
def window_scale (h Θ : ℝ) : ℝ := 2 * h * Θ ^ 10
def differential_dependence_of_paired_bounds (extension_set_of_finset : ℕ) (h Θ : ℝ) : ℝ≥0 := (window_scale h Θ / bounded_analytic_chart_of_prime extension_set_of_finset Θ).toNNReal
def integer_coefficients (k : ℕ) : Fin k → ℤ := fun v => (v : ℤ) + 1
def ultrascale_bound_1 (sc : RationalUltrascale) (G k : ℕ) : ℝ := min (2 ^ G / (2 * k)) sc.T
def scale_function (J : ℝ) : ℝ := Real.sqrt (10 * Real.log J / J)

structure UltrafilterScaleConditions (extension_set_of_finset nat_matrix_to_real cS : ℕ) (c₁ Θ : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U zc : ℝ) (L : List ℕ) : Prop where
  fourth_power_scale_bounds : WeightedUltrascaleParameters extension_set_of_finset (Θ ^ 4) w sc h η m f (measure_threshold_1 Θ) (integer_coefficients (bounded_analytic_chart_of_prime extension_set_of_finset Θ)) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))
    (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (window_scale h Θ) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)
  finite_scale_data : UltrafilterWindowBounds nat_matrix_to_real w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)
  hG : 2 * (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) * ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ) ≤ 2 ^ G
  height_nonneg_of_separation : 0 ≤ h
  inv_sq_pos : 0 < η
  aeval_sum_eq_zero_iff_coeff : 1 ≤ e 0
  log_terms_le_fractional_powers : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ (e' α : ℝ) + 2 ≤ Θ + 2
  eventual_branched_fiber_bound : 1 / 2 + 2 * L.sum * (measure_threshold_1 Θ : ℝ) ≤ 1
  coe_one_sub_eq : ((1 - 2 * L.sum * measure_threshold_1 Θ : ℝ≥0) : ℝ) = 1 - 2 * L.sum * (measure_threshold_1 Θ : ℝ)
  log_exponent_correction : weighted_count_estimate h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * ((e' s : ℝ) - e s) +
      multiplicity_weight η m f m) + L.sum * ultrascale_error_1 extension_set_of_finset sc h η (Fintype.card (Λ × Fin (m + 1))) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (Θ ^ 4) (window_scale h Θ)
      (Θ ^ (-c₁) / 4) (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  weighted_error_bound : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4
  sum_error_le : o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4
  weighted_error_bound_1 : ε + L.sum * ((Θ ^ 4) ^ extension_set_of_finset * (Real.sqrt (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4
  log_scale_estimate_1 : (Θ + 2) * Real.log 2 + (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + (70 + extension_set_of_finset) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (nat_matrix_to_real + 30) * Real.log sc.T) + (L.sum * (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U
  degree_nonneg_of_rank_zero : 0 ≤ weighted_count_estimate h η m f e E
  frame_value_nonneg : 0 ≤ ultrascale_error_1 extension_set_of_finset sc h η (Fintype.card (Λ × Fin (m + 1))) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (Θ ^ 4) (window_scale h Θ) (Θ ^ (-c₁) / 4)
      (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ extension_set_of_finset * (Real.sqrt (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + (70 + extension_set_of_finset) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (nat_matrix_to_real + 30) * Real.log sc.T
  affine_relations_1 : ∀ α, (indexed_root_certificate m f α).AffineRelationSystem m 0 (integer_scale η)
  scaled_affine_relations : ∀ α, (scale_root_certificates_2 (1 - 2 * L.sum * measure_threshold_1 Θ : ℝ≥0) (indexed_root_certificate m f) α).AffineRelationSystem m 0 (integer_scale η)
  le_log_pow_two : ∀ s ≤ m, zc ≤ Real.log (2 ^ e' s)
  integral_matrix_cast_eq : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ (Θ + 2) * Real.log 2 + 1
  exponents : ∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  log_margin_le_1 : lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  measure_estimate_of_compatibility : weighted_count_estimate h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * ((e' s : ℝ) - e s) +
      L.sum * ultrascale_error_1 extension_set_of_finset sc h η (Fintype.card (Λ × Fin (m + 1))) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (Θ ^ 4) (window_scale h Θ) (Θ ^ (-c₁) / 4)
        (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  of_normalized_weight : ∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * measure_threshold_1 Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (weighted_count_estimate h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * ((e' s : ℝ) - e s) +
      L.sum * ultrascale_error_1 extension_set_of_finset sc h η (Fintype.card (Λ × Fin (m + 1))) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (Θ ^ 4) (window_scale h Θ) (Θ ^ (-c₁) / 4)
        (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      weighted_count_estimate h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ extension_set_of_finset * (Real.sqrt (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)

theorem finite_family_scale_estimate_3 (extension_set_of_finset nat_matrix_to_real cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * extension_set_of_finset + 20 : ℝ) ≤ c₁) : ∃ (c₂ : ℝ) (c : ℕ), ∀ {Θ : ℝ} {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ},
    1 ≤ m → UltrascaleSizeConditions c₂ c Θ w sc h η m f e e' G E ρ o ε lo U δ zc → (∀ S ∈ L, 1 ≤ S ∧ S ≤ m) →
    L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) →
    UltrafilterScaleConditions extension_set_of_finset nat_matrix_to_real cS c₁ Θ w sc h η m f e e' G E ρ o ε lo U zc L := by
  refine ⟨(LogarithmicEstimates_1.extension_size_bound extension_set_of_finset nat_matrix_to_real cS c₁ : ℝ), LogarithmicEstimates_1.extension_size_bound extension_set_of_finset nat_matrix_to_real cS c₁, ?_⟩
  intro Θ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc L hm H hL hN
  have H' : LogarithmicEstimates_1.UltrascaleSizeConditions (LogarithmicEstimates_1.extension_size_bound extension_set_of_finset nat_matrix_to_real cS c₁ : ℝ) (LogarithmicEstimates_1.extension_size_bound extension_set_of_finset nat_matrix_to_real cS c₁) Θ w sc h η m f e e' G
      E ρ o ε lo U δ zc :=
    ⟨UltrascaleSizeConditions.hundred_le_theta H, UltrascaleSizeConditions.nat_abs_le_level_bound H, UltrascaleSizeConditions.exists_group_factorization H, UltrascaleSizeConditions.valuation_eval_le_one H, UltrascaleSizeConditions.linear_count_le_log_cube H,
      UltrascaleSizeConditions.aeval_sum_eq_zero_iff_coeff H, UltrascaleSizeConditions.bound_eq_trans H, UltrascaleSizeConditions.field_tower_derivation_property_of_uniformity H, UltrascaleSizeConditions.floor H, UltrascaleSizeConditions.error_le H,
      UltrascaleSizeConditions.total_degree_le H, UltrascaleSizeConditions.error_nonneg H, UltrascaleSizeConditions.error_le_of_box_approximation H, UltrascaleSizeConditions.epsilon_le_one_div_hundred H, UltrascaleSizeConditions.offset_nonneg H,
      UltrascaleSizeConditions.valuation_le_one_of_integral_model H, UltrascaleSizeConditions.prime_algebra_of_polynomial_rows H, UltrascaleSizeConditions.log_dyadic_lower_bound H, UltrascaleSizeConditions.lower_scale_ge H, UltrascaleSizeConditions.lo_le H,
      UltrascaleSizeConditions.root_submonoid_le H, UltrascaleSizeConditions.delta_nonneg_1 H, UltrascaleSizeConditions.hundred_le_u_of_scale_separation H, UltrascaleSizeConditions.zc_nonneg H, UltrascaleSizeConditions.mul_add_le_three_mul H,
      UltrascaleSizeConditions.exists_uniform_prime_thresholds H, UltrascaleSizeConditions.env H, UltrascaleSizeConditions.step_bound H⟩
  have hc : 10 ^ 6 * (extension_set_of_finset + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ LogarithmicEstimates_1.extension_size_bound extension_set_of_finset nat_matrix_to_real cS c₁ := le_rfl
  have hc' : 10 ^ 6 * (extension_set_of_finset + 1) ≤ LogarithmicEstimates_1.extension_size_bound extension_set_of_finset nat_matrix_to_real cS c₁ :=
    le_trans (Nat.mul_le_mul_left (10 ^ 6) (by omega)) hc
  have F := LogarithmicEstimates_1.finite_family_induction_bound extension_set_of_finset _ hc' hm H' hL hN
  obtain ⟨hG, hD, hR, hO, hE, hU, hD0, hK, hD1, h_mem_2319, h_le_2395⟩ :=
    LogarithmicEstimates_1.large_exponent_finite_measure_bound extension_set_of_finset nat_matrix_to_real cS c₁ hc₁ _ hc hm H' hL hN F
  obtain ⟨h_mem_2460, h_loc_1327⟩ := LogarithmicEstimates_1.configuration_scale_estimate extension_set_of_finset nat_matrix_to_real cS c₁ hc₁ _ hc hm H' hL hN F
  have eval_weighted_homogeneous_smul_1 := LogarithmicEstimates_1.configuration_scale_refinement extension_set_of_finset nat_matrix_to_real cS c₁ hc₁ _ hc hm H' hL hN F
  have pol_110 : (1 : ℝ) ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans F.hundred_le_thirtieth_power
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_3823 : (8 : ℝ) ≤ Θ := le_trans (by norm_num) F.hundred_le_theta
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hθ : (measure_threshold_1 Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    unfold measure_threshold_1
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg h_le_3767.le _), Real.rpow_neg h_le_3767.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_le_1820 : 8 * Θ ≤ Θ ^ 10 := by
    have h_loc_102 : 8 ≤ Θ ^ 9 := h_le_3823.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc 8 * Θ ≤ Θ ^ 9 * Θ := mul_le_mul_of_nonneg_right h_loc_102 h_le_3767.le
      _ = Θ ^ 10 := by ring
  have h_loc_21225 : 2 * (L.sum : ℝ) * (measure_threshold_1 Θ : ℝ) ≤ 1 / 2 := by
    rw [hθ, ← div_eq_mul_inv, div_le_iff₀ (pow_pos h_le_3767 10)]
    linarith [F.period_index_le_exp]
  have hcoe : ((2 * (L.sum : ℝ≥0) * measure_threshold_1 Θ : ℝ≥0) : ℝ) = 2 * (L.sum : ℝ) * (measure_threshold_1 Θ : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  have hle : 2 * (L.sum : ℝ≥0) * measure_threshold_1 Θ ≤ 1 := by
    rw [← NNReal.coe_le_coe, hcoe, NNReal.coe_one]
    linarith
  have bounded_field_representation_one : scale_root_certificates_2 (1 : ℝ≥0) (indexed_root_certificate m f) = indexed_root_certificate m f := by
    funext β j k
    simp [scale_root_certificates_2]
  refine
    { fourth_power_scale_bounds := h_mem_2460
      finite_scale_data := h_loc_1327
      hG := hG
      height_nonneg_of_separation := ?_
      inv_sq_pos := F.inv_sq_pos
      aeval_sum_eq_zero_iff_coeff := F.one_le_initial
      log_terms_le_fractional_powers := ?_
      eventual_branched_fiber_bound := by linarith
      coe_one_sub_eq := by rw [NNReal.coe_sub hle, hcoe, NNReal.coe_one]
      log_exponent_correction := hD
      weighted_error_bound := hR
      sum_error_le := hO
      weighted_error_bound_1 := hE
      log_scale_estimate_1 := hU
      degree_nonneg_of_rank_zero := hD0
      frame_value_nonneg := hK
      affine_relations_1 := fun α => by
        simpa [bounded_field_representation_one] using FiniteSetMeasure_9.indexed_root_affine_system F.inv_sq_pos (A := 1) le_rfl H.exists_group_factorization H.valuation_eval_le_one α
      scaled_affine_relations := fun α => FiniteSetMeasure_9.indexed_root_affine_system F.inv_sq_pos tsub_le_self H.exists_group_factorization H.valuation_eval_le_one α
      le_log_pow_two := ?_
      integral_matrix_cast_eq := ?_
      exponents := h_mem_2319
      log_margin_le_1 := h_le_2395
      measure_estimate_of_compatibility := hD1
      of_normalized_weight := eval_weighted_homogeneous_smul_1 }
  · have h0 := F.T_pow 0 (Nat.zero_le _)
    rw [pow_zero] at h0
    linarith
  · intro α hα
    have h1 : (e 0 : ℝ) ≤ e α := by exact_mod_cast (F.eqv_mono α hα).1
    have h2 := F.error_le α hα
    constructor
    · linarith
    · linarith
  · intro s hs
    have h1 := H.log_dyadic_lower_bound s hs
    have h2 : Real.log (2 ^ e s) ≤ Real.log (2 ^ e' s) :=
      Real.log_le_log (by positivity) (pow_le_pow_right₀ (by norm_num) (F.eqv_mono s hs).2)
    have h3 : 0 ≤ (LogarithmicEstimates_1.extension_size_bound extension_set_of_finset nat_matrix_to_real cS c₁ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_loc_3903
    linarith
  · intro s hs
    rw [Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_right (F.error_le s hs) h_loc_5194.le
    linarith

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
