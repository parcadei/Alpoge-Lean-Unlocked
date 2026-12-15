module

public import P.HomCongruenceOfTraceNondegenerate_M76830
public import P.BoundedHeightFamilyEstimate_M44256
public import P.FiniteEncodingCriterion_M04558
public import P.CardLePowOfBinaryMapHeightBound_M19861

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure subgroup_set_condition where
  (a e K n₀ cp : ℕ)
structure FiniteGrowthConstants where
  (e' x C C₂ C₃ n₀ β K : ℕ)

structure FiniteScaleParameters where
  (T' l H π b q ThetaAdditionLaw ArithmeticProjectorData skew_adjoint_of_hermitian_contraction k₀ W₀ T₂ l₂ y : ℕ)
  (I₁ Co coordinate_map_condition no γ₁ padic_subfield_condition σ₁ q₁ I₂ is_valuation_admissible right_exponent_spec integral_matrix_hypotheses_of_growth γ₂ dyadic_bound_eq σ₂ σ₃ : ℕ)
  (D₁ D s Δ h h₀ left_dyadic_scale right_scale_spec dyadic_scale combined_size_bound_1 Λ OrbitChartFamily x₂ d transfer_of_algebraic_independent_images W₃ : ℕ)
  (v₀ v lam z kt C₀ C₀' n definable_exists_of_reindexing c₁ c c₂ g m₁ m₃ map_polynomial_family_comp w complex_transform : ℕ)
  chain_degree_pos : 0 < D

namespace FiniteScaleParameters
variable (k : subgroup_set_condition) (scaled_product_le_scaled_sq : FiniteGrowthConstants) (P : FiniteScaleParameters)
abbrev T := P.T' + (P.l + 1)
abbrev complex_parameter_condition_1 := Fin P.W₀ × modular_matrix_space (P.T₂ + P.l₂)
abbrev minimal_pole_at_shifted_level := MinimalPole (k.a * P.I₁ + 1) (k.a * P.I₁ + 1) P.γ₁ P.padic_subfield_condition (P.l + 1) (0 + k.a + 1)
abbrev finite_index_data_4 := residue_family_1 (k.a * P.I₁ + 1) (k.a * P.I₁ + 1)
abbrev generating_system_index_family := P.minimal_pole_at_shifted_level k ⊕ P.finite_index_data_4 k × modular_matrix_space (P.l + 1)
abbrev α := 0 + k.K * P.no
abbrev finite_index_family_4 := MinimalPole (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) P.γ₂ P.dyadic_bound_eq P.l₂ (P.α k + k.a + 1) ⊕
  residue_family_1 (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) × modular_matrix_space P.l₂
abbrev modular_coordinate_reindexing (ε : modular_matrix_space P.T' × modular_matrix_space (P.l + 1) ≃+ modular_matrix_space P.T)
    (ψ : (modular_matrix_space P.T × Fin (P.H + 1) × Fin P.π → Fin P.b → F) → modular_matrix_space P.T × Fin (P.H + 1) × Fin P.π →
      modular_matrix_space P.T × (Fin (P.H + 1) × Fin P.π ⊕ Fin P.ThetaAdditionLaw))
    (cn : Fin (P.H + 1) × Fin P.π ⊕ Fin P.ArithmeticProjectorData × Bool ⊕ Fin P.skew_adjoint_of_hermitian_contraction ↪ modular_matrix_space P.T) : FiniteAdditiveEncoding :=
  ⟨P.T', P.l, P.T, P.H, P.π, P.b, P.ThetaAdditionLaw, P.ArithmeticProjectorData, P.skew_adjoint_of_hermitian_contraction, P.k₀, ε, P.complex_parameter_condition_1, P.minimal_pole_at_shifted_level k, P.finite_index_data_4 k, ψ, cn⟩
def i₁ := 1 + k.e * P.I₁
def k₁ := k.e * P.I₂ + 1
def finite_configuration_data := P.i₁ k + (P.H + 1) * P.k₁ k
def DifferentialGeneratingSystem : Frame := ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.left_dyadic_scale else if j < P.finite_configuration_data k then P.right_scale_spec else P.h,
  P.D, P.s, P.Δ, P.chain_degree_pos⟩
def n₁ := (0 + 3) ^ 2 * P.y * 2 ^ P.T'
def y₂ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ * (k.K * 2 ^ (P.l + 1) * eta_100 (2 ^ (P.l + 1)) * P.q₁ ^ 50)
def finite_state_space := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ *
  ((0 + k.a + 1) * 2 ^ (P.l + 1) + 2 * (k.K * 2 ^ (P.l + 1) * eta_100 (2 ^ (P.l + 1))))
def n₂ := (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ P.T₂
def finite_index_family_17 := 2 ^ (k.a * P.I₂) * P.n₂ k
def differential_system_finite_index_family := (k.a * P.I₂ + 2) * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ *
  ((P.α k + k.a + 1) * 2 ^ P.l₂ + 2 * (k.K * 2 ^ P.l₂ * eta_100 (2 ^ P.l₂)))
def q₂ := 10 ^ 5 + 4 * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ + P.dyadic_bound_eq + (P.α k + k.a + 1) * (P.l₂ + (k.a * P.I₂ + 1))
def linear_independence_field_intersection (b : Bool) := cond b P.combined_size_bound_1 P.dyadic_scale
def finite_family_1 := 2 ^ (P.T₂ + P.l₂) * card (P.generating_system_index_family k)
def hom_100 (b : Bool) := 2 * P.linear_independence_field_intersection b * 2 ^ (k.a * P.I₂ + 1) * (P.q₂ k + 3 * P.Λ) ^ 1020 + P.finite_index_family_17 k +
  10 ^ 6 * (P.linear_independence_field_intersection b * card (P.finite_index_family_4 k) + P.finite_family_1 k + 1) * (P.Λ + P.l₂ + 1) ^ 3
def finite_index_family_1 := P.W₀ * P.dyadic_scale + P.OrbitChartFamily * P.combined_size_bound_1
def sum_mul_map_sub_sum := card P.complex_parameter_condition_1 * card (P.finite_index_data_4 k) * 2 ^ (P.l + 1)
def p₁ : FiniteCountingParameters := ⟨0, 0, P.sum_mul_map_sub_sum k, 0, P.sum_mul_map_sub_sum k⟩
def p₂ : FiniteCountingParameters := ⟨k.e * P.I₂, 0, 10 ^ 6 * (P.W₀ * (P.hom_100 k false + P.dyadic_scale * card (P.finite_index_family_4 k) + P.finite_index_family_17 k + (k.e * P.I₂ + 1) * P.T) +
    P.OrbitChartFamily * (P.hom_100 k true + P.combined_size_bound_1 * card (P.finite_index_family_4 k) + P.finite_index_family_17 k + P.finite_family_1 k) + (k.e * P.I₂ + 1) * P.T ^ 2) + 2 * P.x₂ * P.T ^ 4,
  P.x₂ * P.T ^ 2, P.W₀ * (P.finite_index_family_17 k + P.dyadic_scale * card (P.finite_index_family_4 k) + 3 * P.T) +
    P.OrbitChartFamily * (P.finite_index_family_17 k + P.finite_family_1 k + P.combined_size_bound_1 * card (P.finite_index_family_4 k) + 3 * P.T)⟩
def p₃ : FiniteCountingParameters := ⟨1, P.finite_index_family_1 * P.transfer_of_algebraic_independent_images, 10 * (P.finite_index_family_1 * P.transfer_of_algebraic_independent_images + 1), 0, P.finite_index_family_1 * P.transfer_of_algebraic_independent_images + 1⟩
def pre : FiniteCountingParameters := P.p₁ k + (P.p₂ k + P.p₃)
def Ari_100 := Nat.log 2 P.T + 1
def filtration_height_data (u : ℕ) : FiniteCountingParameters := counting_parameters scaled_product_le_scaled_sq.C₂ scaled_product_le_scaled_sq.K P.Ari_100 P.v u + ⟨0, 0, 0, P.v / u * (P.T + P.T + P.T) ^ 11, 0⟩
def finite_index_system_data := P.finite_index_family_17 k + P.finite_family_1 k
def valuation_det_le_of_span : FiniteCountingParameters := ⟨P.lam, P.z ^ 2 * P.lam * scaled_product_le_scaled_sq.K * P.v, P.z ^ 2 * P.lam * scaled_product_le_scaled_sq.K * P.v * (P.kt + 1) ^ 2, 0,
  P.z ^ 2 * P.lam * P.v⟩
def uniform_arithmetic_bounds : FiniteCountingParameters := P.filtration_height_data scaled_product_le_scaled_sq (2 ^ (P.l + 1)) + (P.filtration_height_data scaled_product_le_scaled_sq (P.finite_index_system_data k) + P.valuation_det_le_of_span scaled_product_le_scaled_sq)
def p : FiniteCountingParameters := P.uniform_arithmetic_bounds k scaled_product_le_scaled_sq + ⟨0, (P.pre k).S + (P.pre k).cm, (P.pre k).s + (P.pre k).S, (P.pre k).α, 0⟩
def r := P.finite_configuration_data k + 1 + (P.H + 1) * (P.p k scaled_product_le_scaled_sq).f670928
abbrev sub_mem_iff_valuation_lt (φ : (Fin (8 * P.n + 8) → F) → SignType × ℤ) : Val :=
  (Val.signed_function_value (P.finite_configuration_data k + 1) ((P.H + 1) * (P.p k scaled_product_le_scaled_sq).f670928) φ).pol_100 (Val.signed_function_value 0 (P.finite_configuration_data k + 1) (leading_sign_degree P.d))
end FiniteScaleParameters

structure HomogeneousEliminationData (k : subgroup_set_condition) (scaled_product_le_scaled_sq : FiniteGrowthConstants) (P : FiniteScaleParameters) : Prop where
  def_101 : 1 ≤ P.I₁
  ist_100 : 0 + 3 ≤ 2 ^ P.I₁
  matrix_criterion_of_valuation_reduction : 1 ≤ P.Co
  parameter_product_le_1 : k.K * P.Co ≤ P.coordinate_map_condition
  cubic_threshold_le : k.n₀ * (P.Co + P.coordinate_map_condition) ^ 3 ≤ P.no
  order_dvd_two_pow : P.no ∣ 2 ^ (P.l + 1)
  mul_count_le_two_pow_succ : k.K * P.no ≤ 2 ^ (P.l + 1)
  parameter_product_le_degree : k.K * (P.Co + P.coordinate_map_condition) * P.no ≤ P.D₁
  one_le_gamma : 1 ≤ P.γ₁
  gamma_le_two_pow_index : P.γ₁ ≤ 2 ^ P.I₁
  offset_add_mul_lt_two_pow : 6561 + k.a * P.I₁ < 2 ^ P.padic_subfield_condition
  scaled_gamma_left_le_pow_two : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1)
  first_threshold_lower_bound : 6561 + k.a * P.I₁ + P.padic_subfield_condition ≤ P.q₁
  index_add_margin_le_q : 0 + k.a + 1000 ≤ P.q₁
  level_succ_le_q : P.l + 1 ≤ P.q₁
  scaled_height_le_y : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.skew_adjoint_of_hermitian_contraction) ≤ P.y
  nine_mul_y_mul_pow_le_two_pow : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T'
  two_pow_mul_sigma_le_n : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁
  auxiliary_cost_le : P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * eta_100 (2 ^ (P.l + 1))) + 3) + P.s ≤ P.left_dyadic_scale
  auxiliary_size_bounds_1 : (finite_support_parameters k.K P.Co P.coordinate_map_condition (P.l + 1)).AuxiliarySizeBounds P.left_dyadic_scale (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁
  combined_cost_le_scaled_card : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.skew_adjoint_of_hermitian_contraction) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.complex_parameter_condition_1) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁)
  mixed_anticommutator_eq_scaled_delta : 1 ≤ P.y
  padic_field_derivation : 0 < P.D₁
  D1 : P.D₁ ≤ P.D
  hH : P.h ≤ P.left_dyadic_scale
  HH : P.left_dyadic_scale ≤ P.right_scale_spec
  l1 : 0 < P.q
  exists_square_decomposition_of_quartic : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π
  exi_119 : (P.H + 1) * P.π + P.ArithmeticProjectorData * 2 + P.skew_adjoint_of_hermitian_contraction ≤ 2 ^ P.T
  exists_affine_fourth_power_repr : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.ThetaAdditionLaw
  count_le_succ_height_mul_pi : P.ThetaAdditionLaw ≤ (P.H + 1) * P.π
  height_succ_le_pow_two : P.H + 1 ≤ 2 ^ P.b
  base_le_threshold : P.b ≤ P.T
  adjoint_relation_of_local_coordinates : 10 ^ 8 ≤ P.T
  evr_100 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T
  blm_100 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.ArithmeticProjectorData * 2 ^ P.T)
  def_100 : card (P.finite_index_data_4 k) ≤ 2 ^ P.T
  par_102 : (P.k₀ + k.e * P.I₁ + P.ArithmeticProjectorData + P.skew_adjoint_of_hermitian_contraction + (P.H + 1) * (P.π + card P.complex_parameter_condition_1 *
      (2 ^ (k.a * P.I₁ + 1) + card (P.minimal_pole_at_shifted_level k) + card (P.finite_index_data_4 k)) + 1)) * (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.padic_subfield_condition +
      (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.definable_exists_of_reindexing
  auxiliary_height_bound : P.definable_exists_of_reindexing ≤ 2 ^ P.T
  ist_101 : 1 ≤ P.I₂
  ite_101 : P.α k + 3 ≤ 2 ^ P.I₂
  ite_102 : 1 ≤ P.is_valuation_admissible
  fou_104 : k.K * P.is_valuation_admissible ≤ P.right_exponent_spec
  iterate_five_apply : k.n₀ * (P.is_valuation_admissible + P.right_exponent_spec) ^ 3 ≤ P.integral_matrix_hypotheses_of_growth
  iterate_six_apply : P.integral_matrix_hypotheses_of_growth ∣ 2 ^ P.l₂
  mul_le_two_pow : k.K * P.integral_matrix_hypotheses_of_growth ≤ 2 ^ P.l₂
  parameter_product_le_degree_1 : k.K * (P.is_valuation_admissible + P.right_exponent_spec) * P.integral_matrix_hypotheses_of_growth ≤ P.D₁
  one_le_gamma_right : 1 ≤ P.γ₂
  gamma_le_two_pow : P.γ₂ ≤ 2 ^ P.I₂
  error_lt_two_pow : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.dyadic_bound_eq
  one_le_secondary_scale : 1 ≤ P.y₂ k
  card_le_y : card (P.generating_system_index_family k) ≤ P.y₂ k
  shifted_sq_mul_le_two_pow : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂
  two_pow_mul_sigma_le : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k
  scaled_sum_le_bound : P.c₂ + P.W₀ * 2 ^ P.T * P.finite_index_family_17 k * (4 * (k.K * 2 ^ P.l₂ * eta_100 (2 ^ P.l₂)) + 3) + P.s ≤ P.right_scale_spec
  auxiliary_size_bounds : (finite_support_parameters k.K P.is_valuation_admissible P.right_exponent_spec P.l₂).AuxiliarySizeBounds P.right_scale_spec (P.W₀ * 2 ^ P.T * P.finite_index_family_17 k) P.σ₂
  weighted_card_sum_le : 2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.generating_system_index_family k) * 2 ^ P.T₂)) ≤ P.dyadic_scale * (2 ^ (k.a * P.I₂ + 1) * P.γ₂)
  dyadic_index_product_le : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.combined_size_bound_1 * 2 ^ (k.a * P.I₂ + 1)
  double_sum_le_two_pow : ∀ b, 2 * (P.linear_independence_field_intersection b * (2 ^ (k.a * P.I₂ + 1) + card (P.finite_index_family_4 k)) + P.finite_family_1 k + 1) ≤ 2 ^ P.Λ
  finite_size_lt_two_pow_lambda : P.finite_index_family_17 k < 2 ^ P.Λ
  second_q_le_two_pow : P.q₂ k ≤ 2 ^ P.Λ
  sigma_orbit_bound : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.OrbitChartFamily * 2 ^ P.T)
  weight_mul_time_pow_five_le_x : (P.W₀ + P.OrbitChartFamily + 1) * P.T ^ 5 ≤ P.x₂
  x_le_two_pow_time : P.x₂ ≤ 2 ^ P.T
  weight_mul_size_le_two_pow_time : P.W₀ * P.finite_index_family_17 k ≤ 2 ^ P.T
  base_add_scaled_cost_le : P.c + P.sum_mul_map_sub_sum k * 2 ^ P.T ≤ P.c₂
  d1 : P.D₁ * P.differential_system_finite_index_family k + P.differential_system_finite_index_family k < 2 ^ P.d
  d2 : 2 ^ P.d ≤ P.D
  d3 : card (P.finite_index_family_4 k) + (P.finite_configuration_data k + 1) * (P.d + 1) + 3 ≤ P.transfer_of_algebraic_independent_images
  analytic_complexity_bound : 2 * P.finite_index_family_1 ≤ P.W₃ * 2 ^ (2 * P.transfer_of_algebraic_independent_images)
  valuation_bound_of_zero_free_polydisc : P.c + (P.sum_mul_map_sub_sum k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.finite_index_family_1 * P.transfer_of_algebraic_independent_images + 1) * 2 ^ P.T + P.s ≤ P.right_scale_spec
  x1 : 1 ≤ P.C₀
  deformed_anticommutator : 32 * (scaled_product_le_scaled_sq.x + 1 + 1) * (P.C₀ + scaled_product_le_scaled_sq.β) ≤ P.C₀'
  cubic_parameter_bound : scaled_product_le_scaled_sq.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n
  delta_le_initial_mul_pow_two : P.Δ ≤ P.v₀ * 2 ^ P.T
  differential_criterion_of_chordal_bounds : 0 < P.n
  index_le_threshold : P.n ≤ P.T
  scaled_height_le_dyadic_bound : 256 * scaled_product_le_scaled_sq.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T
  scaled_sq_le_base_constant : 512 * scaled_product_le_scaled_sq.C ^ 2 ≤ P.C₀
  scaled_product_le_constant : 256 * scaled_product_le_scaled_sq.C ^ 2 * (scaled_product_le_scaled_sq.x + 2) * (P.C₀ + scaled_product_le_scaled_sq.β) ≤ P.C₀'
  scaled_sum_le_degree : (P.C₀ + P.C₀' + scaled_product_le_scaled_sq.β) * P.n ≤ P.D
  triple_pow_le_dyadic : (P.T + P.T + P.T) ^ scaled_product_le_scaled_sq.C₂ ≤ 2 ^ (P.l + 1)
  weighted_card_sum_le_volume : (card P.complex_parameter_condition_1 * card (P.finite_index_data_4 k) + (P.π + (P.ThetaAdditionLaw + (P.ArithmeticProjectorData * 2 + P.skew_adjoint_of_hermitian_contraction)))) * 2 ^ (P.l + 1) ≤ P.v
  pow_mul_pow_le : 2 ^ (3 * P.T / 4 + scaled_product_le_scaled_sq.C₂) * 2 ^ (P.l + 1) ≤ P.v
  scaled_initial_volume_le_volume : scaled_product_le_scaled_sq.C₂ * P.v₀ ≤ P.v
  scaled_volume_le_two_pow : scaled_product_le_scaled_sq.C₂ * P.v ≤ 2 ^ P.T
  triple_pow_le_index : (P.T + P.T + P.T) ^ scaled_product_le_scaled_sq.C₂ ≤ P.finite_index_system_data k
  weight_sum_mul_index_le : (P.W₀ + P.OrbitChartFamily) * P.finite_index_system_data k ≤ P.v
  two_pow_mul_index_le : 2 ^ (3 * P.T / 4 + scaled_product_le_scaled_sq.C₂) * P.finite_index_system_data k ≤ P.v
  transfer_le_scale : P.transfer_of_algebraic_independent_images ≤ P.T
  transfer_sq_le_pow : P.transfer_of_algebraic_independent_images ^ 2 ≤ P.z ^ scaled_product_le_scaled_sq.e'
  constant_le_z : scaled_product_le_scaled_sq.C₃ ≤ P.z
  log_shift_pow_le_lambda : (Nat.log 2 P.T + 2) ^ scaled_product_le_scaled_sq.C₃ ≤ P.lam
  log_sq_bound_le_kt : scaled_product_le_scaled_sq.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt
  weighted_transfer_product_le : P.W₃ * 2 ^ (2 * P.transfer_of_algebraic_independent_images) * (P.transfer_of_algebraic_independent_images + 1) ≤ P.v
  two_pow_mul_scale_pow_le : 2 ^ (P.T / 2 + 2 * P.transfer_of_algebraic_independent_images + P.kt) * P.T ^ scaled_product_le_scaled_sq.C₃ ≤ P.v
  constant_mul_initial_le : scaled_product_le_scaled_sq.C₃ * P.v₀ ≤ P.v
  sq_mul_lam_mul_le_two_pow : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T
  two_le_transfer : 2 ≤ P.transfer_of_algebraic_independent_images
  fin : ∀ ε ψ cn φ, (∀ v, |(φ v).2| ≤ (P.D : ℤ)) → EncodingSizeIdentities (P.modular_coordinate_reindexing k ε ψ cn) (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ) (P.DifferentialGeneratingSystem k) (P.p k scaled_product_le_scaled_sq) P.y (k.e * P.I₁)
    (P.k₁ k) (P.r k scaled_product_le_scaled_sq) P.h P.h₀ P.definable_exists_of_reindexing (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.finite_state_space k) P.g P.m₁ P.m₃
    P.map_polynomial_family_comp P.w P.complex_transform

end
end Ari_102.PolynomialEliminationData
