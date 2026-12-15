import P.IntegralAuxiliarySolution_M42423
import P.Kappa26_M78830

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField w_arith

section Field
variable {F : Type} [Field F] [NumberField F]

structure ArchimedeanMatrixData (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (h_loc_6440 : InfinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ) (J : ℝ)
    (num : InfinitePlace F → Fin d)
    (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  coordinate_norm_le : ∀ b i, translated_modular_norm.lie_hom_of_commutator (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  epsilon_norm_le : ∀ ρ, translated_modular_norm.lie_hom_of_commutator (ε ρ) ≤ (2 * kappa11_1 N q d t + 1 / (2 * lie_derivation_defects N q d t)) * J
  theta_norm_le : translated_modular_norm.lie_hom_of_commutator θ ≤ 2 * kappa11_1 N q d t * J
  epsilon_mul_sum_norm_le : ∀ w i b, translated_modular_norm.lie_hom_of_commutator (ε (num w) * ∑ j, B (h_loc_6440 w) i j * y b j) ≤
    (2 * kappa11_1 N q d t + c w i + 1 / (2 * lie_derivation_defects N q d t)) * J
  epsilon_mul_theta_norm_le : ∀ w, translated_modular_norm.lie_hom_of_commutator (ε (num w) * θ) ≤ (3 * kappa11_1 N q d t - weighted_coefficient_sum q t
      (c w) + 1 / (2 * lie_derivation_defects N q d t)) * J
  scaled_sum_norm_le : translated_modular_norm.lie_hom_of_commutator ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ) ≤
    ((2 * kappa11_1 N q d t + 1 / (2 * lie_derivation_defects N q d t)) * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t) * J
  exists_weighted_pullback_1 : (∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ ≠ 0
  kappa_inequality : ((d : ℝ) * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + kappa11_1 N q d t) -
      kappa9_1 N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * kappa8_1 N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ) : ℝ)|

structure FinitePlaceMatrixData (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : Fin q × Fin N → 𝓞 F) (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F)
    (A : Fin q → 𝓞 F) (M : ℤ) : Prop where
  modulus_ne_zero_1 : M ≠ 0
  lower_bound_eq_1 : w_arith.derivation_finset_prod M ≤ o
  window_unit_ne_zero : ∀ g, u g ≠ 0
  local_family_eq : ∀ f i b, (M : 𝓞 F) ^ lie_representation_prod N q t * ∑ j, B f i j * y b j = u (f, i) ^ lie_representation_prod N q t * y' (f, i, b)
  dedekind_identity : ∑ f, A f * ∏ f' ∈ Finset.univ.erase f, ∏ i, u (f', i) ^ fueter_polya_count N q t = (M : 𝓞 F) ^ pairing_count N q t
  upper_bound_eq : ∀ g, translated_modular_norm.lie_hom_of_commutator (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  restricted_bound_eq : ∀ x, translated_modular_norm.lie_hom_of_commutator (y' x) ≤ initial_kappa_bound N q d t * J
  local_data_eq : ∀ g, translated_modular_norm.lie_hom_of_commutator (A g) ≤ initial_kappa_bound N q d t * J
  local_exponent_sum_sub_correction : kappa9_1 N q t * finite_place_weight_sum T a - kappa9_1 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * kappa8_1
      N q * J ≤
    ∑ g, (fueter_polya_count N q t : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|

structure DistinctIndexBounds (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N)
    (sec_103 : ℕ)
    (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ) : Prop where
  derivation_criterion_of_generators : j₁ ≠ j₂
  valuation_automorphy_factor_le : sec_103 ≤ d
  integer_ring_data_eq : M₀ ≠ 0
  integrality_witness_eq : w_arith.derivation_finset_prod M₀ ≤ o
  exists_compatible_ring_extension : (M₀ : 𝓞 F) * eval_auxiliary_family y j₁ = g * a
  primitive_extension_bound : (M₀ : 𝓞 F) * (eval_auxiliary_family y j₂ + (sec_103 : 𝓞 F) * eval_auxiliary_family y j₁) = g * cc
  pow_mem_span_of_homogeneous : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)
  g_ne_zero : g ≠ 0
  coefficient_condition_eq : cc ≠ 0
  h_pos : 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h'
  h_le : h' ≤ N
  size_bound_eq : translated_modular_norm.lie_hom_of_commutator a ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  size_bound : translated_modular_norm.lie_hom_of_commutator cc ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  integer_ring_witness_eq : translated_modular_norm.lie_hom_of_commutator g ≤ N * J
  left_bound_eq : translated_modular_norm.lie_hom_of_commutator s₀ ≤ initial_kappa_bound N q d t * J
  right_bound_eq : translated_modular_norm.lie_hom_of_commutator t₀ ≤ initial_kappa_bound N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|
end Field

def relation_presentation_bound (pre_100 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (h_loc_6440 : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) →
      (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ w i b, w (matrix_row_evaluation B (h_loc_6440 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (pre_100 N q d t u : ℝ) * packing_matrix_height B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F),
        ArchimedeanMatrixData N q d t B h_loc_6440 y c J num ε θ

def fueter_polya_bound_condition_1 (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (arithmetic_parameter_bound_3 : FinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ f i, ∃ b, matrix_row_evaluation B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finite_place_family_weight T a ≤ 6 * (d : ℝ) * N * J →
    (∀ v ∈ T, ∀ i b, v (matrix_row_evaluation B (arithmetic_parameter_bound_3 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∀ b i, translated_modular_norm.lie_hom_of_commutator (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cN N q d t u : ℝ) * packing_matrix_height B ≤ J →
    (packing_count_1 N q t : ℝ) * Real.log (finite_place_finset_weight T) ≤ J →
    ∃ (eva_110 : Fin q × Fin N → 𝓞 F) (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F)
      (A : Fin q → 𝓞 F) (M : ℤ),
      FinitePlaceMatrixData N q d t B T a y ((cN N q d t u : ℝ) * packing_matrix_height B) J eva_110 y' A M

def coordinate_field_bound_condition (coordinate_field_const : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, translated_modular_norm.lie_hom_of_commutator (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) → (coordinate_field_const N q d t u : ℝ) * packing_matrix_height B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      J / ((u : ℝ) + 1) < affineHeight_1 ξ →
    ∃ (j₁ j₂ : Fin N) (sec_103 : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      DistinctIndexBounds N q d t u y ((coordinate_field_const N q d t u : ℝ) * packing_matrix_height B) J j₁ j₂ sec_103 M₀ a cc g s₀ t₀ h'

def fueter_polya_reduction_hypothesis : Prop :=
  ∀ (N q d t u : ℕ) (S E h_arg_1102 h_arg_13991 x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + kappa11_1 N q d t) - kappa9_1 N q t * S - d * N * kappa8_1 N
        q - d) * J ≤ h_arg_1102 →
    kappa9_1 N q t * E - kappa9_1 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * kappa8_1 N q * J ≤ h_arg_13991 →
    h_arg_1102 + h_arg_13991 ≤ x →
    0 ≤ recursive_packing_degree_estimate N q d t u 0 0 ∧ recursive_packing_degree_estimate N q d t u 0 0 + 1 / (self_pairing_eq_one_of_not_isomorphic N q d t u : ℝ) ≤ iterated_packing_bound N q d t u 0 * (x / J)

def fueter_polya_coordinate_hypothesis : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h' →
      h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ recursive_packing_degree_estimate N q d t u h' j ∧ recursive_packing_degree_estimate N q d t u h' j + 1 / (self_pairing_eq_one_of_not_isomorphic N q d t u : ℝ) ≤
          iterated_packing_bound N q d t u j * (x / J)

def coordinate_field_bound_1 (pre_100 cN coordinate_field_const : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (pairing_count N q t + lie_representation_prod N q t + lie_derivation_defects N q d t * d + d + 4) * (pre_100 N q d t u + cN N q d t u + coordinate_field_const N q d t u + 1)

def fueter_polya_statement : Prop :=
  ∀ pre_100 cN coordinate_field_const : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, relation_presentation_bound pre_100 → fueter_polya_bound_condition_1 cN → coordinate_field_bound_condition coordinate_field_const → fueter_polya_reduction_hypothesis → fueter_polya_coordinate_hypothesis →
    norm_and_infinite_place_log_bounds → number_field_polynomial_bound_68 (coordinate_field_bound_1 pre_100 cN coordinate_field_const)

def packing_parameter_bound (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (lie_derivation_defects N q d t + 1) * kappa24_1 N d

def kappa26_1 (N q d t _u : ℕ) : ℕ :=
  kappa3_1 d * (2 + packing_scale N q t * d + (d + 2) * pairing_count N q t * packing_scale N q t + pairing_count N q t * packing_scale N
      q t * d +
    packing_scale N q t + lie_representation_prod N q t * packing_scale N q t * d + lie_representation_prod N q t * d) + N + 1

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
