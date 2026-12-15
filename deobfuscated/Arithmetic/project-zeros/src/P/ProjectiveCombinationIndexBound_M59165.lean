module
public import P.PolynomialTransformDegreeBound_M51897
public import P.WeightedOrderEmpty_M52713

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ring_lift_compatible.CharacteristicPolynomial
open Ari_102 Ari_102.weighted_atlas_transform Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ring_lift_compatible
open ExtendedRiemannHypothesis_1.PolynomialMatrixGroup

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {F G : K[X]} {𝔟 : SaturatedSiegelFamilyData M}

theorem projective_combination_index_bound_1
    (H : ∀ (F G : K[X]) (𝔟 : SaturatedSiegelFamilyData M), IsCoprime F G → 1 ≤ polynomial_pair_index F G → 𝔟.polynomial_measure_principle →
      rational_map_apply F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) → ∀ z : M.F,
        (finite_place_order ((0 : K) : OnePoint K) (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.estimate_of_single_depth_weight (projective_point_matrix (rational_map_apply F G ((0 : K) : OnePoint K))) z ≤
          (transform_model_data F G (polynomial_pair_index F G) 𝔟).estimate_of_single_depth_weight (projective_point_matrix ((0 : K) : OnePoint K)) ((finite_place_order ((0 : K) : OnePoint K) (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z))
    (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (h_loc_701 : 𝔟.polynomial_measure_principle) (s : OnePoint K) (z : M.F) :
    (finite_place_order s (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G s) F G) : ℝ) * 𝔟.estimate_of_single_depth_weight (projective_point_matrix (rational_map_apply F G s)) z ≤
      (transform_model_data F G (polynomial_pair_index F G) 𝔟).estimate_of_single_depth_weight (projective_point_matrix s) ((finite_place_order s (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G s) F G) : ℝ≥0) • z) := by
  classical
  have hF : F.natDegree ≤ polynomial_pair_index F G := le_max_left _ _
  have hG : G.natDegree ≤ polynomial_pair_index F G := le_max_right _ _
  obtain ⟨β, hβ⟩ := exists_gl_smul_zero s
  obtain ⟨α, hα⟩ := exists_gl_smul_zero (rational_map_apply F G s)
  have base := fun (N : Finset Unit) (A : ℕ) => paired_weighted_order_estimates β (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => rational_map_apply F G s) hFG
  have h_loc_22544 := (base ∅ 0).1
  have fibre := fun (N : Finset Unit) (A : ℕ) => weighted_order_under_matrix_action α⁻¹ (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => rational_map_apply F G s) h_loc_22544
  set constraint_indicator_product := fractional_linear_transform β (polynomial_pair_index F G) F with dimension_eq
  set extend_with_witnesses := fractional_linear_transform β (polynomial_pair_index F G) G with continuous_matrix_eq
  set joint_observable_filtration := C ((α⁻¹ : GL (Fin 2) K) 1 0) * extend_with_witnesses + C ((α⁻¹ : GL (Fin 2) K) 1 1) * constraint_indicator_product with dimension_eq_1
  set G2 := C ((α⁻¹ : GL (Fin 2) K) 0 0) * extend_with_witnesses + C ((α⁻¹ : GL (Fin 2) K) 0 1) * constraint_indicator_product with differential_eq
  have h_loc_23918 : IsCoprime joint_observable_filtration G2 := (fibre ∅ 0).1
  have house_zero_2 : (α⁻¹ : GL (Fin 2) K) • rational_map_apply F G s = ((0 : K) : OnePoint K) := by
    rw [← hα, inv_smul_smul]
  have com_102 : rational_map_apply joint_observable_filtration G2 ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) := by
    rw [(fibre ∅ 0).2.2, (base ∅ 0).2.2, hβ, house_zero_2]
  have h_loc_18111 : polynomial_pair_index constraint_indicator_product extend_with_witnesses = polynomial_pair_index F G := by
    have := (base ∅ 0).2.1
    rw [weighted_order_empty, weighted_order_empty] at this
    omega
  have h_le_3676 : polynomial_pair_index joint_observable_filtration G2 = polynomial_pair_index F G := by
    have := (fibre ∅ 0).2.1
    rw [weighted_order_empty, weighted_order_empty] at this
    omega
  have hδ2 : 1 ≤ polynomial_pair_index joint_observable_filtration G2 := h_le_3676 ▸ hδ
  have h_loc_11950 : finite_place_order s (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G s) F G) =
      finite_place_order ((0 : K) : OnePoint K) (polynomial_pair_index joint_observable_filtration G2) (projective_polynomial_combination ((0 : K) : OnePoint K) joint_observable_filtration G2) := by
    apply coefficient_submodule_compatibility (projective_combination_ne_zero_1 hFG hδ _) (projective_combination_ne_zero_1 h_loc_23918 hδ2 _)
    have h1 := (base Finset.univ (finite_place_order s (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G s) F G) +
      finite_place_order ((0 : K) : OnePoint K) (polynomial_pair_index joint_observable_filtration G2) (projective_polynomial_combination ((0 : K) : OnePoint K) joint_observable_filtration G2))).2.1
    have h2 := (fibre Finset.univ (finite_place_order s (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G s) F G) +
      finite_place_order ((0 : K) : OnePoint K) (polynomial_pair_index joint_observable_filtration G2) (projective_polynomial_combination ((0 : K) : OnePoint K) joint_observable_filtration G2))).2.1
    rw [unit_weight_eq_sub_twice_index, unit_weight_eq_sub_twice_index] at h1 h2
    simp only [hβ, house_zero_2] at h1 h2
    omega
  have hB : transform_model_data joint_observable_filtration G2 (polynomial_pair_index F G) (𝔟.exists_polynomial_mobius_transform α) = (transform_model_data F G (polynomial_pair_index F G) 𝔟).exists_polynomial_mobius_transform β := by
    apply SaturatedSiegelFamilyData.ext
    funext e
    show Inv_100.transform_siegel_family (transform_siegel_family_1 joint_observable_filtration G2 (polynomial_pair_index F G) (𝔟.exists_polynomial_mobius_transform α).b) e =
      ((transform_siegel_family_1 F G (polynomial_pair_index F G) 𝔟.b).transform_siegel_family e).map (symmetric_power_matrix (β : Matrix (Fin 2) (Fin 2) K) e)
    rw [symmetric_power_family_map]
    congr 1
    funext e'
    exact (matrix_row_polynomial_transform α β hF hG rfl rfl 𝔟.b e').symm
  have hfin : (𝔟.exists_polynomial_mobius_transform α).polynomial_measure_principle := (SaturatedSiegelFamilyData.mobius_preserves_coefficient_bound 𝔟 α).2.1.2 h_loc_701
  have hH := H joint_observable_filtration G2 (𝔟.exists_polynomial_mobius_transform α) h_loc_23918 hδ2 hfin com_102 z
  rw [com_102, ← h_loc_11950, h_le_3676, hB, ExtendedMatrixNorm.depth_weight_action_invariant, ExtendedMatrixNorm.depth_weight_action_invariant, hβ, hα] at hH
  exact hH

end ExtendedRiemannHypothesis_1.ring_lift_compatible.CharacteristicPolynomial
