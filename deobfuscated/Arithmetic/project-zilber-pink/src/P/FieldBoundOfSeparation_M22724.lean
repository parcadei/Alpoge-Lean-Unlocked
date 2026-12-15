import P.ExistsQuarticThetaRelation_M07759
import P.PairedRepresentationBounds_M36061
import P.LieSubalgebraPolynomialBound_M43306
import P.FiniteMatrixCondition_M19929
import P.NormSqMulPowLeSumOfSquares_M19286

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix SiegelGeometry
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem field_bound_of_separation (F : DifferentialGeneratingSystem) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (weighted_product_pos_and_bound : PointedDifferentialAlgebra.paired_rep_number_field_matrix_condition) (ms : quartic_theta_matrix_submodule_condition) (determinant_bounds_of_local_subgroups : finite_place_chordal_distance_properties.finite_matrix_condition_3) (eval_eq_zero_of_mapped_theta_vanishing : lie_subalgebra_polynomial_bound) (separating_coordinates_smul : PolynomialMatrix_4.arithmetic_analytic_condition_1) (exists_bounded_integral_solution : invariant_submodule_condition) :
    lattice_spanning_of_ratio_criterion := by
  rintro g r M Y R₀ hR hg hr - hY
  obtain ⟨c, c1, c0, red⟩ := weighted_product_pos_and_bound g R₀ hR hg
  have vector_submodule_of_matrix := hR.E 1
  have g2 := differentiable_function_integral_estimate.R.exists_quartic_theta_relation hR hg hg
  have r2 := differentiable_function_integral_estimate.R.exists_quartic_theta_relation hR hr hr
  have map_zeta_ratio_inv_action := differentiable_function_integral_estimate.R.card_index_product_le (vector_submodule_of_matrix.E 1) (differentiable_function_integral_estimate.R.exists_quartic_theta_relation vector_submodule_of_matrix g2 r2)
  have determinant_product_equations_of_fintype := differentiable_function_integral_estimate.R.card_index_product_le vector_submodule_of_matrix g2
  have unit_equation_ratio_height_le := differentiable_function_integral_estimate.R.card_order_ideal_le_1 vector_submodule_of_matrix (differentiable_function_integral_estimate.R.exists_quartic_theta_relation hR hg hr)
  obtain ⟨e₁, b₁, ms⟩ := ms _ _ c c0 _ vector_submodule_of_matrix g2 r2 c1
  obtain ⟨e₂, b₂, determinant_bounds_of_local_subgroups⟩ := determinant_bounds_of_local_subgroups _ c c0 _ vector_submodule_of_matrix g2 c1
  obtain ⟨e₃, b₃, eval_eq_zero_of_mapped_theta_vanishing⟩ := eval_eq_zero_of_mapped_theta_vanishing _ _ vector_submodule_of_matrix g2
  obtain ⟨e₄, b₄, exists_bounded_integral_solution⟩ := exists_bounded_integral_solution _ _ ((vector_submodule_of_matrix.E 1).E 1) map_zeta_ratio_inv_action
  obtain ⟨C, h_loc_19190, separating_coordinates_smul⟩ : ∃ C : ℕ, C ≤ PolynomialMatrix_4.E 12 (PolynomialMatrix_4.E 1 R₀) ∧ PolynomialMatrix_4.matrix_transform_bounds (g + g) c C := ⟨_, le_rfl, separating_coordinates_smul _ c _ vector_submodule_of_matrix g2 c0 c1⟩
  simp only [PolynomialMatrix_4.exp_iterate_add] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le b₁ b₂ b₃ b₄ h_loc_19190
  obtain ⟨X, hX⟩ : ∃ X, X = (Y + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ((X + 2) ^ e₂ + 2) ^ e₃ := ⟨_, rfl⟩
  refine ⟨_, ?_, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ _ hb cl a ha s1 s2 => paired_group_action_closure F count_le_succ_height_mul_pi lie_normalizer_reduction_1 (Y := Y) (X := X) (X₁ := W + C * W ^ 2)
    (X₃ := (Fintype.card (power_series_order_ideal (g + g) × power_series_order_ideal (g + g)) * ((W + C * W ^ 2) * X) + (W + C * W ^ 2) * X + 2) ^ e₄) red
    (fun 𝔥 T x y z => ?_) (fun 𝔥 𝔫 τ pow_100 arithmetic_lie_lift inu_100 le nz sp => ?_) (fun ι A h x hx => ?_) M G ρ π 𝒯 𝔲 b κ N t D u hκ hb cl a ha s1
    (polynomial_expression_of_finite_index s2)⟩
  · refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 14) hR ?_)
    rw [norm_sq_mul_pow_le_sum_of_squares, hW, hX]
    generalize Fintype.card (power_series_order_ideal ((g + g) + (r + r)) × power_series_order_ideal ((g + g) + (r + r))) = y₁, Fintype.card (power_series_order_ideal (g + g) × power_series_order_ideal (g + g)) = y₂,
      Fintype.card (power_series_order_ideal (g + r)) = y₃ at map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le ⊢
    repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
  · obtain ⟨h, l, p, q, -⟩ := ms 𝔥 T Y x y z
    exact ⟨h, fun k i j => by rw [hX]; exact_mod_cast (p k i j).1, q⟩
  · obtain ⟨N₀, d0, n0⟩ := (determinant_bounds_of_local_subgroups 𝔥 τ arithmetic_lie_lift).2 X (Nat.cast_nonneg _) fun x hx => Submodule.span_mono (fun _ h => And.intro h.1
      (h.2.imp fun _ h => And.intro h.2.symm fun i j => by exact_mod_cast h.1 i j)) (sp hx)
    obtain ⟨N', n1, d1⟩ := eval_eq_zero_of_mapped_theta_vanishing 𝔥 𝔫 τ N₀ arithmetic_lie_lift inu_100.1 le nz ((lie_normalizer_reduction_1 _ 𝔫 τ).2 inu_100).2.1 d0
    obtain ⟨v, vb, pj⟩ := separating_coordinates_smul 𝔫 τ N' pow_100 inu_100.1 d1
    have : N' ≤ W := hW ▸ n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (by exact_mod_cast n0) 2) _)
    refine ⟨N', v, ⟨d1.1, pj⟩, this.trans (Nat.le_add_right _ _), fun p q => ?_⟩
    have y : |v p q| ≤ (C * N' ^ 2 : ℕ) := by exact_mod_cast vb p q
    exact y.trans (Int.ofNat_le.2 ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)).trans (Nat.le_add_left _ _)))
  · refine Submodule.span_mono ?_ ((exists_bounded_integral_solution ι _ A 0 fun i => ⟨Int.natCast_nonneg _, h i⟩).1 x hx)
    rintro _ ⟨z, p, q⟩
    exact ⟨z, fun k => by exact_mod_cast p k, q⟩
end is_admissible_matrix.galois_equivariant_correspondence_growth.G
