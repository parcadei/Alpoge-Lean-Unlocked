import P.SquareCornerBounds_M00159
import P.IntegralFieldRealization_M20682
import P.ExistsAdjoinCoeffsOfValuationCover_M25477

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.PolynomialMatrixSpaces
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.R
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system finite_type_of_open_fiber_point real_matrix_of_int PlaceSpecialization coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open PolynomialMatrix_4 (E Le)
open W (ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 real_matrix_inv_mul congruent_iff_eq_add_smul)
variable {g R : ℕ}

theorem exists_spanning_families_of_power_bound {σ : WittCoordinateLift g} (h : σ ∈ exi_130 g) (auxiliary_polynomial_substitution_1 : (finite_type_of_open_fiber_point σ)ᵀ = finite_type_of_open_fiber_point σ) {W : upper_half_plane_relation g ℝ} (s : PlaceSpecialization W) :
    (finite_type_of_open_fiber_point σ)⁻¹ * Wᵀ * finite_type_of_open_fiber_point σ = complex_of_rooted_direction_system σ * W * complex_of_rooted_direction_system σ := ext_iff_trace_mul_right.2 fun Y => by
  rw [← SiegelGeometry.finite_place_chordal_distance_properties.T.exists_spanning_families_of_power_bound coefficient_norm_estimate h s, ← trace_transpose (Yᵀ * _)]
  simp only [transpose_mul, transpose_transpose, auxiliary_polynomial_substitution_1, mul_assoc]
theorem exists_uniform_lattice_bound_1 (determinant_product_equations_of_pos : SiegelGeometry.reduced_period_matrix_height_bounds) (det_102 : SiegelGeometry.polynomial_specialization_condition_54) (b : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (pow_100 : exists_uniform_period_matrix_reduction g R) (directional_data_of_sequence : g ≤ R) : ∀ σ ∈ exi_130 g, ∃ δ : SiegelGeometry.GermExpressionBound g,
    ∀ (ι : Type) (A : ι → upper_half_plane_relation g ℤ) (ν : ℝ), 0 < ν → (∀ u, PlaceSpecialization (real_matrix_of_int (A u)) ∧ sum_sq_norm_inner_matrix_mul_vec_eq (complex_of_rooted_direction_system σ) (real_matrix_of_int (A u)) ≤ ν ∧
      complex_of_rooted_direction_system σ * real_matrix_of_int (A u) * complex_of_rooted_direction_system σ ∈ Submodule.span ℝ (Set.range fun u => real_matrix_of_int (A u))) →
        ∀ u i j, |((δ.1 * A u * δ⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun σ hσ => by
  obtain ⟨c, c0, c1, pow_100⟩ := pow_100
  obtain ⟨a, a1, a0, determinant_product_equations_of_pos⟩ := determinant_product_equations_of_pos g c c0 R b directional_data_of_sequence c1
  obtain ⟨C, C1, det_102⟩ := det_102 (power_series_order_ideal g) a a0 (E 2 R) (b.E 2) (by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact PolynomialMatrix_4.con_101 b (Le.add (.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 1 directional_data_of_sequence)) (.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 1 directional_data_of_sequence)))) a1
  rw [PolynomialMatrix_4.exp_iterate_add] at C1
  obtain ⟨δ, r⟩ := pow_100 σ hσ
  refine ⟨δ, fun ι A ν h_loc_2383 h u i j => le_trans ?_ (mul_le_mul_of_nonneg_right C1 h_loc_2383.le)⟩
  have w := (determinant_product_equations_of_pos _ r).1
  have t : ∀ u, real_matrix_of_int (δ.1 * A u * δ⁻¹.1) = real_matrix_of_int δ.1 * real_matrix_of_int (A u) * real_matrix_of_int δ⁻¹.1 := fun u => by rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3]
  have k : ∀ u, (finite_type_of_open_fiber_point (SiegelGeometry.arithmeticAction_1 δ.1 σ))⁻¹ * (real_matrix_of_int (δ.1 * A u * δ⁻¹.1))ᵀ * finite_type_of_open_fiber_point (SiegelGeometry.arithmeticAction_1 δ.1 σ) =
      real_matrix_of_int δ.1 * (complex_of_rooted_direction_system σ * real_matrix_of_int (A u) * complex_of_rooted_direction_system σ) * real_matrix_of_int δ⁻¹.1 := fun u => by
    rw [t, exists_spanning_families_of_power_bound r.1 w.1 (SiegelGeometry.finite_place_chordal_distance_properties.T.place_specialization_mul_1 δ (h u).1), SiegelGeometry.finite_place_chordal_distance_properties.T.symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold δ hσ]
    simp only [mul_assoc, ← mul_assoc (real_matrix_of_int δ⁻¹.1) (real_matrix_of_int δ.1), real_matrix_inv_mul, one_mul]
  refine det_102 _ _ ν (Set.range fun u => δ.1 * A u * δ⁻¹.1) w h_loc_2383 ?_ _ ⟨u, rfl⟩ ?_ i j
  · rintro _ ⟨u, rfl⟩
    refine le_trans (le_of_eq ?_) (h u).2.1
    show ((real_matrix_of_int (δ.1 * A u * δ⁻¹.1))ᵀ * _ * real_matrix_of_int (δ.1 * A u * δ⁻¹.1) * _).trace = _
    rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, k, t, ← mul_assoc, trace_mul_comm _ (real_matrix_of_int δ⁻¹.1), sum_sq_norm_inner_matrix_mul_vec_eq]
    simp only [mul_assoc, ← mul_assoc (real_matrix_of_int δ⁻¹.1) (real_matrix_of_int δ.1), real_matrix_inv_mul, one_mul]
  · show _ * (real_matrix_of_int (δ.1 * A u * δ⁻¹.1))ᵀ * _ ∈ _
    rw [k]
    exact Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
      (LinearMap.mulRight ℝ (real_matrix_of_int δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (real_matrix_of_int δ.1)) _)).2 (by
        rintro _ ⟨v, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨v, rfl⟩, t v⟩) (h u).2.2)
theorem factorial_cardinality_bound {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) :
    ∃ T : Finset G, T.card ≤ (2 * P + 1) ^ Fintype.card ι ∧ ∀ γ ∈ K, ∃ t ∈ T, t⁻¹ * γ ∈ H := by
  classical
  obtain ⟨ist_101, ite_101⟩ := exists_common_coordinate_indexing H K P d b k
  have : Finite (K ⧸ H.subgroupOf K) := Nat.finite_of_card_ne_zero ist_101.ne'
  have := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  refine ⟨Finset.univ.image fun p : K ⧸ H.subgroupOf K => (p.out : K).1,
    Finset.card_image_le.trans (Nat.card_eq_fintype_card.symm.trans_le ite_101), fun γ m => ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), ?_⟩⟩
  exact (QuotientGroup.eq (s := H.subgroupOf K)).1 (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, m⟩ : K)))
theorem operator_relations_of_anticommutation {D : IsHypersurfacePresentation} {B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {y : complex_coordinate_condition D.n ℝ}
    (h : IterateGrowthBounds D l r τ B q) (fx : ∀ v, bifiltration_and_deriv_compatibility_of_over l *ᵥ v = v) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (v : complex_coordinate_condition D.n ℝ) :
    complex_of_rooted_direction_system (τ y) * real_linear_combination r v * complex_of_rooted_direction_system (τ y) = real_linear_combination r (-(v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)) := by
  rw [map_neg, map_add, map_smul, ← fixed_vector_theta_identity h hy (fx (ad D.L ℝ y *ᵥ v))]
  exact complex_automorphism_period_relation ((coefficient_norm_estimate g).1 _ (exists_combined_theta_data h hy)).1 (fixed_vector_theta_identity h hy (fx v))

end PolynomialMethods.B.PolynomialMatrixSpaces
