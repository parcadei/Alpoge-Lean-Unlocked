import P.DefinableCoordinateBounds_M03105
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.PrimeMatrixOfLocalCoefficients_M03432
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.ArithmeticPlaces
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration RankedValueSpace.K RankedValueSpace.X PolynomialIdeal_4 IsLocalRing
open Lie (ProductFieldAutomorphism)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over)
open growth_subalgebra (G T)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime]
theorem growth_subalgebra_valuation_transfer {h_arg_7954 : ℕ} {h_arg_7919 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q : ∀ {n l : ℕ}, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l → ℕ → growth_subalgebra.IntegralLieBracketBasis l → Prop} (h : growth_subalgebra.uniform_presentation_condition_1 (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) Q) : growth_subalgebra.uniform_presentation_condition_1 (h_arg_2719 := (Nat.mul 30 (Nat.add (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) h_arg_7954))) (Sₜ := h_arg_7919) fun H c _ => Q H c ⊥ :=
  fun n l H σ => (h n l H σ).projective_point_condition_mono fun _ h => ⟨h.1, fun _ => h.2 ⊥⟩
theorem local_prime_ideal_condition_1 (k : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) PrimeAdicLiftingHypotheses) (aut : growth_subalgebra.valuative_ideal_condition) (lang : growth_subalgebra.ideal_valuation_condition_3) (exists_unique_adic_variable_lift : exists_split_invariant_frame_1) (prime_bound_of_tuple_closure : split_frame_basepoint_stabilizer_condition) (valuation_polynomial_of_integral_matrix : group_translate_lifting_condition) : valued_polynomial_hypothesis_1 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( ((prime_matrix_of_local_coefficients_1 k aut).eve_100
    ((valuation_ideal_reduction (growth_subalgebra_valuation_transfer lang)).eve_100 (local_coefficient_condition.eve_100 exists_unique_adic_variable_lift (local_coefficient_condition.eve_100 prime_bound_of_tuple_closure valuation_polynomial_of_integral_matrix)))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lang⟩, ⟨F, f⟩, prime_bound_of_tuple_closure, valuation_polynomial_of_integral_matrix⟩ => by
  obtain ⟨-, θ, l, s, sl⟩ := prime_bound_of_tuple_closure F f
  have c1 := Nat.coprime_one_left p
  obtain ⟨a₀, m₀, h_loc_13854, E₀, h_loc_18639⟩ := e.integral_matrix_bound_data.cover 1 _ c1 (admissible_real_coordinates_of_relations e)
  obtain ⟨g, hg, e₀⟩ := f.split_frame_polynomial_bound _ a₀ m₀ _ _ _ h_loc_18639
  have e₁ : g⁻¹ * E₀ = bounded_weighted_family_estimate e F := by rw [e₀, ← Matrix.mul_assoc, nonsing_inv_mul _ (dyadic_weighted_fiber_estimate (κ.graded_generators_of_bounded.product_automorphism_of_fixed_vectors hg).1), Matrix.one_mul]
  obtain ⟨x₀, ε, t, ht, rfl, h_loc_20541, h_loc_5816, e₂, hs⟩ := valuation_polynomial_of_integral_matrix 1 c1 a₀ m₀ θ _ E₀ l h_loc_13854 _ (inv_mem_and_mul_inv κ.graded_generators_of_bounded hg) h_loc_18639 (e₁ ▸ s)
  obtain ⟨P₀, hP⟩ := κ.exists_compatible_transform m₀ κ.ad_mul_vec_decomposition κ.has_lift x₀
  obtain ⟨u, weighted_projectors_mul_inverse, eventually_one_le_weighted_norm_sq, du⟩ := hs P₀ hP
  have δ := (κ.exists_uniform_factorial_threshold (.id _)).2
  have polynomial_of_parameters : u ∈ T e.H ⊤ := tor δ weighted_projectors_mul_inverse.1 fun i j h => by_contra fun z => (s.2.2.2.2.1 _ _ z).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [sl, mul_comm] using congrFun₂ du i j)))
  obtain ⟨⟨_, -⟩, -, -, -, -, _, -⟩ := κ.exists_bounded_degree_coefficients.2 p e.toLoc
  have : IsAdicComplete (maximalIdeal e.W) e.W := κ.maximal_ideal_eq_span_prime ▸ κ.ad_mul_vec_decomposition.2
  obtain ⟨h, hh, e₃⟩ := lang e.W e.valuation_ring_endomorphism p 1 (prod_vars_is_homogeneous (p := p)).two_le (affine_relation_system_of_lt_prime κ.exists_bounded_degree_coefficients l₁ (.id _) fun _ => trivial) (κ.maximal_ideal_eq_span_prime ▸ κ.has_lift) (one_action_witt_lift (Λ := ⊤)).1
    (fun i j z => by rw [weight_eq_of_diagonal_ne_zero (H := e.H) i j z]) _ (inv_mem_and_mul_inv κ.exists_simultaneous_valuation_decomposition (growth_subalgebra.mem_group_of_mem_torus polynomial_of_parameters))
  have padic_series_coeff := valuation_transform_of_mem_group κ.exists_simultaneous_valuation_decomposition hh
  obtain ⟨h, rfl⟩ := growth_subalgebra.exists_diagonal_of_mem (tor δ padic_series_coeff.1 fun i j z => sub_eq_zero.1 (padic_series_coeff.2 i j z))
  have c₀ : com_120 e.valuation_ring_endomorphism P₀ (bounded_bilinear_relation_complexity p e.H e.μ _) (diagonal h * ε) := comparison_trans eventually_one_le_weighted_norm_sq (by
    obtain ⟨u, rfl⟩ := growth_subalgebra.exists_diagonal_of_mem polynomial_of_parameters
    rw [com_120, ← one_mul (Matrix.map _ _), ← e₃, mul_one, bounded_bilinear_relation_complexity, commute_diagonal _ u, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries weighted_projectors_mul_inverse),
      commute_diagonal])
  have h_loc_13222 := product_field_automorphism_mul_1 padic_series_coeff.1 h_loc_20541.1
  have f₀ := exists_leibniz_correction (ring_bifiltration_diagonal_1 h) h_loc_5816
  refine ⟨bounded_weighted_family_estimate e (diagonal h * ε) * E₀, ⟨F, _, mul_mem (tor (κ.exists_uniform_factorial_threshold (eval_complexity_bound e)).2 (product_field_automorphism_map padic_series_coeff.1 (eval_complexity_bound e)) (by
    rw [diagonal_map (map_zero _)]; exact weight_eq_of_diagonal_ne_zero)) ht, f, by rw [action_mul_apply, e₂, ← e₁]; simp only [Matrix.mul_assoc]; rfl⟩,
    fun M scaled_observable_family a ha β ξ E ⟨d, cd, hβ⟩ o => ?_⟩
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, finite_index_system_data, rfl, o₂⟩ := exists_pullback_evaluation ha (mul_assoc 3 M _).symm scaled_observable_family cd hβ (target_mem_of_evaluation h_loc_18639) o
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, u₁⟩, v₁, o₁⟩ := e.integral_matrix_bound_data.up _ _ exi_119 (scaled_observable_family.mul_left (cd.pow_left 2)) a₀ m₀ _ _ _ h_loc_18639
  obtain ⟨c, m, η, η', q, q', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.integral_matrix_bound_data.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ finite_index_system_data
  have r₁ := mul_one (1 : transform_compatible D.n ℚ) ▸ κ.comp exi_119 exi_119 m₁ w₁ o₁
  have r₂ := mul_one β ▸ κ.comp exi_119 exi_119 m₂ w₂ o₂
  generalize Units.map _ g₁ * q = g₁ at r₁
  generalize Units.map _ g₂ * q' = g₂ at r₂
  obtain ⟨z, rfl⟩ := κ.exists_basis_of_independent_span m m₀ r₁ v₁
  obtain rfl : z.comp (η.comp η₁) = x₀ := ring_hom_ext_of_comp_embedding v₁
  have i := inv_eq_right_inv g₂.mul_inv
  generalize diagonal h * ε = ε₀ at c₀ h_loc_13222 f₀ ⊢
  refine ⟨z.comp (η'.comp η₂), ε₀ * g₁.1.map z * g₂⁻¹.1.map z, rfl, product_field_automorphism_mul_1 (product_field_automorphism_mul_1 h_loc_13222 (map_aeval_matrix (valuation_transform_of_over r₁) z).1)
    (map_aeval_matrix (i ▸ eval_fixed_of_mem (valuation_transform_of_over r₂)) z).1, exists_leibniz_correction (exists_leibniz_correction f₀ (induced_homology_map (bifiltration_of_over r₁) z))
    (induced_homology_map (i ▸ exists_nonzero_product_inv_mem (bifiltration_of_over r₂) (dyadic_weighted_fiber_estimate g₂.isUnit)) z), ?_, fun P hP' => ?_⟩
  · obtain ⟨E₃, s, t⟩ := polynomial_transform_eq_1 κ.binary_cubic_covariant_holds exi_119 r₂ w
    rw [power_series_evaluation_unique_1 κ.binary_cubic_covariant_holds exi_119 s o, Matrix.mul_assoc, t, power_series_evaluation_unique_1 κ.binary_cubic_covariant_holds exi_119 (power_series_evaluation_comp_1 κ.binary_cubic_covariant_holds exi_119 r₁ w) h_loc_18639]
    change _ * (bounded_weighted_family_estimate e (g₂.1.map z) * _) = _ * (bounded_weighted_family_estimate e (g₁.1.map z) * _)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← action_mul_apply, ← action_mul_apply, mul_assoc, map_inv_mul_eq_one, mul_one]
  obtain ⟨Q, hQ⟩ := κ.exists_compatible_transform m κ.ad_mul_vec_decomposition κ.has_lift z
  exact comparison_trans (relation_inv (map_mul_inv_eq_one z) (κ.map_mem_compatible_locus m κ.ad_mul_vec_decomposition κ.has_lift ha cd hβ r₂ hQ hP')) (comparison_trans (κ.map_mem_compatible_locus m κ.ad_mul_vec_decomposition κ.has_lift m₀ c1 orbit_approximation_even_scale r₁ hQ hP) c₀))
end finite_scale_index.period_coordinate_list.ArithmeticPlaces
