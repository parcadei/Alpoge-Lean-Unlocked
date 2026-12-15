import P.LieRepresentationOfAdjointGeneration_M55027
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ValuedPolynomialHypothesis_M93128
import P.ThetaFieldPolynomialCondition_M18965
import P.ExistsPositiveCoordinateBound_M74784
import P.EventualPrimeDeterminantBound_M01517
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
open growth_subalgebra.ValuedPolynomialModules (map_mem_of_maps_to_subring)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {A : Type} [CommRing A] {L L' L'' M : ℕ} {a : OrthogonalParitySystem e L} {b : OrthogonalParitySystem e L'}
  {c : OrthogonalParitySystem e L''} {α β θ : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} {E E' : OrthogonalTripotentDecomposition e} {ξ : a.R →+* e.w.V}
theorem prime_matrix_of_local_coefficients_1 (k : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) PrimeAdicLiftingHypotheses) (aut : growth_subalgebra.valuative_ideal_condition) : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) BoundedAdicLifting := finite_scale_index.RankedValueSpace.X.local_coefficient_condition.up ( (k.eve_100 (valuation_ideal_reduction (h_arg_7954 := PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3) (h_arg_7919 := .top) (Q := fun H c _ => CoordinateComplexityBounds H c) fun _ _ _ σ =>
  (exists_positive_coordinate_bound aut σ).projective_point_condition_mono fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, is_unit_factorial_of_lt_prime_1 prod_vars_is_homogeneous l (PolynomialIdeal_4.exists_section_derivative_matrix κ.ad_mul_vec_decomposition), u⟩)
namespace BoundedAdicLifting
variable (κ : BoundedAdicLifting e)
include κ
end BoundedAdicLifting
theorem prime_matrix_of_local_coefficients (k : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) PrimeAdicLiftingHypotheses) (aut : growth_subalgebra.valuative_ideal_condition) (lb : growth_subalgebra.torus_translate_denominator_bound) (reg : growth_subalgebra.twisted_matrix_intertwining_condition) (nhds_within_eq_of_generation_bounds : has_prescribed_valuation_exponents.exists_ring_hom_lift_of_is_unit_jacobian) : group_translate_lifting_condition := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( ((prime_matrix_of_local_coefficients_1 k aut).eve_100 ((valuation_ideal_reduction lb).eve_100
    ((valuation_ideal_reduction reg).eve_100 nhds_within_eq_of_generation_bounds))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, nhds_within_eq_of_generation_bounds⟩ M scaled_observable_family a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, def_101, pm⟩ => by
  obtain ⟨M', -, c, hc, η, g₁, η', g₂, ζ, E', o₁, o₂, rfl, e₂, option_equiv_left_rename_some⟩ := κ.is_unit_of_specialized_block_matrix scaled_observable_family ha o pp fx
  obtain ⟨_, u₀, infinite_place_bounds_1⟩ := κ.exists_integral_regular_representation
  have v1 : ∀ i, e.H.wt i ≠ 0 → IsUnit (l i - 1) := fun i h => let ⟨j, z⟩ := exists_zero_weight_of_ne_zero e.hH.1 h; def_101 j z ▸ sp i j (z ▸ h)
  have v2 : ∀ i, e.H.wt i ≠ 0 → IsUnit (e.ι (l i) - 1) := fun i h => by simpa using (v1 i h).map e.ι
  have weighted_projectors_mul_inverse := siegel_arithmetic_action_mul (valuation_transform_of_over o₂) (inv_eq_right_inv g₁.mul_inv ▸ eval_fixed_of_mem (valuation_transform_of_over o₁))
  obtain ⟨t, ht, k, hk, e₃, e₄⟩ := exists_torus_element_of_intertwining infinite_place_bounds_1 (is_unit_factorial_map u₀ e.ι) (fun η h u g a k b f => by
    simpa using lb ℂ e.w.V (affine_relation_system_of_lt_prime κ.exists_bounded_degree_coefficients l₁ (eval_complexity_bound e) fun w => (e.ι w).2) 1 (one_mem _) η h (fun i z _ => u i z) g a k b f) hg (map_aeval_matrix weighted_projectors_mul_inverse ζ).1 v2
    (analytic_growth_of_local_bounds o (by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← κ.exists_invertible_matrix_of_embeddings exi_119 exi_119 o₁ o₂ option_equiv_left_rename_some fx e₂ o, ← Matrix.mul_assoc g, dg, ← diagonal_map (map_zero _)]; rfl))
  have fg : ∀ t ∈ T e.H (⊤ : Subring ℂ), RingBifiltration e.H e.μ (t * g) := fun t h => let ⟨_, z⟩ := growth_subalgebra.exists_diagonal_of_mem h; exists_leibniz_correction (z ▸ ring_bifiltration_diagonal_1 _) ((ring_bifiltration_iff e.toHomogeneousMonomialCircuit).1
    (ring_bifiltration_of_equivariance e.toHomogeneousMonomialCircuit (a.fr _ _ _ o).2.1 ((trace_one_ne_zero_of_finite_extension y).symm ▸ fr) hom_one_coeff (c := 1) (by rw [one_smul, transform_single_one, Matrix.mul_one])))
  obtain ⟨z, rfl⟩ := nhds_within_eq_of_generation_bounds _ c hc ζ (fun j => η' (a.t j) - η (a.t j)) (by
    have h₁ := congrArg ζ.mapMatrix (κ.jacobian_matrix_identity o₁)
    have h₂ := congrArg ζ.mapMatrix (κ.jacobian_matrix_identity o₂)
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map, ← RingHom.coe_comp, e₂] at h₁ h₂
    have h := congrArg det (congrArg₂ (· - ·) h₂ h₁)
    simp only [← sub_mul, ← mul_sub, det_mul, transpose_map, ← transpose_sub, det_transpose] at h
    have u₁ := c.translated_coordinate_estimate.map ζ
    rw [RingHom.map_det] at u₁
    have u := (u₁.mul (is_unit_det_submatrix_sub BoundedAdicLifting.linear_independent_algebraic_base_change (fun c => (abs_le.1 (weight_add_degree_le e.toHomogeneousMonomialCircuit c)).1) BoundedAdicLifting.ranked_value_space_of_polynomial_relations
      (g' := g₂.1.map ζ) (fun i j h => Subtype.ext ((congrFun₂ e₃ i j).trans (fg t ht i j h))) (induced_homology_map (bifiltration_of_over o₁) ζ)
      (((κ.exists_uniform_factorial_threshold e.ι).1.product_automorphism_of_fixed_vectors hk).1.mul (g₁.isUnit.map ζ.mapMatrix)) v2 (by
        rw [← mul_assoc, e₄, mul_assoc, ← Matrix.map_mul, Units.inv_mul_cancel_right])))
    rw [RingHom.map_det]
    convert isUnit_of_mul_isUnit_left (h.symm ▸ u :) using 2
    ext; simp) fun j => ⟨0, by rw [map_zero, map_sub, ← RingHom.comp_apply, e₂, RingHom.comp_apply, sub_self]⟩
  obtain ⟨ρ, r⟩ := κ.lie_representation_of_adjoint_generation
  have := κ.ad_mul_vec_decomposition.2
  obtain ⟨polynomial_bound_transform, ε, hε, s, hs, e₅⟩ := quotient_lift_of_regular_sequence infinite_place_bounds_1 u₀ κ.homogeneous_relation_matrix (local_inclusion_injective e.toLoc) r (fun t h u => (reg _ _ (affine_relation_system_of_lt_prime κ.exists_bounded_degree_coefficients l₂ (.id _) fun _ => trivial)).1 t h
    fun i z _ => u i z) (map_aeval_matrix weighted_projectors_mul_inverse z).1 v1 sp hk ((congrArg (· * k) (diagonal_map (map_zero _))).trans e₄)
  have h_loc_15320 : s.map e.w.V.subtype * t ∈ T e.H ⊤ := mul_mem (tor (κ.exists_uniform_factorial_threshold (eval_complexity_bound e)).2 (product_field_automorphism_map ((κ.exists_uniform_factorial_threshold e.ι).1.product_automorphism_of_fixed_vectors (Λ := ⊤) (growth_subalgebra.mem_group_of_mem_torus hs)) _) (by
    obtain ⟨_, rfl⟩ := growth_subalgebra.exists_diagonal_of_mem hs
    rw [diagonal_map (map_zero _)]; exact weight_eq_of_diagonal_ne_zero)) ht
  have e₆ : bounded_weighted_family_estimate e ε = s.map e.w.V.subtype * t * g := by rw [mul_assoc, ← e₃, ← Matrix.map_mul, ← e₅]; rfl
  have h_loc_5816 : RingBifiltration e.H e.μ ε := fun i j h => cancel_mapped_family (((congrFun₂ e₆ i j).trans (fg _ h_loc_15320 i j h)).trans (map_zero _).symm)
  refine ⟨z.comp η, ε, _, h_loc_15320, rfl, κ.finite_condition_of_canonical_heights hε, h_loc_5816, e₆, fun P hP => ?_⟩
  obtain ⟨d, cd, hθ⟩ := pp
  obtain ⟨Q, hQ⟩ := κ.exists_compatible_transform hc κ.ad_mul_vec_decomposition κ.has_lift z
  have cm := comparison_trans (relation_inv (map_mul_inv_eq_one z) (κ.map_mem_compatible_locus hc κ.ad_mul_vec_decomposition κ.has_lift ha cd (weighted_pullback_self hθ.1) o₁ hQ hP))
    (κ.map_mem_compatible_locus hc κ.ad_mul_vec_decomposition κ.has_lift ha cd hθ o₂ hQ ((ring_hom_ext_of_comp_embedding e₂ : z.comp η' = z.comp η) ▸ hP))
  have e₇ : ε * (g₂.1.map z * g₁⁻¹.1.map z) = diagonal l * ε := Matrix.map_injective (local_inclusion_injective e.toLoc) (by
    obtain ⟨_, rfl⟩ := growth_subalgebra.exists_diagonal_of_mem hs
    simp only [← Matrix.map_mul (f := z), Matrix.map_mul (f := e.ι), e₅, diagonal_map (map_zero e.ι)]
    rw [← mul_assoc, commute_diagonal, mul_assoc, mul_assoc, e₄]; rfl)
  obtain ⟨g₀, a₀, rfl⟩ := κ.differential_bound_of_compatible ha κ.ad_mul_vec_decomposition κ.has_lift hP
  have h_loc_20541 := valuation_transform_of_mem_group κ.exists_simultaneous_valuation_decomposition hε
  have γ := κ.g_of_lefschetz_and_symmetric_operators κ.ad_mul_vec_decomposition
  have sq := γ.directional_difference_product_bound (p := p) (induced_homology_map h_loc_5816 e.valuation_ring_endomorphism)
  have c₁ : com_120 e.valuation_ring_endomorphism (bounded_bilinear_relation_complexity p e.H e.μ _ * g₀) (bounded_bilinear_relation_complexity p e.H e.μ _ * (valuation_of_directional_difference p e.H e.μ (ε.map e.valuation_ring_endomorphism) * g₀ * ε⁻¹)) ε := by
    rw [com_120, mul_assoc, nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries h_loc_20541), ← mul_assoc, ← sq, mul_assoc]
  have h_mem_2441 := siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (γ.valuation_transform_of_commute κ.ad_mul_vec_decomposition.1 (map_aeval_matrix h_loc_20541 _) sq) a₀) (eval_fixed_of_mem h_loc_20541)
  generalize valuation_of_directional_difference p e.H e.μ _ * g₀ * ε⁻¹ = u at c₁ h_mem_2441
  have e₈ : diagonal (e.valuation_ring_endomorphism ∘ l) * u = u * diagonal l := bilinear_left_cancel (H := e.H) (μ := e.μ) κ.ad_mul_vec_decomposition.1 (h_loc_20541.1.1.mul_right_cancel (by
    have := comparison_trans cm c₁
    rw [e₇, com_120, Matrix.map_mul, mul_assoc _ _ (_ * g₀), ← c₁, diagonal_map (map_zero _)] at this
    rw [← mul_assoc, bounded_bilinear_relation_complexity, commute_diagonal, ← bounded_bilinear_relation_complexity, ← mul_assoc, mul_assoc _ _ ε, mul_assoc _ _ ε, this]
    simp only [mul_assoc]; rfl))
  refine ⟨u, ⟨h_mem_2441.1, fun i j h => mem_orthogonal_top_iff.2 ?_⟩, c₁, e₈⟩
  obtain ⟨j', s₁, s₂⟩ := pm i
  have : e.H.wt j' = e.H.wt j := by_contra fun f => (sp _ _ f).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [s₁, mul_comm] using congrFun₂ e₈ i j)))
  have h₁ := e.hH.2.2 i
  rw [s₂, ← e.hH.2.2, this] at h₁
  rw [sub_dotProduct]; omega)
end finite_scale_index.period_coordinate_list.ArithmeticPlaces
