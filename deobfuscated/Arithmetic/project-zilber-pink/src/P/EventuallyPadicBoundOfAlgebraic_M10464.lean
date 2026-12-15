import P.BoundedCentralizerWitness_M81357
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.DeterminantEquationsOfSpecialLinear_M71022
import P.EtaleSolutionOfMulEqOne_M45303
import P.ExistsPadicPreimageOfFixed_M64522
import P.ExistsIntertwiningMatrix_M89441
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix IsHypersurfacePresentation K Polynomial IsLocalRing
open L (SurjectiveParabolicLieEndomorphism)
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le WeightedLieBasis)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open E (complex_linear_map_of_rational)
variable {p n l : ℕ} [Fact p.Prime]
theorem eventually_padic_bound_of_algebraic {a : ℂ} (h : IsAlgebraic ℚ a) : PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds a) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V :=
  PolynomialMethods.ArithmeticPolynomial_4.exi_101 9 (exists_padic_preimage_of_fixed h) fun R => PolynomialMethods.ArithmeticPolynomial_4.Pol_101.number_field_integrality_criterion R a
variable {H : WeightedLieBasis n l}
variable {D : IsHypersurfacePresentation}
theorem prime_matrix_of_polynomial_bounds (rel : growth_subalgebra.root_element_product_factorization) (aut : growth_subalgebra.valuative_ideal_condition) (exists_adjoint_orbit_coordinates : growth_subalgebra.integral_membership_and_utk_decomposition) (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (exists_generators_and_derivations : exists_compatible_level_operators) : uniform_good_reduction_at_prime := fun D C g s => by
  have not_countable_image_ball := (exists_generators_and_derivations D _ s g.exi_138).1
  obtain ⟨σ, u₀, al, e₀, coeff_add_2⟩ := g.exists_generators_and_derivations
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, exists_adjoint_orbit_coordinates⟩ := exists_adjoint_orbit_coordinates _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, h_loc_18757⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : transform_compatible D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  have bQ := PolynomialMethods.ArithmeticPolynomial_4.etale_solution_of_mul_eq_one i₀
  choose c h_loc_15278 hc using fun x : Fin D.n × Fin D.n => (eventually_padic_bound_of_algebraic (al x.1 x.2)).ex
  choose c' h_loc_15278 hc' using fun x : Fin D.n × Fin D.n => (eventually_padic_bound_of_algebraic (h_loc_18757 x.1 x.2)).ex
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := exists_padic_embedding e.toLoc
  have projective_realization_bound : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.toLocalSubgroupData.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P scaled_corrections_mem_valuation_subring BinaryPolynomial_1 using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q has_maximal_galois_displacement weighted_value_condition using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ projective_realization_bound i j)
  obtain ⟨P, scaled_corrections_mem_valuation_subring⟩ : ∃ P, ι.mapMatrix P = e.toLocalSubgroupData.P₀ := ⟨P, Matrix.ext scaled_corrections_mem_valuation_subring⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext has_maximal_galois_displacement⟩
  rw [← scaled_corrections_mem_valuation_subring] at e₀ coeff_add_2 i₀ BinaryPolynomial_1
  have weighted_polynomial_degree : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := weighted_polynomial_degree (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.toLocalSubgroupData.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => weighted_polynomial_degree (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), map_matrix_ad, map_matrix_ad, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have complexify_matrix_1 : ∀ β, ι.mapMatrix (φ β) = intermediate_field_of_polynomial_hypotheses β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → growth_subalgebra.AffineRelationSystem c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.valuation_le_pow_of_mem_pow _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (prod_vars_is_homogeneous.coprime_iff_not_dvd.2 (mt prod_vars_is_homogeneous.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have h_loc_15063 : ∀ c, c < p → growth_subalgebra.AffineRelationSystem c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (h_loc_15063 c₁ (by omega))
  obtain ⟨-, add_le_mul_add_div, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ((aut _ (h_loc_15063 c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (mul_inv_eq_one_of_weighted_pullback h)).map φ)).mul (.of_mul_eq_one _ i₁), parabolic_automorphism_conjugate i₁ e₁ (map_ad_intertwining _ h.2.1.1)⟩).exists
  obtain ⟨k', ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := (r2 k (r1 ▸ shifted_commutator_sandwich_eq_zero)).2.2
  obtain ⟨u, u1, t, t1, k₀, connected_invariant_open_comparison, rfl⟩ := (exists_adjoint_orbit_coordinates ⊤ _ _ (ok c₃ (by omega)) k' ad_mul_vec_eq_inclusion_mul_ad_mul_projection).2
  obtain ⟨k₁, card_orthogonal_set_le, differential_generating_system_seven⟩ := (add_le_mul_add_div k₀ connected_invariant_open_comparison).2.2
  obtain ⟨b, evr_100, blm_100⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← blm_100, mul_smul, mul_106, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← differential_generating_system_seven, ← mul_assoc (u * t),
      ← mul_assoc k, scaled_product_le_scaled_sq, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem evr_100 (intCast_mem _ _)) (add_le_mul_add_div k₁ card_orthogonal_set_le).2.1
  obtain ⟨v, v1, v2⟩ := exists_intertwiner_of_ad_equivariant i₁ e₁ (standard_subgroup_le σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := exists_diagonal_with_prescribed_norms t1
  obtain ⟨β, h_le_6287, w, dg, h_le_977⟩ := projective_span_of_matrix_algebra e σ i₀ e₀ coeff_add_2 ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero
  have h_lt_532 : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := diagonal_mem_matrix fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.toLocalSubgroupData.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (h_le_977 i) ((e.valuation_le_pow_of_mem_pow _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have finite_place_chordal_distance_properties : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := BinaryPolynomial_1
  have galois_extension_condition_3 : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := weighted_value_condition
  have m₃ := mul_mem (mul_mem (mul_mem finite_place_chordal_distance_properties m₁) m₂) galois_extension_condition_3
  rw [map_mul, map_mul, map_mul, map_mul, hypersurface_bound_of_jacobian (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [complexify_matrix_1, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (h_lt_532 i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, deformed_anticommutator, x1⟩ := exists_bounded_centralizer_factors analytic_polynomial_of_matrix_bounds not_countable_image_ball h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.valuation_le_pow_of_mem_pow _).1 (m₃ i j))
  obtain ⟨⟨j, mixed_anticommutator_eq_scaled_delta⟩, y2⟩ := mul_mem deformed_anticommutator h_le_6287
  obtain ⟨d', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_coprime_denominator (p := p) (weighted_pullback_comp h mixed_anticommutator_eq_scaled_delta) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, exists_left_inverse_pullback mixed_anticommutator_eq_scaled_delta, eqv_of_affine_relation three_pos (by rw [← inv_skew_adjoint_eq mixed_anticommutator_eq_scaled_delta, endpoint_order_one]; exact (inv_mem_matrix_set h3 y2).2.1),
    by rw [mul_assoc, mul_inv_eq_one_of_weighted_pullback mixed_anticommutator_eq_scaled_delta, mul_one]⟩
end finite_scale_index.RankedValueSpace.B
