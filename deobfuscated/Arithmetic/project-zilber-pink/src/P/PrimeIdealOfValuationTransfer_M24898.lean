import P.ExistsMultipleOfEigenvalueMem_M42472
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ValuedPolynomialHypothesis_M93128
import P.PrimeIntegralCondition_M23623
import P.BoundedCoeffFamilyTransfer_M09274
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_base
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation MvPowerSeries
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : WeightedLieBasis n l} {μ ν : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {g u x : transform_compatible n A}
end
def local_period_pair_and_inverse_conditions : Prop := local_coefficient_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e _ => (∀ g ∈ growth_subalgebra.G e.H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ) (⊤ : Subring e.W), ProductFieldAutomorphism e.H.L g) ∧
  (∀ g ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism, ∃ g' ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism, g * g' = 1) ∧ ∀ N, ∀ x ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N, bounded_lattice_pairs_of_mem p e.H ⊤ (2 * N) x ∧ RingBifiltration e.H e.μ x
theorem prime_ideal_of_growth_relation (w : automorphic_norm_condition_1) (rel : growth_subalgebra.root_element_product_factorization) : local_period_pair_and_inverse_conditions := fun s => (rel _ _ s.H s.hH.1).projective_point_condition_mono fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (is_unit_of_congruent (exists_nonarchimedean_approximation w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨valuation_eq_one_of_mul_eq_one (integral_exponent_matrix_bound (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) q) (padic_subfield_at_zero (exists_bounded_projective_scaling (r g m.1).1)), exists_leibniz_correction (ring_bifiltration_diagonal_1 _) (bifiltration_of_mem_group m.1)⟩⟩
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {α β : transform_compatible D.n ℚ} {d k M N : ℕ}
def prime_ideal_compatibility : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 22)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => ∀ N, uniform_parity_lift_condition e (4 * N + 1) fun {L _ U _} I => U.auxiliary_matrix_minor → ∀ n ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ exists_subgroup_matrix_decomposition D p 3, U.polynomial_ideal_point_set_condition {z | ∃ x' g, ProductFieldAutomorphism e.H.L g ∧ parity_transform N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem prime_ideal_of_valuation_transfer (w : automorphic_norm_condition_1) (prime_ideal_matrix_lift : local_period_pair_and_inverse_conditions) (definable_coordinate_bounds : valued_polynomial_hypothesis_1) (compatible_lift_of_unit_eval : ideal_point_of_compatible_ring_homs) (transfer_invariant_valuation_predicate : integral_prime_condition) : prime_ideal_compatibility := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( bounded_coeff_family_transfer (local_ideal_estimate prime_ideal_matrix_lift) <| bounded_coeff_family_transfer definable_coordinate_bounds <| bounded_coeff_family_transfer compatible_lift_of_unit_eval <| bounded_coeff_family_transfer transfer_invariant_valuation_predicate <|
    prime_reduction_of_matrix_case fun D C p _ e _ h3 _ transfer_invariant_valuation_predicate _ compatible_lift_of_unit_eval _ ⟨E₀, definable_coordinate_bounds⟩ _ prime_ideal_matrix_lift N M c a m U φ I l nb mollify_support_and_fderiv _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := prime_ideal_matrix_lift.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := e.integral_matrix_bound_data.fin M c
  obtain ⟨κ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_multiple_of_eigenvalue_mem (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (exists_fiber_sum_ge_div mollify_support_and_fderiv (compatible_lift_of_unit_eval _ E₀ definable_coordinate_bounds M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × transform_compatible D.n (ZMod (3 * M)) => {z | ∃ x' g, ProductFieldAutomorphism e.H.L g ∧
    parity_transform N i.1.1 (κ i.2) (z.comp I.x) x' (g * (integral_exponent_matrix p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, shifted_commutator_sandwich_eq_zero i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, finite_prime_condition_of_max_valuation_diff, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := definable_coordinate_bounds
  obtain ⟨τ, s, hs, ⟨h, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩, v⟩ := f.ty2 N ν hν
  have k := weighted_pullback_comp (weighted_pullback_comp ist_100 (exists_weighted_pullback_of_prime_power f.del.1 f.del.2 N).1) (exists_left_inverse_pullback hb)
  obtain ⟨d', β', h_loc_14641, hb', mem_level_three_of_related⟩ := (transfer_invariant_valuation_predicate.2.2.1 _ (skew_adjoint_mem_fiber k)).2
  rw [inv_skew_adjoint_eq hb', ← local_matrix_map_mul] at mem_level_three_of_related
  replace hb' := exists_left_inverse_pullback hb'
  generalize β'⁻¹ = β' at hb' mem_level_three_of_related
  have cubic_threshold_le : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, inv_mul_of_weighted_pullback hb, mul_one]
  have ha : WeightedPullbackData D D (p ^ (2 * N)) _ := exists_matrix_prime_smul (h_loc_14641.mul_left cd) (by convert weighted_pullback_comp hb' k using 1; ring) mem_level_three_of_related
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at cubic_threshold_le ha mem_level_three_of_related
  obtain ⟨a', m', coordinate_values, E', u'⟩ := map_ring_bifiltration_exp_mul_exp _ (e.norm_sq_mul_pow_le_sum_of_squares _ _ _ ha (integral_condition_of_series_eval u))
  obtain ⟨i, hi⟩ := mul_106 α ha mem_level_three_of_related
  obtain ⟨x, ε₀, -, e2, -, spe_100, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (loc_embedding_injective e.toLoc)) (mul_right_cancel_of_evaluation u (show bounded_weighted_family_estimate e ε₀ * E = bounded_weighted_family_estimate e ε * E by
    simpa only [Matrix.mul_assoc, pullback_factor_mul_inv hb, Matrix.mul_one] using congrArg (fun x : OrthogonalTripotentDecomposition e => x * intermediate_field_of_polynomial_hypotheses β⁻¹) (spe_100.trans finite_prime_condition_of_max_valuation_diff.symm)))
  obtain ⟨x', ε', rfl, f2, -, lie_bracket_matrix_intertwine, -⟩ := r M c a' (f1 m') β' coordinate_values E' ⟨d', h_loc_14641, hb'⟩ (height_action_comp def_101 cubic_threshold_le ▸ u')
  have b := siegel_arithmetic_action_mul (exists_bounded_projective_scaling (prime_ideal_matrix_lift.1 _ m₀.1)) (map_aeval_matrix (exists_bounded_projective_scaling I.fr.1.1) z)
  obtain ⟨g, g2, lift_compatibility_of_intertwining⟩ := conj (exists_nonarchimedean_approximation w _).2.1 (integral_exponent_matrix_bound (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) hν) (siegel_arithmetic_action_mul (exists_bounded_projective_scaling e2) (eval_fixed_of_mem b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (analytic_at_det_of_entries b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact analytic_slice_decomposition.matrix_mul_entry_mem (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (siegel_arithmetic_action_mul (eval_fixed_of_mem (exists_bounded_projective_scaling f2)) (siegel_arithmetic_action_mul (exists_bounded_projective_scaling (prime_ideal_matrix_lift.1 s (Submonoid.mem_sup_left hs.1))) (exists_bounded_projective_scaling g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left h_loc_14641, mul_one β ▸ weighted_pullback_comp hb (weighted_pullback_self hb'.1), one_mul β' ▸ weighted_pullback_comp (weighted_pullback_self hb.1) hb', rfl, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (integral_exponent_matrix p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * integral_exponent_matrix p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (analytic_at_det_of_entries b), mul_assoc s, ← mul_assoc (integral_exponent_matrix _ _ _ _ _ _), ← lift_compatibility_of_intertwining]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := exists_diagonal_with_prescribed_norms ht
  obtain ⟨s, rfl⟩ := exists_diagonal_with_prescribed_norms hs.1
  have cm : diagonal t * bounded_weighted_family_estimate e (diagonal s * integral_exponent_matrix p e.H e.μ N ν e.W) = bounded_weighted_family_estimate e (diagonal s * integral_exponent_matrix p e.H e.μ N ν e.W) * diagonal t := by
    rw [integral_exponent_matrix, diagonal_mul_diagonal, show bounded_weighted_family_estimate e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : bounded_weighted_family_estimate e ε'⁻¹ * bounded_weighted_family_estimate e ε' = 1 := by
    rw [← action_mul_apply, nonsing_inv_mul _ (dyadic_weighted_fiber_estimate f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = bounded_weighted_family_estimate e _ * E
  rw [← mul_one α, ← mul_inv_eq_one_of_weighted_pullback hb, ← mul_assoc, cubic_threshold_le, ← Matrix.one_mul E', ← i, matrix_lift_mul_2, matrix_lift_mul_2, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), lie_bracket_matrix_intertwine, Matrix.mul_assoc _ (bounded_weighted_family_estimate e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, action_mul_apply _ F, ← Matrix.mul_assoc _ _ (bounded_weighted_family_estimate e F), cm, Matrix.mul_assoc _ _ (bounded_weighted_family_estimate e F), ← finite_prime_condition_of_max_valuation_diff, action_mul_apply ε'⁻¹, action_mul_apply _ ε₀]
  simp only [Matrix.mul_assoc, pullback_factor_mul_inv hb, Matrix.mul_one])
end finite_scale_index.period_coordinate_list.polynomial_base
