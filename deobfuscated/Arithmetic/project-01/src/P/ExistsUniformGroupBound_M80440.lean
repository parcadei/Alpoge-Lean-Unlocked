import P.ExistsPowBound_M37232
import P.GermDerivationRealSpanCondition_M89277
import P.ActionAndInverseUniformBounds_M34976
import P.LieSubspaceCompatibilityBound_M35680
import P.NatFunctionGrowthCondition_M72037
import P.ContinuousMatrixIntertwining_M10055
import P.FgAdjoinAndIsTranscendenceBasis_M22105
import P.PolynomialDifferentiationPropertyHolds_M34702
import P.ContinuousDomainScale_M11058
import P.TwoPowLeExp_M32906
import P.OneMatrixAction_M00471
import P.ExistsIterateStablePrimeSubset_M57231
set_option autoImplicit false
noncomputable section
section
namespace SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open SiegelGeometry.weighted_degree_sequence_condition.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def continuous_polynomial_family_condition_1 : Prop := ∃ r₀ r₁ : ℂ, |‖r₀‖| ≤ 65536 ∧ |‖r₁‖| ≤ 65536 ∧ ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A),
  b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 → b * (a - b) - (a - b) * b = (2 * I) • (a - b) →
    algebra_transform a = algebra_transform a * (r₀ • 1 + r₁ • b) * algebra_transform b
open Polynomial in
theorem continuous_polynomial_family_condition_holds : continuous_polynomial_family_condition_1 := by
  refine ⟨-7 * I / 192, -1 / 128, by norm_num [abs_le], by norm_num [abs_le], fun A _ _ a b hq hn => ?_⟩
  have hI : I ^ 2 = -1 := I_sq
  have ev : ∀ (x : A) (p q : ℂ[X]), (∀ z : ℂ, p.eval z = q.eval z) → aeval x p = aeval x q :=
    fun x p q h => by rw [Polynomial.funext h]
  have e1 := ev a (X * (X - C (2 * I)) * (X - C (4 * I))) ((X - C (4 * I)) * ((X - C (2 * I)) * X))
    fun z => by simp only [eval_mul]; ring
  have e2 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X - C (4 * I)) * ((X - C (2 * I)) * (X * ((X + C (2 * I)) * (X + C (4 * I)))))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have spe_100 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640) * (X - C (6 * I)) + C (3840 * I)) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have finite_prime_condition_of_max_valuation_diff := ev b 1 ((C (-7 * I / 192) + C (-1 / 128) * X) * (X * (X - C (2 * I)) * (X - C (4 * I))) +
      (X + C (2 * I)) * (X + C (4 * I)) * (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one]
      generalize I = j at hI
      grind
  generalize (X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640 : ℂ[X]) = s at spe_100
  generalize (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8) : ℂ[X]) = r at finite_prime_condition_of_max_valuation_diff
  generalize ((X + C (2 * I)) * (X + C (4 * I)) : ℂ[X]) = p at e2 finite_prime_condition_of_max_valuation_diff
  simp only [aeval_mul, aeval_add, aeval_sub, aeval_X_pow, aeval_X, aeval_C, aeval_one, map_ofNat,
    Algebra.algebraMap_eq_smul_one, smul_one_mul] at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff
  rw [hq] at e2 spe_100
  have hc : ∀ w : A, (b - (6 * I) • 1) * w = 0 → w = 0 := fun w hw => by
    have h1 := congrArg (· * w) spe_100
    simp only [zero_mul, add_mul, mul_assoc, hw, mul_zero, zero_add, smul_one_mul] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
  generalize aeval b p = u at e2 finite_prime_condition_of_max_valuation_diff
  have hs : ∀ (t t' : ℂ) (w : A), t' = t + 2 * I → (b - t' • 1) * ((a - b) * w) = (a - b) * ((b - t • 1) * w) := by
    intro t t' w ht
    rw [← mul_assoc, ← mul_assoc, ht]
    congr 1
    generalize a - b = n at hn
    rw [sub_mul, mul_sub, smul_one_mul, mul_smul_comm, mul_one, add_smul, ← hn]
    abel
  have sp : ∀ (t : ℂ) (w : A), (a - t • 1) * w = (b - t • 1) * w + (a - b) * w := fun t w => by
    rw [← add_mul]; congr 1; abel
  have z0 : ∀ x : A, x = x - (0 : ℂ) • 1 := fun x => by rw [zero_smul, sub_zero]
  have h1 : (b - (4 * I) • 1) * ((b - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [z0 a, sp, mul_add, mul_add, mul_add, hs 0 _ _ (by ring), hs (2 * I) _ _ (by ring),
      hs (4 * I) _ _ (by ring), ← z0 b, ← e2, mul_zero, mul_zero, add_zero])
  have h2 : (b - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, mul_add, hs (2 * I) _ _ (by ring), hs (4 * I) _ _ (by ring), h1, mul_zero, mul_zero,
      add_zero])
  have h3 : (a - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, hs (4 * I) _ _ (by ring), h2, mul_zero, mul_zero, add_zero])
  have h4 : algebra_transform a * u = 0 := by rw [algebra_transform, e1, mul_assoc, mul_assoc, h3]
  have h5 := congrArg (fun z => algebra_transform a * z) finite_prime_condition_of_max_valuation_diff
  beta_reduce at h5
  rw [mul_one, mul_add, ← mul_assoc (algebra_transform a) u, h4, zero_mul, add_zero, ← mul_assoc] at h5
  exact h5
end SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open SiegelGeometry.weighted_degree_sequence_condition.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem transport_norm_bound : coefficientNorm_1 → action_and_inverse_uniform_bounds → polynomial_family_property_1 → continuous_polynomial_family_condition_1 → differential_polynomial_condition := by
  intro l1 valuation_aeval_eq_one_map _ ⟨r₀, r₁, b₁, b₂, ops⟩ g R₀ hR hg₀
  obtain ⟨C, b₀, hC, hE⟩ := valuation_aeval_eq_one_map g R₀ hR hg₀
  set m : ℝ := (Fintype.card (power_series_order_ideal g × power_series_order_ideal g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := PolynomialMatrix_4.exists_pow_bound ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hg₀)
    have evr_100 := fun j => PolynomialMatrix_4.abs_le_iterate.measure_singleton_eq_zero (j := j) (zero_le_one.trans hC) (PolynomialMatrix_4.le_exp_bound_of_le (k := 1) b₀)
    have blm_100 := fun j => PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast (j := j) (R := PolynomialMatrix_4.E 1 R₀) (b₁)
    have def_100 := fun j => PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast (j := j) (R := PolynomialMatrix_4.E 1 R₀) (b₂)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hR ?_)
    rw [e₁, hm]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun y => ⟨fun w => algebra_transform (DomainScaleBound (CommutingMultiplicative (sym w)) (CommutingMultiplicative (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : HasBoundedRelationComplexity fun _ : invariant_forms_submodule g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.con_101 (4 * I)).con_101 (2 * I)
    exact fun p q => (differentiable_sym_transform.mul h1 p q).sub (h1.mul differentiable_sym_transform p q)
  change (DomainScaleBound (complex_of_rooted_direction_system (sym w)) (complex_of_rooted_direction_system (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → has_normalized_inverse_data B (complex_of_rooted_direction_system (sym w)) →
    _ ∧ (_ → has_normalized_inverse_data _ ((DomainScaleBound (complex_of_rooted_direction_system (sym w)) (complex_of_rooted_direction_system (sym w)) ^ 2) y))
  have hτ : sym w ∈ exi_130 g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (complex_of_rooted_direction_system τ) * toC (complex_of_rooted_direction_system τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := domain_operator_commutator (CommutingMultiplicative τ) (toC (complex_of_rooted_direction_system τ))
  rw [complex_structure_projection_formula l1 hτ, domain_operator_smul, domain_scale_sub_add] at hb
  have hr := domain_operator_complexification (complex_of_rooted_direction_system τ)
  have def_101 : ∀ B, has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → fin_orthonormal_basis (4 * m * B) (DomainScaleBound (toC (complex_of_rooted_direction_system τ)) (toC (complex_of_rooted_direction_system τ))) := fun B h => operator_bound_of_normalized_inverse (normalized_inverse_data_of_real_iff.2 h)
  have bracket_quadratic_form_le := domain_scale_annihilating_identity _ hsq
  have definable_formula_exists_arrays := domain_scale_annihilating_identity _ (complex_structure_sq_eq_neg_one_1 τ)
  have ist_100 : ∀ B, has_normalized_inverse_data B (CommutingMultiplicative τ) → fin_orthonormal_basis (4 * m * B) (DomainScaleBound (CommutingMultiplicative τ) (CommutingMultiplicative τ)) := fun B h => operator_bound_of_normalized_inverse h
  generalize DomainScaleBound (toC (complex_of_rooted_direction_system τ)) (toC (complex_of_rooted_direction_system τ)) = D at *
  generalize DomainScaleBound (CommutingMultiplicative τ) (CommutingMultiplicative τ) = E at *
  generalize DomainScaleBound (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ) = D₀ at *
  have shifted_commutator_sandwich_eq_zero := ops _ E D bracket_quadratic_form_le (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have mul_106 := ops _ D E definable_formula_exists_arrays (by rw [← hb]; noncomm_ring)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : algebra_transform D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [algebra_transform, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB blo_104 => ?_⟩
  · have z : (0 : HomogeneousDerivationPolynomial g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [shifted_commutator_sandwich_eq_zero, Module.End.mul_apply, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have submodule_independence : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have h_loc_4980 := (hE τ hτ).2.1 B (by linarith) blo_104
  have h_loc_10177 : has_normalized_inverse_data (2 * (C * B ^ 2)) (CommutingMultiplicative τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : WittCoordinateLift g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (bounded_one i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [h_loc_4980 i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have h_loc_19584 : fin_orthonormal_basis K E := ist_100 _ h_loc_10177
  have h_loc_16357 : fin_orthonormal_basis K D := def_101 _ (normalized_inverse_mono blo_104 (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have h_loc_1336 : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((orthonormal_basis_transfer h_loc_19584).mono (le_trans ?_ hK1)) μ _ (normalized_inverse_data_of_real_iff.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right h_loc_1336 (by nlinarith)
  · have matrix_criterion_of_valuation_reduction := ((orthonormal_basis_transfer h_loc_16357).mul ((operator_bound_one.smul r₀).add (h_loc_19584.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) h_loc_1336) hK1)
    have h1 := matrix_criterion_of_valuation_reduction μ _ hF p q
    rw [← Module.End.mul_apply, ← mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]
end SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
end

section
set_option linter.deprecated false
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition.G
theorem exists_linear_le_two_pow_1 (A B : ℕ) : ∃ m, m = 2 * (2 * A + B) ∧ A * m + B ≤ 2 ^ m := by
  refine ⟨2 * (2 * A + B), rfl, ?_⟩
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]
theorem finite_exp_bound_of_differential_estimates : lie_trace_nondegeneracy → small_range_lie_subspace_laws → symmetric_comparison_on_ball → analytic_differential_hypothesis_2 → polynomial_determinant_condition_1 → differential_polynomial_hypothesis_2 := by
  intro count_le_succ_height_mul_pi polynomial_matrix_data_5 polynomial_differentiation valuation_aeval_eq_one_map polynomial_specialization_condition_holds_10 g c₀ R₀ hR hg₀ h_arg_7392
  obtain ⟨C0, -, hE⟩ := valuation_aeval_eq_one_map g
  obtain ⟨C, b₀, hC, hT⟩ := polynomial_specialization_condition_holds_10 g R₀ hR hg₀
  obtain ⟨c1, e₁, h1⟩ := PolynomialMatrix_4.exists_pow_bound (16 * C) 4
  set n := Fintype.card (power_series_order_ideal g × power_series_order_ideal g) * Fintype.card (power_series_order_ideal g × power_series_order_ideal g) with hn
  obtain ⟨m, e₀, hm⟩ := exists_linear_le_two_pow_1 (c₀ * n) ((c1 + c₀ + 1) * n + 7)
  obtain ⟨p, hp⟩ : ∃ p, p = c1 + (m + 1) * c₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * n + 1 := ⟨_, rfl⟩
  have h_loc_21879 : (D + 6 : ℝ) ≤ 2 ^ m := by
    have : D + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hD, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c2, e₂, h2⟩ := PolynomialMatrix_4.exists_pow_bound p 1
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, e₃, h3⟩ := PolynomialMatrix_4.exists_pow_bound ((D + 6) ^ c₀) c₀
  refine ⟨c2 + curve_point_vanishing_of_fiber_hypotheses, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 hg₀)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 h_arg_7392)
    have blm_100 := fun j => PolynomialMatrix_4.abs_le_iterate.measure_singleton_eq_zero (j := j) (zero_le_one.trans hC) (PolynomialMatrix_4.le_exp_bound_of_le (k := 2) b₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 2) hR ?_)
    rw [e₂, e₃, hD, hp, e₀, e₁, hn]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y Z hG hτ h_loc_1991 => ?_⟩
  clear e₀ e₁ e₂ e₃
  obtain ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := hG.base
  have hY := hG.two
  have hR := evr_100.1
  have map_zeta_ratio : 1 ≤ Z := by linarith
  set E := Real.exp Z with hle_121
  have h_loc_11651 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have number_field_polynomial_4 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 h_loc_1991
  have h_le_6454 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with blo_104
  have bracket_quadratic_form_le : 18 * E ≤ q := Nat.le_ceil _
  have complex_sequence_estimate : E ^ D ≤ J := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have complex_block_matrix : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_ne_zero_368 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 complex_block_matrix
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have definable_formula_exists_arrays : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have mutual_dependence_and_separation_1 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ number_field_polynomial_4
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_ne_zero_368, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul definable_formula_exists_arrays mutual_dependence_and_separation_1 (Nat.cast_nonneg _) (by positivity)
  have ht : ∀ j < J, (j : ℝ) / (q * J : ℕ) ≤ a.R / 18 := fun j hj => by
    have h4 : 1 ≤ a.R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul def_100 hYE (by linarith) hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_ne_zero_368, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / (q * J : ℕ) - a.c‖ = (j : ℝ) / (q * J : ℕ) := fun j => by
    rw [blm_100, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j : ℕ, ∃ v : HomogeneousDerivationPolynomial g ℤ, j < J → has_normalized_inverse_data (E ^ p) v ∧ ∃ τ ∈ 𝒯, τ false = sym (a.β (j / (q * J : ℕ))) ∧
      ∃ 𝔥 N, root_coordinate_condition 𝔥 (τ false) ∧ HomogeneousMetricData 𝔥 N v ∧ (N : ℝ) ≤ Z ^ (c2 + curve_point_vanishing_of_fiber_hypotheses) := fun j => by
    by_cases hj : j < J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / (q * J : ℕ) := by positivity
    obtain ⟨τ, hτ1, hτ2, 𝔥, N, a1, a2, a3⟩ := hG.pairing_bound_of_geometric_decay j (q * J) (mul_pos q0 complex_block_matrix)
      (hj.le.trans (Nat.le_mul_of_pos_left J q0)) (by linarith)
    have hN := ((polynomial_matrix_data_5 g _).2.1 𝔥 a1.1).1
    obtain ⟨v, wed_100⟩ := ((count_le_succ_height_mul_pi g 𝔥 _ hN).2.2.2.1 N).1 a2
    have le_one_sub_inv_mul : (N : ℝ) ≤ ((D + 6) * Z) ^ c₀ := a3.trans (pow_le_pow_left₀
      (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _)
    have e1 := polynomial_differentiation g a evr_100 (j / (q * J : ℕ)) (by rw [mem_ball, dist_eq_norm, hnm]; linarith)
    rw [hnm, ← hτ2, blm_100, ← auxiliary_height_bound] at e1
    have e2 := ((hE _ (hG.pro_100.mem _ par_102 false)).2.2.2 _ a1.1.1).2
    have spe_100 := (e2 2 one_le_two ((e2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]
      linarith))).2.2.2.2.1 _ hτ
    refine ⟨v, fun _ => ⟨normalized_inverse_mono ((hT 𝔥 _ N v hN wed_100).2.2.1 _ (by linarith) spe_100) ?_, τ, hτ1, hτ2, 𝔥, N, a1, wed_100, ?_⟩⟩
    · have iterate_two_pow_le_ack : (N : ℝ) ≤ (E ^ (m + 1)) ^ c₀ := le_one_sub_inv_mul.trans (pow_le_pow_left₀ (by positivity) (by
        rw [pow_succ]
        exact mul_le_mul (h_loc_21879.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith)
          (by positivity)) _)
      calc C * N * (2 * Real.exp Y) ^ 4 ≤ C * N * (2 * E) ^ 4 := by gcongr
        _ = 16 * C * E ^ 4 * N := by ring
        _ ≤ E ^ c1 * (E ^ (m + 1)) ^ c₀ := mul_le_mul (h1 E (by linarith)) iterate_two_pow_le_ack (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [hp, pow_add E c1, pow_mul]
    · rw [mul_pow] at le_one_sub_inv_mul
      exact (le_one_sub_inv_mul.trans (h3 Z (by linarith))).trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  choose v wed_100 using key
  obtain ⟨w, P, p1, p2⟩ : ∃ (w : HomogeneousDerivationPolynomial g ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    exists_bounded_matrix_witness J v (E ^ p) E (one_le_pow₀ number_field_polynomial_4) (by linarith) (fun j hj => (wed_100 j hj).1) (by
    refine le_trans ?_ complex_sequence_estimate
    rw [hD, pow_succ, pow_mul E, pow_succ' E p, ← hn]
    gcongr
    linarith)
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (show (0 : ℝ) < P.card by linarith))
  refine ⟨w, P.map ⟨fun j : ℕ => (j : ℂ) / (q * J : ℕ), fun i j h => ?_⟩, by rwa [Finset.card_map], ?_, fun t h => ?_⟩
  · exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 (mul_pos q0 complex_block_matrix).ne')).1 h
  · refine normalized_inverse_mono ((p2 eventually_eq_of_equal_invariants hj0).2 ▸ (wed_100 eventually_eq_of_equal_invariants (p2 eventually_eq_of_equal_invariants hj0).1).1) ?_
    rw [hle_121, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    refine ⟨?_, (p2 j hj).2 ▸ (wed_100 j (p2 j hj).1).2⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hnm j).trans_le (ht j (p2 j hj).1)
end SiegelGeometry.weighted_degree_sequence_condition
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open SiegelGeometry.weighted_degree_sequence_condition.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Pointwise in
theorem determinant_equations_of_bounds : coefficientNorm_1 → nondegenerate_matrix_conditions → polynomial_model_condition → polynomial_family_property_1 → germ_derivation_real_span_condition → lattice_span_invariance_condition → differential_relation_condition := by
  intro l1 exists_square_decomposition_of_quartic gram _ frobenius_semilinear_generation conjugate_mem_real_lattice_span g R₀ hR hg₀
  obtain ⟨c₁, b₁, hs⟩ := frobenius_semilinear_generation g R₀ hR hg₀
  obtain ⟨c₂, b₂, hg⟩ := gram ((power_series_order_ideal g × power_series_order_ideal g) × (power_series_order_ideal g × power_series_order_ideal g)) (PolynomialMatrix_4.E 1 R₀) (hR.E 1) (PolynomialMatrix_4.valuation_comparison_of_relations hR (PolynomialMatrix_4.Le.le_card_order_ideal_quad (PolynomialMatrix_4.Le.measure_singleton_eq_zero hg₀)))
  rw [PolynomialMatrix_4.exp_iterate_add] at b₂
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (power_series_order_ideal g × power_series_order_ideal g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, e₁, h₃⟩ := PolynomialMatrix_4.exists_pow_bound (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 hg₀)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 2) b₁)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 2) b₂)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 2) hR ?_)
    rw [e₁, hm, he]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A B η v F hA hB h_loc_24376 wed_100 τ hτ blo_104 h0 hη hw
  obtain ⟨noe_100, n, w, hn, h_loc_18223, hli, commuting_matrix_polynomial_relation⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB wed_100 fun a ha => by
    have h := h_loc_24376 a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → HomogeneousDerivationPolynomial g ℤ := fun γ => germ_derivation_polynomial (ρ false γ) * v * germ_derivation_polynomial (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, germ_derivation_polynomial_one, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, germ_derivation_polynomial (ρ false γ) * z * germ_derivation_polynomial (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, germ_map_mul, mul_assoc]⟩
  have hW : real_span_of_lattice (Set.range y) = Submodule.span ℝ (Set.range fun i => etale_solution_span_pow (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := commuting_matrix_polynomial_relation γ (hA' γ)
      rwa [real_span_of_lattice, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (DomainScaleBound (complex_of_rooted_direction_system (τ false)) (complex_of_rooted_direction_system (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (real_span_of_lattice (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((conjugate_mem_real_lattice_span g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (DomainScaleBound (complex_of_rooted_direction_system (τ' false)) (complex_of_rooted_direction_system (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (real_span_of_lattice (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [domain_scale_sub_add, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have submodule_independence : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have h_le_1872 := coeff_bound_of_linear_independent ((hg _ submodule_independence).1 n) (fun i => y (w i)) (fun i => normalized_inverse_mono (noe_100 _ _ (h_loc_18223 i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at h_le_1872
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => spectral_projector_idempotent _ (domain_scale_annihilating_identity _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, has_normalized_inverse_data ε (conjugate_endomorphism (DomainScaleBound (complex_of_rooted_direction_system (τ' false)) (complex_of_rooted_direction_system (τ' false))) (etale_solution_span_pow (y (w i))))) →
      ∀ i, conjugate_endomorphism (DomainScaleBound (complex_of_rooted_direction_system (τ' false)) (complex_of_rooted_direction_system (τ' false))) (etale_solution_span_pow (y (w i))) = 0 := by
    intro τ' hτ'
    refine stable_span_projection_bound _ _ (hq τ' hτ').1 (fun i => ?_) K ε h_le_1872 ?_
    · rw [← hW, fourth_order_operator_formula]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have h_le_4907 := hz τ hτ fun i p q => by
    obtain ⟨L, coefficient_norm_4, hL2, period_coordinates_2⟩ := h_loc_18223 i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact coefficient_norm_4.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← period_coordinates_2, List.prod_inv_reverse]⟩
    rw [map_inv, (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ (F.mem τ hτ false)).2] at h1
    have hlt_103 : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, evr_100, blm_100⟩ := noe_100 _ _ (h_loc_18223 i)
    refine le_trans (inverse_action_estimate _ _ v hm hB blo_104 (normalized_inverse_mono evr_100 hBe) (normalized_inverse_mono blm_100 hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) hlt_103).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → WittCoordinateLift g => complex_of_rooted_direction_system (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have szp_100 := vanishing_of_preconnected_gap F.conn (fun τ' i => conjugate_endomorphism (DomainScaleBound (complex_of_rooted_direction_system (τ' false)) (complex_of_rooted_direction_system (τ' false))) (etale_solution_span_pow (y (w i))))
    (fun i => (continuous_domain_projector (etale_solution_span_pow (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ h_le_4907
  intro τ' hτ'
  have h2 : conjugate_endomorphism (DomainScaleBound (complex_of_rooted_direction_system (τ' false)) (complex_of_rooted_direction_system (τ' false))) (etale_solution_span_pow v) = 0 := by
    have h3 : etale_solution_span_pow v ∈ real_span_of_lattice (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (szp_100 τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]
end SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open SiegelGeometry.weighted_degree_sequence_condition.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem exists_power_bound_factorial (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ,
    c = ⌈(K * (1 + L) + 1) * (2 ^ (c₁ + 1 + 1) * (c₁ + 1 + 1).factorial) + 2 * M + 1⌉₊ + 1 ∧ ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have h_ne_zero_699 : 0 ≤ W := by positivity
  obtain ⟨c, e₁, hc⟩ := PolynomialMatrix_4.exists_pow_bound (W + 2 * M + 1) 1
  refine ⟨c, e₁, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have int_109 : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ int_109 (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ int_109 (Nat.succ_ne_zero _)
  have abv_100 : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (abv_100.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]
theorem scale_bound_of_trace_nondegeneracy : holds_for_admissible_forms.mutual_dependence_and_separation_1 → exponential_coordinate_list → small_range_lie_subspace_laws → action_and_inverse_uniform_bounds → analytic_matrix_condition_17 → finite_variable_elimination_condition → polynomial_derivative_condition_5 → differential_polynomial_condition → differential_polynomial_hypothesis_2 → differential_relation_condition → lie_subspace_compatibility_bound := by
  intro deriv_eq_sub_base_value exists_affine_fourth_power_repr polynomial_matrix_data_5 valuation_aeval_eq_one_map ch matrix_submodule_bound_combined prop exists_support_pairing polynomial_differentiation_property_holds mv_polynomial_differential_property g c₀ R₀ hR hg₀ h_arg_7392
  obtain ⟨C, b₀, hC, hE⟩ := valuation_aeval_eq_one_map g R₀ hR hg₀
  obtain ⟨C₃, -, hT⟩ := matrix_submodule_bound_combined g
  obtain ⟨cF, b₃, hF⟩ := exists_support_pairing g R₀ hR hg₀
  obtain ⟨c₁, b₁, h₁⟩ := polynomial_differentiation_property_holds g c₀ R₀ hR hg₀ h_arg_7392
  obtain ⟨c₂, b₂, h₂⟩ := mv_polynomial_differential_property g R₀ hR hg₀
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := exists_power_bound_factorial ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 3) b₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 3) b₂)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 3) b₃)
    have def_100 := fun j => PolynomialMatrix_4.abs_le_iterate.measure_singleton_eq_zero (j := j) (zero_le_one.trans hC) (PolynomialMatrix_4.le_exp_bound_of_le (k := 3) b₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 3) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨h_loc_1991, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, wed_100, szp_100⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb h_loc_1991
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, h_loc_487, 𝔥, N, h_mem_1809, hpr, hN⟩ := szp_100 t₁ ht₁
  have F := D.pro_100
  obtain ⟨h_loc_2816, hc0, -, h_loc_6163, h0⟩ := D.base
  rw [← hc0] at h0
  have h_loc_5334 := F.mem τ₀ h_loc_6163 false
  have hS := F.mem τ hτ false
  have exists_spanning_field_generators : ∀ (t : WittCoordinateLift g) (𝔩 : Lie g), root_coordinate_condition 𝔩 t → lie_subspace_compatible 𝔩 t := fun t 𝔩 h => ((polynomial_matrix_data_5 g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, h_mem_1809, ⟨hpr.1, fun X => ⟨cont_diff_at_complex_linear_apply v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have h_loc_23163 : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have h_loc_4741 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (two_pow_le_exp k').trans (Real.exp_le_exp.2 h_loc_23163)
  have h_loc_12961 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have h_diff : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have dedekind_valuation : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have submodule_independence : 2 ≤ B := dedekind_valuation.trans (self_le_exp U)
  have split_variable_equiv : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have evr_100 : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact self_le_exp C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have blm_100 : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact self_le_exp 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have def_100 : has_normalized_inverse_data B v := normalized_inverse_mono wed_100 (Real.exp_le_exp.2 (by nlinarith))
  have blo_104 : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ exi_130 g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → has_normalized_inverse_data B (complex_of_rooted_direction_system t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine normalized_inverse_mono ((((hE _ h_loc_5334).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ blm_100)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 h_loc_4741 (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, h_loc_13548⟩ := hF (etale_solution_span_pow v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen submodule_independence (fun γ hγ => by
      have h := (((hE _ h_loc_5334).2.2.2 _ (F.mem _ (F.trace_span_of_paired_scalars γ τ₀ h_loc_6163) false)).2 _ split_variable_equiv (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨normalized_inverse_mono h.1 evr_100, normalized_inverse_mono h.2 evr_100⟩) def_100 τ hτ
    (blo_104 0 (Nat.zero_le _) _ hS (by
      rw [h_loc_487]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ h_loc_2816 (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (exists_spanning_field_generators _ _ h_mem_1809) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a h_loc_2816).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : arithmeticAction_1 (ρ false γ).1 (τ false) ∈ exi_130 g := F.mem _ (F.trace_span_of_paired_scalars γ τ hτ) false
      have hw : sym (act_on_analytic_coordinates (ρ false γ) (a.β t₁)) = arithmeticAction_1 (ρ false γ).1 (τ false) := by
        rw [act_on_analytic_coordinates, ← h_loc_487, (deriv_eq_sub_base_value g).1 _ hS']
      have hw' : act_on_analytic_coordinates (ρ false γ) (a.β t₁) ∈ weight_submonoid g := by
        change sym _ ∈ exi_130 g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P h_loc_2816 (hΦ p q) hst
        (fun w hw he => ((h_loc_13548 w hw).2 B B submodule_independence (blo_104 k' le_rfl _ hw he)).1 (normalized_inverse_cast_iff.2 def_100) p q)
        (fun z hz => by
          obtain ⟨map_zeta_ratio_inv_action, t, ht, determinant_product_equations_of_fintype, 𝔩, N', unit_equation_ratio_height_le, four_tuple_coordinates, -⟩ := szp_100 z hz
          have h1 := (hT 𝔩 _ N' v (exists_spanning_field_generators _ _ unit_equation_ratio_height_le) four_tuple_coordinates).1
          have h2 := F.mem t ht false
          rw [determinant_product_equations_of_fintype] at h1 h2
          exact ⟨map_zeta_ratio_inv_action, by rw [(h_loc_13548 _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((h_loc_13548 _ hw').2 B _ submodule_independence (blo_104 k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, h_mem_1809.1.2.1,
    ((exists_affine_fourth_power_repr g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (exists_spanning_field_generators _ _ h_mem_1809) hpr).2.2.2.1 _ (key τ' hτ'))⟩
end SiegelGeometry.weighted_degree_sequence_condition.bounded_integral_relation_of_rational
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.G
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem exists_uniform_group_bound (frobenius_semilinear_generation : germ_derivation_real_span_condition) (gp : polynomial_model_bound) (g c₁ c₂ R₀ : ℕ) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg₀ : g ≤ R₀) (b₁ : c₁ ≤ PolynomialMatrix_4.E 4 R₀)
    (b₂ : c₂ ≤ PolynomialMatrix_4.E 4 R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 5 R₀ ∧ ∀ (G : Type) [Group G] (σ σ' : G →* GermExpressionBound g) (A : Set G)
    (y : HomogeneousDerivationPolynomial g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, congruent_at_prime 4 (σ γ).1 1) → (∀ γ, congruent_at_prime 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → has_normalized_inverse_data (Real.exp Y ^ c₁) y → HomogeneousMonomialCircuit σ A (Real.exp Y ^ c₁) → HomogeneousMonomialCircuit σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ ScaleDominates → ∀ v v' : HomogeneousDerivationPolynomial g ℤ, ((∀ γ, Isr_100 l (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹ * v - v' * (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹))) →
        l ∣ m) → IsFractionFieldImage K c fun γ => Isr_100 l (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹ * v - v' * (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹)) := by
  obtain ⟨c₃, b₃, frobenius_semilinear_generation⟩ := frobenius_semilinear_generation g R₀ hR hg₀
  obtain ⟨c₄, b₄, gp⟩ := gp g R₀ hR hg₀
  obtain ⟨c, e₁, hc⟩ := PolynomialMatrix_4.exists_pow_bound (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 4) b₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 4) b₂)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 4) b₃)
    have def_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 4) b₄)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 dot_product_singleton_words => ?_⟩
  obtain ⟨b, -⟩ := frobenius_semilinear_generation G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (congruent_twisted_action_condition σ σ' f f' y) (hB.trans (translated_subobject_le hB _))
    fun k γ hw => normalized_inverse_mono (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * ScaleDominates, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul dot_product_singleton_words power_growth_estimate_of_le_pow (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (polynomial_bound_by_sixth_power l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (fraction_field_image_mono_2 (fun _ k => k) (by omega))
theorem paired_representation_bounds_of_estimates (en : arithmetic_polynomial_condition_13) (adjoin_image_eq_top_of_base_change : lie_subspace_compatibility_bound) (g c₀ R₀ : ℕ) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg₀ : g ≤ R₀) (h_arg_7392 : c₀ ≤ R₀) :
    ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 5 R₀ ∧ ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 A a τ₀ (Y : ℝ),
    PairedRepresentationBounds c₀ ρ 𝒯 A a τ₀ Y → has_normalized_inverse_data (Real.exp Y) (complex_of_rooted_direction_system (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, root_coordinate_condition 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → projective_point_field_condition (s false) (Y ^ c) := by
  obtain ⟨c₁, b₁, en⟩ := en g R₀ hR hg₀
  obtain ⟨c₂, b₂, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change g c₀ R₀ hR hg₀ h_arg_7392
  refine ⟨(c₂ + 2) * c₁, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 4) b₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 4) b₂)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 4) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, h_arg_9587, N, h1, h2, h3, h4⟩ := adjoin_image_eq_top_of_base_change G ρ 𝒯 A a τ₀ Y D hb
  refine projective_point_field_condition_mono_1 ?_ (en G ρ 𝒯 𝔥 h_arg_9587 N D.pro_100 s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have abv_100 : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem exists_power_bound_quartic (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, c = ⌈C⌉₊ + 4 ∧ ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, e₁, hc⟩ := PolynomialMatrix_4.exists_pow_bound C 4
  refine ⟨c, e₁, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
theorem prime_exp_bound_of_arithmetic_condition : nondegenerate_matrix_conditions → small_range_lie_subspace_laws → action_and_inverse_uniform_bounds → polynomial_family_property_1 → germ_derivation_real_span_condition → finite_variable_elimination_condition → polynomial_model_bound → core_or_bounded_common_multiple → arithmetic_polynomial_condition_13 → lie_subspace_compatibility_bound → differential_polynomial_bound → differential_evaluation_condition := fun exists_square_decomposition_of_quartic polynomial_matrix_data_5 valuation_aeval_eq_one_map _ frobenius_semilinear_generation matrix_submodule_bound_combined gp r2 en adjoin_image_eq_top_of_base_change exists_frame_change_det_automorphy g c₀ R₀ hR hg₀ h_arg_7392 => by
  obtain ⟨C, b₀, hC, valuation_aeval_eq_one_map⟩ := valuation_aeval_eq_one_map g R₀ hR hg₀
  obtain ⟨_, -, matrix_submodule_bound_combined⟩ := matrix_submodule_bound_combined g
  obtain ⟨c₁, e₁, sz⟩ := exists_power_bound_quartic C hC
  obtain ⟨c₂, b₂, r2⟩ := r2 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := exists_uniform_group_bound frobenius_semilinear_generation gp g c₁ c₂ R₀ hR hg₀ (by
    have exi_122 := fun j => PolynomialMatrix_4.abs_le_iterate.measure_singleton_eq_zero (j := j) (zero_le_one.trans hC) (PolynomialMatrix_4.le_exp_bound_of_le (k := 1) b₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)) b₂
  obtain ⟨c₄, b₄, analytic_bound_of_arithmetic_data⟩ := paired_representation_bounds_of_estimates en adjoin_image_eq_top_of_base_change g c₀ R₀ hR hg₀ h_arg_7392
  refine ⟨2 * (c₃ + c₄), (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 5) b₃)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 5) b₄)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 5) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 h_loc_17035 => ?_⟩
  have D' := (exists_frame_change_det_automorphy g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (exists_frame_change_det_automorphy g).2 α _ ha.1.1
  obtain ⟨h_arg_9587, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (matrix_submodule_bound_combined 𝔥 _ N v ((polynomial_matrix_data_5 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α h_arg_9587 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := two_le_exp_of_two_le D'.two
  obtain ⟨map_zeta_ratio_inv_action, -, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := sz _ hE
  have m0 := D.pro_100.mem _ D.base.2.2.2.1 false
  have m1 := (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic α m0).1
  have hb' := normalized_inverse_mono hb le
  have norm_sq_mul_pow_le_sum_of_squares : ∀ γ : GermExpressionBound g, Eqv (Real.exp (Y + 1)) (arithmeticAction_1 α.1 (τ₀ false)) (arithmeticAction_1 γ.1 (arithmeticAction_1 α.1 (τ₀ false))) → _ := fun γ h =>
    (((valuation_aeval_eq_one_map _ m1).2.2.2 _ (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : HomogeneousMonomialCircuit (conjugate_germ_representation α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares _ (D'.eq x hx false)).1 unit_equation_ratio_height_le, normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares _ (D'.eq x hx false)).2 unit_equation_ratio_height_le⟩
  have e : ∀ γ, (conjugate_germ_representation α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, coe_mul_inv]; rfl
  have derivation_pairing : has_normalized_inverse_data (Real.exp (Y + 1) ^ c₁) (is_term_add ((conjugate_germ_representation α (ρ false) T).1 - 1)) := by
    refine normalized_inverse_mono (normalized_inverse_double (normalized_inverse_sub (norm_sq_mul_pow_le_sum_of_squares _ ?_).1 bounded_one)) four_tuple_coordinates
    have k := (((valuation_aeval_eq_one_map _ m0).2.2.2 _ (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ m0).1).2 _ (by linarith [two_le_exp_of_two_le hY]) hT).2.1 _ le
    have := (((valuation_aeval_eq_one_map _ m0).2.2.2 _ (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ m0, conjugate_representation_apply, inv_mul_cancel_right, matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ m0]
  refine (r2 G _ _ A _ T h_arg_9587 N _ D'.pro_100 D.gen (hE.trans map_zeta_ratio_inv_action) sh derivation_pairing (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((polynomial_matrix_data_5 g _).2.1 h_arg_9587 ha'.1).1 hp' (hN.trans (le.trans map_zeta_ratio_inv_action))).imp
    (fun h => g1 _ (projective_point_field_condition_mono_1 (up hY (by omega)) (analytic_bound_of_arithmetic_data G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ h_arg_9587 ha' h)))
    fun ⟨m, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ => ?_
  · simpa [conjugate_representation_apply] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * inv_val_mul_val_1 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : GermExpressionBound g, integral_matrix_over_ring ℤ γ = γ.1 := fun γ => by ext; simp [integral_matrix_over_ring]
    have := place_specialization_action α _ h_loc_17035
    rwa [period_relation_action, z, z] at this
  · obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := fin G _ _ A _ _ K m D.gen (D'.pro_100.four false) (D'.pro_100.four false) D'.two
      (hE.trans map_zeta_ratio_inv_action) derivation_pairing sh sh shifted_commutator_sandwich_eq_zero mul_106
    refine ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans (Real.exp_le_exp.2 ?_), fun l hl hd => fraction_field_image_mono_2 (fun γ h => ?_) (by omega)
      (polynomial_bound_by_sixth_power l hl hd _ _ fun h => ad_mul_vec_eq_inclusion_mul_ad_mul_projection l fun γ => by simpa only [conjugate_sub_one_identity] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [conjugate_sub_one_identity, e, ← conjugate_term]
      convert relative_derivation_mul_right (relative_derivation_mul_left (germ_derivation_polynomial α) h) (germ_derivation_polynomial α⁻¹) using 1
      generalize is_term_add ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) germ_derivation_polynomial α * x * germ_polynomial_inv_mul α * v * germ_derivation_polynomial α⁻¹ - germ_derivation_polynomial α * v * germ_polynomial_inv_mul α * x * germ_derivation_polynomial α⁻¹
theorem prime_exp_bound_of_group_estimate : nondegenerate_matrix_conditions → small_range_lie_subspace_laws → action_and_inverse_uniform_bounds → polynomial_family_property_1 → germ_derivation_real_span_condition → finite_variable_elimination_condition → polynomial_model_bound → lattice_span_invariance_condition → polynomial_normalization_condition → arithmetic_polynomial_condition_13 → lie_subspace_compatibility_bound → differential_polynomial_bound → polynomial_derivative_hypothesis := fun exists_square_decomposition_of_quartic polynomial_matrix_data_5 valuation_aeval_eq_one_map _ frobenius_semilinear_generation matrix_submodule_bound_combined gp trace_mul_nilpotent_eq_zero r1 en adjoin_image_eq_top_of_base_change exists_frame_change_det_automorphy g c₀ R₀ hR hg₀ h_arg_7392 => by
  obtain ⟨C, b₀, hC, valuation_aeval_eq_one_map⟩ := valuation_aeval_eq_one_map g R₀ hR hg₀
  obtain ⟨_, -, matrix_submodule_bound_combined⟩ := matrix_submodule_bound_combined g
  obtain ⟨c₁, e₁, sz⟩ := exists_power_bound_quartic C hC
  obtain ⟨c₂, b₂, r1⟩ := r1 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := exists_uniform_group_bound frobenius_semilinear_generation gp g c₁ c₂ R₀ hR hg₀ (by
    have exi_122 := fun j => PolynomialMatrix_4.abs_le_iterate.measure_singleton_eq_zero (j := j) (zero_le_one.trans hC) (PolynomialMatrix_4.le_exp_bound_of_le (k := 1) b₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)) b₂
  obtain ⟨c₄, b₄, analytic_bound_of_arithmetic_data⟩ := paired_representation_bounds_of_estimates en adjoin_image_eq_top_of_base_change g c₀ R₀ hR hg₀ h_arg_7392
  refine ⟨2 * (c₃ + c₄), (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 5) b₃)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 5) b₄)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 5) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN combine_algebra_blocks cl q0 bracket_quadratic_form_le ne => ?_⟩
  let β : Bool → GermExpressionBound g := fun j => cond j (α * κ⁻¹) α
  have D' := (exists_frame_change_det_automorphy g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (exists_frame_change_det_automorphy g).2 α _ ha.1.1
  obtain ⟨h_arg_9587, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (matrix_submodule_bound_combined 𝔥 _ N v ((polynomial_matrix_data_5 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α h_arg_9587 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := two_le_exp_of_two_le D'.two
  have hle_121 : 1 ≤ Real.exp Y := by linarith [two_le_exp_of_two_le hY]
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, -⟩ := sz _ hE
  have m0 := D.pro_100.mem _ D.base.2.2.2.1
  have m1 := D'.pro_100.mem _ D'.base.2.2.2.1
  have mb' := (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic α combine_algebra_blocks).1
  have mk := (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic κ combine_algebra_blocks).1
  have antilinear_part_eq : arithmeticAction_1 (α * κ⁻¹).1 (arithmeticAction_1 κ.1 b) = arithmeticAction_1 α.1 b := by rw [← matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ combine_algebra_blocks, inv_mul_cancel_right]
  have hb' := normalized_inverse_mono hb le
  have evr_100 := (((valuation_aeval_eq_one_map _ (m1 false)).2.2.2 _ mb').2 _ hle_121 ((((valuation_aeval_eq_one_map _ (m0 false)).2.2.2 _ combine_algebra_blocks).2 _ hle_121 q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have definable_formula_exists_arrays := (((valuation_aeval_eq_one_map _ (m0 true)).2.2.2 _ mk).2 _ hle_121 bracket_quadratic_form_le).2.2.2.1 (α * κ⁻¹)
  rw [antilinear_part_eq] at definable_formula_exists_arrays
  have blm_100 := normalized_inverse_mono ((((valuation_aeval_eq_one_map _ mb').2.2.2 _ (m1 true)).2 _ hle_121
    (((valuation_aeval_eq_one_map _ (m1 true)).2.2.2 _ mb').2 _ hle_121 definable_formula_exists_arrays).1).2.2.2.2.1 _ evr_100)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have norm_sq_mul_pow_le_sum_of_squares : ∀ j, ∀ x ∈ A, ∀ B, has_normalized_inverse_data B (complex_of_rooted_direction_system (aeval_preserves_congruence β τ₀ j)) → _ := fun j x hx B h =>
    (((valuation_aeval_eq_one_map _ (m1 j)).2.2.2 _ (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, HomogeneousMonomialCircuit (conjugate_germ_representation (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares false x hx _ hb').1 unit_equation_ratio_height_le, normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares false x hx _ hb').2 unit_equation_ratio_height_le⟩
    · exact ⟨normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares true x hx _ blm_100).1 determinant_product_equations_of_fintype, normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares true x hx _ blm_100).2 determinant_product_equations_of_fintype⟩
  have h_loc_25144 : (fun _ => arithmeticAction_1 α.1 b) ∈ closure (aeval_preserves_congruence β '' 𝒯) := by
    have co : ContinuousOn (aeval_preserves_congruence β) {τ | ∀ j, τ j ∈ exi_130 g} := continuousOn_pi.2 fun j => by
      simp only [aeval_preserves_congruence, (exists_square_decomposition_of_quartic g).1]
      exact ((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (arithmeticAction_1 κ.1 b) b) (by rintro (_ | _); exacts [combine_algebra_blocks, mk])).mono
      D.pro_100.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact antilinear_part_eq.symm
  have hs' : aeval_preserves_congruence β s ∈ aeval_preserves_congruence β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ h_arg_9587 N _ ((trace_mul_nilpotent_eq_zero g).2 G _ _ D'.pro_100).1 D.gen (hE.trans map_zeta_ratio_inv_action) sh ⟨h_loc_25144, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.pro_100.mem _ hs'⟩ ((polynomial_matrix_data_5 g _).2.1 h_arg_9587 ha'.1).1 hp' (hN.trans (le.trans map_zeta_ratio_inv_action)) fun h => ne ?_).imp
    (fun h => g1 _ (projective_point_field_condition_mono_1 (up hY (by omega)) (analytic_bound_of_arithmetic_data G _ _ A _ _ _ D' hb' _ hs' h_arg_9587 ha' h)))
    fun ⟨m, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ => ?_
  · have : arithmeticAction_1 (κ * α⁻¹).1 (arithmeticAction_1 (α * κ⁻¹).1 (s true)) = arithmeticAction_1 (κ * α⁻¹).1 (arithmeticAction_1 α.1 (s false)) := congrArg _ h
    rwa [← matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ (D.pro_100.mem s hs _), ← matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ (D.pro_100.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, one_matrix_action exists_square_decomposition_of_quartic] at this
  · obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := fin G _ _ A 1 _ K m D.gen (D'.pro_100.four true) (D'.pro_100.four false) D'.two
      (hE.trans map_zeta_ratio_inv_action) (normalized_inverse_mono bounded_one (by linarith)) (sh true) (sh false) shifted_commutator_sandwich_eq_zero mul_106
    refine ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => fraction_field_image_mono_2 (fun γ h => ?_) (by omega)
      (polynomial_bound_by_sixth_power l hl hd _ (germ_derivation_polynomial (α * κ⁻¹) * v' * germ_derivation_polynomial (α * κ⁻¹)⁻¹) fun h => ad_mul_vec_eq_inclusion_mul_ad_mul_projection l _ fun γ => by
        simpa only [mul_one, ← germ_map_mul] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : germ_derivation_polynomial (conjugate_germ_representation (β true) (ρ true) γ) * 1 * germ_derivation_polynomial (conjugate_germ_representation (β false) (ρ false) γ)⁻¹ =
          germ_derivation_polynomial (α * κ⁻¹) * germ_derivation_polynomial (ρ true γ * κ * (ρ false γ)⁻¹) * germ_derivation_polynomial α⁻¹ := by
        simp only [mul_one, ← germ_map_mul, conjugate_representation_apply, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert relative_derivation_mul_right (relative_derivation_mul_left (germ_derivation_polynomial (α * κ⁻¹)) h) (germ_derivation_polynomial α⁻¹) using 1
      generalize germ_derivation_polynomial (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) germ_derivation_polynomial δ * x * germ_polynomial_inv_mul α * v * germ_derivation_polynomial α⁻¹ - germ_derivation_polynomial δ * v' * germ_polynomial_inv_mul δ * x * germ_derivation_polynomial α⁻¹
end SiegelGeometry.weighted_degree_sequence_condition.G
end

section
set_option linter.deprecated false
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
variable {g : ℕ}
theorem bounded_index_family_of_presentation_level_bound : holds_for_admissible_forms.mutual_dependence_and_separation_1 → analytic_differential_principle → interpolation_polynomial_degree_condition → polynomial_derivative_hypothesis → differential_evaluation_condition → nat_function_growth_condition_3 := by
  intro deriv_eq_sub_base_value _ polynomial_relation_of_analytic_bounds map_one_intertwine_iff two_le_parameter g c₀ d _ R₀ hR hg₀ h_arg_7392 _
  obtain ⟨c1, b₁, h1⟩ := polynomial_relation_of_analytic_bounds g c₀ R₀ hR hg₀ h_arg_7392
  obtain ⟨c2, b₂, h2⟩ := map_one_intertwine_iff g c₀ R₀ hR hg₀ h_arg_7392
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, b₃, h3⟩ := two_le_parameter g c₀ R₀ hR hg₀ h_arg_7392
  refine ⟨(c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses) + 2, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 6) b₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 6) b₂)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 6) b₃)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 6) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun e _ X h S Γ ρ hX a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight hierarchy_le_of_domain_vector => ?_⟩
  obtain ⟨r, y, n, β, eve_101, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight hierarchy_le_of_domain_vector
  refine ⟨r, y, n, β, eve_101, T, hP, fun s hs 𝔥 N v K κ evr_100 blm_100 def_100 => ?_⟩
  by_cases eval2_smul_of_is_homogeneous : projective_point_field_condition (sym (invariant_form_block false s.2.1)) (X ^ ((c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses) + 2))
  · exact Or.inl eval2_smul_of_is_homogeneous
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have polynomial_condition_6 : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + curve_point_vanishing_of_fiber_hypotheses, ¬ projective_point_field_condition (sym (invariant_form_block false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => eval2_smul_of_is_homogeneous (projective_field_condition_mono_2 h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ polynomial_condition_6 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ polynomial_condition_6 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + curve_point_vanishing_of_fiber_hypotheses, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ polynomial_condition_6) hc))
  have hN := def_100.trans (Real.exp_le_exp.2 hXY)
  have bounded_field_representation_one : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((exists_uniform_exponential_scale (B := (X + K) ^ ((c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses))) _ _ (fun i => ?_) fun i => ?_).imp
    fun ScaleDominates h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, TwoPointTestFunction (fun u => invariant_form_block false (β i u).1) b ∧ TwoPointTestFunction (fun u => invariant_form_block true (β i u).1) (act_on_analytic_coordinates (κ i) b)
    swap
    · exact ⟨1, one_pos, bounded_field_representation_one, fun _ _ _ h => absurd h hb⟩
    by_cases eva_108 : invariant_form_block true s.2.1 = act_on_analytic_coordinates (κ i) (invariant_form_block false s.2.1)
    · exact ⟨1, one_pos, bounded_field_representation_one, fun _ _ _ _ h => absurd eva_108 h⟩
    obtain ⟨b, l1, exists_square_decomposition_of_quartic⟩ := hb
    have hk := symmetrization_equivariant deriv_eq_sub_base_value (κ i) l1.1
    obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := (h2 Γ ρ (exists_prime_support_log_norm_le S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ evr_100 blm_100 hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (invariant_form_block j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (continuous_symm_1.tendsto _).comp l1.2
          · rw [← hk]
            exact (continuous_symm_1.tendsto _).comp exists_square_decomposition_of_quartic.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.exists_integral_commutator_expansion i).2 (t * I) (by simpa [matrix_point_compatibility] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ exists_square_decomposition_of_quartic)
      fun h => eva_108 (((deriv_eq_sub_base_value g).2.1 _).1.symm.trans (congrArg scalar_tower_polynomial_comparison h))).resolve_left (hno _ (by omega))
    exact ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans (hB _ (by omega)), fun l hl hd _ _ v' => fraction_field_image_mono_1 (polynomial_bound_by_sixth_power l hl hd v') (by nlinarith)⟩
  · by_cases eva_108 : ρ false (T i) = 1
    · exact ⟨1, one_pos, bounded_field_representation_one, fun _ _ _ h => absurd eva_108 h⟩
    obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := (h3 Γ ρ (exists_prime_support_log_norm_le S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ evr_100 blm_100 hN (hE i false).1
      eva_108 (hP.exists_universal_support_polynomial i false).1 (hP.exists_universal_support_polynomial i false).2).resolve_left (hno _ (by omega))
    exact ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans (hB _ (by omega)), fun l hl hd _ => fraction_field_image_mono_1 (polynomial_bound_by_sixth_power l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + curve_point_vanishing_of_fiber_hypotheses))) := by gcongr <;> linarith
      _ = _ := by ring
end SiegelGeometry.weighted_degree_sequence_condition
end
