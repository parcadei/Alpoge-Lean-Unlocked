import P.ExistsFiniteFiberOffExceptionalSet_M87685

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.S ArithmeticMatrix.matrix_index_condition ArithmeticMatrix.exponential_coordinate_list ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial
open is_admissible_matrix (is_semisimple_ad_of_commuting exists_nonzero_twisted_power_sum)
open finite_scale_index.analytic_on_complex_ball (sum_100 local_parameter)
variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {χ χ' : complex_coordinate_condition n ℚ} {φ φ' : complex_coordinate_condition n ℂ → ℂ} {Γ : Subgroup (matrix_transformation_group n)}

variable (a : EmbeddingWeightHypotheses) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) {g r : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
include a weighted_projectors_mul_inverse h₀
theorem exists_homogeneous_of_bounded_polynomial {q s M Λ} (galois_valuation_estimate : DeterminantSemiInvariant e q s) (lw : Lw e M Λ Γ) (m : ℕ) (h : HolomorphicTransformationLaw D μ₀ χ φ)
    (law : ∀ β ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∀ δ ∈ Λ, is_admissible_matrix.laurent_series_compatible β ∧ finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ ∧ ∀ μ, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, e.σ μ = aeval_preserves_congruence β δ (e.σ μ') →
      φ μ = ((SiegelGeometry.den β.1 (e.σ μ').1).det * B.D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter B.D δ) (e.σ μ').2 ^ q) ^ m * φ μ')
    (norm_sq_mul_pow_le_sum_of_squares : ∀ A : ℝ, ∃ C : ℝ, ∀ μ ∈ prime_quotient_substitution_relations D μ₀, (∀ i j, |(is_semisimple_ad_of_commuting (e.σ μ).1 i j).im| ≤ A) →
      ‖φ μ‖ ^ 2 * (lift_radius (e.σ μ).1 * sum_100 B.D (e.σ μ).2 ^ q) ^ m ≤ C) (zero_free_polydisc_iff_ring_bifiltration : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, 0 < lift_radius (e.σ μ).1 * sum_100 B.D (e.σ μ).2 ^ q) :
    ∃ f, IsForm_1 D μ₀ Γ (q * m) χ f ∧ ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → f F = φ μ / sum_mul_map_sub_sum s (of F) ^ m := by
  obtain ⟨f, p⟩ := h.ho
  have exists_uniform_adjoint_residual_bound : ∀ {b}, real_matrix_condition D μ₀ b → ∀ μ, μ = exists_nonzero_twisted_power_sum b *ᵥ exists_nonzero_twisted_power_sum b⁻¹ *ᵥ μ := fun h μ => by rw [mulVec_mulVec, (parabolic_automorphism_and_mul_inv h).2, one_mulVec]
  refine ⟨fun F => f F / sum_mul_map_sub_sum s F ^ m, ⟨fun F ⟨μ, c⟩ => ((p μ F c).1.fun_div ((analytic_at_matrix_sum s F).fun_pow m)
    (pow_ne_zero m (galois_valuation_estimate.ne μ F c))).analyticWithinAt, fun μ F c u d => ?_, fun γ hγ μ F c => ?_, fun t b μ F c => ?_, fun μ F c => ?_⟩,
    fun μ F c => congrArg (· / sum_mul_map_sub_sum s (of F) ^ m) (p μ F c).2⟩
  · change f (of F * u :) / sum_mul_map_sub_sum s (of F * u) ^ m * _ = f F / sum_mul_map_sub_sum s (of F) ^ m
    rw [galois_valuation_estimate.wt, (p μ F c).2, (p μ (of F * u :) ⟨c.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans c.2.2⟩).2, mul_pow,
      ← pow_mul, div_mul_eq_mul_div, mul_comm, mul_div_mul_left _ _ (pow_ne_zero _ d)]
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, c.2.1, Matrix.neg_mul]
  · obtain ⟨b, β, hβ, δ, hδ, ha, hr⟩ := lw γ hγ
    obtain ⟨matrix_family_bilinear_form, ia, l⟩ := law β hβ δ hδ
    have c' := exists_fraction_of_adjoin_eq (parabolic_automorphism_and_mul_inv b) c (inverse_action_mem weighted_projectors_mul_inverse h₀ ⟨_, b⟩ c.1)
    have k := exists_uniform_adjoint_residual_bound b μ
    generalize exists_nonzero_twisted_power_sum (γ.1.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ μ = μ' at c' k
    rw [show exists_nonzero_twisted_power_sum (γ.1.map (Int.cast : ℤ → ℝ)) = γ.1.map Int.cast from Matrix.ext fun _ _ => ofReal_intCast _] at c' k
    obtain ⟨y, z⟩ := galois_valuation_estimate.law μ F c γ β δ matrix_family_bilinear_form ia ha hr μ' c'.1 k
    have n0 := galois_valuation_estimate.ne μ F c
    change f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :) / sum_mul_map_sub_sum s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) ^ m = f F / sum_mul_map_sub_sum s (of F) ^ m
    rw [mul_assoc] at z
    rw [(p _ _ c').2, (p μ F c).2, l μ μ' c'.1 y, ← z, mul_pow (sum_mul_map_sub_sum _ _), mul_comm (_ ^ m) (φ μ'),
      mul_div_mul_right _ _ (pow_ne_zero m (right_ne_zero_of_mul (z ▸ n0)))]
  · change f ((1 + ad D.L ℂ t)ᵀ * of F :) / sum_mul_map_sub_sum s ((1 + ad D.L ℂ t)ᵀ * of F) ^ m = _ * (f F / sum_mul_map_sub_sum s (of F) ^ m)
    rw [galois_valuation_estimate.idx μ F c t b, (p μ F c).2, ← mul_div_assoc, ← h.reindex_sigma_of_admissible t b μ c.1,
      (p _ _ (exists_fraction_of_adjoin_eq (par_101 b) c (((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 μ c.1).1 _ ((G D ℂ 2).neg_mem b)))).2]
  · obtain ⟨C, b⟩ := norm_sq_mul_pow_le_sum_of_squares (∑ i, ∑ j, |(is_semisimple_ad_of_commuting (e.σ μ).1 i j).im|)
    refine ⟨1 + C / (‖sum_mul_map_sub_sum s (of F)‖ ^ 2 * (lift_radius (e.σ μ).1 * sum_100 B.D (e.σ μ).2 ^ q)) ^ m, fun t ht => ?_⟩
    have c' := exists_fraction_of_adjoin_eq (parabolic_automorphism_and_mul_inv ht) c (inverse_action_mem weighted_projectors_mul_inverse h₀ ⟨_, ht⟩ c.1)
    replace b := b _ c'.1 fun i j => (congrArg _ (congrFun (congrFun (imaginary_coordinates_transform e a.G.f.coefficient_norm_1 a.l.scalar_field_condition a.l.analytic_matrix_condition_20
      ((weighted_projectors_mul_inverse n D μ₀ h₀).1 _ _ ht ht).2 c.1) i) j)).trans_le (residue_bound_le_log_mean_abs (fun i j => abs_nonneg (is_semisimple_ad_of_commuting (e.σ μ).1 i j).im) i j)
    have n0 := norm_pos_iff.2 (galois_valuation_estimate.ne _ _ c')
    have p0 := zero_free_polydisc_iff_ring_bifiltration _ c'.1
    rw [← galois_valuation_estimate.nm μ F c t ht _ c'.1 (exists_uniform_adjoint_residual_bound ht μ)]
    refine card_self_prod_le ?_
    change ‖f ((t.map ofReal)ᵀ * of F :) / sum_mul_map_sub_sum s ((t.map ofReal)ᵀ * of F) ^ m‖ ^ 2 ≤ _
    rw [show f ((t.map ofReal)ᵀ * of F :) = _ from (p _ _ c').2, norm_div, norm_pow, div_pow, mul_pow (_ ^ 2), pow_right_comm,
      ← mul_div_mul_right _ _ (pow_pos p0 m).ne']
    exact div_le_div_of_nonneg_right b (mul_pos (pow_pos (pow_pos n0 2) m) (pow_pos p0 m)).le
end ArithmeticAlgebra.DirectSumDecomposition
