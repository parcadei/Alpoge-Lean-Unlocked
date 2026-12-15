import P.ProjectionEqOfBracketEqZero_M82182
import P.PeriodJacobianRelation_M43987

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H.ExtensionValuation_1
open Matrix W
theorem exists_integral_norm_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (jac : polynomial_boundedness) {n : ℕ} (mat_110 : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : nonsingular_matrix_subspace_bound => h n) c) :
    ∃ c ≤ PolynomialMethods.A 2 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : intermediate_field_valuation_condition_73 => h n) c := by
  obtain ⟨c, s₀, H⟩ := mat_110
  replace H := fun D => H D
  refine ⟨3 * c + 1, PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) s₀) (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)), fun D D' r r' M M' w w' z z' Δ β β' lam h_loc_24045 B N ν l m m' k k' b is_compatible_lie_extension h_loc_2383 e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have com_109 : ∀ D : IsHypersurfacePresentation, 0 < (scaled_mul_mem_filtration D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.killing_det_ne_zero (R := ℚ) D.mem)))
  have local_congruence_of_intertwining : ∀ {D : IsHypersurfacePresentation} {r M w} {z : _ → Fin r → ℂ} {β lam}, CompatibleLieEmbedding D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      CompatibleLieEmbedding D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos is_compatible_lie_extension 2) (com_109 D')
  have le := dyadic_degree_bounds c b is_compatible_lie_extension h_loc_2383 (com_109 D) (com_109 D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam h_loc_24045 B _ ν l l' m m' b L1 h_loc_2383 e e' (local_congruence_of_intertwining a) (local_congruence_of_intertwining a')
  obtain ⟨d', h_loc_19278, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β h_loc_24045 lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (com_109 D)) h_loc_2383 e' e
    (local_congruence_of_intertwining a') (local_congruence_of_intertwining a)
  refine ⟨d * d', mul_ne_zero d0 h_loc_19278, bounded_algebraic_integer_mul hd hd' le, fun α i exi_145 c1 c2 => ?_⟩
  obtain ⟨α', i', h_loc_14549, ist_101, ite_101⟩ := exists_inverse_with_denominator_1 i exi_145 L1
  obtain ⟨J, t⟩ := integral_matrix_comparison_of_iso jac i exi_145 is_compatible_lie_extension a.1 a'.1
  obtain ⟨J', t'⟩ := integral_matrix_comparison_of_iso jac i' h_loc_14549 L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (h_loc_24045 ^ w / lam ^ w') e'.pos.2.2.2.1
  have curve_point_vanishing_of_fiber_hypotheses := invariant_correspondence_pullback c2 t'.on.1 t'.on.2
  simp only [coordinate_transform_inverse ist_101] at curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨φ, f, g⟩ := t.integral_of_derivation_valuation_bounds.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    bounded_theta_of_scaled_quotient (J' := fun y => J' (aeval_eq_zero_iff_of_prime_relation α y)) (h _ J t c1) (fun j => bounded_arithmetic_theta_pullback (h' _ J' t' curve_point_vanishing_of_fiber_hypotheses j) le_rfl t.on.1 fun y _ => by rw [coordinate_transform_inverse ite_101])
      hd hd' le a.2.1 a'.2.1 hρ (period_jacobian_relation t t' (coordinate_transform_inverse ite_101) e' a'.1)⟩
end finite_scale_index.polynomial_differential_condition_15.H.ExtensionValuation_1
