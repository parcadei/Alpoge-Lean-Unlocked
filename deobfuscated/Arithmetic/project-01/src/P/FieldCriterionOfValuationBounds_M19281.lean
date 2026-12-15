import P.AnalyticGroupCoordinatesAtOne_M68290
import P.AlgebraicIndependentOfAdjoinEqTop_M89009
set_option autoImplicit false

namespace ProjectiveVarieties_1.G
open ValuationRestriction_8
theorem field_criterion_of_valuation_bounds : ValuedPolynomialConditions → CoordinateFrameHypotheses → polynomial_chart_condition_at_point → valuation_polynomial_bound_1 → eval_valuation_strict_comparison → valuative_polynomial_bound → valuation_specialization_condition_15 := by
  intro o opposite_eigenvalues_mul_eq_one coeff_add_2 cr matrix_reduction_of_auxiliary_bounds definable_of_prime_presentations N r K R _ _ _ _ x x' ψ v v' G O exists_invariant_of_bounded_degree
  obtain ⟨-, -, -, -, -, g⟩ := id v
  obtain ⟨-, -, -, -, -, g'⟩ := id v'
  obtain ⟨z, D, -, tb, du, -⟩ := id G
  have exists_valuation_comparison_family : UniformBounds_1.OrthogonalTripotentDecomposition z D := ⟨fg_of_adjoin_ratios_eq_top g, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have x0 := eval_ne_zero_iff_eventually g (tb.1.transcendental 0)
  have h_loc_8510 := eval_ne_zero_iff_eventually g' (tb.1.transcendental 0)
  obtain ⟨B, e, d, ⟨i, i0, m768693⟩, h⟩ := opposite_eigenvalues_mul_eq_one N K R x O x0 exists_invariant_of_bounded_degree
  obtain ⟨B', e', -, ⟨l, analytic_at_of_local_condition, scaled_det_eq_of_mem_span⟩, h'⟩ := opposite_eigenvalues_mul_eq_one N K R x' O h_loc_8510 exists_invariant_of_bounded_degree
  have f := exists_fraction_of_adjoin_eq g i0 ((h i i0).1 m768693)
  have := exists_valuation_extension_adjoin f
  have nm := (coeff_add_2 N 2 K R x z D O v exists_valuation_comparison_family exists_invariant_of_bounded_degree).2
  rw [← e] at nm
  have key : ∀ j, x' j / x' l ∈ B := definable_of_prime_presentations N K R B O (fun j => x' j / x' l) d nm scaled_det_eq_of_mem_span fun U matrix_relation_complexity_bound m j => by_contra fun n => by
    have logarithmic_error_bound (c : K) : algebraMap K R c ∈ U := (matrix_relation_complexity_bound _ (B.algebraMap_mem c)).1
    obtain ⟨A, a, -, -, k⟩ := opposite_eigenvalues_mul_eq_one N K R x U x0 logarithmic_error_bound
    obtain ⟨A', a', dA, -, k'⟩ := opposite_eigenvalues_mul_eq_one N K R x' U h_loc_8510 logarithmic_error_bound
    have my := (k' l analytic_at_of_local_condition).1 m
    have nm' := (coeff_add_2 N 2 K R x' z D U v' exists_valuation_comparison_family logarithmic_error_bound).2
    rw [← a'] at nm'
    obtain ⟨⟨w, p, q, s⟩, t⟩ := exists_quartic_duplication_matrix o.dvd_of_frequently_pow_dvd exists_valuation_comparison_family.fg tb matrix_relation_complexity_bound dA f (exists_fraction_of_adjoin_eq g' analytic_at_of_local_condition my) nm' (my j) n
    obtain ⟨⟨u, c, -⟩, -⟩ := coeff_add_2 N 2 K R x z D U v exists_valuation_comparison_family logarithmic_error_bound
    have le : A ≤ B := (k i i0).2 B matrix_relation_complexity_bound ((h i i0).1 m768693)
    have mu (j) : u j ∈ A := by
      have := c.1 j
      rwa [← a] at this
    have monodromy_sup (j) : w j ∈ GeneralTypeCase_1.Local_1 K x' U := by
      rw [← a']
      exact s j
    exact (matrix_reduction_of_auxiliary_bounds K R U z w u D exists_valuation_comparison_family p q fun j => t _ (le (mu j))).not_ge (cr N 2 K R x z D U v exists_valuation_comparison_family logarithmic_error_bound N r x' ψ u w G c monodromy_sup)
  rw [← e, ← e']
  exact SetLike.coe_subset_coe.2 ((h' l analytic_at_of_local_condition).2 B d key)
end ProjectiveVarieties_1.G
