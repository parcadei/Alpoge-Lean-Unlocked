import P.ThetaValuationCondition_M60290
import P.NumberFieldCoordinateConditions_M75664

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.ControlledFiberMap
open Set finite_scale_index.RationalBoxApproximation

theorem exists_intermediate_field_with_indep_generators : theta_valuation_of_analytic_differential := fun v cone analytic_local_factorization polynomial_elimination_of_local_criteria ⟨S⟩ D Γ M M0 l le => by
  classical
  have m : ∀ N, N ∣ 3 * M → D.norm_kronecker_eq_mul (3 * M) ≤ D.norm_kronecker_eq_mul N := fun N d γ g => ((v.lv D N).1 γ).2 ⟨algebraic_adjoin_of_dimension_gap v.lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 d).trans ((((v.lv D _).1 γ).1 g).2 i j)⟩
  have p : 0 < 3 * M := Nat.mul_pos three_pos M0
  have f : ∀ H ≤ D.norm_kronecker_eq_mul 1, ((D.norm_kronecker_eq_mul (3 * M)).subgroupOf H).FiniteIndex := fun H h => ⟨fun z => ((v.reindex_sigma_of_admissible D).1 _ p).2.1
    (Subgroup.relIndex_eq_zero_of_le_right h z)⟩
  obtain ⟨w, u, G⟩ := lie_word_functional_of_index_bounds v.lv v.ho v.nu cone analytic_local_factorization ((S.C D).base 3 three_pos dvd_rfl).1 ((S.C D).base _ p (dvd_mul_right 3 M)).1
    ⟨m 3 (dvd_mul_right 3 M), f _ fun _ g => mem_unit_bound_of_transformation v.lv (algebraic_adjoin_of_dimension_gap v.lv g)⟩ ((m M (dvd_mul_left M 3)).trans l)
    fun y h => ⟨level_compatibility_of_galois_comparison v.a2 v.polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria _ three_pos dvd_rfl h, level_compatibility_of_galois_comparison v.a2 v.polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria _ p (dvd_mul_right 3 M) h⟩
  have := f Γ le
  obtain ⟨N, t, T⟩ := G.norm v.lv v.ho v.nu le fun γ g y => filtered_coefficients_arithmetic_action v.lv v.count_le_succ_height_mul_pi v.lie_compatible_arithmetic_action v.polynomial_continuity_condition_holds_1 (le g)
  obtain ⟨r, t, T⟩ := T.fin
  exact ⟨r, _, t, ⟨fun i => ⟨dyadic_bound_of_normalized_inverse v.nu (T.exists_valuation_comparison_family i).1 (T.exists_valuation_comparison_family i).2.2, (T.exists_valuation_comparison_family i).2.1⟩, T.ne, T.sep⟩, fun i => (T.exists_valuation_comparison_family i).2.2,
    fun y h => (T.alg y h).hol_100⟩
end finite_scale_index.WeightedAutomorphyFactor.ControlledFiberMap
