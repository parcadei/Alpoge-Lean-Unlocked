import P.GeneratedFunctionAlgebra_M18246
import P.DefinableVectorCombination_M48657
import P.PeriodFunctionSpace_M80517
import P.DifferentialGeneratingSystemSeven_M97746

set_option autoImplicit false
namespace PolynomialMethods.ArithmeticPolynomial_4
open finite_scale_index
theorem prime_measure_bound_of_common_zeros (x : uniformization_uniqueness_and_boundary_condition) (w : ArithmeticDifferential.FiniteScaleHypotheses) (a : X.saturation_equivalence_for_tripotent_data) {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (g : GradedFractionGenerators F) (k : J.scalar_condition_1 F) (n : ExplicitInequalities_1 F S) (e : theta_relation_condition F S)
    (c : X.differential_valuation_of_height_growth F) (s : X.number_field_absolute_value_condition_17 F S) (d : X.prime_map_matrix_norm_bound F) (h : X.prime_parameter F S) (m : X.matrix_descent_1 F S) : X.analytic_differentiability_condition_38 (mem_succ_of_bounded_iteration F) S := fun D R r₀ _ u v r2 l => by
  have l1 := J.id_le_prime_power_window g R
  have u1 := IntegralPolynomialExtensions_1.height_growth_bounds_mono_2 u l1
  have exists_square_decomposition_of_quartic : ack 8 (F (F R)) ≤ mem_succ_of_bounded_iteration F R := (k _).trans (IntegralPolynomialExtensions_1.iterate_le_of_le_ninety_nine g (k := 3) (by decide))
  obtain ⟨⟨c₁, c₂, a1, ζ, a2, a3⟩, b⟩ := x w S D (F (F R)) r₀ v ⟨a _ (u1.1.trans (J.id_le_prime_power_window g _)), e D _ u1 v,
    (n.nm D 3 _ u1 ⟨by decide, dvd_rfl, le_trans (by decide) u1.1⟩).ζ, fun t => ⟨s D _ (c D R u v t), d D _ (c D R u v t), h D _ (c D R u v t),
      fun j => m D _ j u1⟩⟩ r2 (l.trans (l1.trans (J.id_le_prime_power_window g _)))
  exact ⟨⟨c₁, c₂, a1.trans exists_square_decomposition_of_quartic, ζ, NumberFieldPolynomials_5.exists_uniform_power_bound_1 a2 exists_square_decomposition_of_quartic, a3⟩, fun t => (b t).imp fun _ y => y.imp fun _ y => ⟨y.1.trans exists_square_decomposition_of_quartic, y.2⟩⟩
end PolynomialMethods.ArithmeticPolynomial_4
