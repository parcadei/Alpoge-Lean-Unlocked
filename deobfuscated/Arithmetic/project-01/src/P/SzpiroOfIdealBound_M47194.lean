import P.IntegralValuationPresentation_M93984
import P.ExistsIntermediateFieldWithIndepGenera_M72272
import P.HomogeneousVanishingBound_M88833
set_option autoImplicit false
namespace ProjectiveVarieties_1.B
open MvPolynomial
theorem szpiro_of_ideal_bound : ArithmeticAtlasHypotheses → polynomial_bound_in_terms_of_discriminant → global_arithmetic_condition_2 → BirationalCase_1.Szpiro_1 := by
  intro o exists_iterate_stable_prime_subset admissible_polynomial_family_estimate N n d r
  obtain ⟨a, D, admissible_polynomial_family_estimate⟩ := admissible_polynomial_family_estimate N n d r
  obtain ⟨c, exists_iterate_stable_prime_subset⟩ := exists_iterate_stable_prime_subset N n D a r
  refine ⟨c + c * (3 * (c * (a + 1))), fun K _ _ e S I g_of_lefschetz_and_symmetric_operators => ?_⟩
  obtain ⟨g, t, G, t0, l, s, gt, off⟩ := admissible_polynomial_family_estimate K e S I g_of_lefschetz_and_symmetric_operators
  obtain ⟨L, R, _, _, _, _, _, x, u, χ, f, compatible_lift_of_unit_eval, top, n0, z, dg, sz⟩ := exists_iterate_stable_prime_subset K e _ G (Nat.mul_pos t0 (Finset.prod_pos fun w _ => FieldDifferential.localized_indicator_weight_sub_eq w)) gt off
  have admissible_weight_valuation_bound_1 : BirationalCase_1.IsFunctionField_1 (exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K L) G))) x := ⟨compatible_lift_of_unit_eval.1.2, compatible_lift_of_unit_eval.2⟩
  rw [((o.gen N K _ G).2.2.2 L _).1, (o.field N K L _).2.1, s, (o.move N K I g).2.2.2.2.2.1] at admissible_weight_valuation_bound_1
  exact ⟨L, R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, u, χ, f.trans (Nat.le_add_right _ _), prime_local_pairing_lower_bounds.aeval_preserves_congruence o.move admissible_weight_valuation_bound_1, top, n0, z, dg.trans (Nat.le_add_right _ _),
    fun α => (FieldDifferential.hom_100 o.logarithmic_height_condition_8 (sz α)).trans (FieldDifferential.exists_exponential_counting_parameters S t0 Module.finrank_pos f l)⟩
end ProjectiveVarieties_1.B
