import P.IntegralValuationPresentation_M93984
import P.IntegralMatrixHypotheses_M25377

set_option autoImplicit false
namespace ProjectiveVarieties_1.B
theorem finite_field_condition_of_dedekind : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition → dedekind_field_condition_8 → geometric_reduction_with_prescribed_trdeg := by
  intro o admissible_polynomial_family_estimate pb N n d A E J _ _ _ _ _ _ _ G hG
  have : CharZero E := charZero_of_injective_algebraMap (IsFractionRing.injective A E)
  obtain ⟨u, u0, hu⟩ := o.equivariant_descent N n d 0 0 A E J G hG
  by_cases c : polynomial_family_bounds n d 0 0 (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap A E) G) → (exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap E (AlgebraicClosure E)) (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap A E) G)))).IsPrime
  · exact ⟨u, u0, fun L _ φ p _ g => ⟨hu L φ p g.1, pb N n d E J _ (hu L φ p g.1) (c (hu L φ p g.1))⟩⟩
  obtain ⟨f, valuation_eq_uniformizer_pow_2⟩ := Classical.not_imp.1 c
  obtain ⟨f1, f2, -⟩ := ((o.gen N E J _).2.2.2 _ (algebraMap E (AlgebraicClosure E))).2.2.2 n d 0 0 f
  obtain ⟨v, v0, wed_100⟩ := matrix_index_family_2.field_condition_of_adjoint_spectrum (matrix_index_family_2.homogeneous_ideal_not_prime_criterion ((o.gen N _ J _).2.1 (fun _ => d) f1).2.1
    (fun q h => o.radical N _ _ J _ f2 q _ (RingHom.id _) h) valuation_eq_uniformizer_pow_2)
  refine ⟨v, v0, fun L _ φ p _ g => ?_⟩
  obtain ⟨g1, R, _, _, x, g2, -, lift_compatibility_of_intertwining, -⟩ := g
  obtain ⟨⟨R', _, _, j, l⟩, k⟩ := (admissible_polynomial_family_estimate N d L R J _ x g1.1 g2).2.2.2 _ (algebraMap L (AlgebraicClosure L))
  exact (matrix_index_family_2.not_adjoint_spectral_of_saturation (k R' j lift_compatibility_of_intertwining l).1.1.2 (wed_100 L φ p)).elim
end ProjectiveVarieties_1.B
