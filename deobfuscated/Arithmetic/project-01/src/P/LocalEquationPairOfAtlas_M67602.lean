import P.IntegralValuationPresentation_M93984
import P.PrimeSpecializationOfUniformizer_M44112

namespace ProjectiveVarieties_1.B

theorem local_equation_pair_of_atlas : ArithmeticAtlasHypotheses → is_local_equation_pair :=
  fun _ _ _ _ _ _ _ _ _ τ _ ⟨_, _, _, top, h⟩ => analytic_ball_bound_1.prime_specialization_of_uniformizer _ (fun i => ⟨.X i, MvPolynomial.aeval_X τ i⟩) top h

end ProjectiveVarieties_1.B
