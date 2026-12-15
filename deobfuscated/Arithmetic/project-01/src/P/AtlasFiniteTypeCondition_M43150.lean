import P.IntegralValuationPresentation_M93984
import P.ExistsValuationComparisonFamily_M10941

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties_1.B

theorem atlas_finite_type_condition : ArithmeticAtlasHypotheses → homogeneous_valuation_tests_nonempty := fun o N c d J _ => by
  obtain ⟨T, a, B, e, b, h⟩ := exists_dvd_of_box_dimension.prime_specialization_of_uniformizer o.toReductionAndAtlasHypotheses.toRadicalModuleHypotheses N c d J
  have v : ∀ {A : Type} [CommRing A] (G : J → is_polynomial_map N A) (w : exists_dvd_of_box_dimension.U J N d), coefficient_eval G (rename (fun u => (u.1, u.2.1)) w) = exists_dvd_of_box_dimension.map_aeval_eq_zero_of_ker_le d G w := fun G w => eval₂_rename _ _ _ _
  refine ⟨⟨T.card, fun l => rename (fun u => (u.1, u.2.1)) (T.equivFin.symm l).1, fun L _ O G g => (a L O G g).trans (and_congr_right' ?_), B, e, b, fun l G R g r u x m n => ?_⟩⟩
  · simp only [v]
    exact T.equivFin.symm.surjective.exists
  rw [v]
  exact h _ G R g r u x m n

end ProjectiveVarieties_1.B
