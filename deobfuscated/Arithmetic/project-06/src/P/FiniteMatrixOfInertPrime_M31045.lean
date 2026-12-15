import P.HilbertGrowthAndCardBound_M55593

noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

theorem finite_matrix_of_inert_prime : is_inert_prime → prime_distribution_hypothesis := by
  intro congr A ι κ _ _ t t' S h
  have h_loc_6126 : A.B.local_component_lifting t S = A.B.local_component_lifting t' S := by
    unfold PrimeLocalModels.local_component_lifting
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold hilbert_growth_and_card_bound
  rw [has_hilbert_growth.scheme_hom_ker_eq h, has_hilbert_growth.submodule_map_congr h, h_loc_6126]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
