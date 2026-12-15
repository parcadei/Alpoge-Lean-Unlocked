import P.LaurentConditionOfNormalizedGapBasis_M53459
import P.LaurentSubalgebraConditionAddRank_M17261
import P.ResidueSpecializationOfCore_M80622
import P.IntegrallyClosedIffFractionMem_M19101

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem polynomial_limit_differential_identity : intermediate_derivation_condition_1 := by
  refine fun hL => ⟨fun g C hC => laurent_condition_of_normalized_gap_basis hL hC, fun A γ h => ⟨fun j hj => h.residue_specialization_of_core hj, ?_, ?_, ?_⟩⟩
  · rintro rfl
    exact h.field_eq_adjoin_generators
  · intro A' hle δ hδ
    refine ⟨h.laurent_subalgebra_condition_add_rank hle hδ, fun y _ => ?_⟩
    obtain ⟨y', hy', hp⟩ := (h.laurent_subalgebra_condition_add_rank hle hδ).exists_laurent_approximation y
    exact ⟨y', hy', fun n hn => hp n (by push_cast at hn ⊢; omega)⟩
  · obtain ⟨B, hB⟩ := exists_proper_flat_model A
    obtain ⟨γ', hγ⟩ := hB.exists_laurent_subalgebra_extension h
    exact ⟨B, γ', hB, hB.le, hγ, hB.integrally_closed_of_laurent_pair, hB.integrally_closed_iff_model_eq⟩

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
