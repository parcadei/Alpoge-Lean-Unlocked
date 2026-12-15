import P.ResidueMeasureCondition_M94441

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RelationTerm
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E

def configuration_measurable_equiv (g : configuration_permutation_subgroup) : characteristic_locus ≃ᵐ characteristic_locus where
  toEquiv := g.1.symm
  measurable_toFun := measurable_configuration_permutation g⁻¹
  measurable_invFun := measurable_configuration_permutation g

theorem residue_average_condition_holds : residue_average_condition := by
  intro σ _ Z Z' π g _ _ h
  have hP : IntegralFieldRealization.map (configuration_measurable_equiv g) = IntegralFieldRealization := realization_map_perm g⁻¹
  have hs : {ω | ∃ α, permute_configuration g Z α ω ≠ permute_configuration g Z' α ω} =
      (configuration_measurable_equiv g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : IntegralFieldRealization.real ((configuration_measurable_equiv g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) =
      IntegralFieldRealization.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (configuration_measurable_equiv g).map_apply, hP]
  unfold uniform_polynomial_criterion thi_100 at h ⊢
  rw [hs, he]
  exact h

end w_arith.E.RelationTerm
