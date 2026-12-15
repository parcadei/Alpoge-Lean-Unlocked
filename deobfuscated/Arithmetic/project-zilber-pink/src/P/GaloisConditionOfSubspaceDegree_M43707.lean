module
public import P.NonemptyBlowupComparison_M35139
public import P.GeneratedSublatticeRestrictScalars_M38463
public import P.LocalWeightNormBound_M00053
public import P.BasisReductionEquivariant_M47682

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

theorem galois_condition_of_subspace_degree (exists_weighted_homogeneous_monic_relation : ∀ A : DenseRationalPlaceSystem, Nonempty (SubspaceDegree A)) : galois_compatibility := by
  intro L _ _ _ A ω
  let b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L :=
    Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L ω
  have hb : ∀ j, b j = (ω j : L) := fun j =>
    Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) L ω j
  obtain ⟨chart_linear_comp_eq_transition⟩ := NumberFieldScalarExtension.nonempty_blowup_comparison L b A
  obtain ⟨deg⟩ := exists_weighted_homogeneous_monic_relation A
  refine ⟨b, hb, chart_linear_comp_eq_transition, fun S hS => chart_linear_comp_eq_transition.generated_sublattice_restrict_scalars S hS, fun U hU => chart_linear_comp_eq_transition.generated_sublattice_ext U hU,
    fun S ε hε => chart_linear_comp_eq_transition.exists_linear_map_of_period_uniformization S ε hε, fun ℓ _ _ _ S a ha => chart_linear_comp_eq_transition.local_weight_norm_bound ω hb deg ℓ S a ha,
    fun P _ ι => chart_linear_comp_eq_transition.basis_reduction_equivariant ω hb P ι⟩

end com_125.Field
