module
public import P.ModelLiftingPrinciples_M96674
public import P.ContractionAndFilteredLimitComparison_M68204

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
def exists_alg_closed_valuation_extension : PadicComplexValuation → S.HadamardAction
  | .fin u => (S.radial_contraction_and_limit_realization u).choose
  | .inf u => (S.contraction_and_filtered_limit_comparison u).choose
def field_range_le_of_ratios_generate (u : ℕ → ℕ) : S.TorusCoordinateRealization → (S.exists_alg_closed_valuation_extension (.fin u)).B := (S.radial_contraction_and_limit_realization u).choose_spec.choose
theorem filter_of_affine_relations {u} (h : (PadicComplexValuation.fin u).AffineRelationSystem R) : MetricLimitRealization u (S.exists_alg_closed_valuation_extension (.fin u)) (S.field_range_le_of_ratios_generate u) :=
  ((S.radial_contraction_and_limit_realization u).choose_spec.choose_spec h).2
theorem filtered_limit_of_affine_relation {u} (h : (PadicComplexValuation.inf u).AffineRelationSystem R) : FilteredLimitComparison u (S.exists_alg_closed_valuation_extension (.inf u)) :=
  ((S.contraction_and_filtered_limit_comparison u).choose_spec h).2
theorem exists_bihomogeneous_coordinates : ∀ {𝔭 : PadicComplexValuation}, 𝔭.AffineRelationSystem R → (S.exists_alg_closed_valuation_extension 𝔭).EquivariantRadialContraction
  | .fin u, h => ((S.radial_contraction_and_limit_realization u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.contraction_and_filtered_limit_comparison u).choose_spec h).1
def u₀ (R : UltrafilterScale) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def sequence_pair_value (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.exists_alg_closed_valuation_extension (.inf (u₀ R))).modular_matrix_entry y
  ((S.exists_alg_closed_valuation_extension (.inf (u₀ R))).ν ((R.hom_100 fun i => Real.log (c i / a i)).toNNReal • z))
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
