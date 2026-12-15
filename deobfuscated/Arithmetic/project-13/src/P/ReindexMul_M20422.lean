import P.ModelLiftingPrinciples_M74246
import P.EvalAppendRenameRight_M89267

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

theorem reindex_mul_1 {Γ : Type} (g h : configuration_permutation_subgroup) (X : characteristic_locus → Γ) : prime_power_lift_condition_reindex (g * h * g⁻¹) (prime_power_lift_condition_reindex g X) =
    prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

end w_arith.E.RationalUltrascale
