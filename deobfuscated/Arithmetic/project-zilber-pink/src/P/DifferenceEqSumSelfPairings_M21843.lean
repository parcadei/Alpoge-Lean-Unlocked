module

public import P.Core_M52620
public import P.ExistsUniformWittBound_M47425
public import P.ExistsMultipleOfEigenvalueMem_M54380

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N]

structure ClosedConfigurationModel (Q : configuration_space N → Prop) (f : prime_measure_space_type N) where
  T : Closed_1
  U : configuration_space N → T.Sub Unit
  U_zero : U configuration_space.exists_bounded_local_ideal_expansion = T.o
  mem : ∀ x, Q x → U x ∈ T.C Unit
  gen : T.toCommensurableSublatticeFamily.GeneralPosition_1 fun p : {x // Q x} × ℝ => T.exists_uniform_valuation_bound_of_is_algebraic p.2 (U p.1.1)
  value : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ), s.theta_value_entry_nonvanishing Q →
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix s.v fun i => T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (U (s.x i))) = f s

structure DominatedFunctional (Q : configuration_space N → Prop) (J f : prime_measure_space_type N) : Prop where
  exists_bihomogeneous_coordinates : EquivariantRadialContraction Q f
  le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ), s.theta_value_entry_nonvanishing Q → f s ≤ J s

variable {Q : configuration_space N → Prop} {J f : prime_measure_space_type N} {Δ : ℕ → prime_measure_space_type N}
theorem IntegralProjectiveFamily.combine_projector_height_bounds (h : IntegralProjectiveFamily Q J Δ) : DominatedFunctional Q J J :=
  ⟨h.exists_bihomogeneous_coordinates, fun _ _ => le_rfl⟩
theorem IntegralProjectiveFamily.dominated_functional_of_prime (h : IntegralProjectiveFamily Q J Δ) {ℓ : ℕ} (hℓ : ℓ.Prime) : DominatedFunctional Q J (Δ ℓ) :=
  ⟨h.prime_family_compatible_of_local.exists_bihomogeneous_coordinates ℓ hℓ, h.prime_family_compatible_of_local.le ℓ hℓ⟩
def configuration_measure_condition_2 (Q : configuration_space N → Prop) (f : prime_measure_space_type N) : Prop :=
  ∀ (I : Finset N) (x x' : configuration_space N) (ϑ : ℝ), Q x → Q x' → configuration_space.agree_on_finset I x x' →
    f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = ϑ + scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ

namespace ClosedConfigurationModel
variable (R : ClosedConfigurationModel Q f)
def configuration_filtration_piece (x : configuration_space N) (β t : ℝ) : R.T.Sub Unit :=
  R.T.o ⊓ R.T.exists_uniform_valuation_bound_of_is_algebraic (Real.exp t * β) (R.U (x.eval_weighted_homogeneous_scale (Real.exp t)))
def difference_eq_sum_self_pairings (x : configuration_space N) (β : ℝ) : R.T.Sub Unit := R.T.subspace_sup (Set.range (R.configuration_filtration_piece x β))
def theta_subobject {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ) (b : ℝ) : R.T.Sub ρ :=
  int_102.Sub.is_unit_of_specialized_block_matrix s.v fun i => R.difference_eq_sum_self_pairings (s.x i) (b - s.β i)

end ClosedConfigurationModel

end Ari_102
