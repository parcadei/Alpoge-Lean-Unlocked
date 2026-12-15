module
public import P.Full_M02596
import P.PrincipalPartBasisAndRank_M94333

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

namespace Full_1
variable (Z : Full_1)

theorem dyadic_valuation_eq {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedConfigurationModel configuration_space.EventualResidueModel (Z.Δ ℓ)) {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel)
    (hx' : x'.EventualResidueModel) (ϑ : ℝ) : Z.Δ ℓ (DerivationEmbeddingInvariance.exi_114 x x' ϑ) = Z.J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) := by
  rcases le_total 0 ϑ with h | h
  · exact MeasuredSubspaces.delta_interpolation_eq Z hℓ R hx hx' h
  rw [MeasuredSubspaces.radial_contraction_eq_add (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates hx hx',
    MeasuredSubspaces.radial_contraction_eq_add Z.model.combine_projector_height_bounds.exists_bihomogeneous_coordinates hx hx',
    MeasuredSubspaces.delta_interpolation_eq Z hℓ R hx' hx (neg_nonneg.2 h)]
theorem residue_model_of_closed_configuration {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedConfigurationModel configuration_space.EventualResidueModel (Z.Δ ℓ)) : configuration_measure_condition_2 configuration_space.EventualResidueModel (Z.Δ ℓ) := by
  intro I x x' ϑ hx hx' hc
  refine (Z.dyadic_valuation_eq hℓ R hx hx' ϑ).trans ?_
  rw [MeasuredSubspaces.trace_bound_functional_eq Z hx hx', Z.rep.dist_eq_configuration_dist eventual_residue_model_closure Z.model hx hx' hc]
theorem residue_configuration_rank {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedConfigurationModel configuration_space.EventualResidueModel (Z.Δ ℓ)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → configuration_space prime_measure_index) (b : κ → ℝ) (hx : ∀ i, (x i).EventualResidueModel) :
    R.T.exi_111 (R.T.exists_nsmul_mem_lattice_span (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.difference_eq_sum_self_pairings (x i) (b i))) =
      Fin_101.eta_100 (matrix_subspace v fun i => (Z.F (x i)).step (b i)) := by
  have h := MeasuredSubspaces.height_at_zero Z hℓ R (Z.residue_model_of_closed_configuration hℓ R) v hx b
  simp only [MeasuredSubspaces.prime_measure_scale_2, MeasuredSubspaces.weighted_matrix_height, zero_add] at h
  rwa [integral_matrix_block_compatibility]

end Full_1

end Ari_102
