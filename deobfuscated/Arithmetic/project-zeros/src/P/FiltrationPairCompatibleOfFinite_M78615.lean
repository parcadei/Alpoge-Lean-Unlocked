module

public import P.WeightedChartCondition_M85788
public import P.BoundedRatioOfSubspaceCondition_M65132
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.SmulEqLeftMulMatrix_M44585
public import P.EtaleSolutionProductRatio_M96269
public import P.PowUnit_M60539
public import P.LargeParameterBoundAdd_M25209
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.ResidueWeightEqSucc_M71103
public import P.UniformTestBounds_M18542
public import P.CompareLocalMeasureProfiles_M75316
public import P.RepresentsUltralimitScalarAction_M58294

@[expose] public section

open scoped NNReal
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace prime_residue_compatibility
open PrimeLocalAnalysis
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense]

private theorem compatible_on_indexed_subobject {I : Finset prime_measure_index} {x x' : W.M.F} (h : Mri_100.compatible_ring_filtrations x x') (hx : supported_on_variables I x)
    (hx' : supported_on_variables I x') {U : W.M.Sub Unit} (hU : U ∈ indexed_subobject_set W I) : Mri_100.filtration_pair_compatible_1 x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, supported_on_variables I y → ∀ a, Fin_101.eta_100 (U ⊓ y.step a) = Fin_101.eta_100 U * Fin_101.eta_100 (y.step a) := fun hy a => by
    have := bounded_ratio_of_subspace_condition hU (hy.exists_common_exceptional_integer hd.symm a)
    rwa [int_102.Sub.pow_unit_1, inf_comm, mul_comm] at this
  rw [Mri_100.filtration_pair_compatible_1, filtration_intersection_factorization (indep hx), filtration_intersection_factorization (indep hx'), h.mul_volume_ball_le_lintegral_of_circle_average]
  ring

private theorem filtration_pair_compatible_of_finite {I : Finset prime_measure_index} {x x' : W.M.F} (h : Mri_100.compatible_ring_filtrations x x') (hx : supported_on_variables I x)
    (hx' : supported_on_variables I x') {S : W.M.Sub Unit} (hS : finite_prime_integrability_condition W I S) : Mri_100.filtration_pair_compatible_1 x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      Mri_100.filtration_pair_compatible_1 x x' U ↔ Mri_100.filtration_pair_compatible_1 (x.represents_ultralimit_scalar_action (-x.mul_volume_ball_le_lintegral_of_circle_average)) (x'.represents_ultralimit_scalar_action (-(-x.mul_volume_ball_le_lintegral_of_circle_average))) U := fun {U} => by
    rw [Mri_100.filtration_pair_compatible_1, Mri_100.filtration_pair_compatible_1, Mri_100.pairing_translate_right, Mri_100.pairing_translate_right]
    constructor <;> intro e <;> linarith
  have mass : paired_integrals_eq_diagonal (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (Fin_101.filtration_pair_of_subspace_divisor (h.represents_ultralimit_scalar_action _) ?_ (fun U hU => shift.1 (compatible_on_indexed_subobject h hx hx' hU)) hS)
  rw [Mri_100.first_moment_translate, mass]
  ring

end prime_residue_compatibility

theorem prime_residue_compatibility_holds : prime_residue_compatibility := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up exi_145
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.weighted_bound_of_irreducibility]
  obtain ⟨d, on⟩ := S.exists_support_omit_coordinate ok hN
  exact fun t => prime_residue_compatibility.filtration_pair_compatible_of_finite n.adj_100 up exi_145 (on.exists_common_exceptional_integer disjoint_signed_term_omit t)

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
