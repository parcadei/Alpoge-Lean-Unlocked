module
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.NormalizeEqSelfOfZero_M27767
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.BoundedParameterSetOfLoc_M68071
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L}

theorem satisfies_masked_bounds.projection_eq_zero_of_galois {u : h.W.M.F} (hu : satisfies_masked_bounds h u) : u.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact (h.W.eventual_residue_invariants hx).1

theorem satisfies_masked_bounds.preserved_under_nonneg_shift {u : h.W.M.F} (hu : satisfies_masked_bounds h u) : mem_polar_cone_1 u := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact mem_polar_cone_of_eventual_residue_model hx

theorem satisfies_masked_bounds.smul {u : h.W.M.F} (hu : satisfies_masked_bounds h u) (t : ℝ≥0) : satisfies_masked_bounds h (t • u) := by
  obtain ⟨x, hx, rfl⟩ := hu
  by_cases ht : t = 0
  · subst ht
    refine ⟨configuration_space.exists_bounded_local_ideal_expansion, ⟨∅, configuration_space.empty_configuration_filtration⟩, ?_⟩
    rw [MetricCone.nnreal_zero_smul]
    exact h.W.map_eq_zero_of_condition
  · refine ⟨x.eval_weighted_homogeneous_scale t, ?_, h.W.scale t x ht hx⟩
    obtain ⟨I, h_loc_23475⟩ := hx
    exact ⟨I, h_loc_23475.eval_weighted_homogeneous_scale (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem valuation_condition_of_local_1 {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) : satisfies_masked_bounds h (witt_lift_matrix_condition h.W Z) := by
  exact ⟨_, eventual_residue_model_of_local int_109, rfl⟩

theorem filtered_generators_condition (B : FilteredNilpotentGenerators) : satisfies_masked_bounds h (B.exi_106 h.W) := by
  have hg : admissible_permutation B.g.1 := B.g.2
  exact ⟨(configuration_space.finite_family_element ⊤ B.I).move B.g.1, (eventual_residue_model_top B.I).move hg, (h.W.configuration_map_equivariant B.g (eventual_residue_model_top B.I)).symm⟩

theorem satisfies_masked_bounds.symplectic_similitude_product_transport (hI : masked_coefficient_condition_1 h) (p : PadicComplexValuation L) {u u' : h.W.M.F} (hu : satisfies_masked_bounds h u) (hu' : satisfies_masked_bounds h u') :
    dist ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent u) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  rw [hI p x x' hx hx', normalize_eq_self_of_zero (h.W.eventual_residue_invariants hx).1, normalize_eq_self_of_zero (h.W.eventual_residue_invariants hx').1]

theorem satisfies_masked_bounds.dist_smul_image (hI : masked_coefficient_condition_1 h) (p : PadicComplexValuation L) {u u' : h.W.M.F} (hu : satisfies_masked_bounds h u)
    (hu' : satisfies_masked_bounds h u') (t : ℝ≥0) :
    dist ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t • u)) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t • u')) = t * dist u u' := by
  rw [(hu.smul t).symplectic_similitude_product_transport hI p (hu'.smul t), MetricCone.dist_smul_smul]

end com_125.Field.Quantitative_1
