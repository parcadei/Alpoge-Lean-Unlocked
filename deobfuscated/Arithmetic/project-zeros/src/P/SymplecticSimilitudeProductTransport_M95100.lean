module

public import P.SatisfiesMaskedBounds_M82434
public import P.NormalizeEqSelfOfZero_M27767
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.BoundedParameterSetOfLoc_M68071

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

variable {A : DenseRationalPlaceSystem}

theorem satisfies_masked_bounds.projection_eq_zero_of_galois {u : A.M.F} (h : satisfies_masked_bounds A u) : u.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  obtain ⟨x, hx, rfl⟩ := h
  exact (A.toNormalizedMeasureAction.eventual_residue_invariants hx).1

theorem satisfies_masked_bounds.smul {u : A.M.F} (h : satisfies_masked_bounds A u) (t : ℝ≥0) : satisfies_masked_bounds A (t • u) := by
  obtain ⟨x, hx, rfl⟩ := h
  by_cases ht : t = 0
  · subst ht
    refine ⟨configuration_space.exists_bounded_local_ideal_expansion, ⟨∅, configuration_space.empty_configuration_filtration⟩, ?_⟩
    rw [MetricCone.nnreal_zero_smul]
    exact A.toNormalizedMeasureAction.map_eq_zero_of_condition
  · refine ⟨x.eval_weighted_homogeneous_scale t, ?_, A.toNormalizedMeasureAction.scale t x ht hx⟩
    obtain ⟨I, h_loc_23475⟩ := hx
    exact ⟨I, h_loc_23475.eval_weighted_homogeneous_scale (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem valuation_condition_of_local_1 {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) : satisfies_masked_bounds A (witt_lift_matrix_condition A.toNormalizedMeasureAction Z) := by
  exact ⟨_, eventual_residue_model_of_local int_109, rfl⟩

theorem filtered_generators_condition (B : FilteredNilpotentGenerators) : satisfies_masked_bounds A (B.exi_106 A.toNormalizedMeasureAction) := by
  have hg : admissible_permutation B.g.1 := B.g.2
  exact ⟨(configuration_space.finite_family_element ⊤ B.I).move B.g.1, (eventual_residue_model_top B.I).move hg, (A.toNormalizedMeasureAction.configuration_map_equivariant B.g (eventual_residue_model_top B.I)).symm⟩

theorem satisfies_masked_bounds.symplectic_similitude_product_transport (hI : masked_coefficient_condition_1 A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : satisfies_masked_bounds A u) (h' : satisfies_masked_bounds A u') :
    dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent u) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨x', hx', rfl⟩ := h'
  rw [hI ℓ x x' hx hx', normalize_eq_self_of_zero (A.toNormalizedMeasureAction.eventual_residue_invariants hx).1, normalize_eq_self_of_zero (A.toNormalizedMeasureAction.eventual_residue_invariants hx').1]

theorem satisfies_masked_bounds.dist_smul_image (hI : masked_coefficient_condition_1 A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : satisfies_masked_bounds A u)
    (h' : satisfies_masked_bounds A u') (t : ℝ≥0) :
    dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (t • u)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (t • u')) = t * dist u u' := by
  rw [(h.smul t).symplectic_similitude_product_transport hI ℓ (h'.smul t), MetricCone.dist_smul_smul]

end com_125
