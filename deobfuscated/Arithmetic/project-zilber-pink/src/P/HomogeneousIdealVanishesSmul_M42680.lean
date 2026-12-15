module

public import P.ExistsResidueSpecialization_M99512

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeDensity_6
open MetricCone Had_100

variable {K : Type} [Field K] {M N : Fin_101.{0} K}

section Hom
variable {Γ : Type} [Group Γ] {a : AdmissibleSubobjectAction Γ M} {b : AdmissibleSubobjectAction Γ N} (i : AdmissibleActionHom a b)
theorem isometry_adjoint_action_1 : Isometry i.adjoint_sub_eq_smul_imaginary_unit := induced_map_isometry _ _
theorem embedding_dist_eq (x y : M.F) : dist (i.adjoint_sub_eq_smul_imaginary_unit x) (i.adjoint_sub_eq_smul_imaginary_unit y) = dist x y := (isometry_adjoint_action_1 i).dist_eq x y
theorem adjoint_preserves_pairing (x y : M.F) : matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit x) (i.adjoint_sub_eq_smul_imaginary_unit y) = matrix_family_bilinear_form x y := map_preserves_bilinear_form_1 _ _ x y
theorem integrality_test_transfer (x : M.F) : isi_100 (i.adjoint_sub_eq_smul_imaginary_unit x) = isi_100 x := map_preserves_integral_test _ _ x
theorem rank_bound_of_infinite_field (x y : M.F) : i.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ y) = i.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ i.adjoint_sub_eq_smul_imaginary_unit y := map_binary_sum _ _ x y
theorem homogeneous_ideal_vanishes_smul (t : ℝ≥0) (x : M.F) : i.adjoint_sub_eq_smul_imaginary_unit (t • x) = t • i.adjoint_sub_eq_smul_imaginary_unit x := map_cone_smul _ _ t x
theorem action_preserves_projection (x : M.F) : (i.adjoint_sub_eq_smul_imaginary_unit x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := cone_map_preserves_coordinate _ _ x
theorem embedding_weight_eq (A : ℝ≥0) (x : M.F) : i.adjoint_sub_eq_smul_imaginary_unit (x.prime_weight_bound_of_uniform_estimate A) = (i.adjoint_sub_eq_smul_imaginary_unit x).prime_weight_bound_of_uniform_estimate A := map_prime_weight _ _ A x
theorem embedding_matrix_condition_iff {x y z : M.F} : Mri_100.weighted_witt_matrix_condition (i.adjoint_sub_eq_smul_imaginary_unit x) (i.adjoint_sub_eq_smul_imaginary_unit y) (i.adjoint_sub_eq_smul_imaginary_unit z) ↔ Mri_100.weighted_witt_matrix_condition x y z :=
  map_weighted_matrix_condition _ _
theorem dist_prime_weight_invariant (A : ℝ≥0) (x : M.F) : dist (i.adjoint_sub_eq_smul_imaginary_unit x) ((i.adjoint_sub_eq_smul_imaginary_unit x).prime_weight_bound_of_uniform_estimate A) = dist x (x.prime_weight_bound_of_uniform_estimate A) := by
  rw [← embedding_weight_eq, embedding_dist_eq]
end Hom

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
theorem projective_weight_map (i : AdmissibleActionHom a b) (z : OnePoint (ZMod p) → M.F) : projective_family_weight_2 (fun s => i.adjoint_sub_eq_smul_imaginary_unit (z s)) = projective_family_weight_2 z :=
  rank_transfer_of_unit_bound _ _ z
theorem pairing_map_eq (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a) : (X.coordinate_le_of_le i).equivariant_pairing_2 = i.adjoint_sub_eq_smul_imaginary_unit X.equivariant_pairing_2 := by
  simp [EquivariantVectorCovectorFamily.equivariant_pairing_2, projective_residue_value_3, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, measure_hom_of_singleton_bounds]
theorem specialization_preserved_by_inclusion (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a) : (X.coordinate_le_of_le i).exists_aeval_compatible_specialization = X.exists_aeval_compatible_specialization := by
  simp [EquivariantVectorCovectorFamily.exists_aeval_compatible_specialization, pairing_map_eq, integrality_test_transfer]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem transport_covector_eq_adjoint (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a) : (X.coordinate_le_of_le i).V' = i.adjoint_sub_eq_smul_imaginary_unit X.V' :=
  (rank_bound_of_infinite_field i _ _).symm
end Ari_102.PrimeLocalAnalysis.PrimeDensity_6
