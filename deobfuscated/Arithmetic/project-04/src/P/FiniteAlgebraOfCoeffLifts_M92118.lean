import P.DefinableCoordinateBounds_M63038
import P.ExistsMultipleOfEigenvalueMem_M31416
set_option autoImplicit false
namespace UniformPoints_1.IntermediateValuations_1.S
open Set IntermediateField
theorem finite_algebra_of_coeff_lifts (exists_monic_division_degree_bound : UniformBounds_1.tripotent_valuation_extension_condition) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (exists_bounded_specializations : UniformBounds_1.projective_box_power_comparison) (sub : UniformBounds_1.parabolic_automorphism_condition) (affine_lie_morphism_of_torsion_fixed : UniformBounds_1.general_type_transfer_of_specialization) : UniformPoints_1.S.general_type_transfer_of_coordinate_bounds := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fg fr π ρ σ _ _ _ β i p η w w' top le n definable_formula_forall_of_reindex nonarchimedean_sum_le_one_mul _ gt
  have : IsScalarTower k (adjoin F (range w')) L := .of_algebraMap_eq fun _ => rfl
  exact valuation_lifting_of_independent_triple exists_monic_division_degree_bound dvd_of_frequently_pow_dvd exists_bounded_specializations sub affine_lie_morphism_of_torsion_fixed fg fr top (fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))) (UniformBounds_1.PrimeToLevelCover.gen w')
    (fun O u m h o => exists_multiple_of_eigenvalue_mem u m β (fun l => h (i (some o) l)) (fun l => h (i none l)) n) definable_formula_forall_of_reindex (fun q => nonarchimedean_sum_le_one_mul (q.map' (f := (adjoin F (range w')).val) Subtype.val_injective)) gt
end UniformPoints_1.IntermediateValuations_1.S
