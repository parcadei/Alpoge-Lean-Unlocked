import P.CompatibilityOfLocalConditions_M57935
import P.DistLeOfRareResidueError_M68301
set_option autoImplicit false

namespace UniformBounds_1.ValuationFamily

theorem uniform_intermediate_valuation_bound_1 : UniformBounds_1.valued_extension_of_parabolic_elimination := fun dvd_of_frequently_pow_dvd sub down lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ _ fg evaluate_at exists_monic_division_degree_bound sj lo c r gt =>
  transcendence_basis_specialization_step φ sj c dvd_of_frequently_pow_dvd sub down lift fg evaluate_at exists_monic_division_degree_bound lo r gt
theorem uniform_subfield_valuation_estimate : UniformBounds_1.uniform_rational_points_of_valued_extension := by
  intro sub transcendence_basis_specialization_step k Ω R _ _ _ _ _ _ _ _ fg tr O S _ _ φ sj lo c ⟨t, ht⟩ total_degree_aeval_le_sq gt
  obtain ⟨-, n, w, -, -, -, exists_approximation_of_norm_lt, -⟩ := id gt
  obtain ⟨u, y, bu, exists_monic_division_degree_bound⟩ := exists_lift_of_transcendence_basis φ sj c lo tr ht total_degree_aeval_le_sq exists_approximation_of_norm_lt
  exact transcendence_basis_specialization_step k Ω R S Unit (Fin n) u y () O φ (fun j => (j.2 rfl).elim) fg bu exists_monic_division_degree_bound sj lo c (fun j => (j.2 rfl).elim) (ext sub _ gt)

end UniformBounds_1.ValuationFamily
