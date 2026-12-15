module
public import P.ExponentLeTotalDegreeOfMemSupport_M56336

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RankOneRootRelations

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem two_pow_le_frame_bound (g : ℕ) : 2 ^ g ≤ genus_height_cutoff g := by
  unfold genus_height_cutoff
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

private theorem two_pow_le_lattice_bound (g : ℕ) : 2 ^ g ≤ genus_degree_cutoff g := by
  unfold genus_degree_cutoff
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem theta_value_complexity_bound (hM : 0 < M) {C : ℕ} (h_mem_816 : fourier_vanishing_criterion_1 g M C) (hC : 1 ≤ C)
    (a : Der_100 g M) :
    matrix_function_level_condition (polynomial_complexity_bound_of_functions g M 1 (2 ^ g) 0 C 1) M 1 fun τ => theta_value_at_level M τ a := by
  refine rational_polynomial_subalgebra_relation hM h_mem_816 hC le_rfl le_rfl one_pos _ (theta_constant M a) (fun κ => modular_polynomial_index κ a)
    (derivation_matrix_mem M a) (fun x => by rw [theta_coordinate_apply, pow_one]) (fun Γ => ?_)
    fun κ => (theta_constant_polynomial_bounds hM (κ.1 a)).matrix_bounds_residue_pow_smul hM _
  rw [theta_constant_transform hM, Nat.cast_one, one_smul]

theorem derivation_divergence_bound (hM : 0 < M) {C : ℕ} (h_mem_816 : fourier_vanishing_criterion_1 g M C) (hC : 1 ≤ C)
    (f : Frame g M) :
    matrix_function_level_condition (polynomial_complexity_bound_of_functions g M (height_exponent g) (genus_height_cutoff g) (bombieri_height_bound g) C (M ^ (2 * lattice_pair_comparison g))) M (matrix_size_bound_3 g)
      fun τ => derivation_divergence M τ f := by
  refine rational_polynomial_subalgebra_relation (k := matrix_size_bound_3 g) hM h_mem_816 hC (by unfold matrix_size_bound_3; omega) (two_pow_le_frame_bound g)
    (pow_pos hM _) _ (frame_index M f) (fun κ => ((M : ℂ) ^ (2 * lattice_pair_comparison g)) • twist_frame κ f)
    (frame_index_mem_subalgebra M f) (frame_index_apply M f) (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, modular_frame_eq_index hM, Nat.cast_pow]
  · rw [twist_frame, smul_comm]
    exact (polynomial_matrix_bounds_scaled_frame hM (κ.1 ∘ f)).matrix_bounds_residue_pow_smul hM _

theorem theta_matrix_value_bound (hM : 0 < M) {C : ℕ} (h_mem_816 : fourier_vanishing_criterion_1 g M C) (hC : 1 ≤ C)
    (E : Fin g → Der_100 g M) :
    matrix_function_level_condition (polynomial_complexity_bound_of_functions g M (g + 2) (genus_degree_cutoff g) (bombieri_dimension_constant g) C (M ^ g)) M (g + 2)
      fun τ => theta_matrix_value M τ E := by
  refine rational_polynomial_subalgebra_relation hM h_mem_816 hC (by omega) (two_pow_le_lattice_bound g) (pow_pos hM _) _ (rank_index_polynomial M E)
    (fun κ => ((M : ℂ) ^ g) • characteristic_polynomial_index κ E) (rank_index_mem_subalgebra M E) (theta_matrix_polynomial_eval M E)
    (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, modular_rank_eq_index_polynomial hM, Nat.cast_pow]
  · rw [characteristic_polynomial_index, smul_comm]
    exact (scaled_rank_polynomial_bounds hM (κ.1 ∘ E)).matrix_bounds_residue_pow_smul hM _

end w_arith.AbelianHeights_1.RankOneRootRelations
