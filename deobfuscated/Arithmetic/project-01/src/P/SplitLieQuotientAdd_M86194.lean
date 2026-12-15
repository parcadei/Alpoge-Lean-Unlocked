import P.DisjointAverageNormDistBounds_M20993
import P.ExistsBoundedRadicalCertificate_M52370

set_option autoImplicit false
noncomputable section
open Complex Polynomial
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace vector_submodule_of_matrix

def forget_continuity_hom (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S :=
  AlgHom.mk' ContinuousLinearMap.toLinearMapRingHom fun _ _ => rfl

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem operator_transform_commute (n : ℕ) (T : S →L[ℂ] S) : exists_combined_theta_data n (zpow_mul_mem_padic_int_iff T) = zpow_mul_mem_padic_int_iff (exists_combined_theta_data n T) := by
  show exists_combined_theta_data n (forget_continuity_hom S T) = forget_continuity_hom S (exists_combined_theta_data n T)
  simp only [exists_combined_theta_data, thi_100, map_sum, map_smul, aeval_algHom_apply]
theorem analytic_order_condition_map {n : ℕ} {T : S →L[ℂ] S} (h : analytic_order_condition n T) : analytic_order_condition n (zpow_mul_mem_padic_int_iff T) :=
  (aeval_algHom_apply (forget_continuity_hom S) T _).trans ((congrArg (forget_continuity_hom S) h).trans (map_zero _))
theorem differential_height_of_coordinates {T X : S →L[ℂ] S} {c : ℂ} (h : DifferentialHeightData T X c) : DifferentialHeightData (zpow_mul_mem_padic_int_iff T) (zpow_mul_mem_padic_int_iff X) c := by
  have a : forget_continuity_hom S (T * X - X * T) = forget_continuity_hom S (c • X) := congrArg (forget_continuity_hom S) h
  rw [map_sub, map_mul, map_mul, map_smul] at a
  exact a
theorem lefschetz_triple_map {L Λ h : S →L[ℂ] S} (s : LefschetzTriple L Λ h) : LefschetzTriple (zpow_mul_mem_padic_int_iff L) (zpow_mul_mem_padic_int_iff Λ) (zpow_mul_mem_padic_int_iff h) := by
  have a := congrArg (forget_continuity_hom S) s.lefschetz_commutator
  rw [map_sub, map_mul, map_mul] at a
  exact ⟨a, differential_height_of_coordinates s.hL, differential_height_of_coordinates s.hΛ, s.nil.map (forget_continuity_hom S)⟩
theorem complex_height_decomposition (P : ComplexOperatorData S) : zpow_mul_mem_padic_int_iff P.T = zpow_mul_mem_padic_int_iff P.N + I • (zpow_mul_mem_padic_int_iff P.L - zpow_mul_mem_padic_int_iff P.Λ) := by
  show forget_continuity_hom S (P.N + I • (P.L - P.Λ)) = forget_continuity_hom S P.N + I • (forget_continuity_hom S P.L - forget_continuity_hom S P.Λ)
  rw [map_add, map_smul, map_sub]
theorem split_lie_quotient_add_2 {x x' y y' : S →L[ℂ] S} (a : SplitLieQuotient (zpow_mul_mem_padic_int_iff x) (zpow_mul_mem_padic_int_iff x')) (b : SplitLieQuotient (zpow_mul_mem_padic_int_iff y) (zpow_mul_mem_padic_int_iff y')) :
    SplitLieQuotient (zpow_mul_mem_padic_int_iff (x + y)) (zpow_mul_mem_padic_int_iff (x' + y')) := fun u v => split_lie_quotient_add a b u v
theorem split_quotient_mul_reverse {x x' y y' : S →L[ℂ] S} (a : SplitLieQuotient (zpow_mul_mem_padic_int_iff x) (zpow_mul_mem_padic_int_iff x')) (b : SplitLieQuotient (zpow_mul_mem_padic_int_iff y) (zpow_mul_mem_padic_int_iff y')) :
    SplitLieQuotient (zpow_mul_mem_padic_int_iff (x * y)) (zpow_mul_mem_padic_int_iff (y' * x')) := fun u v => matrix_map_action_mul_1 a b u v

end vector_submodule_of_matrix

open vector_submodule_of_matrix in
theorem continuous_matrix_of_differential : height_data_analytic_differential_condition → eq_zero_of_commute_lefschetz_negative_weight → continuous_matrix_condition_1 := by
  intro A1 A2 S _ _ P h
  have index_mem : P.N ∈ P.hypersurface_bound_of_jacobian := Algebra.subset_adjoin (by simp)
  have left_mul_linear_map : P.L ∈ P.hypersurface_bound_of_jacobian := Algebra.subset_adjoin (by simp)
  have h_mem_1086 : P.Λ ∈ P.hypersurface_bound_of_jacobian := Algebra.subset_adjoin (by simp)
  have affine_combination_mem_target : P.T ∈ P.hypersurface_bound_of_jacobian := add_mem index_mem (P.hypersurface_bound_of_jacobian.smul_mem (sub_mem left_mul_linear_map h_mem_1086) I)
  have mul_height_le_exp_of_log_height : P.h ∈ P.hypersurface_bound_of_jacobian := h.sl.lefschetz_commutator ▸ sub_mem (mul_mem left_mul_linear_map h_mem_1086) (mul_mem h_mem_1086 left_mul_linear_map)
  have image_mem_target : SplitLieQuotient (zpow_mul_mem_padic_int_iff P.T) (zpow_mul_mem_padic_int_iff P.T) := by
    rw [complex_height_decomposition]; exact split_lie_quotient_combination h.normal_split_quotient h.lattice_split_quotient
  obtain ⟨h_arg_7422, -, h_loc_21055⟩ := ((A1 (S →L[ℂ] S) P.n P.T).2.1 (fun x x' => x ∈ P.hypersurface_bound_of_jacobian ∧ x' ∈ P.hypersurface_bound_of_jacobian ∧ SplitLieQuotient (zpow_mul_mem_padic_int_iff x) (zpow_mul_mem_padic_int_iff x')) P.T
    ⟨one_mem _, one_mem _, fun _ _ => rfl⟩ ⟨affine_combination_mem_target, affine_combination_mem_target, image_mem_target⟩
    (fun x x' y y' a b => ⟨⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, split_lie_quotient_add_2 a.2.2 b.2.2⟩,
      ⟨mul_mem a.1 b.1, mul_mem b.2.1 a.2.1, split_quotient_mul_reverse a.2.2 b.2.2⟩⟩)
    fun c x x' a => ⟨P.hypersurface_bound_of_jacobian.smul_mem a.1 _, P.hypersurface_bound_of_jacobian.smul_mem a.2.1 _, fun u v => split_lie_quotient_real_smul c a.2.2 u v⟩).2
  have is_semisimple_ad_of_commuting : P.σ * P.σ = 1 := ((A1 (S →L[ℂ] S) P.n P.T).2.2.1 h.transfer_invariant_valuation_predicate).2.2.2.2.1
  obtain ⟨decode_assignment, -, E2, -⟩ := A1 (Module.End ℂ S) P.n (zpow_mul_mem_padic_int_iff P.T)
  obtain ⟨-, -, -, -, s, -, s2, s1, -⟩ := E2 (analytic_order_condition_map h.transfer_invariant_valuation_predicate)
  have s0 := fun X c => (decode_assignment (zpow_mul_mem_padic_int_iff P.T) X c).2
  have h_loc_2624 : exists_combined_theta_data P.n (zpow_mul_mem_padic_int_iff P.T) = zpow_mul_mem_padic_int_iff P.σ := operator_transform_commute _ _
  rw [h_loc_2624] at s s2 s1 s0
  have sl := lefschetz_triple_map h.sl
  obtain ⟨⟨r1, r2, add_le_mul_add_div⟩, ⟨tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298, exponent_table⟩, mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds⟩ := prime_specialization_of_uniformizer (c := P.bounded_polynomial_projection) (p := P.exists_real_invertible_intertwiner) (q := P.disjoint_average_norm_dist_bounds) (d' := P.d')
    (p' := P.complex_linear_endomorphism) (q' := P.complex_endomorphism) sl.lefschetz_commutator sl.hΛ (h.operators_commute.map (forget_continuity_hom S)) (h.commute_generators.map (forget_continuity_hom S)) h.sq h.LocalMatrixAlgebraData h.hd rfl h.Non_101 rfl rfl (complex_height_decomposition P)
    rfl rfl rfl (fun Z c w => A2 _ _ _ _ Z 2 sl c (w.trans (congrArg (fun t : ℂ => t • Z) (by norm_num)))) s s0
    (fun X w => (s1 X w).2.2) (fun X w => (s2 X w).2.2) h.normal_split_quotient h.d_skew_adjoint
  refine ⟨r1, r2, add_le_mul_add_div, h_loc_21055, is_semisimple_ad_of_commuting, h_arg_7422, mul_height_le_exp_of_log_height, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298, exponent_table, mul_pow_add_sq_le, polynomial_comparison, fun y hy => ?_, diff_integral_of_matrix_bounds⟩
  refine Algebra.adjoin_induction (p := fun y _ => ∃ y' ∈ P.hypersurface_bound_of_jacobian, SplitLieQuotient (zpow_mul_mem_padic_int_iff y) (zpow_mul_mem_padic_int_iff y')) (fun x hx => ?_) (fun r => ?_)
    (fun x y _ _ a b => ?_) (fun x y _ _ a b => ?_) hy
  · rcases hx with rfl | rfl | rfl
    exacts [⟨_, index_mem, h.normal_split_quotient⟩, ⟨_, h_mem_1086, h.lattice_split_quotient⟩, ⟨_, left_mul_linear_map, h.lattice_split_quotient.symm⟩]
  · rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨(starRingEnd ℂ r) • 1, P.hypersurface_bound_of_jacobian.smul_mem (one_mem _) _, fun u v => split_lie_quotient_complex_smul r matrix_map_identity_action u v⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨x' + y', add_mem m m', split_lie_quotient_add_2 a b⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨y' * x', mul_mem m' m, split_quotient_mul_reverse a b⟩

end ProjectiveVarieties_1.centralizes_rational_vector
