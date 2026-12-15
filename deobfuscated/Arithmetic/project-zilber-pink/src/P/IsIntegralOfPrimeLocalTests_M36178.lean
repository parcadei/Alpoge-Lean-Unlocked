import P.ExistsUniformAdjointResidualBound_M70619
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.analytic_derivative_condition_6
open Matrix finite_scale_index.IsHypersurfacePresentation

theorem isi_100 (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ} (hn : D.lie_subspace_compatible U y) {w : complex_coordinate_condition D.n ℚ}
    (h : ∀ s ∈ U, ad D.L ℚ s *ᵥ w ∈ U) : w ∈ U ⊔ D.exists_common_valuation_denominator U := by
  obtain ⟨N, p, k⟩ := (count_le_succ_height_mul_pi D U y hn).1
  obtain ⟨d, A, _, q, e, -⟩ := exists_common_denominator_pair w w
  obtain ⟨b, evr_100, blm_100⟩ := k A
  rw [← nat_smul_mem_iff_of_pos q, ← nat_smul_mem_iff_of_pos p, ← e, ← add_sub_cancel (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) (_ • _)]
  refine Submodule.add_mem_sup evr_100 (L.mem_matrix_centralizer_iff.2 fun s a => local_approximation_bound.eq_zero_of_residue_pairings hn ?_ fun t c => ?_)
  · rw [mulVec_sub, e, mulVec_smul, mulVec_smul]
    exact sub_mem (U.smul_mem _ (U.smul_mem _ (h s a))) (hn.2.1 s a _ evr_100)
  rw [L.ad_skew_adjoint, blm_100 _ (hn.2.1 s a t c), neg_zero]

theorem curve_point_bound_of_auxiliary_bounds (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : integer_exponent_data) : curve_point_bound_3 := by
  intro D T σ x' x u U U' B m ht hg hx' lie_comparison_of_sequence_inclusion ht' mono
  obtain ⟨u', w, -⟩ := (m0 D T σ x' x u m).1
  have key : ∀ a ∈ U', ∀ y ∈ variable_degree_and_coeff_le (U ⊔ D.exists_common_valuation_denominator U), ad D.L period_map_absolute_value_bound (rational_matrix_bound_base u *ᵥ skew_adjoint_of_hermitian_contraction a) *ᵥ y ∈ variable_degree_and_coeff_le U := fun a k y l => by
    obtain ⟨_, c, δ, h, e⟩ := mono a k
    rw [w.h.adjoint_matrix_eq w.i, adjoint_reduction_eq, e, map_sum, Matrix.mul_sum, Matrix.sum_mul, sum_mulVec]
    refine sum_mem fun i _ => ?_
    have : ∀ N, ∃ β ∈ D.norm_kronecker_eq_mul 3, arithmeticAction_1 β x ∈ D.analytic_sequence_of_auxiliary_hypotheses U x ∧ (0 < N → ConjugatePeriodLattice N (u N * (δ i).1) (β.1 * u N)) := fun N => by
      rcases N.eq_zero_or_pos with rfl | p
      · exact ⟨1, one_mem _, (local_approximation_bound.one_matrix_action x).symm ▸ hg.1, fun p => absurd p (lt_irrefl 0)⟩
      obtain ⟨_, a, v, m₁, r⟩ := lie_comparison_of_sequence_inclusion N p _ ((h i).2 x' hx')
      obtain ⟨β, b, rfl, s⟩ := (m0 D T σ x' x u m).2.1 _ (h i).1 _ v m₁
      exact ⟨β, b, a, fun _ => conjugate_period_lattice_trans (conjugate_period_lattice_mul (is_symm_congr r) conjugate_period_lattice_refl) (s N p)⟩
    choose β evr_100 blm_100 def_100 using this
    have e := map_ad_mul_transform def_100
    rw [surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform] at e
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, map_sub, map_rat_matrix_one, mul_sub, mul_one, sub_mul, inv_height_bound_iff_mul_mem, e,
      mul_assoc, w.i, mul_one, ← assemble_one_eq_one, ← matrix_bound_map_sub]
    refine (variable_degree_and_coeff_le U).smul_of_tower_mem _ (mul_le' (fun a k => ?_) y l)
    rw [← constant_sequence_embedding, ← matrix_limit_mul_vec]
    refine log_derivative_mem_of_eventually_mem fun N => ?_
    obtain ⟨s, s1, z, map_zeta_ratio_inv_action, e⟩ := Submodule.mem_sup.1 k
    obtain ⟨f1, f2⟩ := c2 D U x _ (evr_100 N) ht (hg.2 _ (evr_100 N) (blm_100 N))
    rw [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (((β N).1 - 1) *ᵥ a) = inv_height_bound_iff_mul_mem (β N) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a by
      rw [sub_mulVec, one_mulVec, inv_height_bound_iff_mul_mem, ← int_mul_vec_cast_rat]; exact funext fun _ => Int.cast_sub _ _, ← e, mulVec_add, f2 z map_zeta_ratio_inv_action,
      add_sub_add_right_eq_sub]
    exact sub_mem (f1.le ⟨s, s1, rfl⟩) s1
  refine finite_prefix_permutation_of_congruence w.c (((lie_normalizer_reduction_1 D U' x').2 ht').2.1.ge.trans (Submodule.span_le.2 ?_ :
    _ ≤ (((variable_degree_and_coeff_le U).comap (rational_matrix_bound_base u).mulVecLin).restrictScalars ℚ).comap skew_adjoint_of_hermitian_contraction))
  rintro _ ⟨a, k, b, l, rfl⟩
  show rational_matrix_bound_base u *ᵥ skew_adjoint_of_hermitian_contraction _ ∈ variable_degree_and_coeff_le U
  rw [← skew_adjoint_equivariant, ← adjoint_reduction_eq, w.h.exists_integral_commutator_expansion]
  refine key a k _ fun φ => isi_100 count_le_succ_height_mul_pi ht.1 fun s c => ?_
  rw [← map_mul_vec_eq_mul_vec_map, ← adjoint_reduction_eq, L.ad_mul_vec_eq_neg_swap]
  exact neg_mem (key b l _ (mem_scalar_extension_iff.2 (Submodule.mem_sup_left c))) φ

end finite_scale_index.fib_100.analytic_derivative_condition_6
