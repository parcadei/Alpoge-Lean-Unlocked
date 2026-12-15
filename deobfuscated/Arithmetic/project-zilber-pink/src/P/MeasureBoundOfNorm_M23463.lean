import P.ContDiffAtSmulFderivApply_M81986
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M44838
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SeparatingCoordinateFamily
open Matrix Complex finite_scale_index.L
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings deriv_div_sub_of_eigenvectors zilber_pink_height_conjecture scale_dominance_valuation_extension matrix_measure_condition_3)
section
variable {n : ℕ} {L : IntegralLieBracket n} {y b b' : complex_coordinate_condition n ℝ} {N : Seminorm ℝ (complex_coordinate_condition n ℝ)} {t : transform_compatible n ℝ}
end
theorem measure_bound_of_norm (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) : matrix_measure_condition_3 := fun n => ⟨32 * (16 * (n + 1)) ^ 2, by positivity, fun D hn t y ⟨r, _, ty, hy⟩ => by
  have h := mem_homogeneous_system_1 hy
  obtain ⟨N, m⟩ := exists_normalized_weight_coordinates h
  obtain ⟨β₀, evr_100, blm_100⟩ := permuted_coordinate_valuation_gap (fiber_matrix_pos_def h) (LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id)
  refine ⟨_, (Submodule.finrank_mono (inf_le_left (b := LinearMap.eqLocus (t.map ofReal).mulVecLin .id))).trans (dim hy).le,
    fun o => Eq.trans (by rw [inf_eq_left.2 fun v _ => by simp [o]]) (dim hy), ?_⟩
  replace evr_100 : ∀ ξ, ξ ∈ Set.range β₀ ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := evr_100
  generalize Module.finrank ℂ ↥(LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id) = d
    at β₀ evr_100 blm_100 ⊢
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 * (n + 1) := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hK
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have K0 : 16 ≤ K := by linarith
  have K1 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have c0 : ((32 * (16 * (n + 1)) ^ 2 : ℕ) : ℝ) = 32 * K ^ 2 := by rw [hK]; push_cast; rfl
  obtain ⟨β, hβ⟩ : ∃ β : (Fin d → ℂ) →L[ℂ] complex_coordinate_condition D.n ℂ, ∀ a, β ((K : ℂ) • a) = β₀ a := ⟨(K : ℂ)⁻¹ • β₀, fun a => by
    rw [ContinuousLinearMap.smul_apply, map_smul, inv_smul_smul₀ K1]⟩
  have weierstrass_invariants_and_torsion_mem : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := fun ξ => Iff.trans
    ⟨fun ⟨a, e⟩ => ⟨(K : ℂ)⁻¹ • a, by rw [← hβ, smul_inv_smul₀ K1, e]⟩, fun ⟨a, e⟩ => ⟨_, (hβ a).trans e⟩⟩ (evr_100 ξ)
  obtain ⟨R, local_pair_relation, maximal_valuation_difference⟩ : ∃ R : (Fin d → ℂ) →+ complex_coordinate_condition D.n ℝ, (∀ a, subset_polynomial D.L y (R a)) ∧ ∀ a, Lie.hermitian_pairing_eq_twice_norm_sq D.L y (R a) = β a :=
    ⟨AddMonoidHom.mk' (fun a i => (β a i).re) fun a b => by rw [map_add]; rfl,
      forall_and.1 fun a => recover_negative_eigenvector_from_real_part (negative_eigenvector_of_projection_fixed h ((weierstrass_invariants_and_torsion_mem _).1 ⟨a, rfl⟩).1)⟩
  have xj : ∀ {a b}, Lie.hermitian_pairing_eq_twice_norm_sq D.L y a = Lie.hermitian_pairing_eq_twice_norm_sq D.L y b → a = b := fun {a b} e => by rw [← real_part_pairing_eq_1 y a, e, real_part_pairing_eq_1]
  have has_prescribed_valuation_weights_1 : ∀ a, ‖a‖ ^ 2 ≤ 2 * K ^ 2 * N (R a) ^ 2 ∧ 16 * N (R a) ≤ ‖a‖ := fun a => by
    obtain ⟨a, rfl⟩ : ∃ a', a = (K : ℂ) • a' := ⟨_, (smul_inv_smul₀ K1 a).symm⟩
    obtain ⟨p, q⟩ := blm_100 a
    rw [← hβ, ← maximal_valuation_difference, m.hermitian_pairing_eq_twice_norm_sq h (local_pair_relation _)] at p q
    rw [norm_smul, Complex.norm_of_nonneg (by linarith)]
    have l : 128 * (D.n : ℝ) ≤ K ^ 2 := by nlinarith [(Nat.cast_le (α := ℝ)).2 hn]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg K)],
      le_of_sq_le_sq_4 (by nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg ‖a‖)])⟩
  have has_prime_valuation_power_bound : ∀ a ∈ Metric.ball 0 1, N (R a) ≤ 1 / 4 := fun a ha => by linarith [(has_prescribed_valuation_weights_1 a).2, mem_ball_zero_iff.1 ha]
  refine ⟨β, fun a => normalized_coordinate_ratio D.L y (R a), weierstrass_invariants_and_torsion_mem, fun a ha => ?_, ⟨by rw [map_zero]; exact (block_diagonal_adjoint_zero h).2.symm, fun x hx l => ?_⟩,
    fun a ha => ?_⟩
  · obtain ⟨k, d1⟩ := m.cont_diff_at_smul_fderiv_apply h (local_pair_relation a) (has_prime_valuation_power_bound a ha)
    have hx := (period_uniformization_of_block_mem hy k).1
    have e := cayley_transform_of_fixed r.1.2 ty k
    rw [xj ((hermitian_lift_equivariant r.1.2 ty).symm.trans ((maximal_valuation_difference a).symm ▸ ((weierstrass_invariants_and_torsion_mem _).1 ⟨a, rfl⟩).2))] at e
    refine ⟨⟨hx, (cayley_transform_eq_iff k).2 e⟩, (normalized_pairing_eq h k).trans (maximal_valuation_difference a), fun b hb => ?_⟩
    obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := m.exists_eval_growth_lipschitz h (local_pair_relation b) (has_prime_valuation_power_bound b hb) (local_pair_relation a) (has_prime_valuation_power_bound a ha)
    obtain ⟨exi_119, exists_affine_fourth_power_repr⟩ := has_prescribed_valuation_weights_1 (b - a)
    obtain ⟨N', m'⟩ := exists_normalized_weight_coordinates (mem_homogeneous_system_1 hx)
    have s : N' (y - normalized_coordinate_ratio D.L y (R a)) ≤ 1 := (le_of_sq_le_sq_4 ((m'.sq _).trans (((norm_lt_one_of_trace_bounds D y hy).2.2.1 _ hx).2.2.1.symm.trans
      (m.sq _).symm)).le).trans (by linarith)
    have u := (m.power_series_map_of_derivations (normalized_coordinate_ratio D.L y (R a)) (normalized_coordinate_ratio D.L y (R b) - normalized_coordinate_ratio D.L y (R a))).trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (show _ ≤ (2 : ℝ) by linarith) 4) (pow_le_pow_left₀ (apply_nonneg _ _) exists_square_decomposition_of_quartic 2) (sq_nonneg _) (by positivity))
    have v := (pow_le_pow_left₀ (apply_nonneg _ _) l1 2).trans ((m.sq _).trans_le ((m'.power_series_map_of_derivations y _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show _ ≤ (2 : ℝ) by linarith) 4) (sq_nonneg _))))
    rw [← map_sub] at u v
    rw [← m'.sq] at u
    rw [c0, norm_sub_rev, show deriv_div_sub_of_eigenvectors D _ _ = _ from (m'.sq _).symm]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left v (sq_nonneg K)],
      by nlinarith [pow_le_pow_left₀ (by positivity) exists_affine_fourth_power_repr 2]⟩
  · obtain ⟨b, k, rfl⟩ := quadratic_form_le_of_weight_bound hx.1 hy
    rw [c0, show deriv_div_sub_of_eigenvectors D _ _ = _ from (m.sq _).symm] at l
    have d0 := apply_nonneg N (normalized_coordinate_ratio D.L y b - y)
    have d1 : N (normalized_coordinate_ratio D.L y b - y) ≤ 1 := le_of_sq_le_sq_4 (by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ K ^ 2 by nlinarith) (sq_nonneg
      (N (normalized_coordinate_ratio D.L y b - y)))])
    have tb : t *ᵥ b = b := sub_eq_zero.1 (m.z _ (by
      have e := cayley_transform_of_fixed r.1.2 ty k
      have e' := (cayley_transform_eq_iff (z := y) k).1 rfl
      have p : subset_polynomial D.L y (t *ᵥ b) := by
        have := congrArg (t *ᵥ ·) (adjoint_condition_iff.1 k.1)
        simp only [SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion r.1.2, ty, mulVec_neg] at this
        exact adjoint_condition_iff.2 this
      have a := m.exists_integral_commutator_expansion (t *ᵥ b - b) (normalized_coordinate_ratio D.L y b - y)
      rw [show ad D.L ℝ (t *ᵥ b - b) *ᵥ (normalized_coordinate_ratio D.L y b - y) = (-2 : ℝ) • ad D.L ℝ (t *ᵥ b - b) *ᵥ y by
        simp only [hx.2, ad_sub_1, sub_mulVec, mulVec_sub, add_mulVec, one_mulVec] at e e' ⊢
        linear_combination (norm := module) e' - e, map_smul_eq_mul, norm_neg, Real.norm_two,
        (m.pp _ (by rw [subset_polynomial, mulVec_sub, p, k.1, neg_sub_neg, neg_sub])).1] at a
      nlinarith [apply_nonneg N (t *ᵥ b - b)]))
    obtain ⟨a, e⟩ := (weierstrass_invariants_and_torsion_mem _).2 ⟨projection_of_neg_eigenvector (pairing_eigenvector_neg_imaginary k.1), by rw [hermitian_lift_equivariant r.1.2 ty, tb]⟩
    obtain rfl := xj ((maximal_valuation_difference a).trans e)
    refine ⟨a, mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one ((has_prescribed_valuation_weights_1 a).1.trans_lt ?_)), rfl⟩
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) (m.norm_sq_mul_pow_le_sum_of_squares h k).2 2) (sq_nonneg K),
      mul_nonneg (sq_nonneg K) (sq_nonneg (N (normalized_coordinate_ratio D.L y (R a) - y)))]
  · have e := cayley_transform_of_fixed (parabolic_lie_automorphism_affine h.1) affine_matrix_mul_vec_self (m.cont_diff_at_smul_fderiv_apply h (local_pair_relation a) (has_prime_valuation_power_bound a ha)).1
    rw [local_pair_relation a, ← map_neg] at e
    exact ((cayley_transform_eq_iff (m.cont_diff_at_smul_fderiv_apply h (local_pair_relation _) (has_prime_valuation_power_bound _ (by simpa using ha))).1).2 e).symm⟩
end finite_scale_index.SeparatingCoordinateFamily
