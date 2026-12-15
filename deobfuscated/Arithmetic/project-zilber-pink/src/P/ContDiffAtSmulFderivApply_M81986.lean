import P.NormalizedWeightCoordinates_M39948
import P.LieNormBound_M15518

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SeparatingCoordinateFamily
open Matrix Complex finite_scale_index.L
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings deriv_div_sub_of_eigenvectors zilber_pink_height_conjecture scale_dominance_valuation_extension)

section
variable {n : ℕ} {L : IntegralLieBracket n} {y b b' : complex_coordinate_condition n ℝ} {N : Seminorm ℝ (complex_coordinate_condition n ℝ)} {t : transform_compatible n ℝ}
theorem NormalizedWeightCoordinates.cont_diff_at_smul_fderiv_apply (m : NormalizedWeightCoordinates L y N) (h : y ∈ homogeneous_system_of_integral_extension L) (p : subset_polynomial L y b) (l : N b ≤ 1 / 4) : b ∈ block_diagonal_adjoint L y ∧ N (normalized_coordinate_ratio L y b - y) ≤ 2 / 3 := by
  have q : (finite_type_of_open_fiber_point L y)ᵀ = finite_type_of_open_fiber_point L y := (fiber_matrix_pos_def h).1
  have k : b ∈ block_diagonal_adjoint L y := ⟨p, PosDef.of_dotProduct_mulVec_pos (show (finite_type_of_open_fiber_point L y * (1 - ad L ℝ b))ᵀ = _ by
    rw [mul_sub, mul_one, transpose_sub, transpose_mul, q, p.sym h]) fun v z => by
      have a := lt_of_not_ge fun o => z (m.z v o)
      have c := mul_le_mul_of_nonneg_left ((m.exists_integral_commutator_expansion b v).trans (mul_le_mul_of_nonneg_right l a.le)) a.le
      rw [star_trivial, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, dotProduct_sub, ← m.sq]
      nlinarith [(abs_le.1 (m.cs v (ad L ℝ b *ᵥ v))).2]⟩
  have a := map_add_le_add N ((2 : ℝ) • ad L ℝ b *ᵥ y) (ad L ℝ b *ᵥ (normalized_coordinate_ratio L y b - y))
  rw [← eq_add_of_sub_eq (ad_mul_vec_normalized_sub k), map_smul_eq_mul, Real.norm_two, (m.pp b p).1] at a
  exact ⟨k, by linarith [(m.exists_integral_commutator_expansion b (normalized_coordinate_ratio L y b - y)).trans (mul_le_mul_of_nonneg_right l (apply_nonneg _ _))]⟩
theorem NormalizedWeightCoordinates.exists_eval_growth_lipschitz (m : NormalizedWeightCoordinates L y N) (h : y ∈ homogeneous_system_of_integral_extension L) (p : subset_polynomial L y b) (l : N b ≤ 1 / 4) (p' : subset_polynomial L y b') (l' : N b' ≤ 1 / 4) :
    N (b - b') ≤ N (normalized_coordinate_ratio L y b - normalized_coordinate_ratio L y b') ∧ N (normalized_coordinate_ratio L y b - normalized_coordinate_ratio L y b') ≤ 4 * N (b - b') := by
  obtain ⟨k', d'⟩ := m.cont_diff_at_smul_fderiv_apply h p' l'
  have e : normalized_coordinate_ratio L y b - normalized_coordinate_ratio L y b' - ad L ℝ b *ᵥ (normalized_coordinate_ratio L y b - normalized_coordinate_ratio L y b') =
      (2 : ℝ) • ad L ℝ (b - b') *ᵥ y + ad L ℝ (b - b') *ᵥ (normalized_coordinate_ratio L y b' - y) := by
    have a := ad_mul_vec_normalized_sub (m.cont_diff_at_smul_fderiv_apply h p l).1
    have a' := ad_mul_vec_normalized_sub k'
    simp only [ad_sub_1, sub_mulVec, mulVec_sub] at a a' ⊢
    linear_combination (norm := module) a - a'
  have a0 : N ((2 : ℝ) • ad L ℝ (b - b') *ᵥ y) = 2 * N (b - b') := by
    rw [map_smul_eq_mul, Real.norm_two, (m.pp _ (by rw [subset_polynomial, mulVec_sub, p, p', neg_sub_neg, neg_sub])).1]
  have a1 := (m.exists_integral_commutator_expansion (b - b') _).trans (mul_le_mul_of_nonneg_left d' (apply_nonneg _ _))
  have a2 := (m.exists_integral_commutator_expansion b (normalized_coordinate_ratio L y b - normalized_coordinate_ratio L y b')).trans (mul_le_mul_of_nonneg_right l (apply_nonneg _ _))
  generalize normalized_coordinate_ratio L y b - normalized_coordinate_ratio L y b' = u, (2 : ℝ) • ad L ℝ (b - b') *ᵥ y = v, ad L ℝ (b - b') *ᵥ (normalized_coordinate_ratio L y b' - y) = w at *
  have a3 := map_add_le_add N (v + w) (ad L ℝ b *ᵥ u)
  have le_one_sub_inv_mul := map_sub_le_add N (u - ad L ℝ b *ᵥ u) w
  rw [← eq_add_of_sub_eq e] at a3
  rw [sub_eq_of_eq_add e] at le_one_sub_inv_mul
  constructor <;> linarith [map_add_le_add N v w, map_sub_le_add N u (ad L ℝ b *ᵥ u), apply_nonneg N (b - b')]
theorem hermitian_lift_equivariant (a : SurjectiveParabolicLieEndomorphism L t) (e : t *ᵥ y = y) : t.map ofReal *ᵥ Lie.hermitian_pairing_eq_twice_norm_sq L y b = Lie.hermitian_pairing_eq_twice_norm_sq L y (t *ᵥ b) := by
  rw [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, Lie.exists_integral_commutator_expansion, mulVec_add, mulVec_smul, ← complexify_mul_vec_1, ← complexify_mul_vec_1, a.exists_integral_commutator_expansion, e]
theorem cayley_transform_of_fixed (a : SurjectiveParabolicLieEndomorphism L t) (e : t *ᵥ y = y) (k : b ∈ block_diagonal_adjoint L y) :
    (1 - ad L ℝ (t *ᵥ b)) *ᵥ t *ᵥ normalized_coordinate_ratio L y b = (1 + ad L ℝ (t *ᵥ b)) *ᵥ y := by
  have := congrArg (t *ᵥ ·) ((cayley_transform_eq_iff (z := y) k).1 rfl)
  simpa only [sub_mulVec, add_mulVec, one_mulVec, mulVec_sub, mulVec_add, a.exists_integral_commutator_expansion, e] using this
end

theorem dim {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : Module.finrank ℂ (LinearMap.eqLocus (D.pm y).mulVecLin .id) = W.differential_anticommutes_with_action D := by
  have h := mem_homogeneous_system_1 hy
  let E : LinearMap.eqLocus (D.pm y).mulVecLin .id ≃ₗ[ℝ] D.pp y := {
    toFun := fun w => ⟨fun i => (w.1 i).re, (mem_fiber_iff h).2 (recover_negative_eigenvector_from_real_part (negative_eigenvector_of_projection_fixed h w.2)).1⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun r w => Subtype.ext (funext fun i => smul_re r (w.1 i))
    invFun := fun b => ⟨Lie.hermitian_pairing_eq_twice_norm_sq D.L y b, projection_of_neg_eigenvector (pairing_eigenvector_neg_imaginary ((mem_fiber_iff h).1 b.2))⟩
    left_inv := fun w => Subtype.ext (recover_negative_eigenvector_from_real_part (negative_eigenvector_of_projection_fixed h w.2)).2
    right_inv := fun b => Subtype.ext (real_part_pairing_eq_1 y b) }
  have a : _ = (ad D.L ℝ y).rank := (Module.finrank_mul_finrank ℝ ℂ _).trans E.finrank_eq
  obtain ⟨Y, -, -, e⟩ := (lie_norm_bound _ D.L _ D.mem).2.2.2.2.2.1 y hy
  have i := exp_mul_exp_neg (ad D.L ℝ Y)
  have r := congrArg (fun z => (ad D.L ℝ z).rank) e
  simp only [(map_exp_ad_eq_conj Y).adjoint_matrix_eq i, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse i),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse i)] at r
  rw [finrank_real_complex, r] at a
  rw [W.differential_anticommutes_with_action, mollify_support_and_fderiv, ← a, Nat.mul_div_cancel_left _ two_pos]

theorem uniform_points_aux (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) : scale_dominance_valuation_extension := fun n => ⟨32 * (16 * (n + 1)) ^ 2, by positivity, fun D hn t y ⟨r, _, ty, hy⟩ => by
  have h := mem_homogeneous_system_1 hy
  obtain ⟨N, m⟩ := exists_normalized_weight_coordinates h
  obtain ⟨β₀, evr_100, blm_100⟩ := permuted_coordinate_valuation_gap (fiber_matrix_pos_def h) (LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id)
  refine ⟨_, (Submodule.finrank_mono (inf_le_left (b := LinearMap.eqLocus (t.map ofReal).mulVecLin .id))).trans (dim hy).le,
    fun o => Eq.trans (by rw [inf_eq_left.2 fun v _ => by simp [o]]) (dim hy), ?_⟩
  replace evr_100 : ∀ ξ, ξ ∈ Set.range β₀ ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := evr_100
  generalize Module.finrank ℂ ↥(LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id) = d
    at β₀ evr_100 blm_100 ⊢
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 * (n + 1) := ⟨_, rfl⟩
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
