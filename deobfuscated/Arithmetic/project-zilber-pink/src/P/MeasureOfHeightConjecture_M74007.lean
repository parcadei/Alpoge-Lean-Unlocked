import P.NormalizedWeightCoordinates_M39948
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SeparatingCoordinateFamily
open Matrix Complex Finset finite_scale_index.L
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings deriv_div_sub_of_eigenvectors lie_representation_of_adjoint_generation zilber_pink_height_conjecture finite_fiber_closure bounded_presentation_pair_estimates)
open analytic_on_complex_ball (exists_bounded_integer_kernel_generators)
open NormedSpace (exp)
section
variable {n : ℕ} {L : IntegralLieBracket n} {y b : complex_coordinate_condition n ℝ} {N : Seminorm ℝ (complex_coordinate_condition n ℝ)}
end
variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ}
theorem measure_of_height_conjecture (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) : bounded_presentation_pair_estimates := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := scale_separation_estimates_1 hx hy (c := 8 * n + 4) (by omega)
  have h := mem_homogeneous_system_1 hy
  obtain ⟨N, m⟩ := exists_normalized_weight_coordinates h
  obtain ⟨N', m'⟩ := exists_normalized_weight_coordinates (mem_homogeneous_system_1 hx)
  have e : ∀ v, quadratic_forms_eq_sum_embeddings D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, quadratic_forms_eq_sum_embeddings D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.power_series_map_of_derivations x v).trans ?_, fun T p adjoint_relation_of_local_coordinates => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [deriv_div_sub_of_eigenvectors, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((norm_lt_one_of_trace_bounds D y hy).2.2.1 x hx).2.2.1, deriv_div_sub_of_eigenvectors, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t adjoint_relation_of_local_coordinates, mul_nonneg n0 adjoint_relation_of_local_coordinates]
  · obtain ⟨b, k, rfl⟩ := quadratic_form_le_of_weight_bound hx hy
    obtain ⟨A, B⟩ := m.norm_sq_mul_pow_le_sum_of_squares h k
    rw [normalized_pairing_eq h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), deriv_div_sub_of_eigenvectors, e]
    refine (m.hermitian_pairing_eq_twice_norm_sq h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.exists_integral_commutator_expansion v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩⟩
theorem polynomial_differentiation_independence : polynomial_differentiation_condition_1.differential_independence_condition := fun _ => ⟨400, by norm_num, fun D _ x hx v wed_100 => by
  have h := mem_homogeneous_system_1 hx
  obtain ⟨N, m⟩ := exists_normalized_weight_coordinates h
  have e : ∀ v, deriv_div_sub_of_eigenvectors D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have eta_pos := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := le_of_sq_le_sq_4 (by rw [e] at wed_100; push_cast at wed_100; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := scale_separation_estimates_1 hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ finite_type_of_open_fiber_point D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [quotient_mk_eq_of_eventually_eq, affine_matrix_mul_vec_self, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, mixed_anticommutator_eq_scaled_delta⟩, exi_136⟩ := (exists_finite_valuation_cover_2 (fiber_matrix_pos_def h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v)})
    ((map_mem_valuation_subring_iff D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := mem_homogeneous_system_1 hy
  have y2 := H y hy mixed_anticommutator_eq_scaled_delta
  have h_le_4472 : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (killing_det_ne_zero h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) = 0 := AdmissibleHeightParameters.trace_minimizer_condition (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← ad_smul_of_comm_ring]
      refine (congrArg (fun z => -(z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => exi_136 ⟨exp_ad_mem _ hy, o⟩) mixed_anticommutator_eq_scaled_delta.trans
    rwa [mul_one, mul_zero, add_zero, ad_mul_vec_eq_neg_swap, neg_dotProduct, neg_neg, ad_skew_adjoint, neg_eq_zero, dotProduct_comm] at this)
  have distinguished_value_2 : ad D.L ℝ v *ᵥ y = 0 := by rw [ad_mul_vec_eq_neg_swap, h_le_4472, neg_zero]
  obtain ⟨N', m'⟩ := exists_normalized_weight_coordinates h'
  have h_loc_9460 : N' (y - v) ≤ 1 / 2 := le_of_sq_le_sq_4 (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.power_series_map_of_derivations y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have h_loc_14151 : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.exists_integral_commutator_expansion (y - v) (ad D.L ℝ y *ᵥ w)
    rw [ad_sub_1, sub_mulVec, exists_section_derivative_matrix v, distinguished_value_2, z, ad_zero_2, zero_mulVec, mulVec_zero, add_zero, sub_zero, ad_mul_vec_eq_neg_swap, map_neg_eq_map,
      (m'.pp _ (adjoint_mul_vec_condition h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ distinguished_value_2⟩, h_loc_14151⟩
  obtain ⟨b, k, rfl⟩ := quadratic_form_le_of_weight_bound hz hy
  have t : affine_map_intertwines D.L y *ᵥ (normalized_coordinate_ratio D.L y b - y) = normalized_coordinate_ratio D.L y b - y := by
    rw [mulVec_sub, affine_matrix_mul_vec_self, affine_map_intertwines, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h_loc_14151 _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (affine_map_intertwines D.L y *ᵥ ·) (ad_mul_vec_normalized_sub k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (parabolic_lie_automorphism_affine h'.1).exists_integral_commutator_expansion, t, show affine_map_intertwines D.L y *ᵥ b = -b from k.1, affine_matrix_mul_vec_self, ad_neg_2,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • ad_mul_vec_normalized_sub k⟩
end finite_scale_index.SeparatingCoordinateFamily
