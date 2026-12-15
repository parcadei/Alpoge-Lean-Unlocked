import P.AdjointOrbitApproximation_M06423
import P.ExistsSpanningFamiliesOfPowerBound_M47800
import P.IntegralMatrixHypotheses_M13252
import P.ExistsUniformResidueBound_M58449
import P.HypersurfaceAnalyticMatrixCondition_M88707
import P.DehomogenizationCoefficientSpec_M90307
import P.LieMatrixDescent_M25368

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SeparatingCoordinateFamily
open Matrix Complex Finset finite_scale_index.L
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings deriv_div_sub_of_eigenvectors lie_representation_of_adjoint_generation zilber_pink_height_conjecture finite_fiber_closure)
open analytic_on_complex_ball (exists_bounded_integer_kernel_generators)
open NormedSpace (exp)

section
variable {n : ℕ} {L : IntegralLieBracket n} {y b : complex_coordinate_condition n ℝ} {N : Seminorm ℝ (complex_coordinate_condition n ℝ)}
variable (L) in
structure NormalizedWeightCoordinates (y : complex_coordinate_condition n ℝ) (N : Seminorm ℝ (complex_coordinate_condition n ℝ)) : Prop where
  sq : ∀ v, N v ^ 2 = v ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ v
  cs : ∀ u v, |u ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ v| ≤ N u * N v
  z : ∀ v, N v ≤ 0 → v = 0
  exists_integral_commutator_expansion : ∀ v w, N (ad L ℝ v *ᵥ w) ≤ N v * N w
  kl : ∀ u v, |u ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ v| ≤ N u * N v
  J : ∀ w, N (ad L ℝ y *ᵥ w) ≤ N w
  pp : ∀ v, subset_polynomial L y v → N (ad L ℝ v *ᵥ y) = N v ∧ N v ^ 2 = v ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ v
  top : ∀ v, (∀ w, N (ad L ℝ v *ᵥ w) ≤ N w) → N v ^ 2 ≤ n
  mat_110 : ∀ v w, subset_polynomial L y v → subset_polynomial L y w → 2 * N (ad L ℝ v *ᵥ w) ^ 2 ≤ N v ^ 2 * N w ^ 2
theorem quotient_mk_eq_of_eventually_eq (u v : complex_coordinate_condition n ℝ) : u ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ v = -(u ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ affine_map_intertwines L y *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec, finite_type_of_open_fiber_point]
theorem le_of_sq_le_sq_4 {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (z : 0 ≤ b := by positivity) : a ≤ b := (abs_le_of_sq_le_sq' h z).2
theorem ad_affine_intertwining (h : y ∈ homogeneous_system_of_integral_extension L) (v : complex_coordinate_condition n ℝ) : (ad L ℝ v)ᵀ * finite_type_of_open_fiber_point L y = finite_type_of_open_fiber_point L y * ad L ℝ (-(affine_map_intertwines L y *ᵥ v)) := by
  rw [finite_type_of_open_fiber_point, mul_neg, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, ad_neg_2, neg_mul, neg_neg, neg_mul_neg, mul_assoc, mul_assoc, parabolic_lie_automorphism_affine h.1, hom_200 h]
theorem exists_normalized_weight_coordinates (h : y ∈ homogeneous_system_of_integral_extension L) : ∃ N, NormalizedWeightCoordinates L y N := by
  obtain ⟨N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := exists_scale_matrix_representation (fiber_matrix_pos_def h)
  have kl : ∀ u v, |u ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ v| ≤ N u * N v := fun u v => by
    have := power_growth_estimate_of_le_pow u (affine_map_intertwines L y *ᵥ v)
    rwa [quotient_mk_eq_of_eventually_eq, hom_200 h, abs_neg, (pow_left_inj₀ (apply_nonneg N (affine_map_intertwines L y *ᵥ v)) (apply_nonneg N v) two_ne_zero).1 (by
      rw [n1, n1, quotient_mk_eq_of_eventually_eq, quotient_mk_eq_of_eventually_eq, hom_200 h, scaled_pairing_comm])] at this
  have j : ∀ w, N (ad L ℝ y *ᵥ w) ^ 2 = -(w ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ w) := fun w => by
    rw [n1, exists_spanning_families_of_power_bound (ad_affine_intertwining h y), affine_matrix_mul_vec_self, ad_neg_2, neg_mulVec, mulVec_neg, dotProduct_neg]
  have exists_integral_regular_representation : ∀ v, subset_polynomial L y v → N v ^ 2 = v ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ v := fun v p => by rw [n1, quotient_mk_eq_of_eventually_eq, p, mulVec_neg, dotProduct_neg, neg_neg]
  refine ⟨N, n1, power_growth_estimate_of_le_pow, fun v l => by_contra fun o => ?_, fun v w => le_of_sq_le_sq_4 ?_, kl, fun w => le_of_sq_le_sq_4 ?_, fun v p => ⟨?_, exists_integral_regular_representation v p⟩,
    fun v l => ?_, fun v w p q => ?_⟩
  · have : 0 < v ⬝ᵥ _ := (fiber_matrix_pos_def h).dotProduct_mulVec_pos o
    rw [← n1, le_antisymm l (apply_nonneg N v)] at this
    simp at this
  · have := (polynomial_bound_by_sixth_power _ _ (ad_affine_intertwining h (-(affine_map_intertwines L y *ᵥ v)))).1 w
    rwa [mulVec_neg, hom_200 h, neg_neg, ← dot_killing_mul_vec_eq_trace_2, mulVec_neg, dotProduct_neg, ← quotient_mk_eq_of_eventually_eq, ← n1, ← mul_pow] at this
  · have a := quotient_mk_eq_of_eventually_eq (L := L) (y := y) w (affine_map_intertwines L y *ᵥ w)
    rw [hom_200 h, affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← n1] at a
    linarith [j w, (abs_le.1 (kl w w)).2]
  · refine (pow_left_inj₀ (apply_nonneg N _) (apply_nonneg N v) two_ne_zero).1 ?_
    rw [ad_mul_vec_eq_neg_swap, map_neg_eq_map, j, adjoint_condition_iff.1 p, mulVec_neg, dotProduct_neg, neg_neg, n1]
  · have := (polynomial_bound_by_sixth_power _ _ (ad_affine_intertwining h v)).2 l
    rwa [← dot_killing_mul_vec_eq_trace_2, scaled_pairing_comm, mulVec_neg, dotProduct_neg, ← quotient_mk_eq_of_eventually_eq, ← n1] at this
  · have a := p.dist_le_of_approximates_linear h
    have t := intertwiner_mul_self h.1
    have := (polynomial_bound_by_sixth_power ((1 - affine_map_intertwines L y) * ad L ℝ v) (ad L ℝ v * (1 - affine_map_intertwines L y)) (by
      rw [transpose_mul, ← mul_assoc (finite_type_of_open_fiber_point L y), ← p.sym h, transpose_sub, transpose_one, finite_type_of_open_fiber_point]
      linear_combination (norm := noncomm_ring) (ad L ℝ v)ᵀ * transpose_intertwining_identity h * affine_map_intertwines L y)).1 w
    rw [show ad L ℝ v * (1 - affine_map_intertwines L y) * ((1 - affine_map_intertwines L y) * ad L ℝ v) = ad L ℝ v * ad L ℝ v + ad L ℝ v * ad L ℝ v +
      (ad L ℝ v * (ad L ℝ v * affine_map_intertwines L y) - ad L ℝ v * affine_map_intertwines L y * ad L ℝ v) by
        linear_combination (norm := noncomm_ring) ad L ℝ v * t * ad L ℝ v - ad L ℝ v * a, trace_add, trace_add, trace_sub,
      trace_mul_comm _ (_ * affine_map_intertwines L y), ← dot_killing_mul_vec_eq_trace_2, ← exists_integral_regular_representation v p, ← mulVec_mulVec, sub_mulVec, one_mulVec, q, sub_neg_eq_add, ← two_smul ℝ,
      mulVec_smul, map_smul_eq_mul, Real.norm_two] at this
    linarith
theorem NormalizedWeightCoordinates.power_series_map_of_derivations (m : NormalizedWeightCoordinates L y N) (x v : complex_coordinate_condition n ℝ) : v ⬝ᵥ finite_type_of_open_fiber_point L x *ᵥ v ≤ (1 + N (x - y)) ^ 4 * N v ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by simp⟩
  have e : affine_map_intertwines L (y + d) *ᵥ v = affine_map_intertwines L y *ᵥ v + (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ d *ᵥ v + ad L ℝ d *ᵥ ad L ℝ y *ᵥ v +
      ad L ℝ d *ᵥ ad L ℝ d *ᵥ v) := by
    simp only [affine_map_intertwines, ad_add_3, pow_two, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add]; module
  have d0 := apply_nonneg N d
  have v0 := apply_nonneg N v
  have a := (neg_le_abs _).trans ((m.kl v _).trans (mul_le_mul_of_nonneg_left ((map_add_le_add N _ _).trans (add_le_add
    ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (m.exists_integral_commutator_expansion d v)) ((m.exists_integral_commutator_expansion d _).trans (mul_le_mul_of_nonneg_left (m.J v) d0))))
    ((m.exists_integral_commutator_expansion d _).trans (mul_le_mul_of_nonneg_left (m.exists_integral_commutator_expansion d v) d0)))) v0))
  rw [add_sub_cancel_left, quotient_mk_eq_of_eventually_eq, e, mulVec_add, dotProduct_add, neg_add, ← quotient_mk_eq_of_eventually_eq, ← m.sq, mulVec_smul, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_nonneg (sq_nonneg (N v * N d)) (show 0 ≤ 4 + 4 * N d + N d ^ 2 by positivity)]
theorem ad_mul_vec_normalized_sub (k : b ∈ block_diagonal_adjoint L y) : normalized_coordinate_ratio L y b - y - ad L ℝ b *ᵥ (normalized_coordinate_ratio L y b - y) = (2 : ℝ) • ad L ℝ b *ᵥ y := by
  have := (cayley_transform_eq_iff (z := y) k).1 rfl
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
  rw [mulVec_sub]; linear_combination (norm := module) this
theorem NormalizedWeightCoordinates.hermitian_pairing_eq_twice_norm_sq (m : NormalizedWeightCoordinates L y N) (h : y ∈ homogeneous_system_of_integral_extension L) (p : subset_polynomial L y b) :
    ‖star (Lie.hermitian_pairing_eq_twice_norm_sq L y b) ⬝ᵥ (finite_type_of_open_fiber_point L y).map ofReal *ᵥ Lie.hermitian_pairing_eq_twice_norm_sq L y b‖ = 2 * N b ^ 2 := by
  have e : ∀ u v, star (block_mem_lie_algebra_iff u) ⬝ᵥ (finite_type_of_open_fiber_point L y).map ofReal *ᵥ block_mem_lie_algebra_iff v = (u ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ v : ℝ) := fun u v => by
    rw [← complexify_mul_vec_1]; simp [block_mem_lie_algebra_iff, dotProduct]
  have s : ∀ u v, u ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ v = v ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ u := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, show (finite_type_of_open_fiber_point L y)ᵀ = _ from (fiber_matrix_pos_def h).1]
  have j : N (ad L ℝ y *ᵥ b) = N b := by rw [ad_mul_vec_eq_neg_swap, map_neg_eq_map, (m.pp b p).1]
  refine (congrArg norm ?_).trans (Complex.norm_of_nonneg (by positivity))
  simp only [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, e, s b (_ *ᵥ b), ← m.sq, j, smul_eq_mul, star_def, conj_I]
  push_cast
  linear_combination -(N b : ℂ) ^ 2 * I_mul_I
theorem NormalizedWeightCoordinates.exists_fraction_of_adjoin_eq (m : NormalizedWeightCoordinates L y N) (h : y ∈ homogeneous_system_of_integral_extension L) (k : b ∈ block_diagonal_adjoint L y) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.OrthogonalTripotentDecomposition L y b t c)
    (l : ∀ a, 1 - t a ^ 2 ≠ 0) : (∀ a, 2 ≤ N (c a) ^ 2) ∧ ∑ a, N (c a) ^ 2 ≤ n ∧ N (normalized_coordinate_ratio L y b - y) ^ 2 =
      ∑ a, 4 * (t a ^ 2 / (1 - t a ^ 2)) * (1 + 2 * (t a ^ 2 / (1 - t a ^ 2))) * N (c a) ^ 2 ∧
      (normalized_coordinate_ratio L y b - y) ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ y = ∑ a, 2 * (t a ^ 2 / (1 - t a ^ 2)) * N (c a) ^ 2 := by
  have p : ∀ a, subset_polynomial L y (c a) := fun a => mem_positive_subspace_iff.1 (f.pos a).2.2.1
  obtain ⟨u, hu⟩ : ∃ u : Fin s → complex_coordinate_condition n ℝ, ∀ a, ad L ℝ (c a) *ᵥ y = u a := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin s → complex_coordinate_condition n ℝ, ∀ a, ad L ℝ (c a) *ᵥ u a = w a := ⟨_, fun _ => rfl⟩
  have h3 : ∀ a, ad L ℝ (c a) *ᵥ w a = u a := fun a => by
    rw [← hw, ← hu, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f.pos a).2.2.2]
  have o : ∀ a a', a' ≠ a → ad L ℝ (c a') *ᵥ u a = 0 ∧ ad L ℝ (c a') *ᵥ w a = 0 := fun a a' d => by
    have : ad L ℝ (c a') *ᵥ u a = 0 := hu a ▸ (f.mul_vec_eq_zero_iff_of_intertwining _ _ d).2
    exact ⟨this, by rw [← hw, exists_section_derivative_matrix, this, show ad L ℝ (c a') *ᵥ c a = 0 from (f.mul_vec_eq_zero_iff_of_intertwining _ _ d).1]; simp [ad_zero_2]⟩
  have A : ∀ v, ad L ℝ b *ᵥ v = ∑ a, t a • ad L ℝ (c a) *ᵥ v := fun v => by
    simp only [f.sum, ad_sum_1, sum_mulVec, ad_smul_of_comm_ring, smul_mulVec]
  have InvariantTensorStabilizer : ∀ a, ad L ℝ b *ᵥ u a = t a • w a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).1, smul_zero]) (by simp), hw]
  have dual_lattice_submodule : ∀ a, ad L ℝ b *ᵥ w a = t a • u a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).2, smul_zero]) (by simp), h3]
  have nu : ∀ a, u a ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ u a = N (c a) ^ 2 := fun a => by rw [← m.sq, ← hu, (m.pp _ (p a)).1]
  have stable_under_fiber_extension : ∀ a v, w a ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ v = u a ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ ad L ℝ (c a) *ᵥ v := fun a v => by rw [← hw, exists_spanning_families_of_power_bound ((p a).sym h)]
  have uy : ∀ a, u a ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ y = 0 := fun a => by
    have := ad_skew_adjoint (L := L) (c a) y y
    rw [hu, scaled_pairing_comm y] at this
    rw [quotient_mk_eq_of_eventually_eq, affine_matrix_mul_vec_self]; linarith
  have coordinate_exponent_2 : ∀ a, w a ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ y = N (c a) ^ 2 := fun a => by rw [stable_under_fiber_extension, hu, nu]
  have d : normalized_coordinate_ratio L y b - y = ∑ a, (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) := sub_eq_of_eq_add' ((cayley_transform_eq_iff k).2 (by
    have : ∀ a, (1 - ad L ℝ b) *ᵥ (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) = (2 : ℝ) • t a • u a := fun a => by
      have := l a
      rw [mulVec_smul, sub_mulVec, one_mulVec, mulVec_add, mulVec_smul, InvariantTensorStabilizer, dual_lattice_submodule]
      match_scalars <;> field_simp <;> ring
    simp only [mulVec_add (1 - _) y, mulVec_sum, this, ← smul_sum]
    simp only [← hu, ← A, sub_mulVec, add_mulVec]; module)).symm
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · have := m.mat_110 _ (u a) (p a) (by rw [← hu, ad_mul_vec_eq_neg_swap, ← mulVec_neg]; exact adjoint_mul_vec_condition h _)
    rw [hw, m.sq (w a), stable_under_fiber_extension, h3, m.sq (u a), nu] at this
    exact le_of_mul_le_mul_right this (pow_pos (lt_of_not_ge fun z => (f.pos a).2.1 (m.z _ z)) 2)
  · have e : N (∑ a, w a) ^ 2 = ∑ a, N (c a) ^ 2 := by
      rw [m.sq, sum_dotProduct]
      exact sum_congr rfl fun a _ => by rw [stable_under_fiber_extension, mulVec_sum (ad _ _ _), sum_eq_single a (fun a' _ d => (o _ _ d.symm).2) (by simp), h3, nu]
    have := (le_abs_self _).trans (m.cs (∑ a, w a) y)
    simp only [sum_dotProduct, coordinate_exponent_2] at this
    nlinarith [m.top y m.J, sq_nonneg (N (∑ a, w a) - N y)]
  · rw [m.sq]
    nth_rw 1 [d]
    rw [sum_dotProduct]
    refine sum_congr rfl fun a _ => ?_
    have e := congrArg (((1 + t a ^ 2) • u a + (2 * t a) • w a) ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ ·) (ad_mul_vec_normalized_sub k)
    generalize normalized_coordinate_ratio L y b - y = d at e ⊢
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← exists_spanning_families_of_power_bound (k.1.sym h), mulVec_add, InvariantTensorStabilizer, dual_lattice_submodule, add_dotProduct,
      smul_dotProduct, uy, coordinate_exponent_2, smul_eq_mul] at e ⊢
    have := l a
    field_simp
    linear_combination 2 * t a * e
  · simp only [d, sum_dotProduct, smul_dotProduct, add_dotProduct, uy, coordinate_exponent_2, smul_eq_mul]
    exact sum_congr rfl fun a _ => by ring
end

variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ}
open analytic_on_complex_ball.P in
theorem invariant_eq_prod_one_sub_sq {b : complex_coordinate_condition D.n ℝ} (h : b ∈ Lie.exists_ball_differentiable_scaled_chart D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.OrthogonalTripotentDecomposition D.L D.y₀ b t c)
    (q : ∀ i, 0 < 1 - t i ^ 2) : analytic_on_complex_ball.sum_100 D (normalized_coordinate_ratio D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := valuation_comparison_of_linear_forms (D := D)
  have e := lie_matrix_descent _ D.L _ D.mem b h s t c f B hB
  have a := gram_det_reassociate hB (coefficient_bound_of_algebraic_independence D (Lie.analytic_matrix_criterion D.L (Lie.hermitian_pairing_eq_twice_norm_sq D.L D.y₀ b)) * Lie.analytic_matrix_criterion D.L (Lie.hermitian_pairing_eq_twice_norm_sq D.L D.y₀ b))
  rw [Matrix.mul_assoc (coefficient_bound_of_algebraic_independence _ _), ← Matrix.mul_assoc _ (coefficient_bound_of_algebraic_independence _ _), Matrix.mul_assoc _ _ (coefficient_bound_of_algebraic_independence _ _),
    show ∀ M, scaled_mul_mem_filtration D.L ℂ * coefficient_bound_of_algebraic_independence D M = Mᴴ * scaled_mul_mem_filtration D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ det_is_unit_1,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [exists_nonzero_eval_factor, E, normalized_pairing_eq D.mem ((chart_eq_block_adjoint D.mem).le h)]
  refine (congrArg norm (mul_right_cancel₀ (Sym_100.ContinuousMatrices_1.sum_100 hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem quadratic_form_le_of_weight_bound (hx : x ∈ D.X) (hy : y ∈ D.X) : ∃ b ∈ block_diagonal_adjoint D.L y, normalized_coordinate_ratio D.L y b = x := (map_mem_valuation_subring_iff (mem_homogeneous_system_1 hy)).1.le ((orbit_eq_of_mem hy).ge hx)
theorem scale_separation_estimates_1 (hx : x ∈ D.X) (hy : y ∈ D.X) {c : ℕ} (hc : 8 * D.n < c) : (0 < lie_representation_of_adjoint_generation D x y ∧ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x / c) ≤ 1 ∧
    1 ≤ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x) ^ c) ∧ deriv_div_sub_of_eigenvectors D y x ≤ 2 * ((x - y) ⬝ᵥ finite_type_of_open_fiber_point D.L y *ᵥ y) + ((x - y) ⬝ᵥ finite_type_of_open_fiber_point D.L y *ᵥ y) ^ 2 ∧
      0 ≤ (x - y) ⬝ᵥ finite_type_of_open_fiber_point D.L y *ᵥ y := by
  obtain ⟨b, k, rfl⟩ := quadratic_form_le_of_weight_bound hx hy
  have h := mem_homogeneous_system_1 hy
  have k' := (chart_eq_block_adjoint h).ge k
  obtain ⟨N, m⟩ := exists_normalized_weight_coordinates h
  obtain ⟨s, t, e, f, ht, -⟩ := dehomogenization_coefficient_spec _ D.L _ h b k'.1
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 k' i) two_ne_zero)
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := m.exists_fraction_of_adjoin_eq h k f fun a => (q a).ne'
  have r : lie_representation_of_adjoint_generation D (normalized_coordinate_ratio D.L y b) y = ∏ a, (1 - t a ^ 2) ^ N (e a) ^ 2 := by
    have a := analytic_on_complex_ball.P.local_bound_matrix_image hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 hy hx
    rw [lie_representation_of_adjoint_generation, mul_comm, ← a, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (a.trans_ne (mul_pos (analytic_on_complex_ball.P.inner_product_bound_pos_1 hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 hy)
      (analytic_on_complex_ball.P.inner_product_bound_pos_1 hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 hx)).ne'))]
    exact (invariant_eq_prod_one_sub_sq (D := analytic_on_complex_ball.P.norm_leading_coeff_mul_le hy) k' f q).trans (prod_congr rfl fun a _ => by rw [(m.pp _ (mem_positive_subspace_iff.1 (f.pos a).2.2.1)).2])
  have := weighted_product_pos_and_bound (c := c) (fun a => ⟨q a, div_nonneg (sq_nonneg _) (q a).le, by have := (q a).ne'; field_simp; ring, f1 a⟩)
    (by have : (8 * D.n : ℝ) < c := by exact_mod_cast hc
        linarith) ((m.sq _).symm.trans map_ring_bifiltration_exp_mul_exp)
  rw [r, lie_bracket_matrix_intertwine]
  exact ⟨this.1, this.2, sum_nonneg fun a _ => by have := q a; positivity⟩

theorem NormalizedWeightCoordinates.norm_sq_mul_pow_le_sum_of_squares {N} (m : NormalizedWeightCoordinates D.L y N) (h : y ∈ homogeneous_system_of_integral_extension D.L) {b} (k : b ∈ block_diagonal_adjoint D.L y) : N b ^ 2 ≤ D.n ∧ N b ≤ N (normalized_coordinate_ratio D.L y b - y) := by
  have A : ∀ w, N (ad D.L ℝ b *ᵥ w) ≤ N w := fun w => le_of_sq_le_sq_4 (by
    have : 0 ≤ w ⬝ᵥ (finite_type_of_open_fiber_point D.L y * (1 - ad D.L ℝ b ^ 2)) *ᵥ w := ((chart_eq_block_adjoint h).ge k).2.posSemidef.dotProduct_mulVec_nonneg w
    rwa [← mulVec_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, dotProduct_sub, ← exists_spanning_families_of_power_bound (k.1.sym h), ← m.sq,
      ← m.sq, sub_nonneg] at this)
  have B := (map_sub_le_add N (normalized_coordinate_ratio D.L y b - y) _).trans (add_le_add le_rfl (A (normalized_coordinate_ratio D.L y b - y)))
  rw [ad_mul_vec_normalized_sub k, map_smul_eq_mul, Real.norm_two, (m.pp b k.1).1] at B
  exact ⟨m.top b A, by linarith⟩

theorem exists_exponential_counting_parameters (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) : finite_fiber_closure := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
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

theorem homogeneous_pullback_vanishing : polynomial_differentiation_condition_1.bounded_relation_of_valuation_cover := fun _ => ⟨400, by norm_num, fun D _ x hx v wed_100 => by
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
