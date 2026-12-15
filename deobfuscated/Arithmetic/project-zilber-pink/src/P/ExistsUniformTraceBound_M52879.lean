import P.ExistsBoundedEliminantOfInvariantFamil_M23460

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open RationalBoxApproximation (projection_inverse_identities)
open W (GermExpressionBound)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 real_matrix_inv_mul)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y : complex_coordinate_condition D.n ℝ} {B₀ : DifferentialGeneratingSystem D.L D.y₀}
  {T : ℝ} {σ : WittCoordinateLift g}

abbrev is_integrally_closed_mv_polynomial_fin : Subring ℂ := (integralClosure ℤ ℂ).toSubring
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
theorem coordinate_sq_le_inv_diag {Q : Matrix ι ι ℝ} (h : Q.PosSemidef) (u v : ι → ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ u ⬝ᵥ Q *ᵥ u * v ⬝ᵥ Q *ᵥ v := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * u ⬝ᵥ Q *ᵥ v) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      s] at this
    linarith
  rw [discrim] at this
  linarith
theorem det_pairing_change_basis (F F' : Matrix ι d ℂ) (K M : Matrix ι ι ℂ) (U U' : Matrix d d ℂ) :
    ((F * U)ᴴ * K * (M * (F' * U'))).det = star U.det * (Fᴴ * K * (M * F')).det * U'.det := by
  rw [← det_conjTranspose, ← det_mul, ← det_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
theorem matrix_mul_cancel_of_mul_eq_one (e : P * P' = 1) {M : Matrix ι d ℂ} : not_mem_of_residue_relations P * (not_mem_of_residue_relations P' * M) = M := by
  rw [← Matrix.mul_assoc, ← map_mul, e, map_one, Matrix.one_mul]
theorem proj_comp_smul_add (s : WeightedIrreducibilityBounds T P P' H) (e : P * P' = 1) : ∃ d : ℕ, 0 < d ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
    rational_matrix_bound T' 4 ((2 * d ^ 2 : ℂ) • (not_mem_of_residue_relations P' * algebra_transform_2 H * not_mem_of_residue_relations P)) ∧ rational_matrix_bound T' 4 ((2 * d ^ 2 : ℂ) • (not_mem_of_residue_relations P' * algebra_transform_1 H * not_mem_of_residue_relations P)) := by
  obtain ⟨-, d, d0, d1, d2⟩ := s
  refine ⟨d, d0, fun T' k t c => ?_⟩
  replace d2 : rational_matrix_bound T' 1 _ := fun i j => W.IntegralLinearIndependence.mono (d2 i j) (by rwa [pow_one, pow_one])
  have e' : not_mem_of_residue_relations P * not_mem_of_residue_relations P' = 1 := by rw [← map_mul, e, map_one]
  have a : ∀ n : ℤ, |(n : ℝ)| ≤ T' ^ 1 → rational_matrix_bound T' 4 (_ * _ + (n : ℂ) • _) := fun n h i j =>
    log_height_add_le_of_finrank_le t (d2.mul t c d2 i j) (height_linear_forms_le t (mul_comp_group_hom t (hint n h) (d2 i j)))
  rw [← algebra_transform_conjugate_1 e', ← algebra_transform_conjugate e']
  generalize not_mem_of_residue_relations P' * H * not_mem_of_residue_relations P = X at a
  constructor
  · convert a (-d) (by simpa using d1.trans k) using 1
    rw [algebra_transform_2]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
  · convert a d (by simpa using d1.trans k) using 1
    rw [algebra_transform_1]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
theorem exists_homogeneous_of_bounded_polynomial {F : Matrix ι d ℂ} {L : Matrix d ι ℂ} (h : (L * F).det ≠ 0) (p : algebra_transform_2 H = F * ((L * F)⁻¹ * L)) (s : WeightedIrreducibilityBounds T P P' H) (e : P * P' = 1) :
    ∃ U : Matrix d d ℂ, U.det ≠ 0 ∧ complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring (F * U) ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
      rational_matrix_bound T' 4 (not_mem_of_residue_relations P' * (F * U)) := by
  obtain ⟨d, d0, k⟩ := proj_comp_smul_add s e
  obtain ⟨I, hI⟩ := exists_independent_test_columns (L := L * not_mem_of_residue_relations P) (F := not_mem_of_residue_relations P' * F) (by rwa [Matrix.mul_assoc, matrix_mul_cancel_of_mul_eq_one e])
  have a : F * ((2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * not_mem_of_residue_relations P).submatrix id I)) = (2 * d ^ 2 : ℂ) • (algebra_transform_2 H * not_mem_of_residue_relations P).submatrix id I := by
    rw [Matrix.mul_smul, p, Matrix.mul_assoc, Matrix.mul_assoc]; rfl
  refine ⟨(2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * not_mem_of_residue_relations P).submatrix id I), by simp [hI, h, d0.ne'], ?_, fun T' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection i j => ?_⟩ <;> rw [a]
  · exact fun i j => mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem (natCast_mem _ d) 2)) ((subring_transform_condition s.1).mul (int_matrix_mem_subring _ P) _ _)
  rw [Matrix.mul_smul]
  exact (Matrix.mul_assoc (not_mem_of_residue_relations P') (algebra_transform_2 H) (not_mem_of_residue_relations P) ▸ (k T' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1 :) i (I j)
theorem rational_matrix_bound.is_integrally_closed_mv_polynomial_fin {k : ℕ} {G : Matrix ι d ℂ} (h : rational_matrix_bound T k (not_mem_of_residue_relations P' * G)) (e : P * P' = 1) : complex_function_condition_2 is_integrally_closed_mv_polynomial_fin G :=
  matrix_mul_cancel_of_mul_eq_one (M := G) e ▸ (int_matrix_mem_subring _ P).mul fun i j => (h i j).1
theorem exi_114 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : rational_matrix_bound T 4 (not_mem_of_residue_relations P' * G)) {M : Matrix (Fin e) ι ℂ} (m : rational_matrix_bound T 6 (M * not_mem_of_residue_relations P)) : BoundedAlgebraicInteger (T ^ 10) (M * G).det := by
  rw [← matrix_mul_cancel_of_mul_eq_one (M := G) p, ← Matrix.mul_assoc]
  exact (m.mul t c (h.up t)).det t c'
theorem bounded_algebraic_integer_of_matrix_bounds {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : rational_matrix_bound T 4 (not_mem_of_residue_relations P' * G)) {K : Matrix ι ι ℤ} (k : ∀ i j, |((Pᵀ * (K * P)) i j : ℝ)| ≤ T ^ 1) : BoundedAlgebraicInteger (T ^ 19) (Gᴴ * not_mem_of_residue_relations K * G).det :=
  height_linear_forms_le t (exi_114 t c c' p h (by
    convert h.matrix_reduction_of_auxiliary_bounds.mul t c (rational_matrix_bound.up t (M := not_mem_of_residue_relations (Pᵀ * (K * P))) fun i j => hint _ (k i j)) using 1
    rw [map_mul, map_mul, ← Matrix.mul_assoc, SiegelGeometry.number_field_prime_condition_16.complexify_transpose_1, ← conj_transpose_cast_int, ← conjTranspose_mul, matrix_mul_cancel_of_mul_eq_one p, Matrix.mul_assoc]))
end
theorem cast_integral_form : not_mem_of_residue_relations (scaled_mul_mem_filtration D.L ℤ) = scaled_mul_mem_filtration D.L ℂ := rfl
theorem siegel_geometry_of_analytic_data (h : σ ∈ exi_130 g) (δ : SiegelGeometry.GermExpressionBound g) (b : ∀ i j, |complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 δ.1 σ) i j| ≤ T) (i : power_series_order_ideal g) :
    |(real_matrix_of_int δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * complex_of_rooted_direction_system σ) *ᵥ (real_matrix_of_int δ⁻¹.1)ᵀ i| ≤ T ∧ ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * complex_of_rooted_direction_system σ) *ᵥ s| ≤ T →
      |s ⬝ᵥ J (Fin g) ℝ *ᵥ (real_matrix_of_int δ⁻¹.1)ᵀ i| ≤ T := by
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, -⟩ := (coefficient_norm_estimate g).1 σ h
  replace deriv_eq_sub_base_value : _ = _ := deriv_eq_sub_base_value
  have e := congrArg real_matrix_of_int (SymplecticGroup.mem_iff'.1 δ⁻¹.2)
  rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, show real_matrix_of_int (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ)] at e
  have a : |(real_matrix_of_int δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * complex_of_rooted_direction_system σ) *ᵥ (real_matrix_of_int δ⁻¹.1)ᵀ i| ≤ T := by
    change |(real_matrix_of_int δ⁻¹.1ᵀ * (J (Fin g) ℝ * complex_of_rooted_direction_system σ * real_matrix_of_int δ⁻¹.1)) i i| ≤ T
    rw [show real_matrix_of_int δ⁻¹.1ᵀ * (J (Fin g) ℝ * complex_of_rooted_direction_system σ * real_matrix_of_int δ⁻¹.1) = J (Fin g) ℝ * complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 δ.1 σ) by
      rw [SiegelGeometry.finite_place_chordal_distance_properties.T.symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold δ h]
      linear_combination (norm := noncomm_ring) (e * real_matrix_of_int δ.1 - real_matrix_of_int δ⁻¹.1ᵀ * J (Fin g) ℝ * real_matrix_inv_mul δ) * complex_of_rooted_direction_system σ * real_matrix_of_int δ⁻¹.1]
    rcases i with i | i <;> simpa [J, mul_apply, one_apply] using b _ _
  refine ⟨a, fun s k => abs_le_of_sq_le_sq ?_ ((abs_nonneg _).trans a)⟩
  have := coordinate_sq_le_inv_diag tensor_valuation_bound.posSemidef s (complex_of_rooted_direction_system σ *ᵥ (real_matrix_of_int δ⁻¹.1)ᵀ i)
  rw [mulVec_mulVec, ← vecMul_transpose (complex_of_rooted_direction_system σ), ← dotProduct_mulVec, mulVec_mulVec, SiegelGeometry.finite_type_of_open_fiber_point, neg_mul, mul_assoc, derivation_coordinate_eq_sum, mul_neg_one, neg_neg,
    eq_neg_of_add_eq_zero_left deriv_eq_sub_base_value, neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg, neg_mul_neg] at this
  exact this.trans ((le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul k a (abs_nonneg _) ((abs_nonneg _).trans a)).trans_eq
    (sq T).symm)))
theorem exists_nonvanishing_inverse_minor (σ : WittCoordinateLift g) (δ : SiegelGeometry.GermExpressionBound g) : ∃ I, zero_free_polydisc_iff_ring_bifiltration σ (δ⁻¹.1.submatrix id I) ≠ 0 :=
  exists_independent_test_columns (L := derivation_to_triples σ * not_mem_of_residue_relations δ⁻¹.1) (F := not_mem_of_residue_relations δ.1 * fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g)) (by
    rw [Matrix.mul_assoc, matrix_mul_cancel_of_mul_eq_one (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ), derivation_to_triples, fromCols_mul_fromRows]; simp)
theorem lattice_estimate_of_iterate_growth (h : IterateGrowthBounds D l r τ B q) {m V R} (z : IntegralMatrixRealization l r m V R) (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) {P δ} (k : ProjectiveLatticeEmbedding D τ x T P δ)
    (s : WeightedIrreducibilityBounds T P.1 P⁻¹.1 (corrected_block_apply D.L (block_mem_lie_algebra_iff x))) (t : 2 ≤ T) (t1 : D.n ≤ T) (t2 : m ≤ T) (matrix_submodule_bound_combined : B + q ≤ T) : ∃ Ξ : transform_compatible D.n ℂ,
      (∀ ξ, (exists_equivariant_coordinate_algebra l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ) ↔ ∃ a, Ξ *ᵥ a = ξ) ∧ (∀ a : complex_coordinate_condition D.n ℕ, complex_function_condition_2 is_integrally_closed_mv_polynomial_fin (D.e2 (Ξ *ᵥ fun i => a i))) ∧
      ∀ i, rational_matrix_bound T 8 (not_mem_of_residue_relations δ.1 * is_analytic_over_of_involution_preserving r (Ξᵀ i) * not_mem_of_residue_relations δ⁻¹.1) := by
  obtain ⟨d, d0, a⟩ := proj_comp_smul_add s P.mul_inv
  replace a := (a T le_rfl t (by simpa using t1)).2
  have e : not_mem_of_residue_relations V * (not_mem_of_residue_relations P.1 * ((2 * d ^ 2 : ℂ) • (not_mem_of_residue_relations P⁻¹.1 * algebra_transform_1 (corrected_block_apply D.L (block_mem_lie_algebra_iff x)) * not_mem_of_residue_relations P.1))) =
      (2 * d ^ 2 * m : ℂ) • ((1 + exists_equivariant_coordinate_algebra l) * D.pm x * not_mem_of_residue_relations P.1) := by
    rw [mul_smul_comm, mul_assoc, matrix_mul_cancel_of_mul_eq_one P.mul_inv, ← pm_eq_coordinate_eval, ← SiegelGeometry.number_field_prime_condition_16.transform_eq_complexification V, show SiegelGeometry.number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over V = _ from z.hV, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_add, map_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, mul_comm (m : ℂ), mul_assoc (1 + exists_equivariant_coordinate_algebra l)]
    rfl
  generalize (2 * d ^ 2 : ℂ) • (not_mem_of_residue_relations P⁻¹.1 * algebra_transform_1 (corrected_block_apply D.L (block_mem_lie_algebra_iff x)) * not_mem_of_residue_relations P.1) = Y at a e
  have c := (exists_graded_family_model h).pm (m := D.mem) (m' := D.mem) x
  have exists_square_decomposition_of_quartic := (exists_graded_family_model h).aeval_tower_eq_eval_map
  have ite_101 := projection_idempotent_1 (mem_homogeneous_system_1 hx.1)
  rw [hx.2, A.Is.lie_target_unique] at c
  refine ⟨(2 * m : ℂ) • (not_mem_of_residue_relations V * (not_mem_of_residue_relations P.1 * Y)), fun ξ => ⟨fun ⟨f1, f2⟩ => ⟨(2 * m * (2 * d ^ 2 * m) * 2 : ℂ)⁻¹ • not_mem_of_residue_relations P⁻¹.1 *ᵥ ξ, ?_⟩, ?_⟩,
    fun a' => ?_, fun i => ?_⟩
  · rw [e, smul_smul, smul_mulVec, mulVec_smul, mulVec_mulVec, mul_assoc _ (not_mem_of_residue_relations P.1), ← map_mul, P.mul_inv, map_one, mul_one,
      ← mulVec_mulVec, f2, add_mulVec, one_mulVec, f1, ← two_smul ℂ, smul_comm, smul_smul _ (2 : ℂ), inv_smul_smul₀]
    simp [d0.ne', z.m0.ne']
  · rintro ⟨a, rfl⟩
    rw [e, smul_smul, mulVec_mulVec, mulVec_mulVec, mul_smul_comm, mul_smul_comm]
    constructor <;> congr 2
    · linear_combination (norm := noncomm_ring) exists_square_decomposition_of_quartic * D.pm x * not_mem_of_residue_relations P.1
    · linear_combination (norm := noncomm_ring) (ite_101 + c * exists_equivariant_coordinate_algebra l * D.pm x + exists_equivariant_coordinate_algebra l * D.pm x * exists_square_decomposition_of_quartic * D.pm x + exists_equivariant_coordinate_algebra l * ite_101) * not_mem_of_residue_relations P.1
  · have mixed_anticommutator_eq_scaled_delta : complex_function_condition_2 is_integrally_closed_mv_polynomial_fin (ad D.L ℂ (((m : ℂ) • (not_mem_of_residue_relations V * (not_mem_of_residue_relations P.1 * Y))) *ᵥ fun i => a' i)) := fun i j => by
      rw [ad, Matrix.sum_apply]
      refine sum_mem fun k _ => mul_mem ?_ (intCast_mem _ _)
      rw [mulVec, dotProduct]
      exact sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ m) ((int_matrix_mem_subring is_integrally_closed_mv_polynomial_fin V).mul ((int_matrix_mem_subring _ P.1).mul
        fun i j => (a i j).1) k s)) (natCast_mem _ _)
    rw [mul_smul, smul_mulVec, IsHypersurfacePresentation.e2, ad_smul_of_comm_ring]
    generalize ad D.L ℂ _ = X at mixed_anticommutator_eq_scaled_delta
    rw [show 1 + (2 : ℂ) • X + (2 : ℂ)⁻¹ • ((2 : ℂ) • X) ^ 2 = not_mem_of_residue_relations 1 + (X + X) + (X * X + X * X) by rw [map_one]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)]
    exact fun i j => add_mem (add_mem (int_matrix_mem_subring _ 1 i j) (add_mem (mixed_anticommutator_eq_scaled_delta i j) (mixed_anticommutator_eq_scaled_delta i j))) (add_mem (mixed_anticommutator_eq_scaled_delta.mul mixed_anticommutator_eq_scaled_delta i j) (mixed_anticommutator_eq_scaled_delta.mul mixed_anticommutator_eq_scaled_delta i j))
  · have y2 : not_mem_of_residue_relations δ.1 * is_analytic_over_of_involution_preserving r (((2 * m : ℂ) • (not_mem_of_residue_relations V * (not_mem_of_residue_relations P.1 * Y)))ᵀ i) * not_mem_of_residue_relations δ⁻¹.1 =
        ∑ j, (2 * Y j i) • not_mem_of_residue_relations (δ.1 * sum_mul_vec_smul R (V *ᵥ P.1ᵀ j) * δ⁻¹.1) := by
      rw [show ((2 * m : ℂ) • (not_mem_of_residue_relations V * (not_mem_of_residue_relations P.1 * Y)))ᵀ i = ∑ j, (2 * Y j i) • block_mem_lie_algebra_iff ((m : ℝ) • projective_line_zero_count (V *ᵥ P.1ᵀ j)) from funext fun s => by
        rw [← mul_assoc, ← map_mul, transpose_apply, Matrix.smul_apply, mul_apply, Finset.smul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [SiegelGeometry.number_field_prime_condition_16.complexify_quadratic_matrix_apply, show (V * P.1) s j = (V *ᵥ P.1ᵀ j) s from rfl]
          simp only [block_mem_lie_algebra_iff, projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring,
        map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, ← complexify_linear_combination, map_smul, ← z.hR, map_mul, map_mul, mul_smul_comm, smul_mul_assoc, ← SiegelGeometry.number_field_prime_condition_16.transform_eq_complexification (sum_mul_vec_smul _ _)]; rfl
    intro u v
    rw [y2, Matrix.sum_apply]
    refine height_linear_forms_le t (sum_mul_pow_eq_pow_mul_sum t (by simpa using t1) fun j =>
      mul_comp_group_hom t (mul_comp_group_hom t (height_linear_forms_le t (hint (k := 1) 2 (by simpa using t))) (a j i)) (hint _ (abs_le_pow_of_sq_le t ?_)))
    obtain ⟨f1, f2⟩ := z.exists_base_coordinates_of_galois_stable_line h hx (P.1ᵀ j)
    obtain ⟨map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := z.sum_sq_norm_inner_matrix_mul_vec_eq h hx f1
    have := k.hA _ map_ring_bifiltration_exp_mul_exp u v
    have n0 := quadratic_forms_bound hx.1 (projective_line_zero_count (P.1ᵀ j))
    have n1 := quadratic_forms_bound hx.1 (projective_line_zero_count (V *ᵥ P.1ᵀ j))
    rw [← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3] at this
    refine this.trans (le_trans ?_ (pow_le_restrict_scalars t (k := 9) (by omega)))
    calc _ ≤ T * (T * (T ^ 2 * (T ^ 2 * (T ^ 2 * T)))) := by
          gcongr
          refine lie_bracket_matrix_intertwine.trans ?_
          gcongr
          refine f2.trans ?_
          gcongr
          exacts [by nlinarith, k.hP j]
      _ = _ := by ring

theorem analytic_polynomial_condition_of_reduction (k : zilber_pink_height_conjecture) (pow_100 : SiegelGeometry.valuation_reduction_principle) : analytic_polynomial_bound_16 := fun nu derivative_transformed_section mem_span_bounded_kernel_vectors exists_rational_intertwiner_of_weight_vanishing norm_lt_one_of_trace_bounds sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := exists_nonzero_specialization_factor pow_100 nu derivative_transformed_section mem_span_bounded_kernel_vectors sp n g q
  obtain ⟨c₂, st⟩ := uniform_bounds_of_certificates exists_rational_intertwiner_of_weight_vanishing norm_lt_one_of_trace_bounds n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, spe_100⟩ : ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c :=
    ⟨_, Nat.le_add_right _ (c₁ + (n + (g + g) + p + b + (g + g) ^ g + 23)), by omega, by omega⟩
  refine ⟨c, fun D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h 𝒥 B₀ hB ⟨⟨a, _⟩, ⟨C, C0, e⟩, _⟩ => ?_⟩
  obtain e | ⟨x, hx⟩ := (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)).eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, fun T y f s => (e.le ⟨s.1.1, f⟩).elim⟩
  obtain ⟨C, P⟩ := exists_generated_degree_bound_1 h hB k a C0 e
  obtain ⟨x, hx, Z, rational_matrix_subspace_power_bounds, variable_degree_and_coeff_le⟩ := st D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h x hx
  obtain ⟨m, V, R, z, sc⟩ := sc D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h
  have g2 := fun y hy => derivation_mul_period_eq_zero (disjoint_average_norm_dist_bounds (τ y)) (τ y) ▸ det_sub_conj_ne_zero (exists_combined_theta_data h hy)
  obtain ⟨P', δ', k', s1', s2'⟩ := (sc Z _ le_rfl).2 x hx variable_degree_and_coeff_le
  obtain ⟨U', h_loc_12120, h_mem_471, h_le_3050⟩ := exists_homogeneous_of_bounded_polynomial (projection_gram_det_ne_zero_and hB hx.1).1 ((hypersurface_evaluation_eq D x).symm.trans (projection_gram_det_ne_zero_and hB hx.1).2) s1' P'.mul_inv
  obtain ⟨W', h_le_5032, h_loc_14471, h_le_6198⟩ := exists_homogeneous_of_bounded_polynomial (g2 x hx) (stacked_period_inverse_formula (exists_combined_theta_data h hx)) s2' (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ')
  have c0 : ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∀ {u w : ℂ}, u ≠ 0 → w ≠ 0 → 𝒥 y * w ^ b / u ^ p ≠ 0 := fun y hy u w u0 wei_121 => by
    simp [(P.2 y hy).1, u0, wei_121]
  refine ⟨(𝒥 x * W'.det ^ b / U'.det ^ p)⁻¹, inv_ne_zero (c0 x hx h_loc_12120 h_le_5032), fun T₀ y f s T₁ l1 => ?_⟩
  have hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := ⟨s.1.1, f⟩
  have exists_square_decomposition_of_quartic : ((B : ℝ) + Z + 2) ^ c₁ ≤ T₁ := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero c₂) (B + 2)
    have := Nat.pow_le_pow_left (show B + Z + 2 ≤ (B + 2) ^ (c₂ + 1 + 1) by
      have := rational_matrix_subspace_power_bounds.trans (Nat.pow_le_pow_right (by omega) (c₂.le_add_right 1)); rw [pow_succ, mul_add]; omega) c₁
    exact_mod_cast this.trans ((pow_mul _ _ _).ge.trans ((Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) e1).trans l1)))
  have exi_119 : ∀ k : ℕ, k ≤ c → (k : ℝ) ≤ T₁ := fun k l => Nat.cast_le.2 (l.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega) c).trans l1)))
  obtain ⟨⟨t, t2, matrix_submodule_bound_combined⟩, sc⟩ := sc T₀ T₁ (by exact_mod_cast (Nat.pow_le_pow_right (by omega) e2).trans l1)
  obtain ⟨P₁, δ, k₁, s1, s2⟩ := sc y hy s
  obtain ⟨U, u0, u1, mem_subfield_of_algebraic_sequence⟩ := exists_homogeneous_of_bounded_polynomial (projection_gram_det_ne_zero_and hB hy.1).1 ((hypersurface_evaluation_eq D y).symm.trans (projection_gram_det_ne_zero_and hB hy.1).2) s1 P₁.mul_inv
  obtain ⟨W, wei_121, tez_100, twm_100⟩ := exists_homogeneous_of_bounded_polynomial (g2 y hy) (stacked_period_inverse_formula (exists_combined_theta_data h hy)) s2 (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ)
  have d1 := exi_119 (Fintype.card (Fin D.n)) (by simp; omega)
  have d2 := exi_119 (Fintype.card (power_series_order_ideal g)) (by simp; omega)
  have d3 := exi_119 (mollify_support_and_fderiv D.L D.y₀) ((Nat.div_le_self _ _).trans ((rank_le_width _).trans (by omega)))
  have analytic_complexity_bound := exi_119 g (by omega)
  replace mem_subfield_of_algebraic_sequence := mem_subfield_of_algebraic_sequence _ le_rfl t d1
  replace h_le_3050 := h_le_3050 _ exists_square_decomposition_of_quartic t d1
  replace twm_100 := twm_100 _ le_rfl t d2
  replace h_le_6198 := h_le_6198 _ exists_square_decomposition_of_quartic t d2
  replace k' := k'.mono (by positivity) exists_square_decomposition_of_quartic
  obtain ⟨Ξ, x1, deformed_anticommutator, cubic_parameter_bound⟩ := lattice_estimate_of_iterate_growth h z hx k' ⟨s1'.1, s1'.2.imp fun d ⟨evr_100, blm_100, def_100⟩ => ⟨evr_100, blm_100.trans exists_square_decomposition_of_quartic, fun i j =>
    finite_scale_index.W.IntegralLinearIndependence.mono (def_100 i j) (by rwa [pow_one, pow_one])⟩⟩ t (exi_119 _ (by omega)) t2 matrix_submodule_bound_combined
  have function_subring_on : ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∀ ξ, exists_equivariant_coordinate_algebra l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ → ∀ (U : transform_compatible (mollify_support_and_fderiv D.L D.y₀) ℂ) (W : WittCoordinateLift g)
      (U' : transform_compatible (mollify_support_and_fderiv D.L D.y₀) ℂ) (W' : WittCoordinateLift g), U.det ≠ 0 → U'.det ≠ 0 → 𝒥 x * W'.det ^ b / U'.det ^ p * star (𝒥 y * W.det ^ b / U.det ^ p) *
        ((projection_inverse_identities D B₀ y * U)ᴴ * not_mem_of_residue_relations (scaled_mul_mem_filtration D.L ℤ) * (D.e2 ξ * (projection_inverse_identities D B₀ x * U'))).det ^ p =
      C * ((stacked_period_matrix (τ y) * W)ᴴ * not_mem_of_residue_relations (J (Fin g) ℤ) * ((1 + is_analytic_over_of_involution_preserving r ξ) * (stacked_period_matrix (τ x) * W'))).det ^ b := fun x hx y hy ξ f U W U' W' u u' => by
    have := star_ne_zero.2 u
    rw [det_pairing_change_basis, det_pairing_change_basis, complex_cast_symplectic_form, cast_integral_form, (augmented_weights (exists_combined_theta_data h hy).1).1, star_div₀, star_mul', star_pow, star_pow, mul_pow, mul_pow]
    field_simp
    linear_combination W'.det ^ b * star W.det ^ b * P.ext h hB hx hy f.1 f.2
  have e0 : D.e2 0 = 1 := by simp [IsHypersurfacePresentation.e2, ad_zero_2]
  have p0 := fun y hy => function_subring_on y hy y hy 0 ⟨mulVec_zero _, mulVec_zero _⟩
  simp only [e0, map_zero, add_zero, Matrix.one_mul] at p0
  have minimal_prime_component_bound : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {G G' : Matrix ι d ℂ} (K : Matrix ι ι ℤ), complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring G →
    complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring G' → (Gᴴ * not_mem_of_residue_relations K * G').det ∈ smooth_mollifier_commutator_deriv_bound := fun K a b => complex_function_condition_2.det ((complex_function_condition_2.mul (fun i j => star_mem_family (a j i)) (int_matrix_mem_subring _ K)).mul b)
  have nat_cast_add_one_ne_zero : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {F F' : Matrix ι d ℂ} {K : Matrix ι ι ℂ} {U U' : Matrix d d ℂ},
      (Fᴴ * K * F').det ≠ 0 → U.det ≠ 0 → U'.det ≠ 0 → ((F * U)ᴴ * K * (F' * U')).det ≠ 0 := fun {_ _ _ _ _ _ F F' K U U'} a b c => by
    have := det_pairing_change_basis F F' K 1 U U'
    rw [Matrix.one_mul, Matrix.one_mul] at this
    exact this ▸ mul_ne_zero (mul_ne_zero (star_ne_zero.2 b) a) c
  have norm_lt_one_of_trace_bounds : ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ((stacked_period_matrix (τ y))ᴴ * not_mem_of_residue_relations (J (Fin g) ℤ) * stacked_period_matrix (τ x)).det ≠ 0 := fun x hx y hy => by
    rw [complex_cast_symplectic_form, (augmented_weights (exists_combined_theta_data h hy).1).1, derivation_mul_period_eq_zero]; exact det_period_sub_conj_ne_zero h hx hy
  have analytic_growth_bound_of_local_estimates : ∀ y ∈ D.X, ∀ u v, quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count u) ≤ T₁ → quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count v) ≤ T₁ → |((u ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ v : ℤ) : ℝ)| ≤ T₁ ^ 1 := fun y hy u v a b =>
    abs_le_pow_of_sq_le t ((real_pairing_eq_int_cast u v ▸ ((nu D n1 y hy y hy).2.2.2.2.2.2.2 _ _).2 :).trans (mul_le_pow_add_of_le_pow t (a.trans_eq (pow_one _).symm)
      (b.trans_eq (pow_one _).symm) (quadratic_forms_bound hy _)))
  have analytic_bound_of_sum : ∀ δ : SiegelGeometry.GermExpressionBound g, ∀ i j, |((δ.1ᵀ * (J (Fin g) ℤ * δ.1)) i j : ℝ)| ≤ T₁ ^ 1 := fun δ i j => by
    rw [← mul_assoc, SymplecticGroup.mem_iff'.1 δ.2, pow_one]
    refine le_trans ?_ (one_le_two.trans t)
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
  have complex_linear_part_basis : ∀ a, not_mem_of_residue_relations δ'.1 * (stacked_period_matrix (τ x) * W') + ∑ k, a k • (not_mem_of_residue_relations δ'.1 * is_analytic_over_of_involution_preserving r (Ξᵀ k) * not_mem_of_residue_relations δ'⁻¹.1 * (not_mem_of_residue_relations δ'.1 * (stacked_period_matrix (τ x) * W'))) =
      not_mem_of_residue_relations δ'.1 * ((1 + is_analytic_over_of_involution_preserving r (Ξ *ᵥ a)) * (stacked_period_matrix (τ x) * W')) := fun a => by
    rw [show Ξ *ᵥ a = ∑ k, a k • Ξᵀ k from funext fun i => by simp [mulVec, dotProduct, mul_comm], map_sum, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_assoc, matrix_mul_cancel_of_mul_eq_one (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ'), map_smul, Matrix.smul_mul, Matrix.mul_smul]
  obtain ⟨d, d0, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero⟩ := kernel_embedding_estimate t (exi_119 _ (by simp; omega)) (k := 15) (x := jacobian_minor_criterion (not_mem_of_residue_relations δ'.1 * (stacked_period_matrix (τ y) * W)))
    (v := fun a : Fin D.n → Fin (Fintype.card (Fin g) + 1) => jacobian_minor_criterion (not_mem_of_residue_relations δ'.1 * ((1 + is_analytic_over_of_involution_preserving r (Ξ *ᵥ fun i => (a i : ℕ))) * (stacked_period_matrix (τ x) * W'))))
    (fun a I => rational_matrix_bound.det t analytic_complexity_bound fun i j => by
      rw [← complex_linear_part_basis, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
      exact log_height_add_le_of_finrank_le t (height_linear_forms_le t (h_le_6198 _ _)) (sum_mul_pow_eq_pow_mul_sum t d1 fun k => mul_comp_group_hom t (height_linear_forms_le t (hint (k := 1) (a k : ℕ) (by
        simpa using exi_119 (a k) (by have := (a k).2; simp at this; omega)))) ((cubic_parameter_bound k).mul t d2 (h_le_6198.up t) _ _))) (by
      obtain ⟨a, ha⟩ := (x1 _).1 (exists_bounded_coeffs_of_mem_span h hy hx)
      obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ := eventually_analytic_orbit_relation h hy hx
      have frame_residual : (Y * W').det ≠ 0 := det_mul Y W' ▸ mul_ne_zero (right_ne_zero_of_mul (by rw [← det_mul, y2]; exact det_sub_conj_ne_zero (exists_combined_theta_data h hx))) h_le_5032
      rw [← mul_nonsing_inv_cancel_left _ W frame_residual.isUnit, ← Matrix.mul_assoc (stacked_period_matrix _), ← Matrix.mul_assoc (stacked_period_matrix _), ← mixed_anticommutator_eq_scaled_delta, ← ha,
        Matrix.mul_assoc (1 + _), ← Matrix.mul_assoc (not_mem_of_residue_relations _), minor_mul_right]
      simp only [← complex_linear_part_basis]
      exact Submodule.smul_mem _ _ (eq_zero_of_grid_vanishing _ _ _))
    fun I => complex_function_condition_2.det (S := is_integrally_closed_mv_polynomial_fin) fun i j => (int_matrix_mem_subring _ _).mul (twm_100.is_integrally_closed_mv_polynomial_fin (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ)) _ _
  obtain ⟨E, inverse_matrix_relations, decode_assignment, E2⟩ := tangent_minor_cross_identity t (exi_119 p (by omega)) (exi_119 b (by omega)) (0 : Fin D.n → Fin (Fintype.card (Fin g) + 1))
    (c0 y hy u0 wei_121) (c0 x hx h_loc_12120 h_le_5032)
    ⟨bounded_algebraic_integer_of_matrix_bounds t d1 d3 P₁.mul_inv mem_subfield_of_algebraic_sequence fun i j => analytic_growth_bound_of_local_estimates y hy.1 _ _ (k₁.hP i) (k₁.hP j), nat_cast_add_one_ne_zero (projection_gram_det_ne_zero_and hB hy.1).1 u0 u0, minimal_prime_component_bound _ u1 u1⟩
    ⟨bounded_algebraic_integer_of_matrix_bounds t d2 analytic_complexity_bound (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ) twm_100 (analytic_bound_of_sum _), minimal_prime_component_bound _ tez_100 tez_100⟩
    (bounded_algebraic_integer_of_matrix_bounds t d1 d3 P'.mul_inv h_le_3050 fun i j => analytic_growth_bound_of_local_estimates x hx.1 _ _ (k'.hP i) (k'.hP j))
    ⟨bounded_algebraic_integer_of_matrix_bounds t d2 analytic_complexity_bound (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ') h_le_6198 (analytic_bound_of_sum _), nat_cast_add_one_ne_zero (norm_lt_one_of_trace_bounds x hx x hx) h_le_5032 h_le_5032⟩ ⟨valuation_bound_of_zero_free_polydisc, d0⟩ (p0 y hy U W U W u0 u0) (p0 x hx U' W' U' W' h_loc_12120 h_loc_12120)
    (fun a => ⟨function_subring_on x hx y hy (Ξ *ᵥ fun i => (a i : ℕ)) ((x1 _).2 ⟨_, rfl⟩) U W U' W' u0 h_loc_12120, complex_function_condition_2.det (S := is_integrally_closed_mv_polynomial_fin) ((complex_function_condition_2.mul (fun i j =>
      IsIntegral.map (starRingEnd ℂ).toIntAlgHom (mem_subfield_of_algebraic_sequence.is_integrally_closed_mv_polynomial_fin P₁.mul_inv j i)) (int_matrix_mem_subring _ _)).mul ((deformed_anticommutator _).mul (h_le_3050.is_integrally_closed_mv_polynomial_fin P'.mul_inv)))⟩) (by
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, ← Pi.zero_def, mulVec_zero, e0, map_zero, add_zero, Matrix.one_mul]
      exact ⟨minimal_prime_component_bound _ u1 h_mem_471, minimal_prime_component_bound _ tez_100 h_loc_14471, nat_cast_add_one_ne_zero (norm_lt_one_of_trace_bounds x hx y hy) wei_121 h_le_5032⟩) fun s hs => by
      have := derivation_six_eq_zero (s • fun I => ∏ j, ((stacked_period_matrix (τ y) * W)ᴴ * not_mem_of_residue_relations (J (Fin g) ℤ) * not_mem_of_residue_relations δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← det_mul_eq_dot_product, Matrix.mul_assoc _ (not_mem_of_residue_relations δ'⁻¹.1), matrix_mul_cancel_of_mul_eq_one (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := exists_nonvanishing_inverse_minor (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_restrict_scalars (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (siegel_geometry_of_analytic_data (exists_combined_theta_data h hy) δ k₁.blo_104 (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero inverse_matrix_relations (pow_ne_zero _ wei_121), ?_⟩
  rintro (S | S) <;> refine finite_scale_index.W.IntegralLinearIndependence.mono ?_ fin
  · convert mul_comp_group_hom t E2 (height_linear_forms_le t (ten_101 t (exi_119 p (by omega)) (exi_114 t d1 d3 P₁.mul_inv mem_subfield_of_algebraic_sequence (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * scaled_mul_mem_filtration D.L ℂ)
      fun i j => height_linear_forms_le t (k := 1) ?_))) using 1
    · rw [Sum.elim_inl, exists_integral_regular_representation, ← Matrix.mul_assoc, det_mul _ U, mul_pow]
      field_simp
    · convert hint _ (analytic_growth_bound_of_local_estimates y hy.1 _ _ (S.2 i) (k₁.hP j)) using 1
      rw [Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, scaled_mul_mem_filtration, SiegelGeometry.number_field_prime_condition_16.complexify_quadratic_matrix_apply]
  · convert mul_comp_group_hom t decode_assignment (height_linear_forms_le t (ten_101 t (exi_119 b (by omega)) (exi_114 t d2 analytic_complexity_bound (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ) twm_100
      (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * (J (Fin g) ℂ)ᵀ) fun i j => height_linear_forms_le t (k := 1) ?_))) using 1
    · rw [Sum.elim_inr, zero_free_polydisc_iff_ring_bifiltration, ← Matrix.mul_assoc, det_mul _ W, ← (augmented_weights (exists_combined_theta_data h hy).1).2, ← det_transpose (_ * _ * _), transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
      ring
    · convert hint (-(S.1ᵀ i ⬝ᵥ J (Fin g) ℤ *ᵥ δ⁻¹.1ᵀ j)) (by
        convert (siegel_geometry_of_analytic_data (exists_combined_theta_data h hy) δ k₁.blo_104 j).2 _ (S.2 i) using 1
        · generalize S.1 = S
          rw [Int.cast_neg, abs_neg, ← Matrix.map_J _ (Int.castRingHom ℝ)]
          simp [dotProduct, mulVec, real_matrix_of_int, -Fintype.sum_sum_type, -Matrix.map_J]
        · exact pow_one _) using 1
      rw [J_transpose, ← complex_cast_symplectic_form, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, SiegelGeometry.number_field_prime_condition_16.complexify_quadratic_matrix_apply, -Fintype.sum_sum_type]

end finite_scale_index.polynomial_differentiation_condition_1.R
