import P.ExistsBaseCoordinatesOfGaloisStableLin_M84741

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 real_matrix_inv_mul to_real_of_int up)
open W (GermExpressionBound)
open finite_scale_index.polynomial_differentiation_condition_1.T (map_pow_and_aeval_of_map_mul_right clear)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y v : complex_coordinate_condition D.n ℝ} {T : ℝ}
  {m : ℕ} {V : transform_compatible D.n ℤ} {R : Fin D.n → upper_half_plane_relation g ℤ}

theorem real_matrix_of_int_injective {κ : Type} {A A' : Matrix κ κ ℤ} (h : real_matrix_of_int A = real_matrix_of_int A') : A = A' :=
  Matrix.ext fun i j => Int.cast_injective (α := ℝ) (congrFun (congrFun h i) j)
theorem realification_integer_linear_combination {a : ℕ} {κ : Type} [Fintype κ] (c : κ → ℤ) (b : κ → complex_coordinate_condition a ℤ) : projective_line_zero_count (∑ i, c i • b i) = ∑ i, (c i : ℝ) • projective_line_zero_count (b i) :=
  funext fun j => by simp [projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
theorem valuation_bound_of_trace_nondegeneracy {U : RootCorootAxioms D.n} (a : D.SmallRangeSequence U y) (b : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.subobject_of_weighted_submodule y) (s : D.sd y = 0) :
    ∀ u ∈ derivation_residue_set U, ∀ u' ∈ derivation_residue_set U, ad D.L ℝ u *ᵥ u' = 0 := by
  have c := ad_mem_of_rational_generators (L := D.L) fun x m x' m' => rational_cast_mem_real_span (b x m x' m')
  have z : derivation_residue_set (D.subobject_of_weighted_submodule y) ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 ((finrank_residue_inf_plane (lie_compatible_of_small_range (small_range_sequence_of_det a.1))).trans (congrArg (2 * ·) s))
  have k : ∀ u ∈ derivation_residue_set U, ad D.L ℝ y *ᵥ u = 0 := fun u m => z.le ⟨c y a.2.2 u m, u, rfl⟩
  have e : D.subobject_of_weighted_submodule y ≤ D.exists_common_valuation_denominator U := sInf_le ⟨fun x m x' m' => mem_matrix_centralizer_iff.2 fun w n => by
    rw [exists_section_derivative_matrix, mem_matrix_centralizer_iff.1 m w n, mem_matrix_centralizer_iff.1 m' w n, ad_zero_2, zero_mulVec, mulVec_zero, add_zero],
    mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun u m => by rw [ad_mul_vec_eq_neg_swap, k u m, neg_zero]⟩
  refine fun u m u' m' => eq_zero_of_quadratic_form_nonpos a.1 ?_
  rw [pairing_eq_of_polynomial_constraint (k (ad D.L ℝ u *ᵥ u') (lie_sub_of_sub a.2.1 u m u' m')), ad_skew_adjoint, mem_centralizer_iff_ad_mul_vec_eq_zero.1 (derivation_residue_set_le_iff.2 e (c u m u' m')) u m, mulVec_zero, dotProduct_zero,
    neg_neg]
variable (D l) in
def Gal_100 (y : complex_coordinate_condition D.n ℝ) (T : ℝ) (U : Set (complex_coordinate_condition D.n ℤ)) : Prop := y ∈ Submodule.span ℝ (projective_line_zero_count '' U) ∧ ∀ u ∈ U, bifiltration_and_deriv_compatibility_of_over l *ᵥ projective_line_zero_count u = projective_line_zero_count u ∧
  ad D.L ℝ y *ᵥ projective_line_zero_count u = 0 ∧ quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count u) ≤ T ∧ ∀ u' ∈ U, ad D.L ℝ (projective_line_zero_count u) *ᵥ projective_line_zero_count u' = 0
theorem tor (nu : finite_fiber_closure) (mem_span_bounded_kernel_vectors : power_series_evaluation_valuation_condition) (n : ℕ) : ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) g l r τ B q m V R y (Z : ℕ) (T : ℝ) (P : matrix_transformation_group D.n), D.n ≤ n →
    IterateGrowthBounds (g := g) D l r τ B q → IntegralMatrixRealization l r m V R → y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) → GermExpressionBound D Z y → 2 ≤ T → D.n ≤ T → m ≤ T → Z ≤ T →
    (∀ i, quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (P.1ᵀ i)) ≤ T) → ∃ U, Gal_100 D l y (T ^ c) U := by
  obtain ⟨c₀, mem_span_bounded_kernel_vectors⟩ := eventually_norm_sub_fderiv_le_second_variable mem_span_bounded_kernel_vectors n
  obtain ⟨c₁, -, nu⟩ := nu n
  refine ⟨1 + (6 * c₀ + (1 + (6 * c₀ + 3))), fun D g l r τ B q m V R y Z T P n1 h z hy ⟨_, s, N, exists_symplectic_action_with_shift, U, u1, mem_subfield_of_algebraic_sequence, is_compatible_lie_extension, triple_sub_one_mul_eq_zero⟩ t t1 t2 matrix_submodule_bound_combined hP => ?_⟩
  obtain ⟨c, c1, mem_span_bounded_kernel_vectors⟩ := mem_span_bounded_kernel_vectors D.n n1
  have cs := fun v w => ((nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2 v w).2
  have norm_bound_operator_action := valuation_bound_of_trace_nondegeneracy u1 mem_subfield_of_algebraic_sequence s
  choose b evr_100 blm_100 using fun i => triple_sub_one_mul_eq_zero (P.1ᵀ i)
  replace evr_100 : ∀ i, projective_line_zero_count (b i) ∈ derivation_residue_set U := fun i => rational_cast_mem_real_span (evr_100 i)
  have def_100 : ∀ i, ∀ x ∈ derivation_residue_set U, ((N : ℝ) • projective_line_zero_count (P.1ᵀ i) - projective_line_zero_count (b i)) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 := fun i x m => LinearMap.mem_ker
    (f := dotProductBilin ℝ ℝ ((N : ℝ) • projective_line_zero_count (P.1ᵀ i) - projective_line_zero_count (b i)) ∘ₗ (scaled_mul_mem_filtration D.L ℝ).mulVecLin).1 (mul_vec_mem_of_generators.2 (fun x m => by
      have := congrArg (Rat.cast : ℚ → ℝ) (blm_100 i x m)
      change ((N : ℝ) • projective_line_zero_count (P.1ᵀ i) - projective_line_zero_count (b i)) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field x = 0
      simpa [projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, dotProduct, mulVec, scaled_mul_mem_filtration] using this) m)
  have N2 : (N : ℝ) ≤ T := (Nat.cast_le.2 exists_symplectic_action_with_shift).trans matrix_submodule_bound_combined
  have par_102 : ∀ i, quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (b i)) ≤ T ^ 3 := fun i => by
    have e := def_100 i _ (evr_100 i)
    have := cs (projective_line_zero_count (P.1ᵀ i)) (projective_line_zero_count (b i))
    rw [sub_dotProduct, smul_dotProduct, ← neg_eq_iff_eq_neg.2 (pairing_eq_of_polynomial_constraint (norm_bound_operator_action y u1.2.2 _ (evr_100 i))), smul_eq_mul] at e
    refine (quadratic_forms_bound hy.1 (projective_line_zero_count (b i))).eq_or_lt.elim (fun o => o ▸ by positivity) fun o => le_of_mul_le_mul_right ?_ o
    calc _ = N ^ 2 * (projective_line_zero_count (P.1ᵀ i) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ projective_line_zero_count (b i)) ^ 2 := by
          linear_combination (quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (b i)) - N * (projective_line_zero_count (P.1ᵀ i) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ projective_line_zero_count (b i))) * e
      _ ≤ T ^ 2 * (T * quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (b i))) := by
          gcongr
          exact this.trans (mul_le_mul_of_nonneg_right (hP i) o.le)
      _ = _ := by ring
  obtain ⟨ρ, e0⟩ : ∃ ρ : Fin D.n → complex_coordinate_condition D.n ℤ, ∀ j i, (ρ j i : ℝ) = m * projective_line_zero_count (P.1ᵀ j) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ (bifiltration_and_deriv_compatibility_of_over l *ᵥ projective_line_zero_count (b i) - projective_line_zero_count (b i)) :=
    ⟨fun j i => P.1ᵀ j ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ V *ᵥ b i - 2 * m * P.1ᵀ j ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ b i, fun j i => by
      rw [Int.cast_sub, Int.cast_mul, ← real_pairing_eq_int_cast, ← real_pairing_eq_int_cast, cast_mul_vec, show V.map _ = _ from z.hV]
      simp only [smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, mulVec_sub, dotProduct_smul, dotProduct_add,
        dotProduct_sub, smul_eq_mul]
      push_cast
      ring⟩
  have w : ∀ x : complex_coordinate_condition D.n ℝ, (∀ s ∈ Set.range ρ, projective_line_zero_count s ⬝ᵥ x = 0) ↔ bifiltration_and_deriv_compatibility_of_over l *ᵥ ∑ i, x i • projective_line_zero_count (b i) = ∑ i, x i • projective_line_zero_count (b i) := fun x => by
    have : ∀ j, projective_line_zero_count (ρ j) ⬝ᵥ x = m * projective_line_zero_count (P.1ᵀ j) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ (bifiltration_and_deriv_compatibility_of_over l *ᵥ ∑ i, x i • projective_line_zero_count (b i) - ∑ i, x i • projective_line_zero_count (b i)) := fun j => by
      rw [mulVec_sum, ← Finset.sum_sub_distrib, mulVec_sum, dotProduct_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mulVec_smul, ← smul_sub, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_left_comm, ← e0, mul_comm, projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Rat.cast_intCast]
    simp only [Set.forall_mem_range, this, mul_eq_zero_iff_left (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')]
    refine ⟨fun k => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun v => ?_)),
      fun k j => by rw [k, sub_self, mulVec_zero, dotProduct_zero]⟩
    obtain ⟨c, rfl⟩ := exists_transpose_row_expansion P v
    rw [dotProduct_comm, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_dotProduct, k, smul_zero]
  obtain ⟨v, v1, v2, -⟩ := mem_span_bounded_kernel_vectors ⌊T ^ 4⌋₊ (Set.range ρ) (by
    rintro _ ⟨j, rfl⟩ i
    have k : ∀ u, quadratic_forms_eq_sum_embeddings D y u ≤ T ^ 3 → |projective_line_zero_count (P.1ᵀ j) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ u| ≤ T ^ 2 := fun u h =>
      abs_le_pow_of_sq_le t ((cs _ _).trans (mul_le_pow_add_of_le_pow (i := 1) (j := 3) t ((hP j).trans_eq (pow_one T).symm) h (quadratic_forms_bound hy.1 u)))
    rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor, Int.cast_abs, e0, abs_mul, Nat.abs_cast, mulVec_sub, dotProduct_sub]
    exact mul_le_pow_add_of_le_pow t (t2.trans_eq (pow_one T).symm) ((abs_sub _ _).trans ((add_le_add (k _ ((quadratic_form_action_invariant h hy _).trans_le (par_102 i))) (k _ (par_102 i))).trans
      (ana_101 t 2))) (abs_nonneg _))
  have v3 : ∀ j i, |(v j i : ℝ)| ≤ T ^ (6 * c₀) := fun j i => le_trans (by exact_mod_cast (v1 j).1 i)
    ((up t (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) c).trans (pow_le_restrict_scalars t (by omega)))
  have le_mul_pow_succ_of_div_le : ∀ j, projective_line_zero_count (∑ i, v j i • b i) ∈ derivation_residue_set U := fun j => Set.mem_of_eq_of_mem (realification_integer_linear_combination (v j) b)
    (sum_mem fun i _ => Submodule.smul_mem _ _ (evr_100 i))
  have integer_height_one_prime : ∀ j, projective_line_zero_count (∑ i, v j i • b i) = ∑ i, projective_line_zero_count (v j) i • projective_line_zero_count (b i) := fun j => (realification_integer_linear_combination _ _).trans (by simp only [projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Rat.cast_intCast])
  refine ⟨Set.range fun j => ∑ i, v j i • b i, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := exists_transpose_row_expansion P y
    have m1 := sub_mem (Submodule.smul_mem _ (N : ℝ) u1.2.2) (sum_mem (t := Finset.univ) fun i _ => Submodule.smul_mem _ (c i) (evr_100 i))
    have e : (N : ℝ) • y = ∑ i, c i • projective_line_zero_count (b i) := sub_eq_zero.1 (eq_zero_of_quadratic_form_nonpos hy.1 (by
      rw [pairing_eq_of_polynomial_constraint (norm_bound_operator_action y u1.2.2 _ m1), neg_eq_zero]
      nth_rw 1 [hc]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, def_100 i _ m1, smul_zero]))
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 is_compatible_lie_extension.ne')).1 (Set.mem_of_eq_of_mem e (Submodule.mem_comap
      (f := Fintype.linearCombination ℝ fun i => projective_line_zero_count (b i)).1 (Submodule.span_le.2 ?_ (v2 c ((w c).2 (by rw [← e, mulVec_smul, hy.2]))))))
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨j, rfl⟩, integer_height_one_prime j⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨(integer_height_one_prime j).symm ▸ (w _).1 fun s hs => ?_, norm_bound_operator_action y u1.2.2 _ (le_mul_pow_succ_of_div_le j), ?_, Set.forall_mem_range.2 fun i => norm_bound_operator_action _ (le_mul_pow_succ_of_div_le j) _ (le_mul_pow_succ_of_div_le i)⟩
  · simpa [projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, dotProduct] using congrArg (Int.cast : ℤ → ℝ) ((v1 j).2 s hs)
  have exists_subst_hom_preserving_constant : ∀ (f : Fin D.n → ℝ) k, (∀ i, |f i| ≤ T ^ k) → |∑ i, v j i * f i| ≤ T ^ (1 + (6 * c₀ + k)) := fun f k h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
      (mul_le_pow_add_of_le_pow t (v3 j i) (h i) (abs_nonneg _))).trans (by
        rw [nsmul_eq_mul, Finset.card_fin]; exact mul_le_pow_add_of_le_pow t (t1.trans_eq (pow_one T).symm) le_rfl (by positivity)))
  rw [pairing_eq_of_polynomial_constraint (norm_bound_operator_action y u1.2.2 _ (le_mul_pow_succ_of_div_le j)), realification_integer_linear_combination]
  simp only [mulVec_sum, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
  exact (neg_le_abs _).trans (exists_subst_hom_preserving_constant _ _ fun i => exists_subst_hom_preserving_constant _ _ fun i' => abs_le_pow_of_sq_le t ((cs _ _).trans (mul_le_pow_add_of_le_pow t (par_102 i) (par_102 i') (quadratic_forms_bound hy.1 _))))
theorem exists_integral_orbit_realization (h : IterateGrowthBounds D l r τ B q) (z : IntegralMatrixRealization l r m V R) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) {U : Set (complex_coordinate_condition D.n ℤ)} {k : ℕ} (u : Gal_100 D l y (T ^ k) U)
    (t : 2 ≤ T) (t1 : m ≤ T) (t2 : B + q ≤ T) : ∃ U' : Set (upper_half_plane_relation g ℤ), complex_of_rooted_direction_system (τ y) ∈ Submodule.span ℝ (real_matrix_of_int '' U') ∧ ∀ A ∈ U',
      PlaceSpecialization (real_matrix_of_int A) ∧ complex_of_rooted_direction_system (τ y) * real_matrix_of_int A = real_matrix_of_int A * complex_of_rooted_direction_system (τ y) ∧ ((eval_ratio_field_descent A : ℤ) : ℝ) ≤ T ^ (1 + (2 + k)) ∧ ∀ A' ∈ U', A * A' = A' * A := by
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_common_valuation_denominator h
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  have shifted_commutator_sandwich_eq_zero : ∀ a ∈ U, ∀ A ∈ Z, A * sum_mul_vec_smul R a = sum_mul_vec_smul R a * A := fun a m A m' => real_matrix_of_int_injective (by
    rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, z.hR, mul_smul_comm, smul_mul_assoc, (map_zeta_ratio_inv_action A m').2.2.2 _ (u.2 a m).1])
  refine ⟨_, (determinant_product_equations_of_fintype y hy).2 m V R z U u.1, ?_⟩
  rintro A (⟨a, m, rfl⟩ | m)
  · obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := u.2 a m
    obtain ⟨evr_100, blm_100⟩ := z.sum_sq_norm_inner_matrix_mul_vec_eq h hy a1
    have c : complex_of_rooted_direction_system (τ y) * real_matrix_of_int (sum_mul_vec_smul R a) = real_matrix_of_int (sum_mul_vec_smul R a) * complex_of_rooted_direction_system (τ y) := by rw [z.hR, mul_smul_comm, smul_mul_assoc, real_linear_combination_period_formula h hy a1 a2]
    refine ⟨evr_100, c, (real_matrix_descent_eq_int_cast (exists_combined_theta_data h hy) evr_100 c).ge.trans (blm_100.trans (mul_le_pow_add_of_le_pow t (t2.trans_eq (pow_one T).symm) (mul_le_pow_add_of_le_pow t (pow_le_pow_left₀
      (Nat.cast_nonneg _) t1 2) a3 (quadratic_forms_bound hy.1 _)) (mul_nonneg (sq_nonneg _) (quadratic_forms_bound hy.1 _)))), ?_⟩
    rintro A' (⟨a', m', rfl⟩ | m')
    · have := (h.lie _ _ a1 (u.2 a' m').1).2
      rw [le_one_sub_inv_mul a' m', coordinate_map_eq_sum, coordinate_map_eq_sum, coordinate_map_eq_sum, map_zero, sub_eq_zero] at this
      exact real_matrix_of_int_injective (by rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, z.hR, z.hR, smul_mul_smul_comm, smul_mul_smul_comm, this])
    · exact (shifted_commutator_sandwich_eq_zero a m A' m').symm
  · refine ⟨(map_zeta_ratio_inv_action A m).2.1, (determinant_product_equations_of_fintype y hy).1 A m, le_trans (by exact_mod_cast (map_zeta_ratio_inv_action A m).2.2.1) (le_trans (a := (B : ℝ)) (by linarith)
      (le_self_pow₀ (one_le_two.trans t) (by omega))), ?_⟩
    rintro A' (⟨a', m', rfl⟩ | m')
    exacts [shifted_commutator_sandwich_eq_zero a' m' A m, (map_zeta_ratio_inv_action A m).1 A' m']
theorem inj (h : IterateGrowthBounds D l r τ B q) : Set.InjOn τ (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) := fun x hx y hy e => by
  have d := abs_val_form_le h hx hy
  rw [e, sub_self, eq_comm, smul_eq_zero_iff_right two_ne_zero] at d
  have f : bifiltration_and_deriv_compatibility_of_over l *ᵥ (x - y) = x - y := by rw [mulVec_sub, hx.2, hy.2]
  have b := fixed_vector_theta_identity h hx f
  rw [d, mul_zero, zero_mul, sub_self, eq_comm, smul_eq_zero_iff_right two_ne_zero] at b
  have t := (h.fraction_field_evaluation x hx _ (prime_ideal_chart_criterion h hx.2 f)).1 ⟨_, rfl⟩
  rw [coordinate_map_eq_sum, b, zero_pow two_ne_zero, trace_zero, eq_comm, mul_eq_zero_iff_left (by exact_mod_cast h.inv.2.2.2.2.ne')] at t
  replace t := eq_zero_of_quadratic_form_nonpos hx.1 t
  rw [mulVec_sub, ad_mul_vec_self_1, zero_sub, neg_eq_zero] at t
  exact coordinates_injective hy.1 hx.1 hy.1 ((eq_zero_of_recursive_divisibility t).trans (eq_zero_of_recursive_divisibility (ad_mul_vec_self_1 y)).symm)

theorem analytic_polynomial_of_height (k : zilber_pink_height_conjecture) : analytic_polynomial_condition_128 := fun pow_100 nu derivative_transformed_section mem_span_bounded_kernel_vectors n g q => by
  obtain ⟨c, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec pow_100 derivative_transformed_section n g q
  obtain ⟨c', tr⟩ := tor nu mem_span_bounded_kernel_vectors n
  refine ⟨c * (1 + (2 + c')), fun D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h => ⟨integral_of_derivation_valuation_bounds h k, inj h, fun y hy => ⟨fun x hx => ?_, fun Z int_109 => ?_⟩⟩⟩
  · have e := factor_of_mul_period_eq_zero ((Matrix.mul_assoc _ _ _).trans (period_matrix_relation h hx hy))
    refine ⟨_, left_ne_zero_of_mul (b := (derivation_to_triples (τ y) * ((1 - is_analytic_over_of_involution_preserving r (D.co y x)) * fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g) :) :).det) ?_, e⟩
    rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + _),
      mul_eq_one_comm.1 (low h hy (exists_bounded_coeffs_of_mem_span h hx hy).1 (exists_bounded_coeffs_of_mem_span h hx hy).2).2, Matrix.one_mul, derivation_to_triples, fromCols_mul_fromRows]
    simp
  obtain ⟨m, V, R, z, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h
  obtain ⟨⟨t, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec Z
  obtain ⟨P, δ, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec y hy int_109
  refine ⟨⟨δ, fun i j => (integer_matrix_certificate_spec.blo_104 i j).trans ((le_self_pow₀ (one_le_two.trans t) (by omega)).trans_eq (pow_mul _ _ _).symm)⟩, fun s => ?_⟩
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 matrix_submodule_bound_combined integer_matrix_certificate_spec.hP
  obtain ⟨U', u1, mem_subfield_of_algebraic_sequence⟩ := exists_integral_orbit_realization h z hy u t t2 integral_base_of_positive_level
  exact ⟨U', u1, fun A a => ⟨specialization_cast_real_iff.1 (mem_subfield_of_algebraic_sequence A a).1, by exact_mod_cast (mem_subfield_of_algebraic_sequence A a).2.2.1.trans_eq (pow_mul _ _ _).symm, (mem_subfield_of_algebraic_sequence A a).2.2.2⟩⟩

end finite_scale_index.polynomial_differentiation_condition_1.R
