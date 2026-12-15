import P.PrimeLipschitzCriteria_M12104
import P.EvApplyEqEvProj_M54162
import P.MatrixActionMemOfMapsLe_M07785

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.PrimeCounting_1
open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform MetricCone Ari_102.int_102.Sub Ari_102.Closed_1

theorem unimodular_tuple_sum_identity {A : DenseRationalPlaceSystem} {k : ℕ} (E : IntegralUnimodularTuple A k) (s : ℤ) (j : ℕ) (hk : 2 ≤ k)
    (hs : E.uniform_polynomial_criterion ((s : ℚ), 1)) :
    E.map_111 (j + 1) ≤ prime_degree_bounds_map_cast_int_matrix (weighted_atlas_transform.symmetric_power_matrix !![1, -s; 0, 1] (j + 1))
      (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun i : Fin (j + 1) => (E.exi_113 ((s : ℚ),
        1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - (i : ℕ) * k)) := by
  set g : Matrix (Fin 2) (Fin 2) ℚ := cast_int_matrix ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, cast_int_matrix, Matrix.det_fin_two]
  have pt : matrix_coordinate_pair g = ((s : ℚ), 1) := by simp [hg, cast_int_matrix, matrix_coordinate_pair]
  have idx : E.exists_common_coordinate_indexing ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = j + 1 := by
    rw [Data_1.exists_common_coordinate_indexing, show ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j : ℝ) = ((E.arithmetic_compatibility_of_three_comparisons - j : ℤ) : ℝ) by push_cast; rfl,
      Int.ceil_intCast]
    omega
  have exists_glued_residue_data := NumberFieldGenerationBounds.matrix_coordinate_exceptional_fiber E.toData_1 hk det (pt ▸ hs) ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) (j + 1)
  rw [pt, E.fiber_value_eq_of_criterion hs,
    show E.exi_107.step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = E.model_at_level (j + 1) from congrArg E.model_at_level idx] at exists_glued_residue_data
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.map_111 (j + 1)).exi_108 (symmetric_power_matrix g (j + 1)) ≤ (E.model_at_level (j + 1)).exists_glued_residue_data g (j + 1) :=
    le_iSup_of_le (j + 1)
      (by rw [one, int_102.Sub.map_one_1]; exact monotone_setoid_comap _ (E.degree_piece_le_of_le le_rfl))
  have unit := (det_symmetric_power_ne_zero det (j + 1)).isUnit
  rw [prime_degree_bounds_map_cast_int_matrix, PrimeMatrixConstructions.cast_symmetric_power_matrix, ← hg]
  have back : E.map_111 (j + 1) =
      ((E.map_111 (j + 1)).exi_108 (symmetric_power_matrix g (j + 1))).map (symmetric_power_matrix g (j + 1)) := by
    rw [map_eq_comap_of_inverse_2 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
      matrix_pullback_comp, Matrix.mul_nonsing_inv _ unit, comap_valuation_eq_one_iff_3]
  refine back.le.trans (map_monomial_1 _ ((low.trans exists_glued_residue_data).trans (submodule_family_sum_mono fun i => Mri_100.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem unimodular_tuple_local_norm_bound {A : DenseRationalPlaceSystem} {k : ℕ} (E : IntegralUnimodularTuple A k) (ℓ : Nat.Primes) (s u : ℤ)
    (j G : ℕ) (hk : 2 ≤ k) (hs : s ≠ 0) (hu : u ∣ s) (h₀ : E.uniform_polynomial_criterion (0, 1))
      (hs' : E.uniform_polynomial_criterion ((s : ℚ), 1)) :
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)))
        ((A.pl ℓ).T.exists_group_factorization ((G : ℝ) * padicValInt ℓ u)
          (A.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 ((s : ℚ), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - G * k)))) ≤
      A.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1)) := by
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit :=
    fun i => (E.exi_113 ((s : ℚ), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - (i : ℕ) * k)
  set Z := T.exists_group_factorization ((G : ℝ) * padicValInt ℓ u)
    (A.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 ((s : ℚ), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - G * k)))
  have e0 : prime_degree_bounds_map_cast_int_matrix (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1)) = (E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) := by
    have q : eventually_bounded_family_relation_of_mem_adjoin ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [eventually_bounded_family_relation_of_mem_adjoin]
    have := PrimeMatrixConstructions.filtration_step_of_comparison E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have h_loc_6404 : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hu)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.exists_uniform_valuation_bound_of_is_algebraic ((i : ℕ) * padicValInt ℓ s) (A.disjoint_average_norm_dist_bounds ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.prime_congruence_1 ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.exists_uniform_valuation_bound_of_is_algebraic ((i : ℕ) * padicValInt ℓ s) (A.disjoint_average_norm_dist_bounds ℓ (V i)) ≤ A.disjoint_average_norm_dist_bounds ℓ (V i) := by
        have := span_power_bound_antitone_1 (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
          (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [zero_stage_eq_self hC.1] at this
      refine h1.trans ((A.disjoint_average_norm_dist_bounds ℓ).mono (Mri_100.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((transform_le_transform_iff _ hC.1 origin_mem_unit_cone_1).2 hC.2.1).trans (span_power_bound_antitone_1 ?_ origin_mem_unit_cone_1)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))).map (PolynomialMatrixMethods.ev 0 (j + 1)) ≤ Z := by
    have split := PrimeMatrixConstructions.symmetric_power_adjugate_mul (g := !![1, -s; 0, 1])
      (by simp [Matrix.det_fin_two]) (j + 1)
    refine (map_monomial_1 _ ((A.disjoint_average_norm_dist_bounds ℓ).mono (unimodular_tuple_sum_identity E s j hk hs'))).trans ?_
    rw [map_split_matrix_image ℓ split, int_102.Sub.ring_map_comp_compatible, PolynomialMatrixMethods.ev, binary_monomial_row_mul_symmetric_power]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add]
    rw [← PolynomialMatrixMethods.ev, projection_matrix_bound]
    refine PolynomialMatrixMethods.inf_map_le_of_scalar_maps _ _ fun i => ?_
    rw [PolynomialMatrixMethods.ev_apply_eq_ev_proj, A.exists_monic_annihilator_of_commute ℓ _ (A.prime_congruence_1 ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      PolynomialMatrixMethods.padic_val_int_pow_2 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j))) Z
      ≤ T.rel (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1))))
          ((A.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))).map (PolynomialMatrixMethods.ev 0 (j + 1))) +
        T.rel ((A.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))).map (PolynomialMatrixMethods.ev 0 (j + 1))) Z := by
        rw [e0]
        exact RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
    _ = A.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1)) := by
        rw [T.ree_100 key, add_zero]
        rfl

end ExplicitBounds_1.PrimeCounting_1
