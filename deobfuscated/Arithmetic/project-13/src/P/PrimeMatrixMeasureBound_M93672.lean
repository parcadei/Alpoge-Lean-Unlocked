import P.SmoothTransitionChainRule_M87777

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform MetricCone Ari_102.int_102.Sub Ari_102.Closed_1

theorem prime_matrix_measure_bound : prime_measure_condition_5 := by
  intro c2 A k E ℓ s u j G hk hs hus h₀ hs'
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.exi_113 ((s : ℚ), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - (i : ℕ) * k)
  set Z := T.exists_group_factorization ((G : ℝ) * padicValInt ℓ u)
      (A.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 ((s : ℚ), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - G * k)))
  have e0 : prime_degree_bounds_map_cast_int_matrix (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1)) = (E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) := by
    have q : eventually_bounded_family_relation_of_mem_adjoin ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [eventually_bounded_family_relation_of_mem_adjoin]
    have := PrimeMatrixConstructions.filtration_step_of_comparison E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have h_loc_6404 : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hus)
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
    refine (map_monomial_1 _ ((A.disjoint_average_norm_dist_bounds ℓ).mono (c2 A k E s j hk hs'))).trans ?_
    rw [map_split_matrix_image ℓ split, int_102.Sub.ring_map_comp_compatible, PolynomialMatrixMethods.ev, binary_monomial_row_mul_symmetric_power]
    have ev : (((!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1,
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1)) =
        (-s, 1) := by simp
    rw [ev, ← PolynomialMatrixMethods.ev, projection_matrix_bound]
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

end w_arith.E.BlockNormalForm
