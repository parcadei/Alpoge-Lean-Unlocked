import P.MatrixBoundOfLatticeData_M79878
import P.TorusLieLiftExpressionBound_M54977

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.L
open Matrix Complex SiegelGeometry is_admissible_matrix is_admissible_matrix.PointedDifferentialAlgebra
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht definable_coordinate_bounds TorusCoordinateRealization NormalizedWeightCoordinates integral_differential_tensor_lattice arithmetic_lie_lift map_mod_principal InvolutionPreservingRepresentation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def matrix_finsupp_condition : Prop := uniform_matrix_bound_1 7 fun g r _ 𝔲 D R => ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∀ d (t : ℝ), ConjugateIntegralOrder (definable_coordinate_bounds (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ PolynomialMatrix_4.E 45 R ∧ ∃ T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p, is_admissible_matrix.PolynomialExpressionBound (bounded_doubled_coordinates g 𝔲 ⊔ arithmetic_lie_lift ⊥ T) N
theorem matrix_finsupp_of_valuation_growth (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (X : complex_span_of_rational_vectors.Ext) (h0 : integral_differential_tensor_lattice) (exists_congruent_lift_of_small_coordinates : square_corner_number_field_polynomial_condition) (lc : torus_lie_lift_expression_bound) : matrix_finsupp_condition := by
  classical
  intro g M lv r 𝔲 D R ⟨exists_common_period_mod_ideal, hn, hα, sp⟩
  have hM : M ≤ R := (PolynomialMatrix_4.le_expansion 95 M).trans exists_common_period_mod_ideal.1
  have hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R := le_trans (Nat.le_add_left _ g) ((PolynomialMatrix_4.le_expansion 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans exists_common_period_mod_ideal.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans exists_common_period_mod_ideal.2
  have maximal_valuation_difference : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, affine_lie_morphism_of_torsion_fixed⟩ := galois_equivariant_correspondence_growth.valuation_growth_sequence_bound G l b
    (exists_congruent_lift_of_small_coordinates g M ⟨lv.1, (Nat.factorial_dvd_factorial (PolynomialMatrix_4.exp_bound_mono (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, exists_bounded_integral_solution⟩ := period_coordinate_list.pointed_submodule_finiteness (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R exists_common_period_mod_ideal
  have h_loc_15100 := le_refl R
  have relation_factorial_bound := le_refl (PolynomialMatrix_4.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, assemble_modular_levels⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (is_admissible_complex_matrix g r M)) +
    Fintype.card (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, hc⟩ := ((((labeled_family_agreement.const C).mul labeled_family_agreement.analytic_at_matrix_of).pow (PolynomialMatrix_4.E 40 R)).add (labeled_family_agreement.const R)).differential_elimination_bound (c' := PolynomialMatrix_4.E 45 R) (by
    rw [← assemble_modular_levels, ← eB]; exact (PolynomialMatrix_4.con_101 (k := 44) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))))
  have M0 := lv.1
  generalize PolynomialMatrix_4.E 40 R = c₁ at lc hc
  generalize PolynomialMatrix_4.E 45 R = c₂ at eval_eq_zero_of_aeval_eq_zero_of_indep
  clear relation_factorial_bound be hR exists_common_period_mod_ideal lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, CompatibleLevelOperators, ⟨s, cc, hs, x0, x1⟩, -⟩ := affine_lie_morphism_of_torsion_fixed p pm
  clear affine_lie_morphism_of_torsion_fixed
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T CompatibleLevelOperators.1)
  have t0 := (ht_nonneg_of_number_field y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : is_admissible_complex_matrix g r M → ℂ, ∀ k, is_admissible_matrix.co M T k = is_admissible_matrix.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, is_admissible_matrix.co M T k = is_admissible_matrix.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have exists_rational_intertwiner_of_weight_vanishing : ∀ i, is_admissible_matrix.compare_compatible_matrix_images D.α (is_admissible_matrix.co M T) i = is_admissible_matrix.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [is_admissible_matrix.compare_compatible_matrix_images, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, dist_le_of_observable_family_close.θ, ← PointedDifferentialAlgebra.coordinate_estimate_eq ((D.sep p pm T CompatibleLevelOperators.1).2 ⟨1, one_mem _, T, CompatibleLevelOperators, (is_admissible_matrix.one_matrix_action T).symm⟩), definable_coordinate_bounds, exists_rational_intertwiner_of_weight_vanishing, exists_rational_intertwiner_of_weight_vanishing,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ exists_homogenization (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := normalized_height_eq_log_height_div_degree h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, transcendence_basis_specialization_step, hβ⟩ := exists_bounded_monomial_relation hs cc j
    obtain ⟨γ, f, symmetric_shear_conjugation, hf⟩ := D.gen T CompatibleLevelOperators.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, transcendence_basis_specialization_step⟩, ⟨transcendence_basis_specialization_step.1.symm, fun S x => (transcendence_basis_specialization_step.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, le_one_sub_inv_mul⟩ := exists_bounded_integer_solution (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (exists_bounded_integral_solution ι R A a x).2) maximal_valuation_difference
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (exists_rational_intertwiner_of_weight_vanishing i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => symmetric_shear_conjugation k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at le_one_sub_inv_mul
    refine ⟨q, a1, a2, le_one_sub_inv_mul ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [le_one_sub_inv_mul]
    refine (exists_homogenization_prod_le_sum h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [height_zpow_2 h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((coordinate_height_le_2 h0 y _).trans hh) (homogenization_nonneg h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, transform_generated_degree, map_affine_points⟩ := exists_finite_extension_of_bounded_powers k (x := fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.exponential_period_and_fourth_power M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := exists_extension_matrix_data K
  have hU : ∀ j, exists_homogenization (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (scaled_correction_lift h0 K (map_affine_points (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (map_affine_points (some _)) (zpow_mem (map_affine_points (some _)) _)⟩)
    ⟨CompatibleLevelOperators.1, map_affine_points none, fun i => by rw [definable_coordinate_bounds, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, T, CompatibleLevelOperators, (galois_equivariant_correspondence_growth.polynomial_bound_sup_rational_blocks l (exists_bounded_polynomial_lift_2 ((doubled_coordinates_index_bound X D.symm).2 R sp)) _ N
    (galois_equivariant_correspondence_growth.witt_lift_le_arithmetic_lift l galois_equivariant_correspondence_growth.orthogonal_splitting_bot CompatibleLevelOperators.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (ht_nonneg_of_number_field _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) eval_eq_zero_of_aeval_eq_zero_of_indep))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast transform_generated_degree.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have le_one_sub_inv_mul := Finset.sum_le_card_nsmul Finset.univ (fun i : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M => exists_homogenization (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (bounded_algebraic_integer_mul h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (map_affine_points (some _))
      (zpow_mem (map_affine_points (some _)) _)).trans (by
      have := height_zpow_2 h0 K (x := u i.2) (map_affine_points (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at le_one_sub_inv_mul
  rw [height_eq_of_complex_coordinates_eq h0]
  have iterate_two_pow_le_ack := le_one_sub_inv_mul.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 iterate_two_pow_le_ack
  change _ + ∑ i : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M, exists_homogenization (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end differentiable_function_integral_estimate.L
