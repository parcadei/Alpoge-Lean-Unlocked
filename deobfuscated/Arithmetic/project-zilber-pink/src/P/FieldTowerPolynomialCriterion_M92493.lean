import P.IsIntegralOfPrimeLocalTests_M69963
import P.ExistsExponentialCountingParameters_M64142

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomials_9.bounded_span_condition
open finite_scale_index finite_scale_index.RationalBoxApproximation Set Pointwise PolynomialMethods.B.FiniteRelationWitnesses
attribute [local instance] map_tensor_action_1

theorem field_tower_polynomial_criterion (lv : finite_scale_index.F.CanonicalHeights_1) (exists_valuation_comparison_family : dehomogenization_coeff_spec_1) (fr : weighted_irreducibility_automorphism_condition) (exists_bezout_on_zero_locus : B.finite_encoding_bound) (galois_valuation_estimate : B.cut_out_in_weight_translate_and_iterate) : smoothness_condition :=
    fun D M s r θ ζ b₀ b C C' κ M0 lie_word_functional_list local_congruence_of_intertwining ge hb h_ne_zero_319 fs hC Γ reindex_sigma_of_admissible V commuting_span_involution_bound r' Θ δ d e K e0 fg _ co arithmetic_analytic_parametrization_base_change => by
  classical
  have g1 : Γ ≤ D.norm_kronecker_eq_mul 1 := fun γ g => mem_unit_bound_of_transformation lv (reindex_sigma_of_admissible.1 γ g)
  obtain ⟨Λ, l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := prod_map_permuted_ratio (Λ := D.norm_kronecker_eq_mul M) g1 (fun _ u => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv u)) (isi_100 lv)
  obtain ⟨T, t1, t2⟩ := reindex_sigma_of_admissible.2
  obtain ⟨-, T', h_loc_9356, h_loc_18714⟩ := PolynomialMethods.F.index (D := D) lv M0
  obtain ⟨N, U, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := exists_quartic_duplication_matrix (H := D.norm_kronecker_eq_mul 1) (fun γ g => t2 γ (algebraic_adjoin_of_dimension_gap lv g)) fun γ g => h_loc_18714 γ (algebraic_adjoin_of_dimension_gap lv g)
  have i : sta_100 D.L D.y₀ N b := ⟨fun γ g => reindex_sigma_of_admissible.1 γ (n1 g), U, eight_mul_sq_le_add_three_cube.trans ((Nat.factorial_le (Nat.mul_le_mul t1 h_loc_9356)).trans (by omega)),
    fun γ g => mixed_sum_le_cube γ (mem_unit_bound_of_transformation lv g)⟩
  obtain ⟨P, -, p⟩ := definable_chart_fiber_condition lv exists_valuation_comparison_family exists_bezout_on_zero_locus galois_valuation_estimate i reindex_sigma_of_admissible n1 polynomial_bound_by_sixth_power
  obtain ⟨Q, bracket_quadratic_form_le, q⟩ := definable_chart_fiber_condition lv exists_valuation_comparison_family exists_bezout_on_zero_locus galois_valuation_estimate i (R := s) ⟨fun γ g => algebraic_adjoin_of_dimension_gap lv (exi_119 g), T, t1, fun γ g => (t2 γ g).imp fun _ u => ⟨u.1, l1 u.2⟩⟩
    (n1.trans l1) polynomial_bound_by_sixth_power
  obtain ⟨ι, _, o, def_101, -, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩ := exists_transversal_card_le_cover (Λ := D.norm_kronecker_eq_mul M) fun γ g => t2 γ (algebraic_adjoin_of_dimension_gap lv g)
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := co.form
  obtain ⟨k₀, -, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := local_congruence_of_intertwining.form
  have kf : ∀ i, CutOutInWeight_1 D.L D.y₀ N (s * δ) (o i • V) := fun i =>
    (q.mem_level_three_of_related (q.c.km (Nat.mul_le_mul_right δ shifted_commutator_sandwich_eq_zero) (cut_out_in_polynomial_weight (fun i => valuation_eval_le_one (le_inf n1 power_growth_estimate_of_le_pow) (mul_106 i)) arithmetic_analytic_parametrization_base_change))).1 _ (exists_square_decomposition_of_quartic (ist_100 i))
  have poly_prime_of_valuation_test := p.inv commuting_span_involution_bound
  have small_range_measure_transfer : ∀ m, permuted_coordinate_valuation_gap Λ (multiplicity_locus (o · • V) m) ⊆ multiplicity_locus (o · • V) m := by
    rintro m _ ⟨μ, u, x, h, rfl⟩
    refine membership_under_reindexing (fun i i' => (o i')⁻¹ * (μ * o i) ∈ Γ) (fun i w => ?_) (fun i₁ i₂ i' a c => parameter_product_le_1 _ _ ?_) h
    · obtain ⟨β, a, γ, c, z⟩ := exists_affine_fourth_power_repr _ (mul_mem u (exists_square_decomposition_of_quartic (ist_100 i)))
      obtain ⟨i', v⟩ := matrix_criterion_of_valuation_reduction β a
      have v' : (o i')⁻¹ * (μ * o i) ∈ Γ := by rw [z, ← mul_assoc]; exact mul_mem v c
      exact ⟨i', v', by rw [← smul_eq_cast_mul_vec poly_prime_of_valuation_test v', mul_smul]; exact smul_mem_smul_set w⟩
    · simpa [mul_assoc] using mul_mem (inv_mem a) c
  have integral_coordinate_specialization := fun m (h : m ∈ Finset.Icc 1 s) =>
    have det_is_unit_1 : CutOutInWeight_1 D.L D.y₀ Λ (b ^ 3 * δ) (multiplicity_locus (o · • V) m) := (small_range_measure_transfer m).antisymm subset_valuation_closure ▸ q.c'.km (by
      rw [Finset.card_powersetCard, pow_succ b 2, mul_assoc, ← mul_assoc _ s]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right two_pos (def_101.trans t1)))).trans (by omega)))) (q.mem_level_three_of_related (cut_out_in_weight_biunion fr (Finset.univ.powersetCard m) fun B u =>
          q.finite_intersection_property kf ((Finset.mem_Icc.1 h).1.trans_eq (Finset.mem_powersetCard.1 u).2.symm))).2
    fs Λ exists_square_decomposition_of_quartic exi_119 _ _ d e K e0 fg det_is_unit_1 fun σ f x h => by
      have index_weight : x ∈ D.X := det_is_unit_1.elim fun _ z => (z.2.le h).1
      have m := fun i => matrix_action_mem_of_maps_le lv (inv_mem (ist_100 i)) index_weight
      obtain ⟨x', x1, deformed_anticommutator, -⟩ := co.rat σ f x index_weight
      refine ⟨x', membership_under_reindexing (fun i i' => (σ ∘ ·) '' con_100 D.L D.y₀ Θ {arithmeticAction_1 (o i)⁻¹ x} = con_100 D.L D.y₀ Θ {arithmeticAction_1 (o i')⁻¹ x'}) (fun i w => ?_)
        (fun i₁ i₂ i' a c => ?_) h, deformed_anticommutator⟩
      · obtain ⟨y', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := co.rat σ f _ (m i)
        obtain ⟨β, a, rfl⟩ := local_congruence_of_intertwining.sep y' mixed_anticommutator_eq_scaled_delta x' x1 (y2.symm.trans ((congrArg _ (cone_singleton_action lv ad_mul_vec_eq_inclusion_mul_ad_mul_projection le_rfl (inv_mem (ist_100 i)) x)).trans deformed_anticommutator))
        obtain ⟨i', c⟩ := matrix_criterion_of_valuation_reduction β a
        refine ⟨i', h_le_4472.trans ?_, ?_⟩
        · rw [← matrix_mul_action_eq_comp_apply]
          exact (cone_singleton_action lv mul_106 inf_le_right (Subgroup.mem_inf.2 ⟨c, mul_mem (inv_mem (ist_100 i')) a⟩) y').symm
        · rw [← smul_eq_cast_mul_vec poly_prime_of_valuation_test c]
          exact smul_mem_smul_set (mem_of_cone_image_eq arithmetic_analytic_parametrization_base_change f (mem_smul_set_iff_inv_smul_mem.1 w) mixed_anticommutator_eq_scaled_delta h_le_4472)
      obtain ⟨ε, a1, a2⟩ := co.sep _ (m i₁) _ (m i₂) (image_injective.2 σ.injective.comp_left (a.trans c.symm))
      rw [Subgroup.mem_inf] at a1
      have : o i₂ * (ε * (o i₁)⁻¹) = 1 := congrArg Subtype.val (analytic_on_complex_ball.P.exists_embedding_transcendental_image lv lie_word_functional_list index_weight ⟨_, mul_mem (ist_100 i₂) (mul_mem a1.2 (inv_mem (ist_100 i₁)))⟩ (by
        rw [matrix_mul_action_eq_comp_apply, matrix_mul_action_eq_comp_apply, ← a2]; exact smul_inv_smul (o i₂) x))
      exact (parameter_product_le_1 _ _ (by rw [inv_eq_of_mul_eq_one_right this, inv_mul_cancel_right]; exact a1.1)).symm
  obtain ⟨i₀, z⟩ := matrix_criterion_of_valuation_reduction 1 (one_mem _)
  have a := fun W (w : W ∈ {W | domain_pair_condition D.L D.y₀ Γ V W}) => (p.lift commuting_span_involution_bound w).imp fun y u => And.intro u.1.1 (And.intro u.2
    ((q.opt (y := y) kf i₀ (((one_smul _ V).symm.trans (smul_eq_cast_mul_vec poly_prime_of_valuation_test z)) ▸ u.1) small_range_measure_transfer).imp fun m v =>
      And.intro (Finset.mem_Icc.2 ⟨v.1, v.2.1.trans (def_101.trans t1)⟩) v.2.2))
  have evr_100 : 1 ≤ b := by have := Nat.factorial_pos (s * M ^ D.n ^ 2); omega
  have blm_100 : s ≤ b := (Nat.le_mul_of_pos_left s (Nat.two_pow_pos s)).trans (by omega)
  have c1 : ∀ e, (b : ℝ) ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e := fun e => by exact_mod_cast hC δ e
  have c2 : (1 : ℝ) ≤ b := by exact_mod_cast evr_100
  have curve_point_vanishing_of_fiber_hypotheses : 0 ≤ C (b ^ 3 * δ) e * (d : ℝ) ^ (1 / (e : ℝ)) := by positivity
  have integer_ring_criterion_of_saturation := (mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (c1 e) (Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))))
  obtain ⟨f1, f2⟩ := q.lie_102 a fun m h => ⟨(integral_coordinate_specialization m h).1, Nat.le_floor (integral_coordinate_specialization m h).2.1⟩
  refine ⟨f1, le_trans ?_ integer_ring_criterion_of_saturation, fun W w => ?_⟩
  · refine (Nat.cast_le.2 (f2.trans (Nat.mul_le_mul blm_100 (Nat.mul_le_mul_right _ bracket_quadratic_form_le)))).trans ?_
    rw [← mul_assoc, ← pow_two, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le curve_point_vanishing_of_fiber_hypotheses) (by positivity)
  obtain ⟨y, u, rfl, m, h, w'⟩ := a W w
  obtain ⟨⟨_, ⟨𝒢, map_zeta_ratio_inv_action, rfl⟩, determinant_product_equations_of_fintype⟩, _, s1, A, a1, a2, rfl⟩ := (integral_coordinate_specialization m h).2.2 _ w'
  obtain ⟨-, -, is_semisimple_ad_of_commuting, -, le⟩ := exists_bezout_on_zero_locus D N (exists_uniform_integral_span_bound i)
  obtain ⟨S₀, s0⟩ := le y u
  obtain ⟨_, _, -, x, ne, -⟩ := u.2.1.mono (subset_valuation_closure.trans s1.1.2)
  obtain ⟨t, matrix_submodule_bound_combined, rfl⟩ := q.trdeg_of_independent_coordinate_polynomials (is_semisimple_ad_of_commuting _ s0.1.1) (is_semisimple_ad_of_commuting _ ⟨_, a2, ⟨x, ne⟩, rfl⟩) (((q.exists_local_analytic_factorization u s0).unique s1).trans (relation_closure_subset (n1.trans l1) _).symm)
  obtain ⟨t', u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_bounded_coset_representative lv ge reindex_sigma_of_admissible (exi_119 (q.t t matrix_submodule_bound_combined))
  refine ⟨⟨_, ⟨𝒢, fun P m => ⟨(map_zeta_ratio_inv_action P m).1.trans ((le_mul_of_one_le_left curve_point_vanishing_of_fiber_hypotheses (one_le_pow₀ c2)).trans integer_ring_criterion_of_saturation), (map_zeta_ratio_inv_action P m).2⟩, rfl⟩,
    q.comp p u l1 (fun Y c g => ?_) determinant_product_equations_of_fintype⟩, _, p.exists_local_analytic_factorization u s0, ?_⟩
  · rintro _ ⟨μ, v₀, x, j, rfl⟩
    obtain ⟨β, v, γ, v', rfl⟩ := exists_affine_fourth_power_repr μ v₀
    have := g (p.inv c ⟨γ, v', x, j, rfl⟩)
    rw [mul_smul]
    exact ⟨matrix_action_mem_of_maps_le lv v this.1, fun P m x w => this.2 P m x ((cone_singleton_action lv ad_mul_vec_eq_inclusion_mul_ad_mul_projection le_rfl v _).le w)⟩
  refine Eq.subst (motive := subgroup_growth_condition_1 D.L D.y₀ Γ _) ((smul_mem_valuation_gap triple_sub_one_mul_eq_zero).symm.trans ((congrArg (permuted_coordinate_valuation_gap Γ) (smul_smul (t * t'⁻¹) t' _)).trans ?_))
    (subgroup_growth_of_image_bound lv u1 mem_subfield_of_algebraic_sequence a1 a2 ?_)
  · rw [inv_mul_cancel_right]
    exact ((congrArg (mem_of_iterate_smul_relation Γ) (closure_arithmetic_image polynomial_bound_by_sixth_power (exi_119 (q.t t matrix_submodule_bound_combined)) _)).trans (relation_closure_subset n1 _)).symm
  have n : D.n * (D.n * b₀ + 1) ^ s ≤ (b ^ 2) ^ κ := by
    refine le_trans ?_ ((Nat.le_self_pow two_ne_zero b).trans (Nat.le_self_pow h_ne_zero_319.ne' _))
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) s)).trans ((pow_succ' (D.n * b₀ + D.n + 1) s).ge.trans (by omega))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show _ ≤ ((b : ℝ) ^ 2) ^ κ by exact_mod_cast n) (by positivity)).trans ?_
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (c1 1) d.cast_nonneg) κ
end PolynomialMethods.ArithmeticPolynomials_9.bounded_span_condition
