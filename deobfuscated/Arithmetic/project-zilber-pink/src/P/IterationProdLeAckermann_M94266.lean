import P.MatrixMeasureMulLe_M94434

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AnalyticCoordinates
open Matrix finite_scale_index finite_scale_index.IsHypersurfacePresentation adjoint_mem_and_neg_eigenvalue Filter

theorem twisted_matrix_product {c t : ℕ} (B : ContainsSpecialLinear_1 t) (l : c ≤ t) (k : ℕ) : (fun t => A 10 (t + c))^[k] t ≤ A (11 * k) t := by
  induction k with
  | zero => exact le_rfl
  | succ k h =>
    rw [Function.iterate_succ_apply']
    exact (monotone_bound 10 (NumberFieldPolynomials_5.ad B h (NumberFieldPolynomials_5.polynomial_sum_range_bound l))).trans_eq (NumberFieldPolynomials_5.iterate_bound_add.trans (congrArg (A · t) (by ring)))
theorem iteration_prod_le_ackermann {c t : ℕ} (B : ContainsSpecialLinear_1 t) (l : c ≤ t) : derivation_finset_prod (mem_succ_of_bounded_iteration fun t => A 10 (t + c)) t ≤ ack 7 (ack 7 (A 1 t)) := by
  have h : mem_succ_of_bounded_iteration _ t ≤ _ := twisted_matrix_product B l 99
  unfold derivation_finset_prod
  generalize mem_succ_of_bounded_iteration (fun t => A 10 (t + c)) t = y at h ⊢
  rw [mem_succ_of_bounded_iteration, ← Function.iterate_mul]
  refine (twisted_matrix_product B l _).trans ((J.iterate_ack_le_succ_1 6 _ _).trans (J.valuation_matrix_aeval 7 ?_))
  rw [← mul_assoc]
  exact (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) h)).trans ((J.iterate_ack_le_succ_1 6 _ _).trans
    (J.valuation_matrix_aeval 7 (NumberFieldPolynomials_5.ad (j := 0) B le_rfl (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))))

theorem coordinate_polynomial_of_trace (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (F S) : multivariate_polynomial_hypothesis_8 F S := fun sum_vanishes_iff_on_uniqueness_sets li ac g not_countable_image_ball ge split_frame_polynomial_bound re D C M R sd c l => by
  obtain rfl : C = S.C D := c.2.trans (not_countable_image_ball D).2.symm
  obtain ⟨K, ζ, z, b₀, exi_122, i⟩ := split_frame_polynomial_bound D M R sd l
  have r := J.id_le_prime_power_window g.toGradedFractionGenerators
  have B : ContainsSpecialLinear_1 (F R) := sd.1.trans (r R)
  have n1 : D.n ≤ F R := sd.2.1.1.trans (r R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (NumberFieldPolynomials_5.level_bound_mono h).trans (g.le x)
  have trace_matrix_mul_vec_eq_zero : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (g.pair_eq_code_of_equality x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have evr_100 : F R ≤ b := hb ▸ NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl
  have blm_100 : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have def_100 : F b ≤ mem_succ_of_bounded_iteration F R := (g.mono blm_100).trans (J.iterate_le_succ_level g.toGradedFractionGenerators (a := 3) (by decide) R)
  have B' : ContainsSpecialLinear_1 b := B.trans evr_100
  have p0 : (0 : ℝ) < F R := Nat.cast_pos.2 (J.localized_indicator_weight_sub_eq g.toGradedFractionGenerators R)
  have exists_subst_hom_preserving_constant : HeightGrowthBounds D b := have e := (r R).trans evr_100
    ⟨B', ⟨n1.trans evr_100, fun i j k => (sd.2.1.2 i j k).trans (Nat.cast_le.2 e)⟩, fun j =>
      let ⟨P, u, v, w, x⟩ := sd.2.2 j; ⟨P, u, v.trans e, fun i => (w i).trans (Nat.cast_le.2 e), x⟩⟩
  obtain ⟨PP, p1, p2⟩ := exists_bounded_orbit_finset D.n b
  refine ⟨J.localized_indicator_weight_sub_eq (J.graded_generators_iterate g.toGradedFractionGenerators) R, PP, 1 / b, p1.trans (((NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B' (NumberFieldPolynomials_5.ad B' (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) B' (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B' (by decide)) le_rfl)
    (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B' (by decide))) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B' (NumberFieldPolynomials_5.polynomial_sum_range_bound (n1.trans evr_100)) (NumberFieldPolynomials_5.polynomial_sum_range_bound (n1.trans evr_100)))).trans (fa _ (by decide))).trans def_100),
    fun y m => ?_, fun P m => ⟨fun U y N u v w => ?_, coordinate_complexity_mono (sum_vanishes_iff_on_uniqueness_sets D M _ _ _ l.1 l.2.1 ((S.C D).base M l.1 l.2.1).1 1 ![ζ] _ b
      (li 1 _ _ B (le_trans (by decide) B) fun i => by rwa [Subsingleton.elim i 0]) (ge D R b sd evr_100).1
      (ac D _ K M 1 _ _ b i (hb ▸ monotone_bound 3 exi_122)) P ((p2 P).1 m)) (auxiliary_degree_mono ?_)⟩⟩
  · obtain ⟨γ, a, P, u, v⟩ := (re D R sd).1 y m
    obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (fib_100.generated_le_of_subset (one_dvd _) a)
    exact ⟨_, matrix_submodule_bound_combined, _, (p2 _).2 (adjoint_orbit_approximation_mono (adjoint_orbit_approximation_mul (adjoint_orbit_inv t1) u) (hb ▸ NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.polynomial_sum_range_bound n1) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)))),
      local_approximation_bound.matrix_mul_action_eq_comp_apply t⁻¹ γ y ▸ compatible_valuation_antitone (PolynomialMethods.F.PolynomialDifferentiation_1.compatible_valuation_smul (((lv D 1).1 _).1 (inv_mem t2)).1 v) (one_div_le_one_div_of_le p0 (Nat.cast_le.2 evr_100))⟩
  · obtain ⟨q, k⟩ := ((count_le_succ_height_mul_pi D U y v).2.1 N).1 w
    exact ⟨q, fun i j => le_trans (by exact_mod_cast (re D b exists_subst_hom_preserving_constant).2.1 U y N q ⟨P, (p2 P).1 m, u⟩ v k i j)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 def_100) (sq_nonneg _)), k.2⟩
  · exact (iteration_prod_le_ackermann B' evr_100).trans ((trace_matrix_mul_vec_eq_zero _).trans ((g.mono ((trace_matrix_mul_vec_eq_zero _).trans (g.mono ((fa _ (by decide)).trans (g.mono blm_100))))).trans
      (J.iterate_le_succ_level g.toGradedFractionGenerators (a := 5) (by decide) R)))

theorem analytic_continuation_of_modular_index : intermediate_field_matrix_condition_of_bounds := fun sum_vanishes_iff_on_uniqueness_sets li ac ge i0 re separating_coordinates_smul D C M M0 lie_word_functional_list => by
  obtain ⟨K, s, ζ, b₀, i⟩ := i0 D C M M0 lie_word_functional_list
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨c, PP, c0, r⟩ := re D M M0
  obtain ⟨K', g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨evr_100, -⟩, blm_100, def_100, par_102⟩ := (g.and ((eventually_ge_atTop (A 3 b₀)).and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, Adj_101 b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le def_100
  choose E e using fun P => separating_coordinates_smul D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (derivation_finset_prod (mem_succ_of_bounded_iteration F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, le_one_sub_inv_mul⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun q k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (le_one_sub_inv_mul P m) (sq_nonneg _)), k.2⟩,
      coordinate_complexity_mono (sum_vanishes_iff_on_uniqueness_sets D M _ _ _ M0 lie_word_functional_list (C.base M M0 lie_word_functional_list).1 s ζ F b f evr_100 (ac D C K M s ζ _ b i blm_100) P (par_102 P m)) (auxiliary_degree_mono a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, compatible_valuation_antitone w ((one_div_le p c0).2 def_100)⟩

end PolynomialMethods.AnalyticCoordinates
