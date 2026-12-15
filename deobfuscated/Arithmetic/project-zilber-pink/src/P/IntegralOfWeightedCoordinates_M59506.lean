import P.ExistsUniformValuationBoundOfIsAlgebra_M31104

set_option autoImplicit false

noncomputable section
namespace differentiable_function_integral_estimate.P
open SiegelGeometry is_admissible_matrix Matrix Complex MvPolynomial
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht definable_coordinate_bounds complex_vector_height integral_differential_tensor_lattice)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PolynomialMatrix_4.E
variable {g r M R : ℕ}

theorem integral_of_weighted_coordinates (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) {p : WittCoordinateLift (g + r)} (hp : p ∈ theta_coordinate_value_pow_four_transform g r) {n N : ℕ}
    (h : D.BoundedCoefficientFamily (D.map_aeval_eq_zero_of_ker_le p) n) (hn : n ≤ N) : ∃ 𝔥, is_admissible_matrix.SmallRangeSequence 𝔥 (polynomial_sum_bound (0 : WittCoordinateLift (0 + 0)) p) ∧ PolynomialExpressionBound 𝔥 N ∧
      ∀ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.SmallRangeSequence 𝔥 (polynomial_sum_bound (0 : WittCoordinateLift (0 + 0)) T) → T ∈ D.map_aeval_eq_zero_of_ker_le p := by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : WittCoordinateLift (g + r) → WittCoordinateLift (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ h_arg_9587 : Lie (g' + r'),
        (∀ T, is_admissible_matrix.SmallRangeSequence h_arg_9587 (β T) ↔ is_admissible_matrix.SmallRangeSequence 𝔥 T) ∧ ∀ N, PolynomialExpressionBound 𝔥 N → PolynomialExpressionBound h_arg_9587 N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = cone_add_add_swap 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [cone_add_add_swap]
  obtain ⟨𝔥, T₀, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := h
  obtain ⟨γ, evr_100, T, blm_100, rfl⟩ := iterate_ack_le_higher_ack.le (mem_orbit_closure_of_mem _ (mem_analytic_sequence_of_transform _ hp))
  obtain ⟨𝔨, def_100⟩ := exists_rational_local_matrix_data G γ 𝔥
  obtain ⟨par_102, -, auxiliary_height_bound⟩ := transfer_lie_bounds G l (germ_computable_of_mem l evr_100) def_100
  obtain ⟨-, polynomial_matrix_data_1, ideal_polynomial_data, -⟩ := auxiliary_height_bound T blm_100.1
  obtain ⟨h_arg_9587, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (polynomial_sum_bound 0) (fun T i j => by simp [e, polynomial_sum_bound]) 𝔨
  replace polynomial_matrix_data_1 := polynomial_matrix_data_1 (le_one_sub_inv_mul.mem_auxiliary_sequence_of_small_range.1 blm_100)
  refine ⟨h_arg_9587, (c1 _).2 polynomial_matrix_data_1, c2 _ (homogeneous_bound_prod_pow (par_102 _ iterate_two_pow_le_ack) hn), fun T' _ h => ?_⟩
  obtain ⟨T', curve_point_vanishing_of_fiber_hypotheses, rfl⟩ := ideal_polynomial_data.ge (polynomial_matrix_data_1.mem_auxiliary_sequence_of_small_range.2 ((c1 _).1 h))
  exact iterate_ack_le_higher_ack.ge ⟨γ, evr_100, T', le_one_sub_inv_mul.chart_fiber_eq (le_one_sub_inv_mul.mem_auxiliary_sequence_of_small_range.1 blm_100) ▸ curve_point_vanishing_of_fiber_hypotheses, rfl⟩

theorem linearized_chart_bound (l : ComplexMatrixIdentities) {𝔲 : Sub r} {D : dist_le_of_observable_family_close g r M 𝔲} (al : D.NaturalScalarFamilyCondition) {p : WittCoordinateLift (g + r)} (hp : p ∈ theta_coordinate_value_pow_four_transform g r) :
    D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le p) < (g + r) ^ 2 + 1 := by
  obtain ⟨𝔭, a, b⟩ := (l.module_condition_1 g r).2.1
  have c := dyadic_bound_mono (show witt_lie_lift 𝔲 p ≤ 𝔭 from fun A h =>
    (a A).2 ((((l.module_condition_1 g r).2.2 p hp).2.2.2.2.2 𝔲 D.symm).1.2.1 A h)) p
  have d := dist_le_of_observable_family_close.finrank_eq_lift_bound l al hp
  rw [(b p hp).2.2, mul_add, mul_one, ← sq] at c
  have := Nat.le_self_pow two_ne_zero (g + r)
  omega

theorem solve {n C Y U X N : ℝ} {c : ℕ} (c0 : 0 < c) (n1 : 1 ≤ n) (C0 : 0 ≤ C) (is_compatible_lie_extension : 0 ≤ N) (pol_105 : 0 ≤ Y) (hN : N ≤ Y ^ c)
    (h : n ≤ C * N ^ (1 / ((2 * c : ℕ) : ℝ))) (hY : Y ≤ n * (U * X)) : n ≤ C ^ 2 * (U * X) := by
  have z0 : 0 ≤ N ^ (1 / ((2 * c : ℕ) : ℝ)) := Real.rpow_nonneg is_compatible_lie_extension _
  have map_zeta_ratio_inv_action : (N ^ (1 / ((2 * c : ℕ) : ℝ))) ^ 2 ≤ Y := (pow_le_pow_iff_left₀ (by positivity) pol_105 c0.ne').1 (by
    rwa [← pow_mul, one_div, Real.rpow_inv_natCast_pow is_compatible_lie_extension (by omega)])
  refine le_of_mul_le_mul_left ?_ (show 0 < n by linarith)
  nlinarith [pow_le_pow_left₀ (by linarith) h 2, mul_le_mul_of_nonneg_left (map_zeta_ratio_inv_action.trans hY) (sq_nonneg C)]

theorem number_field_polynomial_of_irreducible_chart (H : IrreducibleChartCriterion) : number_field_matrix_condition_4 := by
  intro g_of_lefschetz_and_symmetric_operators iso polynomial_matrix_of_admissible finite_set_condition_of_polynomial matrix_bound_of_lattice_data exists_uniform_integral_span_bound submodule_of_analytic_continuation_1 h_arg_2323 g M lv r 𝔲 D R lie_representation_subquotient μ hμ 𝒢 h𝒢 a d t ar p hp h_loc_23158 off_diagonal_entry_eq_zero
  classical
  have cl : ∀ s, submodule_growth_condition g r M s := fun s => by
    induction s with
    | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ s ih => exact con_101 H g_of_lefschetz_and_symmetric_operators iso polynomial_matrix_of_admissible exists_uniform_integral_span_bound submodule_of_analytic_continuation_1 h_arg_2323 lv ih
  obtain ⟨exi_138, conjugate_orbit_condition⟩ := contains_special_linear_and_level_le lv lie_representation_subquotient.1
  have arithmetic_family_of_higher_order := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  have al := H.alg g M lv r 𝔲 D
  obtain ⟨a1, a2, t0⟩ := conjugate_integral_order_spec H.h0 ar
  obtain ⟨map_zeta_ratio_inv_action, -⟩ := coordinate_derivative_of_simple_root H.h0 (n := 2 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((2 * M ^ 2 : ℕ) : ℂ)) = dou_100 M by rw [dou_100]; push_cast; rfl] at map_zeta_ratio_inv_action
  obtain ⟨k, _, shifted_commutator_sandwich_eq_zero, mul_106⟩ := a1.elim map_zeta_ratio_inv_action
  have := galois_equivariant_correspondence_growth.number_field_sup_adjoin_range k h_loc_23158
  have fin := (galois_equivariant_correspondence_growth.finite_and_ncard_le_finrank k _ (galois_equivariant_correspondence_growth.adjugate_entry_mem k (definable_coordinate_bounds (D.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (galois_equivariant_correspondence_growth.RationalAndLocalMatrixData k (definable_coordinate_bounds (D.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : ideal_tuple_condition (Sum.elim a (definable_coordinate_bounds (D.θ p))) (n * (d * (2 * M ^ 2))) := ⟨_, this, (galois_equivariant_correspondence_growth.valuation_comparison_iff
    (fun L c => (H.G.f.siegel_algebra_condition L c).1) k h_loc_23158 hn.ge).trans (Nat.mul_le_mul_left n shifted_commutator_sandwich_eq_zero), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (mul_106 (.inl i)), galois_equivariant_correspondence_growth.adjugate_entry_mem k _ i]⟩
  have hb := cl _ 𝔲 D R lie_representation_subquotient μ hμ 𝒢 h𝒢 a _ t p hp t0 a2 dg off_diagonal_entry_eq_zero (linearized_chart_bound H.l al hp.1)
  obtain ⟨U, hU⟩ : ∃ U, U = E 45 (E (600 * ((g + r) ^ 2 + 1)) R) := ⟨_, rfl⟩
  have lR := PolynomialMatrix_4.le_expansion (600 * ((g + r) ^ 2 + 1)) R
  have weight_sequence_element_2 : ∀ {x}, x ≤ E 45 R → x ≤ U := fun h => (h.trans (PolynomialMatrix_4.bound_mono_right 45 lR)).trans_eq hU.symm
  have ModularLinearAlgebra := weight_sequence_element_2 (PolynomialMatrix_4.le_expansion 45 R)
  have h_loc_10033 := exi_138.mono ModularLinearAlgebra
  have mem_subfield_of_algebraic_sequence : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_loc_10033
  have mU : ((2 * M ^ 2 : ℕ) : ℝ) ≤ U :=
    Nat.cast_le.2 (weight_sequence_element_2 (PolynomialMatrix_4.up (PolynomialMatrix_4.valuation_comparison_of_relations exi_138 (Le.mono (j := 3) (Le.mul Le.exists_exponential_counting_parameters (Le.pow (Le.measure_singleton_eq_zero conjugate_orbit_condition) Le.exists_exponential_counting_parameters))))))
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * (2 * M ^ 2)) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_loc_8981 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ d + t + 2 := by linarith
  have AnalyticPolynomials_1 : ((n * (d * (2 * M ^ 2)) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have DedekindArithmetic_10 : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * (2 * M ^ 2)))]
  have AnalyticDerivatives_5 : Y ≤ n * (U * (d + t + 2)) := by
    have evr_100 : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right evr_100 (show 0 ≤ t + 2 by linarith)]
  have complex_of_rooted_direction_system : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ theta_coordinate_value_pow_four_transform g r, (definable_coordinate_bounds (D.θ p') = fun i => σ (definable_coordinate_bounds (D.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.BoundedCoefficientFamily (D.map_aeval_eq_zero_of_ker_le p') N := fun σ p' m e => by
    have w := exists_uniform_valuation_bound_of_is_algebraic h_loc_10033 DedekindArithmetic_10 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (show E (600 * ((g + r) ^ 2 + 1)) R ≤ U from (PolynomialMatrix_4.le_expansion 45 _).trans_eq hU.symm)
    have tez_100 := exists_uniform_valuation_bound_of_is_algebraic (y := Y) (e := 1) h_loc_10033 DedekindArithmetic_10 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) h_loc_10033)
    obtain ⟨N, evr_100, blm_100⟩ := matrix_bound_of_lattice_data g M arithmetic_family_of_higher_order r 𝔲 D R lie_representation_subquotient p' m _ _ (conjugate_order_of_bounded_features H.h0 (U := U)
      ((dg.map σ).reindex_bounded_family le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (derivation_bound_aut_invariant H.h0 σ _).trans_le ((hb i).trans w)) (by positivity) (by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact weight_sequence_element_2 (PolynomialMatrix_4.up (PolynomialMatrix_4.valuation_comparison_of_relations exi_138 (Le.mono (j := 1) (Le.mul (Le.measure_singleton_eq_zero lie_representation_subquotient.2.1) (Le.measure_singleton_eq_zero lie_representation_subquotient.2.1)))))))
    refine ⟨N, evr_100.trans ?_, blm_100⟩
    rw [pow_mul]
    refine (pow_le_pow_left₀ (by positivity) (exists_exponential_counting_parameters h_loc_10033 DedekindArithmetic_10 ?_) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (weight_sequence_element_2 le_rfl))
    generalize (U * Y) ^ U = W at tez_100 ⊢
    have twm_100 : W ≤ U * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right mem_subfield_of_algebraic_sequence (show 0 ≤ U * W by linarith)]
  have ch : ∀ ξ ∈ galois_equivariant_correspondence_growth.RationalAndLocalMatrixData k (definable_coordinate_bounds (D.θ p)), ∃ p', definable_coordinate_bounds (D.θ p') = ξ ∧ D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le p') = D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le p) ∧
      p' ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a ∧ ¬ D.theta_locus_at (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a) p' ∧
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.BoundedCoefficientFamily (D.map_aeval_eq_zero_of_ker_le p') N := by
    rintro _ ⟨σ, x, rfl⟩
    have s2 : σ (dou_100 M) = dou_100 M := x _ (mul_106 (.inr ()))
    obtain ⟨p', c, -⟩ := al.1.exists_independent_descent σ s2 p hp.1
    obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := automorphism_preserves_double_pair_locus H.G al h𝒢 (fun i => x _ (mul_106 (.inl i))) s2 c hp off_diagonal_entry_eq_zero
    exact ⟨p', coordinate_ratio_bound, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, complex_of_rooted_direction_system σ p' deriv_eq_sub_base_value.1 coordinate_ratio_bound⟩
  choose! f f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine bracket_eq_zero_of_fixed using ch
  have c0 : 0 < E 1 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (h_loc_10033.E 1)) (lt_of_lt_of_le (by norm_num) h_loc_10033)
  have c1 : 2 * (E 1 U * U) ≤ E 2 U :=
    PolynomialMatrix_4.con_101 h_loc_10033 (Le.mono (j := 2) (Le.mul Le.exists_exponential_counting_parameters (Le.mul (Le.measure_singleton_eq_zero le_rfl) (Le.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 1 U)))))
  have frame_residual : 1 ≤ Y ^ (E 1 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ E 30 (E 2 U) * (⌊Y ^ (E 1 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 1 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := finite_set_condition_of_polynomial g M arithmetic_family_of_higher_order r 𝔲 D _ (encoding_size_mono lie_representation_subquotient (PolynomialMatrix_4.exists_alg_hom_of_relations 2 ModularLinearAlgebra)) 0 0 _ _ (Nat.zero_le _) (Nat.zero_le _) (by omega) c1
      (filtration_family_bound _ _ h𝒢 (PolynomialMatrix_4.exists_alg_hom_of_relations 2 ModularLinearAlgebra) (a := a) (K := ⊤) fun _ => trivial) 0 ⟨isSymm_zero, Subsingleton.elim (α := WittCoordinateLift 0) _ _,
        (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ (D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le p))
      ⌊Y ^ (E 1 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, evr_100, blm_100⟩ := bracket_eq_zero_of_fixed ξ x
        exact ⟨map_ring_bifiltration_exp_mul_exp ξ x, f2 ξ x, integral_of_weighted_coordinates H.G H.l D (map_ring_bifiltration_exp_mul_exp ξ x).1 blm_100 (Nat.le_floor evr_100)⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨coordinate_values, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((coordinate_estimate_eq e).symm.trans
          (f1 coordinate_values (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x coordinate_values x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 coordinate_values (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact lie_bracket_matrix_intertwine ξ (fin.mem_toFinset.1 x) j
  have exists_local_modular_solution := solve c0 h_loc_8981 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key AnalyticDerivatives_5
  obtain ⟨N, evr_100, blm_100⟩ := complex_of_rooted_direction_system (RingEquiv.refl ℂ) p hp.1 rfl
  have h_loc_15844 := h_loc_10033.E 33
  have c2 : ((E 30 (E 2 U) : ℕ) : ℝ) * U ≤ E 33 U := by
    rw [PolynomialMatrix_4.exp_iterate_add]
    exact_mod_cast PolynomialMatrix_4.con_101 h_loc_10033 (Le.mono (j := 1) (Le.mul (Le.measure_singleton_eq_zero le_rfl) (Le.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 32 U))))
  have curve_point_vanishing_of_fiber_hypotheses : Y ≤ (E 33 U * (d + t + 2)) ^ 2 := (AnalyticDerivatives_5.trans (mul_le_mul_of_nonneg_right exists_local_modular_solution (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (growth_le_pow h_loc_15844 log_product_ratio_le_matrix_bound ?_).trans (pow_le_pow_right₀ (by linarith) ?_), blm_100⟩
  · refine ((evr_100.trans (pow_le_pow_left₀ (by linarith) curve_point_vanishing_of_fiber_hypotheses _)).trans ((pow_mul _ _ _).ge.trans
      (exists_uniform_valuation_bound_of_is_algebraic h_loc_15844 log_product_ratio_le_matrix_bound (by positivity) le_rfl (PolynomialMatrix_4.up c1)))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) h_loc_15844)
  · simp only [hU, PolynomialMatrix_4.exp_iterate_add]
    exact PolynomialMatrix_4.exp_bound_mono (by omega) R

end differentiable_function_integral_estimate.P
