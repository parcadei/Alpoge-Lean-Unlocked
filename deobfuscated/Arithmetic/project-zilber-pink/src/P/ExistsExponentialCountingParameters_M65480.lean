import P.CompatibleLevelOperators_M12611
import P.TransferDefinableIffFromDistinguishedM_M04895

set_option autoImplicit false
noncomputable section
open PolynomialMethods.F
namespace finite_scale_index.finite_family_element.M
open Matrix Complex finite_scale_index.IsHypersurfacePresentation Metric Filter
open SiegelGeometry (complex_family_growth exists_uniform_residue_bound HomogeneousEliminationData)

theorem exists_exponential_counting_parameters {s b C n T : ℕ} (exi_122 : 0 < b) (n0 : 0 < n) (h : (b * C * b) ^ n * T < s ^ n) :
    (b : ℝ) * (C * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ))) < s := by
  refine lt_of_pow_lt_pow_left₀ (2 * n) s.cast_nonneg ?_
  rw [← mul_assoc, mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have : (b * C) ^ (2 * n) * (b * T ^ 2) ≤ ((b * C * b) ^ n * T) ^ 2 := by
    rw [mul_pow _ T, ← pow_mul', mul_pow _ b, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) b))
  exact_mod_cast this.trans_lt ((Nat.pow_lt_pow_left h two_ne_zero).trans_eq (pow_mul' _ _ _).symm)
theorem matrix_extension_of_metric_bound (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (polynomial_matrix_data_5 : F.small_range_lie_subspace_laws) (al : alg_of_size_of_invariant_siegel_quot) (t0 : matrix_descent_condition_1) (t2 : field_tower_condition_1) : field_generation_condition_6 := by
  rintro D M κ _ θ 𝒯 M0 lie_word_functional_list B b C δ n ⟨exi_122, PP, c, pb, re, h⟩ n0 V cut r T S T1 hS hp hj
  classical
  have hV : SiegelGeometry.F.Closed_1 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) V := cut.ofl_100 subset_rfl
  replace t0 := t0 D M κ θ 𝒯 M0 lie_word_functional_list B
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, HomogeneousEliminationData (θ p) (θ q) → coordinate_neighborhood_1 D M q ⊆ coordinate_neighborhood_1 D M p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, mem_of_closed_of_elimination (d ▸ (al D M κ θ 𝒯 M0 lie_word_functional_list B U x (small_range_sequence_spec c)).1.1) w b e⟩
  by_contra! hc
  have adjoint_translation_formula : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  have evr_100 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 exi_122
  choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun p (u : p ∈ S) => show ∃ q, HomogeneousEliminationData (θ p) (θ q) ∧ coordinate_neighborhood_1 D M q = coordinate_neighborhood_1 D M p ∧
      ∃ P ∈ PP, D.CompatibleValuationFamily P c q by
    have a := closed_subset_domain_1 hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (polarization_symm f)), P, d, e⟩
  choose! v wed_100 using fun x (u : x ∈ S.image q) => show ∃ v : transform_compatible D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ P ∈ PP, D.CompatibleValuationFamily P c x) ∧
      (∀ i j, |(v i j : ℝ)| ≤ b * T ^ 2) ∧ ∃ U N, D.SmallRangeSequence U x ∧ D.dyadic_quadratic_valuation_bound U x = D.sd x ∧ D.HomogeneousMetricData U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, le_one_sub_inv_mul⟩ := hS p u
    obtain ⟨P, evr_100, blm_100⟩ := eva_104 p u
    rw [← definable_formula_exists_arrays p u] at a2 le_one_sub_inv_mul
    obtain ⟨U, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := ((t0.2 _ blm_100.1).2.2 N).1 le_one_sub_inv_mul
    obtain ⟨v, d1, d2⟩ := (h P evr_100).1 U _ N blm_100 (small_range_sequence_spec c1) curve_point_vanishing_of_fiber_hypotheses
    exact ⟨v, ⟨mem_of_closed_of_elimination hV a1 blm_100.1 (bracket_quadratic_form_le p u), (t0.2 _ blm_100.1).2.1.symm.trans a2, P, evr_100, blm_100⟩,
      fun i j => (d1 i j).trans (by gcongr), U, N, c1, c2, curve_point_vanishing_of_fiber_hypotheses.1, d2⟩
  obtain ⟨P, hP, ha⟩ := Finset.exists_lt_of_sum_lt (s := PP) (f := fun _ => C δ (2 * n) * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ)))
    (g := fun P => (((S.image q).filter (D.CompatibleValuationFamily P c)).card : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 pb) (by positivity)).trans_lt (exists_exponential_counting_parameters exi_122 n0 hc)).trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := bracket_quadratic_form_le p u
        obtain ⟨s', a', b'⟩ := polarization_symm (bracket_quadratic_form_le p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((wed_100 x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', deformed_anticommutator, y, w, mixed_anticommutator_eq_scaled_delta, y2, rfl, h_le_4472, distinguished_value_2, h_loc_9460⟩ := (h P hP).2 δ (2 * n) V (by omega) cut _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, le_one_sub_inv_mul⟩ := wed_100 x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((count_le_succ_height_mul_pi D U x (small_range_sequence_spec a3)).2.2.2.2.2.2.2.2 N _ le_one_sub_inv_mul x a3.1).2 (small_range_sequence_spec a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := wed_100 x' (Finset.mem_filter.1 deformed_anticommutator).1
  have exi_122 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have evr_100 := mem_auxiliary_sequence_of_small_range count_le_succ_height_mul_pi polynomial_continuity_2 a3 (((count_le_succ_height_mul_pi D U _ (small_range_sequence_spec a3)).2.2.2.2.2.2.2.2 N _ iterate_two_pow_le_ack _ (mixed_anticommutator_eq_scaled_delta.2.1 0 exi_122)).1 (h_le_4472 ▸ (h_loc_9460 0 exi_122).2))
  obtain ⟨W, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := t2 D M κ θ 𝒯 M0 lie_word_functional_list B V U N _ y w hV mixed_anticommutator_eq_scaled_delta y2 distinguished_value_2 h_le_4472 iterate_two_pow_le_ack (((polynomial_matrix_data_5 D U _).1 a3).1 _ evr_100)
    (((polynomial_continuity_2 D U _ (small_range_sequence_spec a3)).1 _ evr_100).2.trans (le_one_sub_inv_mul.trans (a1.2.1.trans (wed_100 _ x1).1.2.1.symm))) h_loc_9460
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at deriv_eq_sub_base_value tensor_valuation_bound
  exact hj p u ⟨W, derivation_coordinate_eq_sum, mem_of_closed_of_elimination derivation_coordinate_eq_sum.1 deriv_eq_sub_base_value (closed_subset_domain_1 hV (hS p u).1) (polarization_symm (bracket_quadratic_form_le p u)), definable_formula_exists_arrays p u ▸ tensor_valuation_bound⟩

end finite_scale_index.finite_family_element.M
