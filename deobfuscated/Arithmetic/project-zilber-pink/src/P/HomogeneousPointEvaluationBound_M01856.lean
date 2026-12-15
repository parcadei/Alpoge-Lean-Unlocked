import P.CoreData_M05127
import P.ExistsRationalShiftDiagonal_M86350

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex Filter Topology finite_scale_index.polynomial_differentiation_condition_1
open finite_scale_index.analytic_on_complex_ball (local_parameter exists_bounded_integer_kernel_generators sum_100 smooth_continuity_condition_2)
open finite_scale_index.analytic_on_complex_ball.P (matrix_mul_action_eq_comp_apply matrix_action_mem_of_maps_le valuation_subring_coordinate_criterion local_parameter_mul automorphy_factor_mem exists_bounded_polynomial_coefficients one_le_log_norm_discr_sum)
open Z.Moc_103 (algebraic_adjoin_of_dimension_gap)
theorem homogeneous_point_evaluation_bound {n c : ℕ} (a : PolynomialMethods.number_field_polynomial_bound.C.core_data n c) : PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h : homogeneous_point_criterion_1 LocalModelCompatibility => h n) c := ⟨a.1, fun D l ι q δ R k s x hx d0 d1 tendsto_inv_pow_at_top_zero dot_product_ad_eq sep nonproportional_of_distinct_unit_residues => by
  classical
  rw [← Finset.sum_image (f := fun y => √(lie_representation_of_adjoint_generation D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, deriv_div_sub_self]))]
  refine a.2 D l δ R k _ x hx d0 d1 tendsto_inv_pow_at_top_zero dot_product_ad_eq fun y m => ?_
  obtain ⟨i, m768693, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, nonproportional_of_distinct_unit_residues i m768693, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
end finite_scale_index.idempotent_component_hom.Q
namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex Filter Topology Asymptotics Metric finite_scale_index.polynomial_differentiation_condition_1
open multivariate_polynomial_analytic_hypothesis (valuation_neighborhood_condition)
open W (differential_anticommutes_with_action)
open finite_scale_index.analytic_on_complex_ball (local_parameter exists_bounded_integer_kernel_generators sum_100 smooth_continuity_condition_2)
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition matrix_mul_action_eq_comp_apply one_matrix_action matrix_action_mem_of_maps_le automorphy_factor_mem exists_bounded_polynomial_coefficients continuous_on_directional_derivative)
open Z.Moc_103 (algebraic_adjoin_of_dimension_gap)
attribute [local irreducible] lie_representation_of_adjoint_generation deriv_div_sub_of_eigenvectors analytic_on_complex_ball.sum_100 IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous
theorem filtration_degree_comparison_1 {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (cn : smooth_continuity_condition_2) (norm_le_of_mul_right_le : zilber_pink_height_conjecture) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) {n c₀ c₁ c₂ : ℕ} (_ : c₀ ≤ valuation_filtration_piece) (_ : c₁ ≤ valuation_filtration_piece) (_ : c₂ ≤ valuation_filtration_piece)
    (nu : PolynomialMethods.number_field_polynomial_bound.C.base_datum n c₀) (uniform_points_aux : PolynomialMethods.number_field_polynomial_bound.C.auxiliary_datum n c₁) (ta : PolynomialMethods.number_field_polynomial_bound.C.core_data n c₂) : ∃ c ≤ PolynomialMethods.A 12 valuation_filtration_piece, PolynomialMethods.number_field_polynomial_bound.C.prime_coordinate_data n c := by
  classical
  obtain ⟨p0, nu⟩ := nu
  obtain ⟨p1, uniform_points_aux⟩ := uniform_points_aux
  obtain ⟨p2, ta⟩ := homogeneous_point_evaluation_bound ta
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ c₀ * (c₂ * 2 ^ c₂) := ⟨_, rfl⟩
  refine ⟨4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2 + 2, by subst hH; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun D Γ M Z Ξ l lv nonproportional_of_distinct_unit_residues j k hk => ?_⟩
  have N : NormalizedWeightCoordinates c₀ D := fun x a y b => let ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, _⟩ := nu D l x a y b
    ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, ((norm_le_of_mul_right_le D y b).2.2.1 x a).2.2.1, u4⟩
  have mem_span_variables_of_constant_coeff_zero := fun y : Ξ => (nonproportional_of_distinct_unit_residues y y.2).1
  have : ∀ y : Ξ, ∃ β χ, polynomial_differentiation_condition_1.ScaledLaurentMonomialData c₁ D 1 y.1 (d := differential_anticommutes_with_action D) β χ := fun y => by
    obtain ⟨d, -, e, h⟩ := uniform_points_aux D l 1 y ⟨⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩, mul_one _, one_mulVec _, mem_span_variables_of_constant_coeff_zero y⟩
    obtain rfl := e rfl
    exact h
  choose β χ ch using this
  obtain ⟨m, g, m0, m1, hg⟩ := eq_zero_of_grid_vanishing j
  have com_109 : (4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2) * ((Z + 2) ^ 2 * (j + 1)) ≤ k := by
    rw [pow_add, mul_assoc] at hk
    exact (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le).trans hk
  have shifted_commutator_sandwich_eq_zero : c₀ * c₂ * 2 ≤ k := (le_add_self.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans com_109
  have mul_106 : 256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) ≤ k / 4 := (Nat.le_div_iff_mul_le four_pos).2
    (le_trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ le_self_add)) com_109)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (lt_of_lt_of_le (by positivity) shifted_commutator_sandwich_eq_zero)
  have c1 : (1 : ℝ) ≤ c₁ := Nat.one_le_cast.2 p1
  have dot_product_singleton_words : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  have A1 := one_le_pow₀ (n := c₀) (one_le_two (α := ℝ))
  have vector_submodule_of_matrix := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 p2) (one_le_pow₀ (n := c₂) (one_le_two (α := ℝ)))
  replace hH : (H : ℝ) = 2 ^ c₀ * (c₂ * 2 ^ c₂) := by exact_mod_cast hH
  have ScaledDerivationConditions : (0 : ℝ) ≤ Z := Z.cast_nonneg
  obtain ⟨ε, ε0, h_loc_23634⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * H * (Z + 2) * ε = 1 := ⟨_, by rw [hH]; positivity, mul_inv_cancel₀ (by rw [hH]; positivity)⟩
  have h1 : H * ε * (Z + 2) = 1 / 4 := by linarith
  have h2 : 2 ^ c₀ * ε ≤ H * ε := mul_le_mul_of_nonneg_right (hH ▸ le_mul_of_one_le_right (by positivity) vector_submodule_of_matrix) ε0.le
  have h3 := le_mul_of_one_le_left ε0.le A1
  have h4 : H * ε ≤ 1 / 8 := by nlinarith
  let a : (Fin (differential_anticommutes_with_action D) → Fin j) → Fin (differential_anticommutes_with_action D) → ℂ := fun I l => (ε / (2 * m) : ℝ) • g (I l)
  have a1 : ∀ I, ‖a I‖ ≤ ε := fun I => (pi_norm_le_iff_of_nonneg ε0.le).2 fun l => (norm_smul _ _).trans_le (by
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg _).1 ε0.le)
  have a2 := fun I => mem_ball_zero_iff.2 ((a1 I).trans_lt (show ε < 1 by linarith))
  have elimination_ideal := fun y I => ((ch y).pt _ (a2 I)).1.1
  have dl : ∀ y I, deriv_div_sub_of_eigenvectors D y.1 (χ y (a I)) ≤ ε ^ 2 := fun y I => le_trans (by simpa only [(ch y).exists_theta_mem_mul_with_smul_identity.1, zero_sub, norm_neg] using
    (((ch y).pt 0 (mem_ball_self one_pos)).2.2 _ (a2 I)).2) (pow_le_pow_left₀ (norm_nonneg _) (a1 I) 2)
  have d1 : (ε / (2 * m)) ^ 2 / c₁ ≤ ε ^ 2 := (div_le_self (by positivity) c1).trans
    (pow_le_pow_left₀ (by positivity) (div_le_self ε0.le (by linarith)) 2)
  have e1 : ε ^ 2 ≤ 1 := pow_le_one₀ ε0.le (by linarith)
  let e := (Fintype.equivFinOfCardEq (α := Ξ × (Fin (differential_anticommutes_with_action D) → Fin j)) (n := Ξ.card * j ^ mollify_support_and_fderiv D.L D.y₀) (by simp)).symm
  obtain ⟨f, exists_valuation_comparison_family, hf⟩ := exists_rational_shift_diagonal cn norm_le_of_mul_right_le matrix_reduction_of_auxiliary_bounds N p0 (ta D l) p2 lv.2.2.2 (P := fun i => χ (e i).1 (a (e i).2)) (fun _ => elimination_ideal _ _)
    (by positivity) (d1.trans e1) (fun i i' γ q l => by
      rw [← e.injective.eq_iff]
      generalize e i = u at l ⊢
      generalize e i' = u' at l ⊢
      obtain ⟨⟨y, I⟩, y', I'⟩ := u, u'
      have weighted_projectors_mul_inverse := algebraic_adjoin_of_dimension_gap (lv.2.2.2 q)
      have t1 := N.pairing_submodule_inclusion (z := arithmeticAction_1 γ y') (mem_span_variables_of_constant_coeff_zero y) (elimination_ideal y I) ((dl y I).trans e1)
      have t2 := N.pairing_submodule_inclusion (z := arithmeticAction_1 γ y') (elimination_ideal y I) (matrix_action_mem_of_maps_le weighted_projectors_mul_inverse (elimination_ideal y' I')) (l.le.trans (d1.trans e1))
      rw [derivative_quotient_invariant cn weighted_projectors_mul_inverse, (N _ (mem_span_variables_of_constant_coeff_zero y') _ (elimination_ideal y' I')).2.2.2.1] at t2
      obtain ⟨rfl, z⟩ := (nonproportional_of_distinct_unit_residues y y.2).2 y' y'.2 γ q (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (quadratic_difference_eq_dot_product.symm.trans_le <| show _ ≤ 10 * (H * ε) ^ 2 from
        calc _ ≤ 2 * (1 * 1 * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (1 * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := t1.trans (by
              simp only [one_mul]
              gcongr
              exacts [dl y I, t2.trans (by gcongr; exacts [l.le.trans d1, dl y' I'])])
          _ ≤ 2 * (2 ^ c₀ * 2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := by gcongr
          _ = 10 * (2 ^ c₀ * ε) ^ 2 := by ring
          _ ≤ _ := by gcongr) ScaledDerivationConditions) (by nlinarith [mul_le_mul h4 (show H * ε * Z ≤ 1 / 4 by linarith) (by positivity) (by norm_num)]))
      obtain rfl := Subtype.ext z
      refine ⟨Prod.ext rfl (funext fun r => by_contra fun n => l.not_ge ?_), rfl⟩
      rw [one_matrix_action, div_le_iff₀' (by positivity)]
      refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (norm_le_pi_norm _ r)) 2) (((ch y').pt _ (a2 I)).2.2 _ (a2 I')).1
      rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) ((hg _).2 _ n)) shifted_commutator_sandwich_eq_zero (by
      have u1 : (m : ℝ) ^ 2 ≤ 2 * (j + 1) := by exact_mod_cast m1
      have mem_subfield_of_algebraic_sequence : c₂ * 2 ^ c₂ ≤ (H : ℝ) := hH ▸ le_mul_of_one_le_left (by positivity) A1
      rw [div_pow, div_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc _ = 8 * (c₂ * 2 ^ c₂) * c₂ * c₁ * m ^ 2 * (1 : ℝ) ^ 2 := by ring
        _ ≤ 8 * H * c₂ * c₁ * (2 * (j + 1)) * (4 * H * (Z + 2) * ε) ^ 2 := by rw [h_loc_23634]; gcongr
        _ = (256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) : ℕ) * ε ^ 2 := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 mul_106) (by positivity))
  refine ⟨f, exists_valuation_comparison_family, fun b o => norm_le_zero_iff.1 ?_⟩
  have := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖b‖ * (1 / 8) + ‖b‖ / 2)).2 fun i => ((hf b).2 i).trans (add_le_add
    ((one_le_inverse_branch_jacobian_bound cn norm_le_of_mul_right_le matrix_reduction_of_auxiliary_bounds N (mem_span_variables_of_constant_coeff_zero _) (ch _) (analytic_on_complex_ball.P.pointwise_sum_mem _ fun i => (intertwining_condition D).smul_mem (exists_valuation_comparison_family i).1 (b i)) (hf b).1 (o _ (e i).1.2)
      (mem_ball_zero_iff.1 (a2 _))).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_trans ?_ h4)
        (norm_nonneg _)))) le_rfl)
  · linarith [norm_nonneg b]
  have u := mul_le_mul_of_nonneg_left (a1 (e i).2) (zero_le_one.trans A1)
  exact (mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (by linarith) k.succ_ne_zero).trans u)
    (by positivity)).trans_eq (by rw [hH]; ring)
end finite_scale_index.idempotent_component_hom.Q
