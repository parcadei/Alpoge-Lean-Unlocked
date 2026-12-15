import P.SquareCornerBounds_M28939
import P.ExistsQuarticThetaRelation_M07759
import P.NormBoundOfValuationCondition_M32737
import P.MatrixBoundsOfEntrywiseApprox_M10502
import P.CubicSplittingHeightData_M75150

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.AnalyticFieldExtensions
open Matrix SiegelGeometry is_admissible_matrix.galois_equivariant_correspondence_growth NumberField
variable {g M : ℕ}
def bounded_analytic_chart_of_prime (g b : ℕ) : ℕ := (1 + 2 * (b + 4 ^ g * b)) * b + 2 * (1 + 2 * (b + b) + (1 + 2 * b) + b * (2 + (1 + 2 * (b + 4 ^ g * b)) * b))
def FixedFieldGeneratorBounds (r : ℕ) (𝒯 : Finset (Finset (FiniteRelationWitnesses g M))) (C : ℕ) : Prop := ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X →
  ‖is_admissible_matrix.co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, is_admissible_matrix.co M T (none, c)‖ → (∀ o, ‖is_admissible_matrix.co M T‖ ≤ X * ‖fun c => is_admissible_matrix.co M T (o, c)‖) →
    ∀ i j, |(is_semisimple_ad_of_commuting T i j).im| ≤ C * Real.log X
def finite_relation_height_condition (r : ℕ) (𝒯 : Finset (Finset (FiniteRelationWitnesses g M))) (C : ℕ) : Prop := ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
  ∀ (P : is_admissible_complex_matrix g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖is_admissible_matrix.co M T c'‖ ≤ Real.exp β * ‖is_admissible_matrix.co M T c‖) → ∀ i j, |(is_semisimple_ad_of_commuting T i j).im| ≤ C * β
def arithmetic_lie_lift_expression_bound (g r M e : ℕ) : Prop := ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, TorusCoordinateRealization M T k y →
  ∃ N : ℕ, PolynomialExpressionBound (arithmetic_lie_lift ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ e
end is_admissible_matrix.AnalyticFieldExtensions

namespace is_admissible_matrix.B.BlockMatrixModel
open Matrix Complex SiegelGeometry Filter Topology
variable {g r M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (X : BlockMatrixModel)
include X
theorem exponential_decay_sum_bound {C₁ δ C₂ K₁ K₂ K₃ : ℝ} (hδ : 0 < δ) (hd : ∀ τ : WittCoordinateLift g, Med_100 c₀ τ → (∃ i, δ ≤ ‖number_field_evaluation_estimate M τ i‖) ∧
    (∀ i, ‖number_field_evaluation_estimate M τ i‖ ≤ C₁) ∧ ∀ T ∈ 𝒯, ‖∏ i ∈ T, number_field_evaluation_estimate M τ i‖ ≤ C₁ * Real.exp (-(δ * ∑ i, (τ i i).im))) (hC₂ : 0 < C₂)
    (hl : ∀ τ : WittCoordinateLift g, Med_100 c₀ τ → ∀ y, Real.exp (-(C₂ * (1 + witt_lift_scale τ))) ≤ ‖exi_113 M τ y‖ ∧ ‖exi_113 M τ y‖ ≤ C₂)
    (e₁ : K₁ = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ) (e₂ : K₂ = 1 + 2 * |Real.log C₂ - Real.log δ|)
    (e₃ : K₃ = 1 + 2 * |Real.log C₁ - Real.log 1|) : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, Med_100 c₀ (local_component_lifting T) → ∀ Y, 2 ≤ Y → CubicSplittingHeightData 𝒯 Y (co M T) →
      ∀ i j, |(is_semisimple_ad_of_commuting T i j).im| ≤ (K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁))) * Real.log Y := by
  intro T hT hr Y hY ⟨⟨U, hU, shifted_commutator_sandwich_eq_zero⟩, mul_106⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have h_mem_1528 : 0 ≤ Y := by linarith
  have hL := half_le_log_prime hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (coeff_none_eq_eval hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have power_growth_estimate_of_le_pow : ‖co M T‖ ≤ Y * C₁ := (mul_106 none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [coeff_none_eq_eval hT.1]; exact d2 c) h_mem_1528)
  simp only [coeff_none_eq_eval hT.1] at shifted_commutator_sandwich_eq_zero
  have t1 : witt_lift_scale (local_component_lifting T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact valuation_bound_of_series_substitution (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (shifted_commutator_sandwich_eq_zero.trans (mul_le_mul_of_nonneg_left (d3 U hU) h_mem_1528)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have projection_eq_of_bracket_eq_zero : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have transpose_mul_form_eq_form_mul : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(period_lattice_transform (is_semisimple_ad_of_commuting T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (period_lattice_transform (is_semisimple_ad_of_commuting T) o).im)) * ‖exi_113 M (local_component_lifting T) (elliptic_quotient_parameter T *ᵥ local_congruence_of_intertwining o)‖ :=
      norm_eq_of_reindexed_scaling (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, coordinate_eval_formula hT, norm_mul, automorphy_bound_of_finite_cosets, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := hl _ hr (elliptic_quotient_parameter T *ᵥ local_congruence_of_intertwining o)
    generalize (period_lattice_transform (is_semisimple_ad_of_commuting T) o).im = w at hb ⊢
    have u1 := valuation_bound_of_series_substitution (t := Real.pi * w) hδ hC₂ hY (n1.trans ((mul_106 o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right exists_square_decomposition_of_quartic (Real.exp_pos _).le) h_mem_1528)))
    have mem_subfield_of_algebraic_sequence := valuation_bound_of_series_substitution (t := -(Real.pi * w) + -(C₂ * (1 + witt_lift_scale (local_component_lifting T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans power_growth_estimate_of_le_pow)))
    rw [← e₂] at u1
    rw [← e₃] at mem_subfield_of_algebraic_sequence
    have triple_sub_one_mul_eq_zero : C₂ * (1 + witt_lift_scale (local_component_lifting T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  intro i j
  rcases regular_away_from_pole_criterion ((X.ad_cube_apply_eq_ad_apply g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (coefficient_bound_of_algebraic_independence i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (coefficient_bound_of_algebraic_independence i))
    have a3 := abs_le.1 (hI (coefficient_bound_of_algebraic_independence j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem denominator_bound_of_uniform_card {b : ℕ} (G : differentiable_function_integral_estimate.PrimeWindowAnalyticBounds g M b) : AnalyticFieldExtensions.FixedFieldGeneratorBounds r (relation_witness_subsets g M) (AnalyticFieldExtensions.bounded_analytic_chart_of_prime g b) := by
  have evr_100 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by norm_num) G.pure.1.1.exi_138)
  have analytic_at_of_local_condition := Real.log_nonneg evr_100
  have l1 := Real.log_le_self (zero_le_one.trans evr_100)
  have hG := G.good
  intro T hT U hU Y hY shifted_commutator_sandwich_eq_zero mul_106 i j
  obtain ⟨γ, h, m1, dot_product_singleton_words, -⟩ := (X.ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 _ hG.red.2 T hT
  obtain ⟨-, γ₀, b', c', -, e⟩ := (X.dot_product_singleton_words g r).2.2.1 γ h
  have := X.exponential_decay_sum_bound (by positivity) G.pure.1.1.decay (by positivity) G.low rfl rfl rfl _ m1 dot_product_singleton_words Y hY
    (X.cubic_height_data_action hG h hT ⟨⟨U, hU, shifted_commutator_sandwich_eq_zero⟩, mul_106⟩) i j
  rw [(X.arithmetic_action_coordinates_1 h e hT).2.2, Matrix.add_apply, add_im, exists_nonzero_twisted_power_sum, Matrix.map_apply, ofReal_im, add_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith)))
  rw [Real.log_pow, one_div, Real.log_inv, Real.log_one, sub_zero, div_inv_eq_mul, mul_neg, sub_neg_eq_add, sub_neg_eq_add,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg analytic_at_of_local_condition, AnalyticFieldExtensions.bounded_analytic_chart_of_prime]
  push_cast
  gcongr
end is_admissible_matrix.B.BlockMatrixModel

namespace is_admissible_matrix.AnalyticFieldExtensions
open Filter Topology Matrix Complex SiegelGeometry is_admissible_matrix.galois_equivariant_correspondence_growth NumberField SiegelGeometry.weighted_degree_sequence_condition.I
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym scalar_tower_polynomial_comparison act_on_analytic_coordinates weight_submonoid BlockNormalFormConditions)
open SiegelGeometry.scalar_extension_condition_1 (divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (finite_witness_condition has_normalized_inverse_data complex_coordinate_bound bounded_weighted_family_estimate rename_option_variables complexify_polynomial_1 Pol_100)
open SiegelGeometry.weighted_degree_sequence_condition.R (sym_of_symmetric)
variable {g r M m n : ℕ}
theorem denominator_bound_of_uniform_card {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} {k : ℕ} (H : FixedFieldGeneratorBounds r 𝒯 k) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : finite_relation_height_condition r 𝒯 (k * 4 ^ g) := by
  intro T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => is_admissible_matrix.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]

theorem exists_uniform_transform_parameters (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (evr_100 : vector_submodule_of_matrix) {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} {C : ℕ} (H : finite_relation_height_condition r 𝒯 C) (hT : ∀ U, U ∈ 𝒯 ↔ finite_witness_condition U) :
    ∀ (I : ExtendedLieSubalgebraData g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, Is I (8 * (r * C) + 1) X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → is_admissible_matrix.co M T c₀ ≠ 0 → F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) c₀ T = s ∘ cond j I.u' I.u →
      (2 * (r * C) * (Fintype.card (is_admissible_complex_matrix g r M) + 1) + 1 : ℕ) * β ≤ t' →
      ((is_semisimple_ad_of_commuting T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  intro I X t s β t' j c₀ T h hI hz hβ hs h0 e ht
  obtain ⟨U, μ, ⟨⟨U₀, u1, mem_subfield_of_algebraic_sequence⟩, triple_sub_one_mul_eq_zero⟩, hμ, u4, h_loc_20248⟩ := affine_chart_of_stalk_condition hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have auxiliary_polynomial_substitution_1 := ((ad_cube_apply_eq_ad_apply g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) h.2 (elliptic_quotient_parameter T) _ auxiliary_polynomial_substitution_1
  generalize field_range_le_of_ratios_generate _ _ _ = T' at a1 a2 a3 le_one_sub_inv_mul
  have n : ∀ c, ‖is_admissible_matrix.co M T' c‖ = ‖is_admissible_matrix.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (exi_110 c.1 ⬝ᵥ exi_110 c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.exists_intermediate_field_with_indep_generators, mul_div_cancel₀ _ h0,
      (((evr_100 g r).1 T h).2.2.2 M c).1, (((evr_100 g r).1 T' a1).2.2.2 M c).1, a2, a3, le_one_sub_inv_mul, add_mulVec, dotProduct_add,
      add_div, number_field_prime_condition_16.determinant_product_equations_add, ← mul_assoc, norm_mul, number_field_prime_condition_16.automorphy_bound_of_finite_cosets, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (exi_110 c.1 j : ℂ)) ⬝ᵥ (fun j => (exi_110 c.1 j : ℂ)) = (((exi_110 c.1 ⬝ᵥ exi_110 c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (is_admissible_complex_matrix g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (is_admissible_complex_matrix g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := localized_indicator_weight_sub_eq (auxiliary_polynomial_substitution_1.map im) (t := μ / Real.pi + t') (le_one_sub_inv_mul ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, mem_subfield_of_algebraic_sequence⟩ triple_sub_one_mul_eq_zero
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, h_loc_20248 c' h']) (by
      have bracket_quadratic_form_le : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have definable_formula_exists_arrays := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q definable_formula_exists_arrays
      push_cast at ht definable_formula_exists_arrays
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem normalized_inverse_of_imaginary_bound (number_field_polynomial_data_2 : upper_half_plane_action_laws) {q : ℕ} (hq : Fintype.card (power_series_order_ideal g) = q) : ∀ (T : WittCoordinateLift (g + r)) (c P : ℝ), period_matrix_bound_3 c T → 1 ≤ P → has_normalized_inverse_data P (complex_of_rooted_direction_system (local_component_lifting T)) →
    (∀ i j, |(is_semisimple_ad_of_commuting T i j).im| ≤ P) → has_normalized_inverse_data ((q ^ 3 + q ^ 2 + q + 4 : ℕ) * P) (transfer_invariant_valuation_predicate T) := by
  intro T c P h scaled_corrections_mem_valuation_subring h1 h2
  have v : has_normalized_inverse_data 1 (elliptic_quotient_parameter T) := h.2.2.1
  have w := normalized_inverse_data_mul_2 h1 v
  have x : has_normalized_inverse_data (1 + Fintype.card (power_series_order_ideal g) * (P * 1)) (I • exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [exists_nonzero_twisted_power_sum] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := normalized_inverse_data_mul_2 (A := _ᵀ) (fun i j => x j i) (normalized_inverse_symplectic_matrix ℂ)
  have y := normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (A := _ᵀ) (fun i j => w j i) (normalized_inverse_symplectic_matrix ℝ)) v
  have y' := normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (A := _ᵀ) (fun i j => v j i) (normalized_inverse_symplectic_matrix ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left scaled_corrections_mem_valuation_subring q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans scaled_corrections_mem_valuation_subring)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans scaled_corrections_mem_valuation_subring)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : IteratedIdealBounds r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(number_field_polynomial_data_2 g r T h.1).2.2.1]
  intro i j
  rw [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_apply]
  generalize (spe_100 g r).symm i = a, (spe_100 g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem theta_bound_of_prime_power_window (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (level_subgroup_of_matrix_and_polynomial : finite_place_chordal_distance_properties.level_subgroup) (f2 : MatrixSubmoduleGeometry.joint_observable_filtration) (c1 : MatrixSubmoduleGeometry.exists_dvd_of_box_dimension) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound)
    (card_budget_le : analytic_continuation_condition_4) (evr_100 : vector_submodule_of_matrix) {c 𝒯} (g_of_lefschetz_and_symmetric_operators : Num_100 g M c 𝒯) (b : ThetaMonodromyCriterion g r M 𝒯) {h_arg_12741 card_common_zeros_le_of_not_dvd K e q : ℕ}
    (H1 : ∀ (τ : WittCoordinateLift g) k η, Med_100 c τ → finite_place_chordal_distance_properties.GeneratedFunctionAlgebra M k τ → finite_place_chordal_distance_properties.arithmetic_point_condition M k τ η →
      ∀ i j, |complex_of_rooted_direction_system τ i j| ≤ h_arg_12741 * ((Module.finrank ℚ k + 1) * η + 1)) (H2 : finite_relation_height_condition r 𝒯 card_common_zeros_le_of_not_dvd)
    (siegel_uniformization_of_galois_compatibility : ∀ (T : WittCoordinateLift (g + r)) (c P : ℝ), period_matrix_bound_3 c T → 1 ≤ P → has_normalized_inverse_data P (complex_of_rooted_direction_system (local_component_lifting T)) → (∀ i j, |(is_semisimple_ad_of_commuting T i j).im| ≤ P) → has_normalized_inverse_data (K * P) (transfer_invariant_valuation_predicate T))
    (lattice_hermite_polynomial : arithmetic_lie_lift_expression_bound (g + g) (r + r) M e) (hq : Fintype.card (is_admissible_complex_matrix (g + g) (r + r) M × is_admissible_complex_matrix (g + g) (r + r) M) = q) :
    ∀ (I : ExtendedLieSubalgebraData g r M m) c₀ T T' (s : Fin m → ℂ) (k : Equ_100) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      EtaleSolution I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) →
      (K * (h_arg_12741 + card_common_zeros_le_of_not_dvd + 1) + (2 * q + 2) : ℕ) * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_bound T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : GermExpressionBound (g + r), laurent_series_compatible α ∧ has_normalized_inverse_data P (transfer_invariant_valuation_predicate (arithmeticAction_1 α.1 (cond j T' T))) := by
  obtain ⟨π₁, π₂, hπ, -⟩ := (evr_100 g r).2 g r M
  intro I c₀ T T' s k _ D η P h padic_field_derivation hη hs hP
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have commuting_span_involution_bound : ∀ j c, is_admissible_matrix.co M (cond j T' T) c = is_admissible_matrix.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (exists_nonzero_frame_coordinate_1 h j).2.2 c, F.exists_intermediate_field_with_indep_generators, ← mul_assoc,
        div_mul_cancel₀ _ padic_field_derivation, mul_div_cancel₀ _ (exists_nonzero_frame_coordinate_1 h j).2.1]
  have n0 := fun j => div_ne_zero (exists_nonzero_frame_coordinate_1 h j).2.1 padic_field_derivation
  have decode_assignment := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have inverse_matrix_relations : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : is_admissible_complex_matrix (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := MatrixSubmoduleGeometry.exists_complex_automorphism_extending c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := lattice_hermite_polynomial (polynomial_sum_bound T T') k (fun i => a i.1 / a i.2) ⟨((card_budget_le g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, is_admissible_matrix.co M (polynomial_sum_bound T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (commuting_span_involution_bound false _) (commuting_span_involution_bound true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [definable_coordinate_bounds, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (log_height_le_finrank_mul (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, power_growth_estimate_of_le_pow.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (h_arg_12741 + card_common_zeros_le_of_not_dvd + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := exists_nonzero_frame_coordinate_1 h j
    replace commuting_span_involution_bound := commuting_span_involution_bound j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 commuting_span_involution_bound n0
    have nu : ∀ c, number_field_evaluation_estimate M (local_component_lifting T₀) c = _ := fun c => (((evr_100 g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (commuting_span_involution_bound _)
    obtain ⟨α, a1, a2⟩ := (ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c g_of_lefschetz_and_symmetric_operators.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, le_one_sub_inv_mul⟩ := exists_lift_of_arithmetic_action exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply a1 t1
    obtain ⟨ist_101, ite_101⟩ := (level_subgroup_of_matrix_and_polynomial g γ (local_component_lifting T₀)).2 M c 𝒯 k g_of_lefschetz_and_symmetric_operators.base g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion.1 ⟨t1.2, ‹_›, 
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : galois_equivariant_correspondence_growth.dou_100 M ∈ k), fun c c' => by
      rw [tangent_minor_cross_identity, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have evr_100 := H1 _ k η (a3 ▸ a2.2.1) ist_101 (ite_101 η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have blm_100 := H2 T₀ t1 (is_admissible_matrix.co M T₀ · ≠ 0) E inverse_matrix_relations ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [commuting_span_involution_bound c, commuting_span_involution_bound c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (commuting_span_involution_bound c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at evr_100
    have : 0 ≤ h_arg_12741 * E := by positivity
    have : 0 ≤ card_common_zeros_le_of_not_dvd * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (siegel_uniformization_of_galois_compatibility _ c ((h_arg_12741 + card_common_zeros_le_of_not_dvd + 1) * E) a2 (by linarith) (fun i j => (evr_100 i j).trans (by linarith))
      (fun i j => le_one_sub_inv_mul i j ▸ (blm_100 i j).trans (by linarith)) x y).trans (by linarith)⟩

theorem exists_finite_congruence_quotient (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : GermExpressionBound G →* R),
    Fintype.card R = (32 ^ (G + G)) ^ (G + G) ∧ ∀ γ, f γ = 1 → congruent_at_prime 32 γ.1 1 :=
  ⟨_, _, inferInstance, (number_field_prime_condition_16.lie_representation_of_adjoint_generation 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype,
    (Fintype.card_congr Matrix.of.symm).trans (by simp), fun _ h => number_field_prime_condition_16.conjugate_period_lattice_iff_local.2 (h.trans (map_one _).symm)⟩

theorem field_reduction_of_mutual_dependence (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) (ci : holds_for_admissible_forms.analytic_local_inverse_criterion) (c2 : holds_for_admissible_forms.automorphic_period_and_dual_lattice_laws) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring)
    (matrix_lattice_of_coprime_level : scalar_extension_condition_1.intermediate_field_matrix_condition_4) (h3 : scalar_extension_condition_1.binary_cubic_covariant) (re : weighted_degree_sequence_condition.intermediate_field_specialization_principle) (exists_polynomial_relations_of_integral : weighted_degree_sequence_condition.embedding_conjugacy_condition) (op : weighted_degree_sequence_condition.intermediate_field_valuation_bound_7) (level_subgroup_of_matrix_and_polynomial : finite_place_chordal_distance_properties.level_subgroup) (polynomial_bound_of_joint_filtration : PolynomialMatrix_4.analytic_height_condition)
    (f2 : MatrixSubmoduleGeometry.joint_observable_filtration) (c1 : MatrixSubmoduleGeometry.exists_dvd_of_box_dimension) (X₀ : B.BlockMatrixModel) (card_budget_le : analytic_continuation_condition_4) {R₁ : ℕ} (G : differentiable_function_integral_estimate.PrimeWindowAnalyticBounds g M (PolynomialMatrix_4.E 95 M))
    (hT : ∀ U, U ∈ relation_witness_subsets g M ↔ finite_witness_condition U) (polynomial_matrix_of_admissible : differentiable_function_integral_estimate.finite_polynomial_family_for_frames) (lv : differentiable_function_integral_estimate.Ari_100 6 g M) (exists_common_period_mod_ideal : differentiable_function_integral_estimate.rep_top_eq_smul g r M R₁)
    (lc : arithmetic_lie_lift_expression_bound (g + g) (r + r) M (PolynomialMatrix_4.E 41 R₁)) : uniform_level_bound g r M (PolynomialMatrix_4.E 42 R₁) := fun m n R₀ hR hb hm₀ hn₀ => by
  classical
  obtain ⟨exists_square_decomposition_of_quartic, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, evr_100⟩ : nondegenerate_matrix_conditions ∧ matrix_translation_half_bound ∧ exists_action_period_matrix_bound ∧ vector_submodule_of_matrix := ⟨X₀.exists_square_decomposition_of_quartic, X₀.dot_product_singleton_words, X₀.ad_cube_apply_eq_ad_apply, X₀.evr_100⟩
  have g_of_lefschetz_and_symmetric_operators := G.good
  have b := X₀.combine_algebra_blocks g r M _ _ g_of_lefschetz_and_symmetric_operators
  have r1 : R₁ ≤ R₀ := (PolynomialMatrix_4.le_expansion _ _).trans hb
  have hg₀ : g ≤ R₀ := (Nat.le_add_right g r).trans (exists_common_period_mod_ideal.2.trans r1)
  have hr₀ : r ≤ R₀ := (Nat.le_add_left r g).trans (exists_common_period_mod_ideal.2.trans r1)
  have h_loc_3537 : M ≤ R₀ := (PolynomialMatrix_4.le_expansion _ _).trans (exists_common_period_mod_ideal.1.trans r1)
  have map_zeta_ratio_inv_action : PolynomialMatrix_4.E 95 M ≤ R₀ := exists_common_period_mod_ideal.1.trans r1
  have determinant_product_equations_of_fintype : PolynomialMatrix_4.E 4 (PolynomialMatrix_4.E 95 M) ≤ R₀ := ((PolynomialMatrix_4.bound_mono_right 4 exists_common_period_mod_ideal.1).trans (PolynomialMatrix_4.exp_bound_mono (by norm_num) _)).trans hb
  have unit_equation_ratio_height_le : PolynomialMatrix_4.E 41 R₁ ≤ R₀ := (PolynomialMatrix_4.exp_bound_mono (by norm_num) _).trans hb
  have four_tuple_coordinates : PolynomialMatrix_4.E 9 R₁ ≤ R₀ := (PolynomialMatrix_4.exp_bound_mono (by norm_num) _).trans hb
  have h_loc_6351 := differentiable_function_integral_estimate.R.card_admissible_matrices_le hR hg₀ hr₀ h_loc_3537
  have h_le_5733 := differentiable_function_integral_estimate.R.card_order_ideal_le_1 hR hg₀
  have h_loc_19342 := (differentiable_function_integral_estimate.R.card_admissible_matrices_le (hR.E 1) (differentiable_function_integral_estimate.R.exists_quartic_theta_relation hR hg₀ hg₀) (differentiable_function_integral_estimate.R.exists_quartic_theta_relation hR hr₀ hr₀) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 h_loc_3537)).trans_eq (PolynomialMatrix_4.exp_iterate_add 1 1 R₀)
  have adjoint_square_mul_eq_neg := denominator_bound_of_uniform_card (X₀.denominator_bound_of_uniform_card (r := r) G) g_of_lefschetz_and_symmetric_operators.base.card
  have lo := exists_uniform_transform_parameters (m := m) ad_cube_apply_eq_ad_apply evr_100 adjoint_square_mul_eq_neg hT
  obtain ⟨card_common_zeros_le_of_not_dvd, exists_ring_maps_with_nilpotent_images⟩ := both (m := m) b hT
  have ar := theta_bound_of_prime_power_window (m := m) exists_square_decomposition_of_quartic level_subgroup_of_matrix_and_polynomial f2 c1 dot_product_singleton_words ad_cube_apply_eq_ad_apply card_budget_le evr_100 g_of_lefschetz_and_symmetric_operators b (polynomial_bound_of_joint_filtration g M _ G.pure.1.1) adjoint_square_mul_eq_neg (normalized_inverse_of_imaginary_bound X₀.number_field_polynomial_data_2 rfl) lc (Fintype.card_prod _ _)
  choose 𝓔 inverse_matrix_relations E2 using polynomial_matrix_of_admissible g M lv r R₁ exists_common_period_mod_ideal
  have decode_assignment := fun c₀ T h h' f hf => (inverse_matrix_relations c₀ f hf).2 T h h'
  replace inverse_matrix_relations := fun c₀ f hf => (inverse_matrix_relations c₀ f hf).1
  have h_loc_17138 : bounded_analytic_chart_of_prime g (PolynomialMatrix_4.E 95 M) * 4 ^ g ≤ PolynomialMatrix_4.E 1 R₀ := PolynomialMatrix_4.con_101 (k := 0) hR (by
    unfold bounded_analytic_chart_of_prime
    generalize PolynomialMatrix_4.E 95 M = y at map_zeta_ratio_inv_action
    repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))
  generalize bounded_analytic_chart_of_prime g (PolynomialMatrix_4.E 95 M) * 4 ^ g = y₁, PolynomialMatrix_4.E 4 (PolynomialMatrix_4.E 95 M) = y₂, PolynomialMatrix_4.E 41 R₁ = e, PolynomialMatrix_4.E 9 R₁ = y₄,
    Fintype.card (is_admissible_complex_matrix g r M) = y₅, Fintype.card (power_series_order_ideal g) = y₆, Fintype.card (is_admissible_complex_matrix (g + g) (r + r) M) = y₇ at lo ar inverse_matrix_relations determinant_product_equations_of_fintype unit_equation_ratio_height_le four_tuple_coordinates h_loc_6351 h_le_5733 h_loc_19342 h_loc_17138
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * (r * y₁) + 1 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = 2 * (r * y₁) * (y₅ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨vanishing_of_many_curve_points_2, matrix_geometry_identity⟩ : ∃ vanishing_of_many_curve_points_2, vanishing_of_many_curve_points_2 = (y₆ ^ 3 + y₆ ^ 2 + y₆ + 4) * (y₂ + y₁ + 1) + (2 * (y₇ * y₇) + 2) := ⟨_, rfl⟩
  rw [← hC, ← hC'] at lo
  rw [← matrix_geometry_identity] at ar
  have C0 : 0 < C := hC ▸ Nat.succ_pos _
  obtain ⟨e', lie_bracket_eq_zero_of_ne, he⟩ := weighted_degree_sequence_condition.R.exists_uniform_polynomial_exponent m 0 vanishing_of_many_curve_points_2
  rw [Nat.ceil_natCast] at lie_bracket_eq_zero_of_ne
  obtain ⟨nat_matrix_to_real, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := exists_polynomial_relations_of_integral n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = y₄ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, ClosedProjectiveEmbedding (MvPolynomial.X (none : Option (is_admissible_complex_matrix g r M)) ^ (8 * M ^ 2) - 1) Y
      (2 ^ Y) ∧ ∀ c₀, ∀ f ∈ 𝓔 c₀, ClosedProjectiveEmbedding f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨PolynomialMatrix_4.closed_embedding_pow_sub_one _ (by omega), fun c₀ f hf =>
        PolynomialMatrix_4.closed_projective_embedding_mono (inverse_matrix_relations c₀ f hf) (by omega)⟩⟩
  obtain ⟨R', _, _, f, h_loc_2775, hf⟩ := exists_finite_congruence_quotient (configuration_permutation_subgroup g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * nat_matrix_to_real +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 2) hR (by rw [hC]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))),
    PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 2) hR (by rw [hν, h_loc_2775, e₁, hC', lie_bracket_eq_zero_of_ne, matrix_geometry_identity, configuration_permutation_subgroup]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))),
    fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D is_term_eval_section int_109 => ?_⟩
  clear map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le four_tuple_coordinates h_loc_6351 h_le_5733 h_loc_19342 h_loc_17138 hC hC' matrix_geometry_identity lie_bracket_eq_zero_of_ne e₁ h_loc_2775 b₁ b₂ inverse_matrix_relations adjoint_square_mul_eq_neg r1 hg₀ hr₀ h_loc_3537 hb hm₀ hn₀
  have deformed_anticommutator := D.two
  have local_congruence_of_intertwining : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := coordinate_mem_divisor_section_space D.mod
  have h_loc_10038 := is_term_eval_section.2.2.2.2.1
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self deformed_anticommutator).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : is_admissible_complex_matrix g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (deformed_anticommutator.trans xl) xl
    (pow_mul X _ nat_matrix_to_real ▸ (local_congruence_of_intertwining (by omega)).trans int_109) _ (zero_free_polydisc_rename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le deformed_anticommutator fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      finite_conjugates_of_integral_tuple D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have definable_exists_of_reindexing : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) deformed_anticommutator
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have h_loc_15742 := fun Y (h : X ^ (c + 1) ≤ Y) => ((ClosedProjectiveEmbedding.X 0).mul definable_formula_exists_arrays).mono (definable_exists_of_reindexing.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, galois_valuation_estimate⟩ := mab_100 D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators⟩ := flat_bound_of_surjective_tests exists_square_decomposition_of_quartic deriv_eq_sub_base_value h_le_2310 tensor_valuation_bound c0 ci c2 dot_product_singleton_words ad_cube_apply_eq_ad_apply card_budget_le evr_100 b hf eva_104 definable_exists_finite_coefficient_data (is_transcendence_basis_sum_elim matrix_lattice_of_coprime_level op D.mod
    (fun φ i => normal_level_polynomial_bound φ i _ (by simp [scalar_extension_condition_1.residue_congr_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ mixed_anticommutator_eq_scaled_delta (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, h_loc_10038,
          galois_equivariant_correspondence_growth.dou_100, CompatibleRealComplexCoordinates.ex_pow_eq_imaginary_unit, sub_eq_zero]
        convert number_field_prime_condition_16.quadratic_exp_invariant_int_shift 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, power_growth_estimate_of_le_pow, -⟩ := galois_valuation_estimate p hp.2 h
      choose U u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← decode_assignment _ _ (exists_nonzero_frame_coordinate_1 is_term_eval_section j).1 (exists_nonzero_frame_coordinate_1 is_term_eval_section j).2.1 f hf, (exists_nonzero_frame_coordinate_1 is_term_eval_section j).2.2, ← h_loc_10038]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [scalar_extension_condition_1.place_aeval φ a1, ← funext h2, scalar_extension_condition_1.place_val_zero, MvPolynomial.aeval_rename] at this
        rw [← this, ← h_loc_10038, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) (by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, le_mul_pow_succ_of_div_le, -⟩ := affine_chart_of_stalk_condition n1 C0 power_growth_estimate_of_le_pow (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (le_mul_pow_succ_of_div_le _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (le_mul_pow_succ_of_div_le _ hc).1⟩)
      exact ⟨U false, U true, u1 _, u1 _, mem_subfield_of_algebraic_sequence _, mem_subfield_of_algebraic_sequence _, hp.1.trans h_loc_10038, fun c =>
        ⟨(congrFun (triple_sub_one_mul_eq_zero false) c).symm, (congrFun (triple_sub_one_mul_eq_zero true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.eval_eq_quadratic_remainder i).symm⟩ (fun h => bracket_quadratic_form_le (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (h_loc_15742 Z ((local_congruence_of_intertwining (by omega)).trans int_109)) ((eval_rename_option_variables _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) is_term_eval_section
  clear R mixed_anticommutator_eq_scaled_delta y2 decode_assignment E2 hk Eq normal_level_polynomial_bound
  replace galois_valuation_estimate := fun p hp => galois_valuation_estimate _ (det_102 p hp).1.2 (s1.mem p hp).1
  have scaled_matrix_product_expansion : ∀ j (v : invariant_forms_submodule (configuration_permutation_subgroup g r)), cond j (affine_row_derivative true v) (affine_row_derivative false v) = affine_row_derivative j v := fun j v => j.rec rfl rfl
  have eval_tensor_polynomial := fun p hp j => scaled_matrix_product_expansion j _ ▸ exists_nonzero_frame_coordinate_1 (det_102 p hp).2.2 j
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 deformed_anticommutator
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨bracket_quadratic_form_le, ⟨size p1 (zero_free_polydisc_rename (h_loc_15742 _ le_rfl) _) (le_trans ?_ (local_congruence_of_intertwining (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(det_102 p hp).2.1 ▸ ((card_budget_le g r g r).1 _ _).1.2 ⟨(eval_tensor_polynomial p hp _).1, (eval_tensor_polynomial p hp _).1⟩, (det_102 p hp).2.1⟩,
    fun γ => ⟨(determinant_product_equations_of_pos γ).1, (determinant_product_equations_of_pos γ).2.1, fun j => ((b.mem _).1 ((determinant_product_equations_of_pos γ).2.2 j).1).1⟩, fun w => (mul_vec_eq_zero_of_det_ne_zero w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self deformed_anticommutator).le).trans
        ((pow_add _ _ _).ge.trans (local_congruence_of_intertwining (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (eval_tensor_polynomial p hp j).1
      (galois_valuation_estimate p hp).1 (galois_valuation_estimate p hp).2.1 (one hR) ((galois_valuation_estimate p hp).2.2 R hR hw).1 (eval_tensor_polynomial p hp j).2.1 (eval_tensor_polynomial p hp j).2.2 ?_,
    ⟨card_common_zeros_le_of_not_dvd * (2 * X + X * A), fun p hp R hR hw hh j i i' => (exists_ring_maps_with_nilpotent_images I C X t _ _ _ j _ _ (eval_tensor_polynomial p hp j).1 (galois_valuation_estimate p hp).1 C0
      (galois_valuation_estimate p hp).2.1 (one hR) ((galois_valuation_estimate p hp).2.2 R hR hw).1 (eval_tensor_polynomial p hp j).2.1 (eval_tensor_polynomial p hp j).2.2
      (((galois_valuation_estimate p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (determinant_product_equations_of_pos γ).2.2 j, fun p hp => ⟨(det_102 p hp).2.2, (det_102 p hp).1.2⟩, definable_determinant_product_equations⟩, dominates_ackermann_of_graded_generators⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self deformed_anticommutator).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self deformed_anticommutator).le).trans ((pow_succ _ _).ge.trans
      (local_congruence_of_intertwining (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := det_102 p hp
    obtain ⟨k, d, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := exists_equivariant_coordinate_algebra_1 p1 h3 D.mod φ hW (e1 ▸ h)
    have definable_bounded_exists := (pow_one X).ge.trans (local_congruence_of_intertwining (by omega))
    have singleton_height_bound_iff : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, add_le_mul_add_div⟩ := ar I c₀ _ _ _ k d _ _ finite_prime_condition_of_max_valuation_diff ad_mul_vec_eq_inclusion_mul_ad_mul_projection (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ scaled_product_le_scaled_sq i) (he X _ _ W deformed_anticommutator definable_bounded_exists hW mul_106).2
    simp only [scaled_matrix_product_expansion] at add_le_mul_add_div
    refine ⟨⟨N', spe_100 ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ singleton_height_bound_iff (by omega)))⟩, fun j =>
      (add_le_mul_add_div j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ singleton_height_bound_iff (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end is_admissible_matrix.AnalyticFieldExtensions
