import P.ScalarEqZeroOfTangentRelation_M44192

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.B
open Matrix Complex SiegelGeometry Filter Topology

variable {g r M : ℕ}

theorem norm_eq_of_reindexed_scaling {ι : Type} [Fintype ι] (e : ι ≃ ι) {x y : ι → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, ‖y (e i)‖ = a * ‖x i‖) : ‖y‖ = a * ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) ?_
  · rw [← e.apply_symm_apply i, h]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) ha
  · rw [← Real.norm_of_nonneg ha, ← norm_smul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha, ← h]
    exact norm_le_pi_norm y _

theorem half_le_log_prime {Y : ℝ} (hY : 2 ≤ Y) : 1 / 2 ≤ Real.log Y := by
  linarith [Real.log_le_log two_pos hY, Real.log_two_gt_d9]

theorem valuation_bound_of_series_substitution {a b Y t : ℝ} (ha : 0 < a) (hb : 0 < b) (hY : 2 ≤ Y) (h : a ≤ Y * (b * Real.exp (-t))) :
    t ≤ (1 + 2 * |Real.log b - Real.log a|) * Real.log Y := by
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by linarith) (by positivity), Real.log_mul hb.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
  nlinarith [le_abs_self (Real.log b - Real.log a),
    mul_le_mul_of_nonneg_left (half_le_log_prime hY) (abs_nonneg (Real.log b - Real.log a))]

def CubicSplittingHeightData (𝒯 : Finset (Finset (FiniteRelationWitnesses g M))) (Y : ℝ) (x : is_admissible_complex_matrix g r M → ℂ) : Prop :=
  (∃ U ∈ 𝒯, ‖x‖ ^ 4 ^ g ≤ Y * ‖∏ c ∈ U, x (none, c)‖) ∧ ∀ o, ‖x‖ ≤ Y * ‖fun c => x (o, c)‖

variable {c₀ Y : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem system_rescaling {x y : is_admissible_complex_matrix g r M → ℂ} {a : ℝ} (ha : 0 ≤ a) (h1 : ‖y‖ = a * ‖x‖)
    (h2 : ∀ o, ‖fun c => y (o, c)‖ = a * ‖fun c => x (o, c)‖)
    (h3 : ∀ U ∈ 𝒯, ∃ U' ∈ 𝒯, ‖∏ c ∈ U', y (none, c)‖ = a ^ 4 ^ g * ‖∏ c ∈ U, x (none, c)‖) (h : CubicSplittingHeightData 𝒯 Y x) :
    CubicSplittingHeightData 𝒯 Y y := by
  obtain ⟨⟨U, hU, shifted_commutator_sandwich_eq_zero⟩, mul_106⟩ := h
  obtain ⟨U', hU', e⟩ := h3 U hU
  refine ⟨⟨U', hU', ?_⟩, fun o => ?_⟩
  · rw [h1, e, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero (by positivity)
  · rw [h1, h2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_106 o) ha

theorem cubic_splitting_height_smul (hc : ∀ U ∈ 𝒯, U.card = 4 ^ g) (s : ℂ) {x : is_admissible_complex_matrix g r M → ℂ} (h : CubicSplittingHeightData 𝒯 Y x) : CubicSplittingHeightData 𝒯 Y (s • x) :=
  system_rescaling (norm_nonneg s) (norm_smul _ _) (fun o => norm_smul s fun c => x (o, c)) (fun U hU => ⟨U, hU, by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hc U hU, norm_mul, norm_pow]⟩) h

theorem exists_uniform_cubic_height_on_compact {K : Set (is_admissible_complex_matrix g r M → ℂ)} (hK : IsCompact K) (h : ∀ x ∈ K, uniform_polynomial_criterion 𝒯 x) :
    ∃ Y, 2 ≤ Y ∧ ∀ x ∈ K, CubicSplittingHeightData 𝒯 Y x := by
  have mono : ∀ {Y Y' : ℝ} {x : is_admissible_complex_matrix g r M → ℂ}, Y ≤ Y' → CubicSplittingHeightData 𝒯 Y x → CubicSplittingHeightData 𝒯 Y' x := fun l ⟨⟨U, hU, shifted_commutator_sandwich_eq_zero⟩, mul_106⟩ =>
    ⟨⟨U, hU, shifted_commutator_sandwich_eq_zero.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩,
      fun o => (mul_106 o).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩
  refine hK.induction_on (p := fun S => ∃ Y, 2 ≤ Y ∧ ∀ x ∈ S, CubicSplittingHeightData 𝒯 Y x) ⟨2, le_rfl, fun _ h => h.elim⟩
    (fun S S' l ⟨Y, h1, h2⟩ => ⟨Y, h1, fun x hx => h2 x (l hx)⟩)
    (fun S S' ⟨Y, h1, h2⟩ ⟨Y', _, h2'⟩ => ⟨max Y Y', le_max_of_le_left h1, fun x hx =>
      hx.elim (fun hx => mono (le_max_left _ _) (h2 x hx)) fun hx => mono (le_max_right _ _) (h2' x hx)⟩)
    fun x hx => ?_
  obtain ⟨⟨U, hU, shifted_commutator_sandwich_eq_zero⟩, mul_106⟩ := h x hx
  have ev : ∀ a b : ℝ, 0 < b → ∀ᶠ Y : ℝ in atTop, a < Y * b := fun a b hb =>
    (tendsto_id.atTop_mul_const hb).eventually_gt_atTop a
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := ((eventually_ge_atTop (2 : ℝ)).and ((ev (‖x‖ ^ 4 ^ g) _ (norm_pos_iff.2 shifted_commutator_sandwich_eq_zero)).and
    (eventually_all.2 fun o => ev ‖x‖ ‖fun c => x (o, c)‖ (norm_pos_iff.2 (Function.ne_iff.2 (mul_106 o)))))).exists
  have e1 : ∀ᶠ y in 𝓝 x, ‖y‖ ^ 4 ^ g < Y * ‖∏ c ∈ U, y (none, c)‖ :=
    ContinuousAt.eventually_lt (continuous_norm.pow _).continuousAt
      (continuous_const.mul (continuous_finset_prod U fun c _ => continuous_apply (none, c)).norm).continuousAt y2
  have e2 : ∀ᶠ y in 𝓝 x, ∀ o, ‖y‖ < Y * ‖fun c => y (o, c)‖ := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuous_norm.continuousAt
      (continuous_const.mul (continuous_pi fun c => continuous_apply (o, c)).norm).continuousAt (h_le_4472 o)
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (e1.and e2), Y, mixed_anticommutator_eq_scaled_delta, fun y hy => ⟨⟨U, hU, hy.1.le⟩, fun o => (hy.2 o).le⟩⟩

namespace BlockMatrixModel
variable (X : BlockMatrixModel)
include X

theorem cubic_height_data_action (hG : Num_100 g M c₀ 𝒯) {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
    (hy : CubicSplittingHeightData 𝒯 Y (co M T)) : CubicSplittingHeightData 𝒯 Y (co M (arithmeticAction_1 γ.1 T)) := by
  have hM := hG.field_tower_polynomial_criterion.1
  obtain ⟨e, he, H⟩ := X.mono (r := r) hG
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  obtain ⟨s, -, eval_sum_smul_basis⟩ := H T hT
  have hk : ∀ k, ‖co M (arithmeticAction_1 γ.1 T) (k.1, π k.1 k.2)‖ = ‖s‖ * ‖co M T k‖ := fun k => by
    rw [eval_sum_smul_basis, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z k) he.ne', mul_one]
  have h2 : ∀ o, ‖fun c => co M (arithmeticAction_1 γ.1 T) (o, c)‖ = ‖s‖ * ‖fun c => co M T (o, c)‖ := fun o =>
    norm_eq_of_reindexed_scaling (π o) (norm_nonneg _) fun c => hk (o, c)
  refine system_rescaling (norm_nonneg s) (norm_eq_of_reindexed_scaling (Equiv.prodCongrRight π) (norm_nonneg _) hk) h2 (fun U hU => ?_) hy
  obtain ⟨-, γ₀, b, c, -, e'⟩ := (X.dot_product_singleton_words g r).2.2.1 γ h
  obtain ⟨π', ζ', z', hU', H'⟩ := hG.base.mono γ₀
  obtain ⟨s', -, es'⟩ := H' (local_component_lifting T) hT.2
  have hk' : ∀ i, ‖number_field_evaluation_estimate M (arithmeticAction_1 γ₀.1 (local_component_lifting T)) (π' i)‖ = ‖s'‖ * ‖number_field_evaluation_estimate M (local_component_lifting T) i‖ := fun i => by
    rw [es', norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z' i) (by positivity), mul_one]
  have h3 := h2 none
  simp only [coeff_none_eq_eval (X.matrix_action_mem_of_maps_le h hT).1, coeff_none_eq_eval hT.1, (X.arithmetic_action_coordinates_1 h e' hT).1] at h3 ⊢
  have h4 : ‖s'‖ = ‖s‖ := mul_right_cancel₀ (norm_ne_zero_iff.2 ((X.a2 g M 𝒯 hG.field_tower_polynomial_criterion).2.2.2.1 (local_component_lifting T) hT.2))
    ((norm_eq_of_reindexed_scaling π' (norm_nonneg _) hk').symm.trans h3)
  refine ⟨_, hU' U hU, ?_⟩
  simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, hk', Finset.prod_mul_distrib, Finset.prod_const,
    hG.base.card U hU, h4]

theorem exists_log_entry_bound (hG : Num_100 g M c₀ 𝒯) : ∃ C : ℝ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, Med_100 c₀ (local_component_lifting T) → ∀ Y, 2 ≤ Y →
    CubicSplittingHeightData 𝒯 Y (co M T) → witt_lift_scale (local_component_lifting T) ≤ C * Real.log Y ∧ ∀ i j, |(is_semisimple_ad_of_commuting T i j).im| ≤ C * Real.log Y := by
  obtain ⟨C₁, δ, hδ, hd⟩ := hG.base.decay
  obtain ⟨C₂, hC₂, hl⟩ := hG.low
  obtain ⟨K₁, e₁⟩ : ∃ K, K = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ := ⟨_, rfl⟩
  obtain ⟨K₂, e₂⟩ : ∃ K, K = 1 + 2 * |Real.log C₂ - Real.log δ| := ⟨_, rfl⟩
  obtain ⟨K₃, e₃⟩ : ∃ K, K = 1 + 2 * |Real.log C₁ - Real.log 1| := ⟨_, rfl⟩
  refine ⟨K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁)), fun T hT hr Y hY ⟨⟨U, hU, shifted_commutator_sandwich_eq_zero⟩, mul_106⟩ => ?_⟩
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
  refine ⟨by linarith, fun i j => ?_⟩
  rcases regular_away_from_pole_criterion ((X.ad_cube_apply_eq_ad_apply g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (coefficient_bound_of_algebraic_independence i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (coefficient_bound_of_algebraic_independence i))
    have a3 := abs_le.1 (hI (coefficient_bound_of_algebraic_independence j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem continuous_on_arithmetic_action_1 {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) : ContinuousOn (arithmeticAction_1 γ.1) (theta_coordinate_value_pow_four_transform g r) := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.dot_product_singleton_words g r).2.2.1 γ h
  obtain ⟨-, -, -, c1, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩ := X.ad_cube_apply_eq_ad_apply g r
  have c0 : ContinuousOn (fun T : WittCoordinateLift (g + r) => arithmeticAction_1 γ₀.1 (local_component_lifting T)) (theta_coordinate_value_pow_four_transform g r) := by
    simp only [(X.exists_square_decomposition_of_quartic g).1]
    exact ((X.exists_square_decomposition_of_quartic g).2.2.2 _ ((X.exists_square_decomposition_of_quartic g).2.1 γ₀).1).1.comp (continuous_id.matrix_submatrix _ _).continuousOn
      fun T hT => hT.2
  refine ContinuousOn.congr ?_ fun T hT => X.arithmetic_action_block_formula h e hT
  generalize toR (exists_derivation_over_algebraic_extension γ₀.1) = A
  generalize exists_positive_trace_ratio (b.map Int.cast) = B
  generalize exists_positive_trace_ratio ((2 : ℚ)⁻¹ • c.map Int.cast) = C
  have integer_ring_criterion_of_saturation : Continuous fun v : is_projective_tensor_power g r ℝ => A * v := continuous_const.matrix_mul continuous_id
  have polynomial_reduction_of_finite_count : Continuous fun v : is_projective_tensor_power g r ℝ => (A * v)ᵀ * J (Fin g) ℝ * B - Bᵀ * J (Fin g) ℝ * (A * v) :=
    ((integer_ring_criterion_of_saturation.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub
      (continuous_const.matrix_mul integer_ring_criterion_of_saturation)
  have polynomial_criterion_of_valuation_bounds : Continuous fun v : is_projective_tensor_power g r ℝ => (2 : ℝ)⁻¹ • bilinear_operation_bound B (A * v) := polynomial_reduction_of_finite_count.const_smul (2 : ℝ)⁻¹
  have valuation_extension_of_approximation : Continuous fun v : is_projective_tensor_power g r ℝ => C + (2 : ℝ)⁻¹ • bilinear_operation_bound B (A * v) := continuous_const.add polynomial_criterion_of_valuation_bounds
  have curve_point_bound_of_auxiliary_bounds : Continuous fun v : is_projective_tensor_power g r ℝ => exists_nonzero_twisted_power_sum (C + (2 : ℝ)⁻¹ • bilinear_operation_bound B (A * v)) := valuation_extension_of_approximation.matrix_map continuous_ofReal
  exact curve_point_vanishing_of_fiber_hypotheses.comp_continuousOn (c0.prodMk (((integer_ring_criterion_of_saturation.comp_continuousOn c1).add continuousOn_const).prodMk
    (c2.add (curve_point_bound_of_auxiliary_bounds.comp_continuousOn c1))))

theorem exists_domain_pair (hG : Num_100 g M c₀ 𝒯) (K : Set (is_admissible_complex_matrix g r M → ℂ)) (hK : IsCompact K) (hO : ∀ x ∈ K, uniform_polynomial_criterion 𝒯 x) :
    ∃ K' ⊆ theta_coordinate_value_pow_four_transform g r, IsCompact K' ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) K' := by
  classical
  obtain ⟨Y, hY, hlo_123⟩ := exists_uniform_cubic_height_on_compact hK hO
  obtain ⟨C, hC⟩ := X.exists_log_entry_bound (r := r) hG
  obtain ⟨G, hGf⟩ := X.exists_compatible_coset_representative (g := g) (r := r) hG.field_tower_polynomial_criterion.1 (dvd_trans ⟨2, rfl⟩ hG.field_tower_polynomial_criterion.2.1)
  have com_109 : IsCompact ((fun p : WittCoordinateLift g × is_projective_tensor_power g r ℝ × WittCoordinateLift r => field_range_le_of_ratios_generate p.1 p.2.1 p.2.2) ''
      ({τ | Med_100 c₀ τ ∧ witt_lift_scale τ ≤ C * Real.log Y} ×ˢ (Metric.closedBall (0 : ℝ) 1).matrix ×ˢ
        ((Metric.closedBall (0 : ℂ) (1 + C * Real.log Y)).matrix ∩ {s | sᵀ = s}))) :=
    (((X.inv_seven_mem_valuation_subring g).2.2.1 _ _ hG.red.1).prod ((isCompact_closedBall _ _).matrix.prod
      ((isCompact_closedBall _ _).matrix.inter_right (isClosed_eq continuous_id.matrix_transpose continuous_id)))).image
      (X.ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.1
  generalize hK₀ : (fun p : WittCoordinateLift g × is_projective_tensor_power g r ℝ × WittCoordinateLift r => field_range_le_of_ratios_generate p.1 p.2.1 p.2.2) '' _ = K₀ at com_109
  have shifted_commutator_sandwich_eq_zero : K₀ ⊆ theta_coordinate_value_pow_four_transform g r := by
    rw [← hK₀]
    rintro _ ⟨p, hp, rfl⟩
    exact ((X.ad_cube_apply_eq_ad_apply g r).2.1 _ hp.1.1.1 _ _ hp.2.2.2).1
  refine ⟨⋃ γ ∈ G.filter laurent_series_compatible, arithmeticAction_1 γ.1 '' K₀, Set.iUnion₂_subset fun γ hγ => ?_, (G.filter laurent_series_compatible).isCompact_biUnion
    fun γ hγ => com_109.image_of_continuousOn ((X.continuous_on_arithmetic_action_1 (Finset.mem_filter.1 hγ).2).mono shifted_commutator_sandwich_eq_zero), fun T hT s hs => ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact X.matrix_action_mem_of_maps_le (Finset.mem_filter.1 hγ).2 (shifted_commutator_sandwich_eq_zero hS)
  have s0 : s ≠ 0 := fun e => by
    obtain ⟨c, hc⟩ := (hO _ hs).2 none
    exact hc (by rw [e, zero_smul]; rfl)
  have hy := cubic_splitting_height_smul hG.base.card s⁻¹ (hlo_123 _ hs)
  rw [inv_smul_smul₀ s0] at hy
  obtain ⟨γ, h, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := (X.ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c₀ hG.red.2 T hT
  obtain ⟨evr_100, blm_100⟩ := hC _ m1 dot_product_singleton_words Y hY (X.cubic_height_data_action hG h hT hy)
  obtain ⟨γ', g1, g2, lift_compatibility_of_intertwining⟩ := (hGf _ (X.admissible_inv h)).2
  have level_subgroup_of_matrix_and_polynomial := (hGf γ' g2).1 _ lift_compatibility_of_intertwining
  have polynomial_bound_of_joint_filtration := ((X.homogeneous_theta_relation_of_action _).1 level_subgroup_of_matrix_and_polynomial).1
  refine ⟨_, level_subgroup_of_matrix_and_polynomial, arithmeticAction_1 γ'.1 (arithmeticAction_1 γ.1 T), Set.mem_biUnion (Finset.mem_filter.2 ⟨g1, g2⟩) ⟨_, ?_, rfl⟩, ?_⟩
  · rw [← hK₀]
    exact ⟨(_, _, _), ⟨⟨dot_product_singleton_words, evr_100⟩, fun i j => mem_closedBall_zero_iff.2 (ad_cube_apply_eq_ad_apply i j), fun i j => mem_closedBall_zero_iff.2
      ((norm_le_abs_re_add_abs_im _).trans (add_le_add (number_field_polynomial_data_2 i j) (blm_100 i j))), ((X.ad_cube_apply_eq_ad_apply g r).1 _ m1).2.1⟩,
      ((X.ad_cube_apply_eq_ad_apply g r).1 _ m1).1⟩
  · rw [← X.matrix_mul_action_eq_comp_apply polynomial_bound_of_joint_filtration g2 m1, ← X.matrix_mul_action_eq_comp_apply (X.germ_condition_mul polynomial_bound_of_joint_filtration g2) h hT,
      show γ' * (γ'⁻¹ * γ⁻¹) * γ'⁻¹ * γ' * γ = 1 by group, X.one_matrix_action]

theorem combine_algebra_blocks : admissible_weight := by
  intro g r M c 𝒯 hG
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.field_tower_polynomial_criterion.2.1
  refine ⟨fun T hT => ⟨?_, fun o => ?_⟩, X.mono hG, X.homogeneous_theta_relation_of_action, X.exists_compatible_coset_representative hG.field_tower_polynomial_criterion.1 h2, X.symplectic_phase_eq hG, X.coefficient_property_of_finite_expansion hG, X.scalar_eq_zero_of_tangent_relation hG, ?_,
    X.exists_domain_pair hG⟩
  · simp only [coeff_none_eq_eval hT.1]
    exact hG.base.exists_bounded_eliminant_of_invariant_family _ hT.2
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hG.field_tower_polynomial_criterion.1 h2 (local_component_lifting T) hT.2).1 (elliptic_quotient_parameter T *ᵥ local_congruence_of_intertwining o))
    exact ⟨i, by rw [coordinate_eval_formula hT]; exact mul_ne_zero hi (ex_pow_succ_ne_zero _)⟩
  · obtain ⟨C, hC⟩ := X.exists_log_entry_bound (r := r) hG
    refine ⟨C, fun T hT U hU Y hY shifted_commutator_sandwich_eq_zero mul_106 i j => ?_⟩
    obtain ⟨γ, h, m1, dot_product_singleton_words, -⟩ := (X.ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c hG.red.2 T hT
    obtain ⟨-, γ₀, b, c', -, e⟩ := (X.dot_product_singleton_words g r).2.2.1 γ h
    have := (hC _ m1 dot_product_singleton_words Y hY (X.cubic_height_data_action hG h hT ⟨⟨U, hU, shifted_commutator_sandwich_eq_zero⟩, mul_106⟩)).2 i j
    rwa [(X.arithmetic_action_coordinates_1 h e hT).2.2, Matrix.add_apply, add_im, exists_nonzero_twisted_power_sum, Matrix.map_apply, ofReal_im, add_zero] at this

end BlockMatrixModel

theorem admissible_weight_of_absolute_value (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (a2 : binary_lie_comparison_property) (inv_seven_mem_valuation_subring : LieComparisonWitness) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (hf : analytic_continuation_hypothesis_1) (evr_100 : vector_submodule_of_matrix)
    (law : padic_complex_absolute_value_hypothesis) : admissible_weight := BlockMatrixModel.combine_algebra_blocks ⟨exists_square_decomposition_of_quartic, a2, inv_seven_mem_valuation_subring, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, hf, evr_100, law⟩

end is_admissible_matrix.B
