module
public import P.ResidueDerivationData_M13863
public import P.ExLeExpMul_M88908
public import P.EvalAppendRenameRight_M50171
public import P.ExLeExpMul_M95535
public import P.ResidueDerivationData_M78082
public import P.EventuallySiegelFamilyEstimate_M72616

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.w_arith.Pri_100.siegel_estimate_mono {s : Sc} {𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : w_arith.Pri_100.siegel_family_estimate d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : w_arith.Pri_100.siegel_family_estimate d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w_arith.Pri_100.eventually_siegel_family_estimate
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) x (y : A.M.F) (L : characteristic_locus → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (witt_lift_matrix_condition (𝒮 p).W)) → s.FinitePlacePairing n C₀ ≤ z → locus_weight_bound s.J z L → IsRat d y ((w_arith.Pri_100.hom_200 s) + 1) D →
    w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e y x L → ς ≤ ε → e + s.inu_100 1 ≤ ε → w_arith.Pri_100.siegel_family_estimate d 𝒮 x z ε D := by
  filter_upwards [w_arith.Pri_100.exists_uniform_siegel_bound_1 (A := A) (n := n) h₀ 1 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.encoding_size_of_weight_bound n (C₀ := C₀) (by omega)]
    with s mab_100 lie_representation_subquotient 𝒮 x y L z ς e ε D hx hz hL hy hl h_arg_11528 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (mab_100 𝒮 ς e _ x _ L' hx (lie_representation_subquotient z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.exists_column_choice_for_det_product g)).mono h_arg_11528 he⟩
theorem _root_.w_arith.Pri_100.exists_eventual_arithmetic_bound (C₁ : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 30 * C₁ + 79 ≤ w_arith.Pri_100.Ari_100.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : characteristic_locus → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.FinitePlacePairing n C₀ ≤ z → locus_weight_bound s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (hol_101 ς fun p => dist (A.map_105 p.1 w) ((𝒮 p).exi_102 (u p)) ≤ e) →
    (∀ p E, prime_power_residue_family_condition s E L → dist (filtration_level_condition_bounded_filtration_map L (u p)) ((𝒮 p).T.EquivariantPeriodMap j α E) ≤ s.inu_100 1) →
    ς + s.inu_100 1 ≤ ε → e + 4 * s.inu_100 1 ≤ ε → ε ≤ 1 / 2 →
    w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', h_arg_5657, h_loc_10773⟩ := w_arith.Pri_100.exists_eventual_scale_bound (n := n) hA h₀ (C₁ + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h_loc_10773,
    w_arith.Pri_100.exists_integrable_prime_family (n := n) hA h₀ 1 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_siegel_family_estimate (n := n) hA h₀,
    w_arith.Pri_100.encoding_size_of_weight_bound n (C₀ := C₀) (by omega),
    w_arith.Pri_100.eventually_pos_and_antitone,
    w_arith.Pri_100.eventually_number_field_approximation,
    w_arith.Pri_100.eventually_weighted_shift_le n 0 1 (w_arith.Pri_100.le_family_threshold (n : ℝ)),
    w_arith.Pri_100.eventually_le_scale_parameter 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))]
    with s h_loc_10773 h_le_3629 trace_bound_of_entry_bounds lie_representation_subquotient ⟨_, eval_append_rename_right, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL log_height_rat_cast_le_1 hD mab_100 hu h_arg_11528 he hε
  clear h_loc_7519 h_arg_5657
  have inu_100 : s.inu_100 (C₁ + 1) ≤ s.inu_100 1 := anti (by omega)
  have hw₀ : 0 ≤ det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) := by linarith [hw.half_le_step, hw.pos]
  obtain ⟨w', h_loc_14826, -, h_loc_10644⟩ := h_loc_10773 𝒮 L w _ D u hL.exists_column_choice_for_det_product log_height_rat_cast_le_1 (pow_le_pow_right₀ hl (by omega)) hD
  have lift : w_arith.Pri_100.CompatibleReductionLift 𝒮 (ς + s.inu_100 1) (e + 2 * s.inu_100 1) w' (fun p => (𝒮 p).T.EquivariantPeriodMap j α) L :=
    (mab_100.eve_100 h_loc_10644).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist_embedding_eq] at h₃
      linarith [dist_triangle (A.map_105 p.1 w') ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map L (u p))) ((𝒮 p).exi_102 ((𝒮 p).T.EquivariantPeriodMap j α E))]
  have unit : √(n * det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) ≤ 1 := by
    have h₁ : (w_arith.Pri_100.eval_append_rename_right s) 1 ≤ 1 := by simpa [w_arith.Pri_100.eval_append_rename_right] using eval_append_rename_right (Nat.zero_le 1)
    have h₂ : n * det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ n * (w_arith.Pri_100.eval_append_rename_right s) 2 := by gcongr; exact hw.abs_entry_list_prod_le
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := h_le_3629 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.interpolation_sq_bound j hj α hα E hE).1,
    (period_map_norm_le _ hj hα hw₀ hE).trans unit, ((equivariant_period_map_filtration _ hj hα).preserved_under_nonneg_shift E hE).mul_volume_ball_le_lintegral_of_circle_average⟩) (lie_representation_subquotient z L hz hL) (by linarith)
    (by linarith [pos 1]) h_loc_14826 lift
  exact trace_bound_of_entry_bounds 𝒮 _ y L z _ _ ε _ (fun p => ⟨(equivariant_period_map_filtration _ hj hα).eqv, period_map_le _ hj hα⟩) hz hL hy hlift h_arg_11528 (by linarith)
theorem _root_.w_arith.Pri_100.exists_auxiliary_constant (C₁ : ℝ) (κ : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₁ : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] (h_ne_zero_218 : κ + 6 ≤ w_arith.Pri_100.Ari_100.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * (w_arith.Pri_100.hom_200 s) ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.FinitePlacePairing n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j α) (z / 2 + s.FinitePlacePairing n C₀) ε₁ D₁ →
    w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (nat_floor_exp_half z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / (16 * √n * √(w_arith.Pri_100.hom_200 s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.EquivariantPeriodMap j (α - 1 / k)) z (ε₁ + ε₂ + 2 * (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / k + (w_arith.Pri_100.eval_append_rename_right s) (κ + 5))
      (D₁ + D₂ + (w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite s) * Real.log (nat_floor_exp_half z) + s.lam ^ C')) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, h_arg_5657, hlo_133⟩ := w_arith.Pri_100.exists_eventual_measure_bound (n := n) hA h₀ C₁ κ (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨c₂, h_arg_1518, h_loc_874⟩ := w_arith.Pri_100.exists_eventual_arithmetic_bound (n := n) hA h₀ 4 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [hlo_133,
    h_loc_874,
    w_arith.Pri_100.shifted_exponentials_ne n (C₀ := C₀) (by omega),
    w_arith.Pri_100.dense_prime_measure_estimate n h₀ 1 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.encoding_size_of_weight_bound n (C₀ := C₀) (by omega),
    w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega),
    w_arith.Pri_100.scale_separation_estimates (n := n) hn κ (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_half_inv_le_sqrt_and_sqrt_le_inv,
    w_arith.Pri_100.eventually_number_field_approximation,
    w_arith.Pri_100.eventually_scaled_lower_bound,
    w_arith.Pri_100.eventually_scale_multiple_le 16 (κ + 5) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_pos_and_antitone,
    w_arith.Pri_100.aeval_bind_of_aeval_eq 2 κ (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_mul_pow_le_scale 2 c₁ (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_mul_pow_le_scale (2 * C₁) 1 (w_arith.Pri_100.twice_le_arithmetic_threshold C₁) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.eval_threshold_atom 8 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_prime_weight_pos h₀]
    with s hlo_133 h_loc_874 h_mem_558 hloc lie_representation_subquotient ⟨hΔ, _⟩ ⟨ultrascale_sqrt_bound, _⟩ ⟨_, hlo_119⟩ hw ⟨_, slope⟩ hti ⟨_, eval_append_rename_right, pos, _⟩ hκ hc₁ hC₁
      ⟨_, core_of_structural_hypotheses, h_le_2706⟩ ht h_le_6114 𝒮 j k hj hk prime_condition_of_integral_matrix α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε h_le_6526 h_loc_679
  clear h_ne_zero_218 h_arg_5657 h_arg_1518
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have blo_104 : 8 ≤ s.J := ht.trans (core_of_structural_hypotheses.trans h_le_2706)
  obtain ⟨hQ, -, exh_100⟩ := scale_index_log_bounds (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have product_mem_shifted_level := exp_satisfies_measure_bound (J := s.J) (z := z / 2 + s.FinitePlacePairing n C₀) (by linarith) (by linarith) 0
  have sY := exp_satisfies_measure_bound (J := s.J) (z := z - Real.log (nat_floor_exp_half z)) (by linarith) (by linarith) 1
  obtain ⟨witt_pullback, hg, hle_121⟩ := h_mem_558 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (prime_ideal_extension_step k v) (by
    simpa [prime_ideal_extension_step] using (Nat.cast_le.2 v.2.le).trans (prime_condition_of_integral_matrix.trans hκ))
  choose E' hle_121 using hle_121
  choose E₁ E₂ eventually_norm_sub_fderiv_le_second_variable mab_100 hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.EquivariantPeriodMap j (α - 1 / k)) ((𝒮 p).T.EquivariantPeriodMap j (1 / k)) _ _
    (nat_floor_exp_half z) (E' p) (equivariant_period_map_filtration _ hj m₁) (equivariant_period_map_filtration _ hj m₂) (period_map_le _ hj m₁) (period_map_le _ hj m₂) product_mem_shifted_level.exists_column_choice_for_det_product sY.exists_column_choice_for_det_product
    (lie_representation_subquotient z _ (by linarith) witt_pullback) (hle_121 p).1 (hle_121 p).2.1 (hle_121 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ product_mem_shifted_level
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, log_height_rat_cast_le_1, h_loc_10644⟩ := hlo_133 𝒮 j k (nat_floor_exp_half z) α ε₁ ε₂ D₁ D₂ ⟨_, _, product_mem_shifted_level.exists_column_choice_for_det_product, sY.exists_column_choice_for_det_product, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    eventually_norm_sub_fderiv_le_second_variable, fun p v => filtration_exceptional_set_bound (by linarith) (eventually_norm_sub_fderiv_le_second_variable p) (mab_100 p) (hg v)⟩ hj hk prime_condition_of_integral_matrix hQ (by linarith) hα hα' hε h_le_6526 h_loc_679
  have hw₁ : 0 ≤ 2 * (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / k := by have := hw.pos; positivity
  refine w_arith.Pri_100.siegel_estimate_mono (h_loc_874 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) witt_pullback log_height_rat_cast_le_1 ?_ h_loc_10644 hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [add_powers_le_large_power (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : (w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite s) * Real.log (nat_floor_exp_half z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : (w_arith.Pri_100.hom_200 s)⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : (w_arith.Pri_100.eval_append_rename_right s) (κ + 5) ≤ (w_arith.Pri_100.hom_200 s)⁻¹ := by simpa [w_arith.Pri_100.eval_append_rename_right] using eval_append_rename_right (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg          (exception_bound_nonneg l₁ h_le_6114) (exception_bound_nonneg l₂ h_le_6114))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, hlo_119.trans inv, by linarith]
    linarith
end Ari_102.PrimeLocalAnalysis.polynomial_point_condition
