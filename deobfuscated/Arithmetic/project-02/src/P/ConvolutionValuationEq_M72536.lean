import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem convolution_valuation_eq {L : Type*} [CompleteValuedLattice L] (u w : Mri_100 L) : u.exists_maximal_ideal_of_valuation ⊞₂ w.exists_maximal_ideal_of_valuation = (u ⊞₂ w).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left,
    MetricCone.binary_sum_comm, Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

private theorem square_root_error_bound_1 {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]

theorem nonnegative_log_estimate : core_growth_condition := by
  intro finite_family_eq finset_card_eq measure_independence_eq finite_type_eq real_identity A n ι _ _ K dep τ hK hS R q m hg ω hω nonvanishing_on_closed_ball_of_frequently x hx
  have hR := finite_family_eq K dep τ hK hS
  have hG := finset_card_eq K dep τ hK hS
  have L := measure_independence_eq K hK R.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))
  have pro_100 : K.S.Inv_100 R.F ((10 : ℕ) * K.π) :=
    ((finite_type_eq K hK).2 R.F (hom_100 K dep τ ∘ exists_valuation_adapted_coordinates K dep τ) R.adapted_coordinate_data hR.card.2.2).1
      (fun α => (hR.size (exists_valuation_adapted_coordinates K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.LieRepresentationData R.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (exists_rational_intertwiner_of_weight_vanishing K dep τ ω) (R.Θ ω) (K.eval_append_rename_right 60) 100 1 := R.lie_representation_data ω
  have h_loc_6434 := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have h_le_1145 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.mul_pow_le_geometric_moment (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.one_le_q_pow 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.hundred_le_Q]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have h_le_6935 : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.mul_pow_le_geometric_moment (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.hundred_le_Q (Nat.le_self_pow (by norm_num) _))
  have h_loc_2594 := real_identity K hK R.F _ _ _ _ _ _ _ 100 10 _ _ pro_100 hΘ h_loc_6434 (by norm_num) (by norm_num) h_le_1145
  have has_deriv_at_linear_exp_action := real_identity K hK R.F _ _ _ _ _ _ _ 10 10 _ _ pro_100 hx hx (by norm_num) (by norm_num) h_le_6935
  have h_le_1881 := real_identity K hK R.F _ _ _ _ _ _ _ 100 100 _ _ pro_100 hΘ hΘ (by norm_num) (by norm_num) q0
  have h_loc_17721 : ∀ β : FilteredNilpotentGenerators dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have exists_simultaneous_valuation_decomposition := (hG.bounded_weight_comparison_1 1 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) h_loc_17721).1
  simp only [Nat.cast_one, one_smul, one_mul] at exists_simultaneous_valuation_decomposition
  have h_loc_8225 := hG.restricted_weight_condition ω hω
  have h_loc_11907 := hG.derivation_estimate_le ω
  have hQ := hK.hundred_le_scale_1
  have homogeneous_pred := hK.eventually_one_le_scale_1
  have blo_104 := hK.scale_j_pos
  have h_lt_325 := hK.length_pos_1
  have h_loc_11995 := (hK.weighted_valuation_bound (Nat.zero_le 60)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
  have h_loc_21515 := (hK.weighted_valuation_bound (Nat.zero_le 50)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
  have h_loc_2211 := (hK.weighted_valuation_bound (Nat.zero_le 37)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
  have h_le_6593 : 0 ≤ K.lam := hK.eventually_lambda_pos.le
  have h_le_4028 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.mul_pow_le_of_mul_le (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this h_le_6593
  have h_le_918 : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.mul_pow_le_of_mul_le (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this h_le_6593
  have differential_coefficient_eval : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ h_le_6593
  have lie_adjoint_matrix : ((K.Q ^ 13 : ℕ) : ℝ) * K.eval_append_rename_right 50 = K.eval_append_rename_right 37 := by
    rw [Nat.cast_pow]; exact hK.scale_pow_mul_shift rfl
  have hnx : isi_100 x.exists_maximal_ideal_of_valuation ≤ K.Q * K.lam := by
    have := (abs_le.1 has_deriv_at_linear_exp_action.2.2.1).2
    linarith
  have hnt : isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 h_le_1881.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 h_loc_2594.1).2
    linarith
  have hdc : dist (R.Θ ω).exists_maximal_ideal_of_valuation (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).exists_maximal_ideal_of_valuation ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (Mri_100.dist_normalize_le_of_zero (show Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 from A.paired_integrals_eq_diagonal) _ _).trans hD
  have h_le_3333 : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).exists_maximal_ideal_of_valuation = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation := Mri_100.filtration_value_smul _ _
  rw [h_le_3333] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have exh_100 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have h_loc_15828 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.bounded_complexity_polynomial_locus.1))
  have h_loc_4062 := hg.lo
  have h_loc_10895 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.eval_append_rename_right 11 * K.J := by
    simp only [BlockMatrixModel.L, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]; field_simp
  have h_loc_4494 : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.pow_mul_length_eq_scale
  have h_le_1568 : K.eval_append_rename_right 11 ≤ K.eval_append_rename_right 10 := hK.weighted_valuation_bound (by norm_num)
  have h_loc_2913 := hK.scale_function_pos 10
  have h_loc_145 := hK.scale_function_pos 11
  have exi_200 : isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ≤ (K.Q : ℝ) ^ 13 * isi_100 x.exists_maximal_ideal_of_valuation + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ≤ dist (R.Θ ω).exists_maximal_ideal_of_valuation (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation) +
        isi_100 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation) := dist_triangle _ _ _
    rw [MetricCone.gauss_valuation_smul, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.theta_subobject q m ω) (R.field_range_le_of_ratios_generate q m) ≤ m * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation := by
      unfold finite_matrix_family_condition.theta_subobject finite_matrix_family_condition.field_range_le_of_ratios_generate
      rw [MetricCone.smul_metric_cone_box]
      refine ((A.exi_101 q).filtration_projection_properties _ _).1.trans_eq ?_
      rw [← convolution_valuation_eq, dist_comm, MetricCone.dist_add_right_1, Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd exh_100.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ≤ K.L * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation :=
      mul_le_mul_of_nonneg_right h_loc_15828 (matrix_norm_nonneg _)
    have h₃ := mul_le_mul_of_nonneg_left exi_200 h_lt_325.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * isi_100 x.exists_maximal_ideal_of_valuation + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * isi_100 x.exists_maximal_ideal_of_valuation + 8 / 10 * (K.eval_append_rename_right 11 * K.J) := by
      rw [← h_loc_10895, ← h_loc_4494]; ring
    have h₅ : K.eval_append_rename_right 11 * K.J ≤ K.eval_append_rename_right 10 * K.J := mul_le_mul_of_nonneg_right h_le_1568 blo_104.le
    have h₆ : 0 ≤ K.eval_append_rename_right 11 * K.J := by positivity
    linarith
  ·
    unfold finite_matrix_family_condition.theta_subobject finite_matrix_family_condition.field_range_le_of_ratios_generate
    rw [MetricCone.smul_metric_cone_box]
    have g1 := K.S.exists_bihomogeneous_coordinates.twist.difference_eq_sum_self_pairings q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [Mri_100.filtration_value_smul, MetricCone.matrix_family_bilinear_form_smul_right, NNReal.coe_natCast] at g1
    have my : K.sequence_level_condition 1 R.y₀ := R.left_representation.1
    have mΘ : K.sequence_level_condition 1 (R.Θ ω) := (R.lie_representation_data ω).1
    have g2 := K.S.exists_bihomogeneous_coordinates.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.hundred_le_Q]) _)
    rw [NNReal.coe_natCast] at g2
    have h_loc_3634 : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.homogeneous_gradient_estimate q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      nonvanishing_on_closed_ball_of_frequently.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.prime_place_weight q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [h_loc_3634] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := square_root_error_bound_1 hK.re_quadratic_form_pos hm1 (matrix_norm_nonneg _) hcd
    have pow_mul_unit_identity : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [BlockMatrixModel.L]; field_simp
    have finite_intersection_property : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.eval_append_rename_right 11 * K.J) := by
      simp only [BlockMatrixModel.L, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]; field_simp
    have h_loc_4005 : K.J / (K.Q : ℝ) ^ 43 ≤ K.eval_append_rename_right 11 * K.J := by
      have h₁ : K.eval_append_rename_right 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right homogeneous_pred (by positivity)
      have h₃ : K.eval_append_rename_right 43 * K.J ≤ K.eval_append_rename_right 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.weighted_valuation_bound (by norm_num)) blo_104.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12 := by
      have := matrix_norm_nonneg (R.Θ ω).exists_maximal_ideal_of_valuation
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.eval_append_rename_right 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right h_loc_15828 hS1
      have h₂ : isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ h_lt_325.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have h_loc_21909 := matrix_norm_nonneg v.exists_maximal_ideal_of_valuation
    set cd := A.B.prime_place_weight q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with h_arg_12545
    have h_loc_18440 : Real.log (q : ℕ) * (isi_100 v.exists_maximal_ideal_of_valuation * √(2 * cd)) ≤
        isi_100 v.exists_maximal_ideal_of_valuation * (28 / 10 * (K.eval_append_rename_right 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg exh_100.le h_loc_21909)
      have h₂ := mul_le_mul_of_nonneg_left hS2 h_loc_21909
      calc Real.log (q : ℕ) * (isi_100 v.exists_maximal_ideal_of_valuation * √(2 * cd))
          = Real.log (q : ℕ) * isi_100 v.exists_maximal_ideal_of_valuation * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * isi_100 v.exists_maximal_ideal_of_valuation *
            (m * (2 / (K.Q : ℝ) ^ 30 + isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12)) := h₁
        _ = isi_100 v.exists_maximal_ideal_of_valuation * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := MetricCone.pairing_sub_le_dist_mul_norm v.exists_maximal_ideal_of_valuation (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).exists_maximal_ideal_of_valuation (R.Θ ω).exists_maximal_ideal_of_valuation
    rw [h_le_3333, MetricCone.matrix_family_bilinear_form_smul_right, cN] at hip
    have h_loc_2609 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation) (R.Θ ω).exists_maximal_ideal_of_valuation ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (isi_100 v.exists_maximal_ideal_of_valuation * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation) (R.Θ ω).exists_maximal_ideal_of_valuation) ≤
        isi_100 v.exists_maximal_ideal_of_valuation * (8 / 10 * (K.eval_append_rename_right 11 * K.J)) := by
      have h₁ := mul_le_mul h_loc_15828 (mul_le_mul_of_nonneg_left h_loc_2609 h_loc_21909) (mul_nonneg h_loc_21909 dist_nonneg)
        h_lt_325.le
      calc _ ≤ K.L * (isi_100 v.exists_maximal_ideal_of_valuation * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = isi_100 v.exists_maximal_ideal_of_valuation * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [h_loc_10895]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← h_loc_4494]; exact mul_le_mul_of_nonneg_right h_loc_15828 (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right h_loc_4062 (pow_pos hK.re_quadratic_form_pos 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [BlockMatrixModel.L]; field_simp
      linarith
    have h_lt_1230 : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos blo_104 (pow_pos hK.re_quadratic_form_pos 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h_loc_19887 := MetricCone.abs_bilinear_form_le_1 v.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation
    have imaginary_unit_cube : -(isi_100 v.exists_maximal_ideal_of_valuation * (K.eval_append_rename_right 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * matrix_family_bilinear_form v.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * matrix_family_bilinear_form v.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation| ≤
          K.J / (K.Q : ℝ) ^ 47 * (isi_100 v.exists_maximal_ideal_of_valuation * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (h_loc_19887.trans (mul_le_mul_of_nonneg_left hnx h_loc_21909)) (abs_nonneg _)
          h_lt_1230.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (isi_100 v.exists_maximal_ideal_of_valuation * (K.Q * K.lam)) =
          isi_100 v.exists_maximal_ideal_of_valuation * (K.eval_append_rename_right 46 * K.J) := by
        rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * matrix_family_bilinear_form v.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation)
      linarith
    have hE : K.eval_append_rename_right 46 * K.J + 36 / 10 * (K.eval_append_rename_right 11 * K.J) ≤ K.eval_append_rename_right 10 * K.J := by
      have h₁ : K.eval_append_rename_right 46 * K.J ≤ K.eval_append_rename_right 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.weighted_valuation_bound (by norm_num)) blo_104.le
      have h₂ : 100 * K.eval_append_rename_right 11 * K.J ≤ K.eval_append_rename_right 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.hundred_mul_later_le_earlier (by norm_num)) blo_104.le
      have h₃ : 0 ≤ K.eval_append_rename_right 11 * K.J := by positivity
      linarith
    have hle_121 := mul_le_mul_of_nonneg_left hE h_loc_21909
    have backward_orbit_level_compatibility := mul_le_mul_of_nonneg_left g1 exh_100.le
    have h_loc_9696 := mul_le_mul_of_nonneg_left hip hu0
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
