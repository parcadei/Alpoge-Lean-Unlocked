import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.CoreCriterion_M03897
import P.AdBracketEigenvalueAdd_M17587

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit weighted_monomial_index is_profile_comparison)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {ι : Type} [Finite ι] [DecidableEq ι]

private theorem quarter_le_sum_weights {n : ℕ} {dep : ι → ℕ} (h_linIndep_45 : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (β : FilteredNilpotentGenerators dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ sum_100 (NormalizedWeightCoordinates dep) n κ x y := by
      unfold sum_100
      split_ifs <;> positivity
    positivity
  have hj : G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β < n := G.generator_depth_lt h_linIndep_45 β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x y * G.wt dep s t y := by
    intro b u hu valuation_polynomial_data
    set x₀ : NormalizedWeightCoordinates dep × Fin n := ((β, b), ⟨G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, valuation_polynomial_data]
    have hg : sum_100 (NormalizedWeightCoordinates dep) n κ x₀ x₀ = ((G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β : ℕ) + 1) * κ := by
      simp [sum_100, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            sum_100 (NormalizedWeightCoordinates dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

private theorem step_valuation_difference_bound {L : Type*} [CompleteValuedLattice L] (w : Mri_100 L) (x x' : ℝ) :
    Con_101.is_term_conditional_prod (w.step x) (w.step x') ≤ |Con_101.val (w.step x) - Con_101.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [Con_101.controlled_product_with_indicator_comm, Con_101.relative_value_eq_sub_of_le (w.anti h)]
    exact le_abs_self _
  · rw [Con_101.relative_value_eq_sub_of_le (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem modular_finset_property : finite_model_condition := by
  intro h_arg_7757 _ _ h_arg_12429 A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_loc_17465, h_loc_19944, h_le_7064, -⟩ := w_arith.E.ArithmeticHypotheses.core_criterion_3
  obtain ⟨h_arg_7523, h_loc_4793⟩ := hy
  obtain ⟨h_loc_999, exists_weighted_homogeneous_monic_relation⟩ := (h_arg_12429 K hK).step c y l h_arg_7523
  have homogeneous_pred := hK.eventually_lambda_pos
  refine ⟨h_loc_999, ?_, ?_⟩
  · have h_loc_18083 : (100 : ℝ) ≤ K.D₀ := by
      have := hK.mul_pow_le_of_mul_le (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.scale_power_mul_succ_le.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (h_arg_7757 K.S).mono h_loc_4793 (by push_cast; nlinarith [hK.first_scale_nonneg]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have hle_121 : modular_observable_condition ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E hle_121
  have hU : siegel_uniformization_1 (fun ω α => E α ω) := hE.1
  have blo_104 := (K.S.cont P hP).exists_nonsingular_derivative_matrix
  set w := K.S.field_range_le_of_ratios_generate (normalized_weight_polynomial K dep z) (G.wt dep s t) P E with h_arg_5646
  have eval2_smul_of_is_homogeneous : K.S.field_range_le_of_ratios_generate (normalized_weight_polynomial K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    blo_104.smul E _ _ _ hU hF
  have h_le_1119 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_arg_1939
  have hd : dist (A.map_105 P y') w ≤ K.eval_append_rename_right 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ h_le_1119.ne' w).symm
    rw [h_arg_1939, MaskedCoefficientBounds.map_to_residue_field_smul_2, hw', ← eval2_smul_of_is_homogeneous, MetricCone.dist_smul_smul]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.map_105 P y) (K.S.field_range_le_of_ratios_generate (normalized_weight_polynomial K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.eval_append_rename_right 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.eval_append_rename_right 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 (isi_100 w ^ 2).toNNReal :=
    blo_104.normal E _ _ hU hF
  set v : ℝ≥0 := (isi_100 w ^ 2).toNNReal with h_arg_12360
  have wed_100 : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have h_loc_3952 : isi_100 w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * sum_100 (NormalizedWeightCoordinates dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← MetricCone.pairing_self_eq_norm_sq]
      exact blo_104.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := quarter_le_sum_weights (fun l => (hS.depth_bounds_1 l).2) K.S.κ K.S.parameter_nonneg_4 s t β hβ
    rw [h_arg_12360, Real.coe_toNNReal _ (sq_nonneg _), h_loc_3952]
    obtain ⟨shifted_commutator_sandwich_eq_zero, -⟩ := hK.exists_integral_lift_of_integer
    linarith
  have height_cons_one_le_sum : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) wed_100
  have h_lt_791 : 0 < v := by exact_mod_cast height_cons_one_le_sum
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul height_cons_one_le_sum.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have h_le_1978 : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul height_cons_one_le_sum.le]
    exact hsq
  have exists_square_parameter_configuration : y'.step ((l : ℝ) / N) = y.step l := by
    rw [h_arg_1939, Mri_100.smul_step_bounds (inv_ne_zero h_le_1119.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.scale_function_pos 35
  have hR := h_le_7064 _ (A.map_105 P y') w v (K.eval_append_rename_right 52) (K.eval_append_rename_right 35) ((l : ℝ) / N) h_lt_791 hr hnorm hd
  rw [MaskedCoefficientBounds.map_to_residue_field_step, exists_square_parameter_configuration] at hR
  have hshift : Con_101.is_term_conditional_prod (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (step_valuation_difference_bound w _ _).trans ?_
    rw [h_loc_19944 _ w v h_lt_791 hnorm, h_loc_19944 _ w v h_lt_791 hnorm]
    refine (h_loc_17465 _ _ _ (Real.sqrt_pos.2 height_cons_one_le_sum)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) homogeneous_pred]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl homogeneous_pred.le]
  have h_loc_12721 : K.eval_append_rename_right 52 / K.eval_append_rename_right 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.prime_pow_pos 17).ne',
      ← hK.scale_pow_mul_shift (a := 17) (i := 35) (j := 52) rfl]
    ring
  have h_le_7863 : 2 * (K.eval_append_rename_right 52 / K.eval_append_rename_right 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [h_loc_12721, div_pow, one_pow, ← pow_mul]
    ring
  have h_loc_1568 : 2 * K.eval_append_rename_right 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h_le_1978) (hK.prime_pow_pos 35)]
    have h1 := hK.scale_pow_mul_shift (a := 35) (i := 0) (j := 35) rfl
    rw [BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1] at h1
    linarith
  have h_loc_18716 : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.prime_pow_pos 32
    have h_loc_4531 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have h_loc_18621 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have h_le_3344 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.hundred_le_scale_1 hK.hundred_le_scale_1 (by norm_num) hK.re_quadratic_form_pos.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have h_loc_21546 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul h_le_3344 hK.hundred_le_scale_1 (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [h_loc_4531, h_loc_18621, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_le_3344
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_loc_21546
    linarith
  change Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (y.step l)) (w.step b)
      ≤ Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (y.step l)) (w.step ((l : ℝ) / N)) +
          Con_101.is_term_conditional_prod (w.step ((l : ℝ) / N)) (w.step b) :=
        Con_101.symm_rel_triangle _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
