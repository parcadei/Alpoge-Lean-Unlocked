import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.CoreCriterion_M03897
import P.AdBracketEigenvalueAdd_M17587

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

private theorem controlled_product_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊔ a') (b ⊔ b') ≤ Con_101.is_term_conditional_prod a b + Con_101.is_term_conditional_prod a' b' := by
  have right := Con_101.join_contraction a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [Con_101.symm_rel_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), Con_101.join_contraction a b a']

private theorem lattice_inf_bound {L : Type*} [Lattice L] [Con_101 L] (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊓ a') (b ⊓ b') ≤ Con_101.is_term_conditional_prod a b + Con_101.is_term_conditional_prod a' b' := by
  have right := Con_101.controlled_product_inf_le_1 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [Con_101.symm_rel_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), Con_101.controlled_product_inf_le_1 a b a']

private theorem scaled_error_le_mu {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have h_loc_15872 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.base_constant_pos
  have hq := hK.prime_pow_pos 60
  have h_loc_102 := hK.mul_pow_le_of_mul_le (i := 9) (j := 20) (by norm_num)
  have h_loc_20732 := (hK.prime_pow_pos 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.scaled_parameter_le_eta_mul_mu
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.first_scale_nonneg
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have spe_100 : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have finite_prime_condition_of_max_valuation_diff : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right spe_100 hq.le).trans e2

theorem core_extension_holds : core_extension_2 := by
  intro arithmetic_bound_condition_2 A n ι _ _ K dep τ a hK _ T T' U U' ϱ h_loc_11591 c c' hT
  have field_condition_of_adjoint_spectrum := arithmetic_bound_condition_2 K.S
  obtain ⟨h_loc_22979, polynomial_bound_transform, affine_combination_mem_target⟩ := hT
  have hD := hK.base_constant_pos
  have hμ := hK.first_scale_nonneg
  refine ⟨fun h_loc_1054 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨h_loc_22979, polynomial_bound_transform.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      field_condition_of_adjoint_spectrum.mono affine_combination_mem_target (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans h_loc_1054⟩
  obtain ⟨h_arg_5538, h_arg_12564, h_arg_1416⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, h_arg_3104⟩ := K.S.exists_bihomogeneous_coordinates.box.sup T T' h_loc_22979 h_arg_5538
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.prime_pow_pos 60
    positivity
  have hX : 4 - A.finrank_adjoin_le_card_of_galois_labels T - A.finrank_adjoin_le_card_of_galois_labels T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have h_loc_18314 := scaled_error_le_mu hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.finrank_adjoin_le_card_of_galois_labels T - A.finrank_adjoin_le_card_of_galois_labels T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have h_loc_19500 := field_condition_of_adjoint_spectrum.and (field_condition_of_adjoint_spectrum.and affine_combination_mem_target h_arg_1416) (field_condition_of_adjoint_spectrum.small_outside_exception bsup hsum hε)
  have h_loc_14107 := field_condition_of_adjoint_spectrum.and (field_condition_of_adjoint_spectrum.and affine_combination_mem_target h_arg_1416) (field_condition_of_adjoint_spectrum.small_outside_exception h_arg_3104 hsum hε)
  refine ⟨⟨MaskedCoefficientBounds.generated_sublattice_sup h_loc_22979 h_arg_5538, ?_, field_condition_of_adjoint_spectrum.mono h_loc_19500 count fun P _ hP E hE => ?_⟩,
    ⟨MaskedCoefficientBounds.generated_sublattice_inf h_loc_22979 h_arg_5538, ?_, field_condition_of_adjoint_spectrum.mono h_loc_14107 count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [controlled_product_bound (A.dist_le_of_rare_residue_error P T) (A.dist_le_of_rare_residue_error P T') (U P E) (U' P E),
      Con_101.symm_rel_triangle (A.dist_le_of_rare_residue_error P (T ⊔ T')) (A.dist_le_of_rare_residue_error P T ⊔ A.dist_le_of_rare_residue_error P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [lattice_inf_bound (A.dist_le_of_rare_residue_error P T) (A.dist_le_of_rare_residue_error P T') (U P E) (U' P E),
      Con_101.symm_rel_triangle (A.dist_le_of_rare_residue_error P (T ⊓ T')) (A.dist_le_of_rare_residue_error P T ⊓ A.dist_le_of_rare_residue_error P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply is_profile_comparison)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem polynomial_criterion_permute (hR : finite_prime_condition_6) (hF : block_frame_and_weight_action_laws) {a : PrimeTestData K dep τ} (hK : K.ScaleSeparationBounds_1)
    (V : a.WeightedRepresentativeFamily) {g : configuration_permutation_subgroup} {z : ι → K.C → ℤ} {s t : FilteredNilpotentGenerators dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : uniform_polynomial_criterion (permute_configuration g a.F) (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep z) a.F) K.π) :
    K.LieRepresentationData a.F (normalized_weight_polynomial K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.eval_append_rename_right 52)
      90 1 := by
  obtain ⟨h₀, -, -, positive_matrix_family_data, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at positive_matrix_family_data
  have h_loc_8203 : uniform_polynomial_criterion (permute_configuration g a.F) (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))).carry a.F (weight_coordinate_operator K dep z) (normalized_weight_polynomial K dep z) g
    (G.wt dep s t) (V.x s t) (K.eval_append_rename_right 60) 99 1 1 a.finite_index_condition_3.1 h_loc_8203 positive_matrix_family_data (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (normalized_weight_polynomial K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.weighted_valuation_bound (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem normalized_lie_representation (hS : arithmetic_matrix_condition_7) {a : PrimeTestData K dep τ} (hK : K.ScaleSeparationBounds_1)
    (h_loc_24376 : ValuativeRankOneBounds K dep τ) (V : a.WeightedRepresentativeFamily) {g : configuration_permutation_subgroup} {z : ι → K.C → ℤ} {s t : FilteredNilpotentGenerators dep → ℝ≥0} (l : ℤ)
    (hw : is_profile_comparison s t)
    (h : K.LieRepresentationData a.F (normalized_weight_polynomial K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.eval_append_rename_right 52) 90 1) :
    a.weighted_residue_bound (A.exists_bounded_metric_extension g ((V.x s t).step l)) (specializes_of_normalized_monomials K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK h_loc_24376 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem core_compatibility_holds : disjoint_blocks_core_compatibility := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK h_loc_24376 V
  have exists_full_root_presentation : ∀ (g : configuration_permutation_subgroup) z s t (l : ℤ), is_profile_comparison s t →
      uniform_polynomial_criterion (permute_configuration g a.F) (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep z) a.F) K.π →
      a.weighted_residue_bound (A.exists_bounded_metric_extension g ((V.x s t).step l)) (specializes_of_normalized_monomials K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.weighted_residue_bound (A.exists_bounded_metric_extension g ((V.x s t).step l)) (specializes_of_normalized_monomials K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := polynomial_criterion_permute hR hF hK V hw.1 hoff
    refine ⟨normalized_lie_representation hS hK h_loc_24376 V l hw hrp, fun hle => normalized_lie_representation hS hK h_loc_24376 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.AffineRelationSystem x → embedding_exponent_bound K a.q a.InvolutionPreservingRepresentation 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨exists_full_root_presentation, fun x hx => ⟨(exists_full_root_presentation (a.mv x.y) x.y x.s x.t _ hx.2 (a.polynomial_comparison_5 x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := polynomial_criterion_permute hR hF hK V hx.2.1 (a.polynomial_comparison_5 x.y (hadm x hx))
  have h_mem_156 := V.exists_group_factorization x.s x.t x.β
  have hb : |((V.norm_kronecker_eq_mul x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.eval_append_rename_right 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_mem_156.1, h_mem_156.2]
  have h₁ := hS a hK h_loc_24376 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.eval_append_rename_right 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
    field_simp [hK.eventually_lambda_pos.ne', (hK.prime_pow_pos 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.prime_pow_pos 4) (hK.base_pow_mono (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.eval_append_rename_right 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK h_loc_24376 _ (V.val x) _ (V.exists_integral_tuple_of_valuation_bound x) _ _ _ _ h₁).1 hle le_rfl

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

namespace arithmetic_matrix_bound_2

theorem residual_ideal_bound_le_one (A : MaskedCoefficientBounds) (T : A.M.Sub Unit) : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ≤ 1 := by
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  have h₁ := Mri_100.size_le_of_bounded_filtration hm (Mri_100.algebraic_independent_of_adjoin_eq_top T)
  have h₂ : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T) ^ 2 ≤ 1 := (Mri_100.sq_eq_val T).trans_le ((Mri_100.val_le_total T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (matrix_norm_nonneg _)).1 h₂)

theorem embedding_exponent_estimate {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeTestData K dep τ) {z : ι → K.C → ℤ} (hz : a.SmallRangeSequence z) :
    embedding_exponent_bound K a.q a.InvolutionPreservingRepresentation 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end arithmetic_matrix_bound_2

open arithmetic_matrix_bound_2

theorem finite_weight_estimate : core_stability := by
  intro auxiliary_condition_25 nnreal_estimate finite_family_eq_1 real_bound_identity A n ι _ _ K dep τ a hK hS V z x hz hx log_height_le_of_size_bound
  have exists_bihomogeneous_coordinates := nnreal_estimate K hK
  have exists_weighted_intertwiner := auxiliary_condition_25 K.S a.F
  obtain ⟨h_loc_15247, exists_weighted_homogeneous_monic_relation, h_loc_7696⟩ := real_bound_identity a hK hS V x hx log_height_le_of_size_bound
  have h_loc_9052 : K.AdjointInvariantProjector (((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)) :=
    (exists_bihomogeneous_coordinates.ind 1 _ 0 h_loc_15247 exists_weighted_homogeneous_monic_relation hK.one_le_power_representation (exists_bihomogeneous_coordinates.mono 0 1 0 exists_bihomogeneous_coordinates.zero zero_le_one)).1
  have h_cont_63 := exists_bihomogeneous_coordinates.mv (a.mv z)⁻¹ _ h_loc_9052.1
  have hmid := h_cont_63.2.2.2.2 h_loc_9052
  have hinv := ((finite_family_eq_1 K).2 dep z 0).2.2.1
  have h_loc_462 := ((finite_family_eq_1 K).2 dep (-z) 0).2.2.2.1.1
  have h_loc_13344 : K.S.algebraic_coordinate_polynomial_condition a.F (((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    exists_weighted_intertwiner.mono _ _ _ _ _ _ _ (h_loc_7696 1) le_rfl (by linarith [hK.analytic_component_size.1])
      (mul_le_mul_of_nonneg_right (hK.base_pow_mono (by norm_num)) hK.first_scale_nonneg)
  have h_loc_20222 := exists_weighted_intertwiner.move (weight_coordinate_operator K dep z) (weight_coordinate_operator K dep (-z)) (a.mv z) _ _ _ _ _ a.finite_index_condition_3.1
    (a.polynomial_comparison_5 z (embedding_exponent_estimate a hz)) h_loc_462 hinv h_loc_13344
  have htop := a.top _ _ hmid (by positivity) h_loc_20222
  have hvol : (A.exi_101 a.q).compact_chart_density_gluing (a.mv z • a.Λ) = 0 := (A.density_smul a.q (a.mv z) a.Λ).1.trans a.compact_chart_density_gluing
  have h₃ := K.S.exists_bihomogeneous_coordinates.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.exists_bihomogeneous_coordinates.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.relation_witness_row z (x.eval V.val) =
      -A.prime_local_weight_1 a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)) := by
    rw [← h₁]
    simp [PrimeTestData.relation_witness_row]
  have hn : isi_100 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)).exists_maximal_ideal_of_valuation ≤ 1 := by
    rw [h_cont_63.2.1, Mri_100.filtration_value_smul, gauss_valuation_smul]
    simpa using residual_ideal_bound_le_one A (x.eval V.val)
  have blo_104 := hK.scale_j_pos
  have e₁ : K.eval_append_rename_right 10 * K.J * isi_100 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)).exists_maximal_ideal_of_valuation ≤
      K.eval_append_rename_right 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.scale_function_pos 10).le blo_104.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.eval_append_rename_right 4 * K.J := by
    have := hK.prime_pow_pos 15
    have := hK.prime_pow_pos 4
    simp only [BlockMatrixModel.eval_append_rename_right, BlockMatrixModel.lam, Nat.cast_one]
    field_simp
  have e₃ : K.eval_append_rename_right 10 + K.eval_append_rename_right 4 + K.eval_append_rename_right 40 ≤ K.eval_append_rename_right 2 := by
    linarith [hK.weighted_valuation_bound (i := 3) (j := 10) (by norm_num), hK.weighted_valuation_bound (i := 3) (j := 4) (by norm_num),
      hK.weighted_valuation_bound (i := 3) (j := 40) (by norm_num), hK.hundred_mul_later_le_earlier (i := 2) (j := 3) (by norm_num),
      hK.scale_function_pos 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ blo_104.le
  rw [hΨ]
  linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
