module
public import P.GaloisCongruenceAndLocalMeasureEstimat_M17333
public import P.PointModificationImage_M63955
public import P.HypersurfaceStabilizerCondition_M77118
public import P.ResidueConcentrationOfScaleBound_M61736
public import P.DistScaledTupleExtensionLe_M75125
public import P.LocusWeightProjection_M40264
import P.SumCharacterMap_M52599

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

theorem mean_le_root_mean_square {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]


open Classical in
theorem theta_residue_measure_estimate (w : FlatUltrafilterModel) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {S t e : ℝ} {k Y N' n i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod ((P : ℕ) ^ n)} {G : Subgroup residue_coordinate_space} [Fintype G] {ε₁ δ' δ η ζ : ℝ}
    (F : ThetaResidueMeasureData_1 (w.sys P h7) n h_arg_9710 h_arg_7136 t ((k : ℝ) * t) e S k i₀ om (prime_index_window Y N') G Y N'
      (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) ε₁ δ' δ S η (δ ^ 2 / 4) ζ)
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_loc_24755 : LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S ≤ Y) (hk : k ≤ LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) (ht : 0 < t)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1) [NeZero (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S)]
    (h_loc_12612 : Y ≤ (P : ℕ)) (h_loc_19448 : (P : ℕ) ≤ Y + LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) (h_loc_11788 : 4 * LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S + k ≤ (P : ℕ))
    (h_arg_11755 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (h_arg_474 : (k : ℝ) * (k + 1) / LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S)) × G =>
        ¬ (separated_family_of_samples (G := G) w.A Y N' (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) t (1 / 2 + e.toNNReal) hY hN h_loc_24755 hk ht hθ hθ₁ x).Num_100 P).card
        : ℝ) / Fintype.card (Fin k → (Bool × Fin (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S)) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × Fin (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S)) × G,
        if (separated_family_of_samples (G := G) w.A Y N' (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) t (1 / 2 + e.toNNReal) hY hN h_loc_24755 hk ht hθ hθ₁ x).Num_100 P
        then dist ((separated_family_of_samples (G := G) w.A Y N' (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) t (1 / 2 + e.toNNReal) hY hN h_loc_24755 hk ht hθ hθ₁
            x).modulus_error_estimate P (w.A.res P) (w.homogeneous_mem_span_of_degree_gt P n ![om, om] ![h_arg_9710, h_arg_7136]))
          (w.homogeneous_mem_span_of_degree_gt P n ![function_adjusted_bound (real_weight_kernel t ((k : ℝ) * t)) e om, adjusted_scale_bound e om] ![h_arg_9710, h_arg_7136]) else 0) /
      Fintype.card (Fin k → (Bool × Fin (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S)) × G) ≤ S⁻¹ ^ 8 := by
  set H' := LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S with h_le_7456
  set D := separated_family_of_samples (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_loc_24755 hk ht hθ hθ₁ with hD
  set affine_lie_arithmetic_point_transfer : (Fin k → (Bool × Fin H') × G) → Prop := fun x => projective_tuple_condition (residue_projective_point (P : ℕ) Y H' G) (padic_residue_locus (P : ℕ) H' k) x
    with h_le_4780
  have h_loc_14087 : ∀ x, affine_lie_arithmetic_point_transfer x → (D x).Num_100 P := fun x hx =>
    (prime_window_place_estimate w.A hY hN h_loc_24755 hk ht hθ hθ₁ h_loc_12612 h_loc_19448 h_loc_11788 x).2 (by rw [reindex_signed_eq_self hk hx]; exact hx)
  have h_loc_13512 := card_bad_projective_tuples (G := G) h_loc_24755 hk h_loc_12612 h_loc_19448 h_loc_11788
  have h_le_6895 : (0 : ℝ) < Fintype.card (Fin k → (Bool × Fin H') × G) := by
    have : Nonempty (Fin k → (Bool × Fin H') × G) := ⟨finite_group_index_embedding hk⟩
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have tan_101 : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have tangent_size_one_of_height_axioms : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right tan_101 hS2
      _ ≤ S⁻¹ ^ 8 / 2 := h_arg_474
  have h_mem_1862 : 0 ≤ S⁻¹ ^ 8 := by positivity
  have h_le_4357 : ((Finset.univ.filter fun x => ¬ (D x).Num_100 P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (h_loc_14087 x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (D x).Num_100 P).card : ℝ) / Fintype.card (Fin k → (Bool × Fin H') × G)
        ≤ (Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card / Fintype.card (Fin k → (Bool × Fin H') × G) :=
          div_le_div_of_nonneg_right h_le_4357 h_le_6895.le
      _ ≤ (k : ℝ) * (k + 1) / H' := h_loc_13512
      _ ≤ S⁻¹ ^ 8 := by linarith
  · have h_loc_7381 : w.homogeneous_mem_span_of_degree_gt P n ![function_adjusted_bound (real_weight_kernel t ((k : ℝ) * t)) e om, adjusted_scale_bound e om] ![h_arg_9710, h_arg_7136] =
        (w.core P).exi_102 (sum_filtration_increments (w.sys P h7) n (rescaled_error_bound t ((k : ℝ) * t) e om) h_arg_9710 ⊞₂
          sum_filtration_increments (w.sys P h7) n (perturbed_bound e om) h_arg_7136) := by
      simp only [FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, sum_univ_fin_two, FlatUltrafilterModel.con_100, dif_pos h7, Core.map_pair_add, rescaled_error_bound, perturbed_bound,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    set h_loc_7002 := sum_filtration_increments (w.sys P h7) n (rescaled_error_bound t ((k : ℝ) * t) e om) h_arg_9710 ⊞₂ sum_filtration_increments (w.sys P h7) n (perturbed_bound e om) h_arg_7136
      with h_arg_1166
    set d : (Fin k → (Bool × Fin H') × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (tuple_scalar_extension (P : ℕ) (residue_projective_point (P : ℕ) Y H' G)
          (theta_level_weight (w.sys P h7) n om h_arg_9710 h_arg_7136 t e Y N' H' (prime_index_window Y N') G) y).exi_113
            ((0 : padic_matrix_set_transform (P : ℕ)) : OnePoint (padic_matrix_set_transform (P : ℕ)))) h_loc_7002 with hd
    have exists_square_parameter_configuration : ∀ x, (D x).Num_100 P → dist ((D x).modulus_error_estimate P (w.A.res P) (w.homogeneous_mem_span_of_degree_gt P n ![om, om] ![h_arg_9710, h_arg_7136]))
        (w.homogeneous_mem_span_of_degree_gt P n ![function_adjusted_bound (real_weight_kernel t ((k : ℝ) * t)) e om, adjusted_scale_bound e om] ![h_arg_9710, h_arg_7136]) = d (reindex_signed_tuple Y H' hk x) := by
      intro x hx
      rw [prime_power_scale_estimate_2 w h7 ![h_arg_9710, h_arg_7136] hY hN h_loc_24755 hk ht hθ hθ₁ x hx, h_loc_7381, (w.core P).coordinate_map_isometry.dist_eq]
      rfl
    have h_loc_8823 : ∀ y, d y ≤ 20 * S ^ 2 := fun y => theta_level_point_estimate F y
    have has_matrix_derivative_at_ratio : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have h_loc_6700 : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have h_loc_5629 : ∀ x, (if (D x).Num_100 P then dist ((D x).modulus_error_estimate P (w.A.res P) (w.homogeneous_mem_span_of_degree_gt P n ![om, om] ![h_arg_9710, h_arg_7136]))
        (w.homogeneous_mem_span_of_degree_gt P n ![function_adjusted_bound (real_weight_kernel t ((k : ℝ) * t)) e om, adjusted_scale_bound e om] ![h_arg_9710, h_arg_7136]) else 0) ≤
        (if affine_lie_arithmetic_point_transfer x then d x else 0) + (if affine_lie_arithmetic_point_transfer x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (D x).Num_100 P <;> by_cases hx : affine_lie_arithmetic_point_transfer x
      · rw [if_pos hg, if_pos hx, if_pos hx, exists_square_parameter_configuration x hg, reindex_signed_eq_self hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, exists_square_parameter_configuration x hg, zero_add]; exact h_loc_8823 _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact has_matrix_derivative_at_ratio x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact h_loc_6700
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × Fin H') × G))) => h_loc_5629 x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × Fin H') × G, if affine_lie_arithmetic_point_transfer x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have h_loc_9143 := residue_locus_scaled_distance F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at h_loc_9143
    have hj := mean_le_root_mean_square (fun x => if affine_lie_arithmetic_point_transfer x then d x else 0)
      (fun x => by by_cases hx : affine_lie_arithmetic_point_transfer x <;> simp only [hx, if_true, if_false] <;> [exact has_matrix_derivative_at_ratio x; exact le_rfl])
    have hsq : ∀ x, (if affine_lie_arithmetic_point_transfer x then d x else 0) ^ 2 = if affine_lie_arithmetic_point_transfer x then d x ^ 2 else 0 := fun x => by
      by_cases hx : affine_lie_arithmetic_point_transfer x <;> simp [hx]
    simp only [hsq] at hj
    have hA : (∑ x, if affine_lie_arithmetic_point_transfer x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) ≤ S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans h_arg_11755)
      simpa only [one_div] using h_loc_9143
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card : ℝ) /
        Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left h_loc_13512 h_loc_6700
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := h_arg_474
    calc _ ≤ ((∑ x, if affine_lie_arithmetic_point_transfer x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card) /
          Fintype.card (Fin k → (Bool × Fin H') × G) := div_le_div_of_nonneg_right hsum h_le_6895.le
      _ = (∑ x, if affine_lie_arithmetic_point_transfer x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ affine_lie_arithmetic_point_transfer x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring


theorem galois_log_estimate : galois_congruence_and_local_measure_estimates := by
  refine ⟨300, ?_⟩
  intro w ω S G hR t k Y B i₀ n N' _ ht hk hY h_loc_5707 submodule_independence hBS hn hq hlq
  have hS : (100 : ℝ) ≤ S := hR.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have h_loc_5769 : Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have h_loc_10325 : ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) := fun P hP => by
    have h1 := h_loc_5707 P hP
    rwa [← inv_pow] at h1
  have num := fun P (hP : P ∈ ω.S) =>
    LogarithmicScaleBounds_1.nearby_prime_power_bound hS ht hk hY (h_loc_10325 P hP).1 (h_loc_10325 P hP).2 hq' h_loc_5769
  obtain ⟨⟨hnS, -, mem_base_of_mem_dvr_localizations, prime_measure_eq_4, -, -, exh_100⟩, ⟨hle_101, -, h_loc_24755, -, -, -⟩, ⟨h_le_5311, hN2, h_loc_3057, h_loc_6240⟩, -, -, -⟩ := num P₀ hP₀
  have hζ1 : (S ^ 300)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  refine ⟨?_, residue_concentration_of_scale_bound h_le_5311 hN2 hS1 h_loc_6240 h_loc_5707 hζ1 hq⟩
  intro om hom hle exists_square_parameter_configuration _
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast submodule_independence
  have he0 : 0 < e := by positivity
  have h_lt_1240 : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hyps : PositiveScaleParameters t ((k : ℝ) * t) e S k i₀ n om :=
    { prime_measure_estimate_pos := by linarith
      k_pos := by omega
      log_node_product_eq_sum := rfl
      ramification_index_pos := he0
      linear_count_le_log_cube := h_lt_1240
      measure_eq_of_bound := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      concatenate_intervals := hom
      valuation_bound_of_four_term_relation := hle
      exists_square_configuration := exists_square_parameter_configuration }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (h_loc_10325 P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hex : ∀ P (hP : P ∈ ω.S), ∃ h_arg_9710 h_arg_7136 : characteristic_locus → ZMod ((P : ℕ) ^ n),
      prime_power_residue_condition_1 (LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N') ![h_arg_9710, h_arg_7136] (locus_weight_pair Y N') ∧
      ∀ᶠ I in Filter.atTop, ∀ [Fintype (Lift.finite_coordinate_stabilizer (fin_110 (prime_index_window Y N')) I)],
        Nonempty (ThetaResidueMeasureData_1 (w.sys P (h7 P hP)) n h_arg_9710 h_arg_7136 t ((k : ℝ) * t) e S k i₀ om (prime_index_window Y N')
          (Lift.finite_coordinate_stabilizer (fin_110 (prime_index_window Y N')) I) Y N' (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) (LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k) (1 / k)
          (S⁻¹ ^ 30) S (LogarithmicScaleBounds_1.logarithmic_error S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) := by
    intro P hP
    obtain ⟨⟨h_arg_9246, hnp, h_loc_21032, h_loc_11924, prime_condition_of_integral_matrix, prime_measure_eq_2, h_loc_10335⟩, ⟨h_le_7260, h_le_8585, h_arg_12922, h_loc_19448, h_loc_11788, measure_bound_1⟩, ⟨h_arg_4205, h_loc_4942, -, -⟩,
      ⟨h_loc_6042, hQ, -, hτ, -, -, h_le_3157⟩, ⟨parameter_pos_1, h_loc_12195, hδ1, h_loc_1129⟩, -⟩ := num P hP
    exact prime_power_range_bound (w.sys P (h7 P hP)) w.exists_int_of_linear_tests hyps h_arg_4205 h_loc_4942 prime_measure_eq_2 hQ h_loc_6042 hS1 h_arg_9246 hnp h_loc_10335 h_loc_21032
      (by omega) h_arg_12922 measure_bound_1 h_loc_1129 (by positivity) h_loc_11788 h_loc_11924 prime_condition_of_integral_matrix hτ h_le_3157 parameter_pos_1 h_loc_12195 hδ1 (by positivity)
  choose h_arg_9710 h_arg_7136 hE hI using hex
  have exi_115 : ∀ᶠ I in Filter.atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.finite_coordinate_stabilizer (fin_110 (prime_index_window Y N')) I)],
        Nonempty (ThetaResidueMeasureData_1 (w.sys P (h7 P hP)) n (h_arg_9710 P hP) (h_arg_7136 P hP) t ((k : ℝ) * t) e S k i₀ om
          (prime_index_window Y N') (Lift.finite_coordinate_stabilizer (fin_110 (prime_index_window Y N')) I) Y N' (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) (LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k)
          (1 / k) (S⁻¹ ^ 30) S (LogarithmicScaleBounds_1.logarithmic_error S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) :=
    (Filter.eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ => hx
  obtain ⟨I, h_loc_7444⟩ := exi_115.exists
  haveI : Finite (Lift.finite_coordinate_stabilizer (fin_110 (prime_index_window Y N')) I) := Lift.finite_coordinate_stabilizer_finite _ _
  letI : Fintype (Lift.finite_coordinate_stabilizer (fin_110 (prime_index_window Y N')) I) := Fintype.ofFinite _
  haveI : NeZero (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) := ⟨by omega⟩
  have exc_101 : 0 < t := by linarith
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  refine ⟨Fin k → (Bool × Fin (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S)) × Lift.finite_coordinate_stabilizer (fin_110 (prime_index_window Y N')) I, inferInstance,
    ⟨finite_group_index_embedding h_loc_3057⟩, separated_family_of_samples w.A Y N' (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) t (1 / 2 + e.toNNReal) h_le_5311 hN2 h_loc_24755 h_loc_3057 exc_101 hθ hθ₁, ?_⟩
  intro P hP
  obtain ⟨F⟩ := h_loc_7444 P hP hP
  obtain ⟨⟨-, -, -, -, -, h_loc_12612, -⟩, ⟨-, -, -, h_loc_19448, h_loc_11788, -⟩, -, ⟨-, -, -, -, h_mem_1138, -, -⟩, -, ⟨h_arg_11755, h_arg_474⟩⟩ := num P hP
  have exists_square_parameter_configuration := theta_residue_measure_estimate w (h7 P hP) F h_le_5311 hN2 h_loc_24755 h_loc_3057 exc_101 hθ hθ₁ h_loc_12612 h_loc_19448 h_loc_11788 h_arg_11755 h_arg_474 hS1
  refine ⟨exists_square_parameter_configuration.1, ![h_arg_9710 P hP, h_arg_7136 P hP], ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans h_mem_1138⟩, exists_square_parameter_configuration.2⟩

end com_125
