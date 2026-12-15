module
public import P.FiniteLogEstimateHolds_M73409
public import P.RootCertificateAffineRelations_M94009
public import P.LatticePointZeroOne_M61340
public import P.SiegelUniformizationFstOfProd_M63204
public import P.SiegelUniformizationFstOfProd_M67785
public import P.TransformedPairMem_M17312
public import P.FiniteMeasureScaleBounds_M08108
public import P.CombineResiduesProd_M36381
public import P.DecayLeTwiceError_M12590
public import P.BijectiveCombineResidues_M17824

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def finite_log_estimate_3 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e base_point_free_affine_embedding_principle S₁ hle_112 z : ℝ} {R₀ : ℕ} {Θ h_arg_10194 US zc : ℝ} {q₂ : ℕ} [NeZero q₂],
    FiniteScaleParameters h η β r k₀ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ s : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112 → Real.log q ≤ z → 1 ≤ z →
    scale_by_seven_fifths h * scale_threshold β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) + C * Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * scale_threshold β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ S₁ → scale_threshold β r * (coordinates_of_weight_operator β r + 1) ^ 2 * D ≤ base_point_free_affine_embedding_principle / 10 ^ 10 →
    FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc δ δ₁ o e Λ →
    zc ≤ Real.log q₂ → 4 ^ coordinates_of_weight_operator β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : AdmissibleScale Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : AdmissibleScale Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₂ ((root_enumeration_of_admissible_scale (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) →
      Le combine_residue_families_1 (change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)) (Inv_100.wei_100 fun x => (ζ x).toInv_100)
        ((8 * δ₁ + C * prime_power_residue_family_condition.neg_mul_error_bound sc 8 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (coordinates_of_weight_operator β r + 1) * o + C * hle_112 +
          C * (coordinates_of_weight_operator β r + 1) * (e + Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))

theorem finite_residue_measure_estimate_1 : finite_log_estimate_3 := by
  obtain ⟨bounded_projection_weight, prime_level_bound, hW⟩ := FiniteProbability_1.finite_residue_condition_2
  obtain ⟨extension_set_of_finset, intermediate_field_matrix_condition_8, hL⟩ := FiniteProbability_1.transformed_pair_mem
  obtain ⟨h_loc_11205, reduction_fiber_set, hU⟩ := finite_log_estimate_holds
  obtain ⟨c, hc₀, h_loc_189⟩ := FiniteProbability_1.finite_measure_scale_bounds (max 1 (max bounded_projection_weight (max extension_set_of_finset h_loc_11205)))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |prime_level_bound| + |intermediate_field_matrix_condition_8| + |reduction_fiber_set| + 1 := ⟨_, rfl⟩
  have hKW : prime_level_bound ≤ K := by linarith [le_abs_self prime_level_bound, abs_nonneg intermediate_field_matrix_condition_8, abs_nonneg reduction_fiber_set]
  have hKL : intermediate_field_matrix_condition_8 ≤ K := by linarith [le_abs_self intermediate_field_matrix_condition_8, abs_nonneg prime_level_bound, abs_nonneg reduction_fiber_set]
  have hKU : reduction_fiber_set ≤ K := by linarith [le_abs_self reduction_fiber_set, abs_nonneg intermediate_field_matrix_condition_8, abs_nonneg prime_level_bound]
  have hK1 : 1 ≤ K := by linarith [abs_nonneg reduction_fiber_set, abs_nonneg intermediate_field_matrix_condition_8, abs_nonneg prime_level_bound]
  refine ⟨c, max intermediate_field_matrix_condition_8 (8 * K), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e base_point_free_affine_embedding_principle S₁ hle_112 z R₀ Θ h_arg_10194 US zc q₂ _
    hN hT s hq h_loc_2425 h_loc_4634 hz coordinate_height_bound_one hR₀ h_arg_14022 hS₁ hD h_le_8075 bounded_integral_weighted_coeff hq₂ h_mem_728 h_loc_16225 h_loc_2808 ζ hζ
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_17032 : bounded_projection_weight ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc₀
  have extension_size_le : extension_set_of_finset ≤ c :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hcU : h_loc_11205 ≤ c :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc₀
  obtain ⟨measure_index_size, q₁', R', h_loc_13511, h_loc_23665, h_arg_13069, h_arg_8758, h_arg_908, h_loc_9452, h_arg_14384, h_le_4124, h_loc_13186⟩ :=
    h_loc_189 hN h_le_8075 (Nat.pos_of_ne_zero (NeZero.ne q₂)) hq₂ h_mem_728
  haveI : NeZero measure_index_size := ⟨h_loc_13511.ne'⟩
  haveI : NeZero q₁' := ⟨h_loc_23665.ne'⟩
  have h_loc_13004 := h_le_8075.mono h_loc_17032
  have h_loc_8440 := h_le_8075.mono extension_size_le
  have h_loc_17616 := h_le_8075.mono hcU
  have h_loc_21213 : FiniteMeasureScaleBounds h_loc_11205 Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 :=
    { env := h_loc_17616.env, weight_coordinate_le_theta := h_loc_17616.weight_coordinate_le_theta, valuation_bound_of_transcendental_ratio := h_loc_17616.valuation_bound_of_transcendental_ratio, exp_le_pow_mul_exp := h_loc_17616.exp_le_pow_mul_exp,
      one_div_beta_le := h_loc_17616.one_div_beta_le, r_le := h_loc_17616.r_le, exists_uniform_prime_thresholds := h_loc_17616.exists_uniform_prime_thresholds, threshold_le_lo := h_loc_17616.threshold_le_lo,
      threshold_le_root := h_loc_17616.threshold_le_root, log_margin_le := h_loc_17616.log_margin_le, small_scale_le := h_loc_17616.small_scale_le, hundred_le_u_of_scale_separation := h_loc_17616.hundred_le_u_of_scale_separation,
      log_le_log_mul_right := h_loc_17616.log_le_log_mul_right, scale_error_le_2 := h_loc_17616.scale_error_le_2, card_le := h_loc_17616.card_le, threshold_le_theta_sq := h_loc_17616.threshold_le_theta_sq,
      delta_nonneg_1 := le_rfl, delta_nonneg_2 := le_rfl, offset_nonneg := le_rfl, nonneg_of_box_bound := le_rfl, lambda_nonneg := le_rfl }
  have h_lt_526 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have h_loc_24623 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr h_loc_23665
  have h_loc_11523 : (0 : ℝ) < measure_index_size := Nat.cast_pos.mpr h_loc_13511
  have h_loc_3684 : (q₁' : ℝ) ≤ q₁ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)) h_loc_9452
  have h_loc_4636 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)) s.family_eq
  have h_loc_7597 : (q₁' : ℝ) ≤ q := le_trans h_loc_3684 h_loc_4636
  have h_loc_17320 : (q₁' : ℝ) * sc.T ^ bounded_projection_weight ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110
      (le_trans (le_max_left _ _) (le_max_right _ _))) (Nat.cast_nonneg _)) h_loc_9452
  have h_le_4972 : zc ≤ Real.log q₁' := le_trans bounded_integral_weighted_coeff (Real.log_le_log h_lt_526 h_arg_14384)
  have h_loc_1378 : Real.log q₁' ≤ z := le_trans (Real.log_le_log h_loc_24623 h_loc_7597) hz
  have h_le_6486 : Real.log q₁' ≤ US := by
    have h1 := h_le_8075.log_margin_le
    have h2 := h_le_8075.hundred_le_u_of_scale_separation
    have h3 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
    have h4 := Real.rpow_nonneg adj_101.le (1 / 2000 : ℝ)
    linarith
  have h_loc_13265 : ∀ x : AdmissibleScale Φ β r,
      ∃ ζ' : ResidueCellEstimate w sc q₁' ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ' := fun x =>
    (h_le_8075.exists_uniform_prime_thresholds (root_certificate_of_scale_1 (β := β) h η k₀ x) (root_certificate_affine_relations hN _ (Nat.lt_succ_iff.mp x.2.isLt))).2 q₁' h_le_4972 h_le_6486
  choose h_loc_21672 h_mem_989 using h_loc_13265
  by_cases first_period_eq : Fintype.card (AdmissibleScale Φ β r) = 0
  · haveI : IsEmpty (AdmissibleScale Φ β r) := Fintype.card_eq_zero_iff.mp first_period_eq
    have hsub : ∀ a b : (∀ _x : AdmissibleScale Φ β r, ZMod q'), a = b := fun a b => funext fun x => isEmptyElim x
    rw [first_period_eq, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    unfold Le
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X _ => ?_⟩
    have hA : (fun o => combine_residue_families_1 (A o) (X o)) = A := funext fun o => hsub _ _
    simp [hA]
  have h_le_5096 := hW hN s h_loc_13004 hz h_loc_17320 h_le_4972 h_loc_16225 h_loc_21672 h_mem_989
  have h_le_5738 := hL (max intermediate_field_matrix_condition_8 (8 * K)) (le_max_left _ _) hN hT s hq h_loc_2425 h_loc_4634 hz coordinate_height_bound_one hR₀ h_arg_14022 hS₁ hD h_loc_8440 h_arg_8758
    h_arg_908 h_loc_7597 h_loc_16225 h_loc_2808 h_le_4124 h_loc_13186 h_loc_21672 h_mem_989 _ h_le_5096
  have hUle := hU hN h_loc_21213 h_arg_908 h_arg_13069 h_le_4972 bounded_integral_weighted_coeff h_loc_1378 h_le_4124 h_loc_13186 h_loc_21672 h_mem_989 ζ hζ
  have hbij : ∀ d : (∀ _x : AdmissibleScale Φ β r, ZMod q₂),
      Function.Bijective fun a : (∀ _x : AdmissibleScale Φ β r, ZMod q') => combine_residue_families_1 a d := by
    intro d
    have hf : (fun a : (∀ _x : AdmissibleScale Φ β r, ZMod q') => combine_residue_families_1 a d) =
        fun a => a + fun x => ((d x).val : ZMod q') := by
      funext a x
      rfl
    rw [hf]
    exact (Equiv.addRight _).bijective
  have hM1 : (1 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr first_period_eq
  have h_le_5587 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_8075.env.step_bound
  have h_ne_zero_1243 : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg adj_101.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_le_4907 : (0 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) * sc.T ^ (-10 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg adj_101.le _)
  have hτ1 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 :=
    calc (Fintype.card (AdmissibleScale Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)
        ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right h_le_5587 (Real.rpow_nonneg adj_101.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + (-10)) := (Real.rpow_add adj_101 _ _).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have hsum : (∑ _x : AdmissibleScale Φ β r, (q₂ : ℝ) / measure_index_size) ≤ Fintype.card (AdmissibleScale Φ β r) * sc.T ^ (-10 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [h_ne_zero_1243, div_le_iff₀ h_loc_11523, inv_mul_eq_div, le_div_iff₀ (pow_pos adj_101 10)]
    exact h_arg_13069
  have hs := FiniteProbability_1.combine_residues_prod (σ := AdmissibleScale Φ β r) (Q := fun _ => q') (q := fun _ => measure_index_size) (p := fun _ => q₂)
  have hMod := analytic_bounds_change_modulus (q' := q') hN.h_pos hN.one_le_rank R₀ (admissible_scale_preimage_shear (β := β) s.y) h_loc_2808
  have hτ : ((Finset.univ.filter fun p : (∀ _x : AdmissibleScale Φ β r, ZMod q') × (∀ _x : AdmissibleScale Φ β r, ZMod measure_index_size) ×
        (∀ _x : AdmissibleScale Φ β r, ZMod q₂) =>
        combine_residue_families_1 (combine_residue_families_1 p.1 p.2.2) p.2.1 ≠ combine_residue_families_1 p.1 (combine_residue_families_1 p.2.1 p.2.2)).card : ℝ) ≤
      ((Fintype.card (AdmissibleScale Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)) *
        (Fintype.card (∀ _x : AdmissibleScale Φ β r, ZMod q') * Fintype.card (∀ _x : AdmissibleScale Φ β r, ZMod measure_index_size) *
          Fintype.card (∀ _x : AdmissibleScale Φ β r, ZMod q₂)) := by
    have h' := le_trans hs (mul_le_mul_of_nonneg_right hsum (by positivity))
    first
    | exact h'
    | (convert h' using 3 <;> simp)
  have hch := FiniteIndexData.shift_box_relation_comp (h_arg_9646 := combine_residue_families_1) (τ := (Fintype.card (AdmissibleScale Φ β r) : ℝ) * sc.T ^ (-10 : ℝ))
    h_le_5738 hUle hbij h_le_4907 hτ1 (by
      convert hτ using 3 <;>
        first
        | exact Finset.filter_congr_decidable _ _ _
        | exact Fintype.card_congr' rfl
        | (congr; done)
        | simp) hMod
  refine FiniteIndexData.family_le_mono hch ?_
  have h_loc_2794 : sc.T ≤ h := le_trans (le_self_pow₀ pol_110 (by omega)) h_le_8075.env.cubic_splitting_bound
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by
    have : 1 ≤ scale_threshold β r := by
      unfold scale_threshold
      have := hN.one_le_rank
      omega
    exact_mod_cast this
  have h_le_4924 : sc.T ≤ scale_by_seven_fifths h * scale_threshold β r := by
    have := mul_le_mul_of_nonneg_left h_le_5827 (le_trans adj_101.le h_loc_2794)
    unfold scale_by_seven_fifths
    linarith
  have h_loc_18716 := FiniteProbability_1.decay_le_twice_error hT hM1 h_le_5587 h_le_4924
  set m := Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) with hm
  have hm1 : 1 ≤ m := by
    rw [hm, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  set a := prime_power_residue_family_condition.neg_mul_error_bound sc 8 with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg adj_101.le _
  have analytic_polynomial_condition_of_special_linear : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.inv_sq_pos.le (Real.sqrt_nonneg _)
  have h_le_1001 : 0 ≤ Real.sqrt (coordinates_of_weight_operator β r + 1) * o := mul_nonneg (Real.sqrt_nonneg _) h_le_8075.offset_nonneg
  have has_matrix_derivative_at_ratio : 0 ≤ hle_112 := le_trans (by have := h_loc_4634.power_lower_bound; positivity) h_loc_4634.inv_scale_le
  have eq_zero_of_rat_mul_integral : 0 ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * (e + Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S) :=
    mul_nonneg (by positivity) (add_nonneg h_le_8075.nonneg_of_box_bound (mul_nonneg h_le_8075.lambda_nonneg (Real.sqrt_nonneg _)))
  have hδ₁ : 0 ≤ δ₁ * m := mul_nonneg h_le_8075.delta_nonneg_2 (by linarith)
  have is_term_binary_apply : 0 ≤ a * m := mul_nonneg ha0 (by linarith)
  have span_pow_le_derivation_filtration : 0 ≤ η * Real.sqrt (r * Θ) * m := mul_nonneg analytic_polynomial_condition_of_special_linear (by linarith)
  have h_mem_716 : 0 ≤ Real.sqrt (coordinates_of_weight_operator β r + 1) * o * m := mul_nonneg h_le_1001 (by linarith)
  have packing_degree_bound_1 : 0 ≤ hle_112 * m := mul_nonneg has_matrix_derivative_at_ratio (by linarith)
  have transform_complex_function : 0 ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * (e + Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S) * m := mul_nonneg eq_zero_of_rat_mul_integral (by linarith)
  have h_loc_1703 : 8 * K ≤ max intermediate_field_matrix_condition_8 (8 * K) := le_max_right _ _
  have hX : ∀ X Y t : ℝ, X ≤ Y → 0 ≤ t → X * t ≤ Y * t := fun X Y t h ht => mul_le_mul_of_nonneg_right h ht
  have eval2_smul_of_is_homogeneous : a ≤ a * m := le_mul_of_one_le_right ha0 hm1
  linarith [hX _ _ _ hKW is_term_binary_apply, hX _ _ _ hKW transform_complex_function, hX _ _ _ hKL is_term_binary_apply, hX _ _ _ hKL h_mem_716, hX _ _ _ hKL packing_degree_bound_1,
    hX _ _ _ hKL transform_complex_function, hX _ _ _ hKU is_term_binary_apply, hX _ _ _ hKU span_pow_le_derivation_filtration, hX _ _ _ h_loc_1703 is_term_binary_apply, hX _ _ _ h_loc_1703 span_pow_le_derivation_filtration, hX _ _ _ h_loc_1703 h_mem_716,
    hX _ _ _ h_loc_1703 packing_degree_bound_1, hX _ _ _ h_loc_1703 transform_complex_function, hX _ _ _ hK1 is_term_binary_apply, hX _ _ _ hK1 span_pow_le_derivation_filtration, hX _ _ _ hK1 h_mem_716, hX _ _ _ hK1 packing_degree_bound_1,
    hX _ _ _ hK1 transform_complex_function]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
