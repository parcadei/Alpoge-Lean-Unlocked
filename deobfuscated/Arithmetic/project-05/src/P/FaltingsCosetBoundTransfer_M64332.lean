module
public import P.EffectiveFormBoundMono_M61868
public import P.LeftWeightLeDegree_M80362
public import P.AbsoluteValueExtensionEstimate_M21844
public import P.BoundedIntConst_M11235
public import P.AlgOfSizeMono_M13364
public import P.PolynomialSpecializationTransfer_M59651

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.height_bound_of_growth_duality
open NumberField Height Module MvPolynomial GeneratedCotangent_1 w_arith.V.EffectiveForm_1

theorem coordinate_representation_binop {g r e n g₂ Gg PairedRepresentationBounds A B d : ℕ} (hr : r + 1 ≤ g) (h1 : (g + 1) * (g + 1) ≤ g₂ + 1)
    (h2 : (g + 2) * n ≤ A) (h3 : (g + 1) * (n * Gg * d + PairedRepresentationBounds) ≤ B) {hz hs eval_eq_zero_of_aeval_eq_zero_of_indep L exists_rational_intertwiner_of_weight_vanishing h_loc_15320 h_loc_13078 complex_transform : ℝ}
    (h_loc_8439 : 0 ≤ hz) (hbc : 0 ≤ eval_eq_zero_of_aeval_eq_zero_of_indep) (hL : 1 ≤ L) (h_loc_3150 : exists_rational_intertwiner_of_weight_vanishing ≤ d * Gg) (h_loc_17464 : 0 ≤ exists_rational_intertwiner_of_weight_vanishing) (h_loc_23778 : h_loc_15320 ≤ eval_eq_zero_of_aeval_eq_zero_of_indep)
    (h_exists_126 : h_loc_13078 ≤ n * h_loc_15320 + (1 / (g₂ + 1 : ℝ) * hz + n * (eval_eq_zero_of_aeval_eq_zero_of_indep + exists_rational_intertwiner_of_weight_vanishing) + PairedRepresentationBounds * L))
    (hS : complex_transform ≤ (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (eval_eq_zero_of_aeval_eq_zero_of_indep + exists_rational_intertwiner_of_weight_vanishing) + PairedRepresentationBounds * L))
    (hsplit : e * hz - hs ≤ h_loc_13078 + complex_transform) :
    (e - 1 / (g + 1) : ℝ) * hz ≤ hs + A * eval_eq_zero_of_aeval_eq_zero_of_indep + B * L := by
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have hg2 : (0 : ℝ) < g₂ + 1 := by positivity
  have hR : (r : ℝ) + 2 ≤ g + 1 := by exact_mod_cast (by omega : r + 2 ≤ g + 1)
  have h_loc_21736 : ((g : ℝ) + 1) * (g + 1) ≤ g₂ + 1 := by exact_mod_cast h1
  have h2' : ((g : ℝ) + 2) * n ≤ A := by exact_mod_cast h2
  have h_loc_24669 : ((g : ℝ) + 1) * (n * Gg * d + PairedRepresentationBounds) ≤ B := by exact_mod_cast h3
  have h_lt_325 : (0 : ℝ) ≤ L := by linarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h_ne_zero_1085 : 0 ≤ 1 / (g₂ + 1 : ℝ) * hz + n * (eval_eq_zero_of_aeval_eq_zero_of_indep + exists_rational_intertwiner_of_weight_vanishing) + PairedRepresentationBounds * L :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) h_loc_8439) (mul_nonneg form_nonneg_of_mem (add_nonneg hbc h_loc_17464)))
      (mul_nonneg (Nat.cast_nonneg _) h_lt_325)
  have f2 : (n : ℝ) * h_loc_15320 ≤ n * eval_eq_zero_of_aeval_eq_zero_of_indep := mul_le_mul_of_nonneg_left h_loc_23778 form_nonneg_of_mem
  have map_ring_bifiltration_exp_mul_exp : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (eval_eq_zero_of_aeval_eq_zero_of_indep + exists_rational_intertwiner_of_weight_vanishing) + PairedRepresentationBounds * L) ≤
      (g + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (eval_eq_zero_of_aeval_eq_zero_of_indep + exists_rational_intertwiner_of_weight_vanishing) + PairedRepresentationBounds * L) := mul_le_mul_of_nonneg_right hR h_ne_zero_1085
  have bracket_eq_zero_of_fixed : ((g : ℝ) + 1) / (g₂ + 1) * hz ≤ 1 / (g + 1) * hz := by
    refine mul_le_mul_of_nonneg_right ?_ h_loc_8439
    rw [div_le_div_iff₀ hg2 hg1]
    linarith
  have bracket_map_of_fixed_vector : ((g : ℝ) + 2) * n * eval_eq_zero_of_aeval_eq_zero_of_indep ≤ A * eval_eq_zero_of_aeval_eq_zero_of_indep := mul_le_mul_of_nonneg_right h2' hbc
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : exists_rational_intertwiner_of_weight_vanishing ≤ d * Gg * L := h_loc_3150.trans (le_mul_of_one_le_right (by positivity) hL)
  have h_loc_23811 : ((g : ℝ) + 1) * n * exists_rational_intertwiner_of_weight_vanishing ≤ (g + 1) * n * (d * Gg * L) :=
    mul_le_mul_of_nonneg_left ad_mul_vec_eq_inclusion_mul_ad_mul_projection (mul_nonneg hg1.le form_nonneg_of_mem)
  have h_loc_10637 : ((g : ℝ) + 1) * (n * Gg * d + PairedRepresentationBounds) * L ≤ B * L := mul_le_mul_of_nonneg_right h_loc_24669 h_lt_325
  have e1 : (e - 1 / (g + 1) : ℝ) * hz = e * hz - 1 / (g + 1) * hz := by ring
  have e2 : (g + 1 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (eval_eq_zero_of_aeval_eq_zero_of_indep + exists_rational_intertwiner_of_weight_vanishing) + PairedRepresentationBounds * L) =
      (g + 1) / (g₂ + 1) * hz + (g + 1) * n * eval_eq_zero_of_aeval_eq_zero_of_indep + (g + 1) * n * exists_rational_intertwiner_of_weight_vanishing + (g + 1) * PairedRepresentationBounds * L := by ring
  have spe_100 : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (eval_eq_zero_of_aeval_eq_zero_of_indep + exists_rational_intertwiner_of_weight_vanishing) + PairedRepresentationBounds * L) =
      (1 / (g₂ + 1 : ℝ) * hz + n * (eval_eq_zero_of_aeval_eq_zero_of_indep + exists_rational_intertwiner_of_weight_vanishing) + PairedRepresentationBounds * L) + (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (eval_eq_zero_of_aeval_eq_zero_of_indep + exists_rational_intertwiner_of_weight_vanishing) + PairedRepresentationBounds * L) := by
    ring
  have finite_prime_condition_of_max_valuation_diff : ((g : ℝ) + 2) * n * eval_eq_zero_of_aeval_eq_zero_of_indep = n * eval_eq_zero_of_aeval_eq_zero_of_indep + (g + 1) * n * eval_eq_zero_of_aeval_eq_zero_of_indep := by ring
  have integral_polynomial_hypothesis_of_aux_conditions : ((g : ℝ) + 1) * n * (d * Gg * L) + (g + 1) * PairedRepresentationBounds * L = (g + 1) * (n * Gg * d + PairedRepresentationBounds) * L := by ring
  rw [e1]
  linarith

theorem faltings_coset_bound_transfer_1 {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (hT : GrowthDualityHypotheses G) (h_arg_1447 : specialization_point_lifting G)
    (h_loc_14536 : archimedean_bound_condition_2 G) (h_arg_1371 : finite_place_system_height_bound G) (h_loc_16411 : sum_neg_log_eval_le_system_height G)
    (h_arg_4282 : growth_comparison G (faltings_coset_bound G)) : polynomial_height_bounds G' (faltings_coset_bound G') := by
  intro g k _ _ θ r ι _ ρ hρ ω GradedFractionGenerators commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently hlo_122 K _ _ o ξ hg h_loc_5482 ι' _ σ e hσ hcard h_ne_zero_788 h_mem_2244 hno
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h_loc_21843 : Num_100 G := blo_104.1
  have hlt : ∀ b, b < G b := (polynomial_presentation_property G h_loc_21843).1
  obtain ⟨hb1, hb2, h_mem_2364, -, h_le_8493, h_loc_13604, h_le_5509, h_loc_1308, h_loc_13520, h_loc_12851, -, -⟩ := absolute_value_extension_estimate blo_104 g 0
  have h_loc_21209 : r + 1 ≤ g := hlo_122.2.2.2.1
  have h_le_3353 : Fintype.card ι ≤ g := hlo_122.2.2.1
  have h_loc_23709 : ξ o = 1 := hg.1.2.1
  have finite_prime_condition_of_max_valuation_diff : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  have integral_polynomial_hypothesis_of_aux_conditions : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have h_loc_14860 : G (G^[6] g) = G^[7] g := (Function.iterate_succ_apply' G 6 g).symm
  have level_subgroup_of_matrix_and_polynomial : g + 1 ≤ G^[4] g := h_le_8493
  have lift_compatibility_of_intertwining : g ≤ G^[3] g := hb1.trans hb2
  have determinant_bounds_of_local_subgroups : G^[6] g ≤ G' g := by
    have := hlt (G^[6] g)
    rw [h_loc_14860] at this
    exact this.le.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans h_loc_12851)
  obtain ⟨Φ, T, hΦ₁⟩ := h_loc_14536 g k θ r ι ρ hρ ω GradedFractionGenerators commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently hlo_122 K o ξ hg
  have hΦ : Φ.homogeneous_chart_data (G^[3] g) (fun _ : Unit => θ) ∅ T := marked_coordinate_relation hΦ₁ hb2
  set y := combine_selected_coordinates (fun _ : Unit => θ) ∅ ξ T with hy
  choose σ' h_arg_6706 hσ' using h_ne_zero_788
  have h_mem_537 : ∀ i, mv_polynomial_parameter_condition (G^[3] g) (fun _ : Unit => θ) (σ i) := fun i => by
    obtain ⟨p, hp, he⟩ := sized_unit_family ⟨σ' i, h_arg_6706 i, hσ' i⟩
    exact ⟨p, effective_form_bound_mono lift_compatibility_of_intertwining hp, he⟩
  obtain ⟨i₀, hi₀⟩ := generating_point_field_extension_condition.polynomial_specialization_transfer ω hno h_loc_23709
  have he : e ≤ g := by
    have eva_108 : σ i₀ ≠ 0 := fun h0 => hi₀ (by rw [h0, map_zero])
    rw [← (hσ i₀).totalDegree eva_108, ← hσ' i₀]
    exact (total_degree_specialization_le θ _).trans (h_arg_6706 i₀).1
  have h_loc_25005 : Fintype.card (↥(∅ : Finset Unit) ⊕ ↥T) ≤ G^[4] g := by
    have : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
    simp only [Fintype.card_sum, Finset.coe_sort_coe, Fintype.card_coe, Finset.card_empty, zero_add]
    omega
  obtain ⟨h, hh, log_height_linear_family, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := cone_condition_of_prime_windows h_arg_1447 hlo_122.1 hg.2.1 y hΦ.2.2.2.2.1 (G^[4] g) h_loc_25005 (by omega)
    (alg_111 (by omega) (alg_of_size_of_bounded_relation hlo_122.2.1 y))
    (fun l => alg_111 h_mem_2364 (hΦ.2.2.2.2.2.2 l).1)
  obtain ⟨H, m, h_loc_24104, h_arg_3581, h_arg_2766⟩ := exists_bounded_specialization o h hh
  rw [integral_polynomial_hypothesis_of_aux_conditions] at h_loc_24104
  set q' : MvPolynomial (Option (Fin (r + 1))) ℤ := X (some o) * H with hq'
  have h_loc_23534 : Bounded_1 (G^[6] g) q' :=
    effective_form_bound_mono h_le_5509 (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (some o)) h_loc_24104)
  set q : MvPolynomial (Fin (r + 1)) k := specialise_1 θ q' with h_arg_1052
  have h_loc_5649 : q = X o * specialise_1 θ H := by
    simp only [h_arg_1052, hq', specialise_1, map_mul, aeval_X, Option.elim]
  have hqhom : q.IsHomogeneous (1 + m) := by
    rw [h_loc_5649]
    exact (isHomogeneous_X k o).mul (h_arg_3581 k θ)
  have h_loc_10213 : aeval ξ q ≠ 0 := by
    rw [h_loc_5649, map_mul, aeval_X, h_loc_23709, one_mul, aeval_specialise, h_arg_2766 K _ ξ h_loc_23709]
    exact log_height_linear_family
  have hcos := h_arg_4282 (G^[6] g) k θ r ι Unit ρ hρ ω GradedFractionGenerators commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently (effective_coset_condition_mono hlo_122 (by omega)) (fun _ => q)
    (fun _ => ⟨_, hqhom⟩) (by simp only [Fintype.card_unit]; omega) (fun _ => ⟨q', h_loc_23534, rfl⟩)
  refine ⟨q, 1 + m, ⟨q', effective_form_bound_mono determinant_bounds_of_local_subgroups h_loc_23534, rfl⟩, hqhom, h_loc_10213, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_arg_408, h_loc_22744⟩ := absolute_value_extension_estimate blo_104 g (finrank ℚ F)
  have hbc := ω.coordinate_height_nonneg z
  have hL := HomogeneousCoefficientSystem.one_le_one_add_log_discr F
  have h_loc_20866 := logHeight_nonneg z
  have h_loc_5305 := logHeight_nonneg fun i => aeval z (σ i)
  by_cases hqz : aeval z q = 0
  · have hon : P.power_series_evaluation_condition fun _ : Unit => q := (HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hcos F E z P hP hon with h' | h'
    · exact Or.inl h'
    · right
      unfold faltings_coset_bound at h' ⊢
      rw [h_loc_14860] at h'
      have shifted_commutator_sandwich_eq_zero : (e : ℝ) * logHeight z ≤ (g : ℝ) * (G^[7] g * ω.filtered_finite_place_log_norm_sum z +
          G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul (by exact_mod_cast he) h' h_loc_20866 (Nat.cast_nonneg _)
      have c1 : ((g * G^[7] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_loc_12851
      have c2 : ((g * G (G^[6] g + finrank ℚ F) : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast h_loc_22744
      push_cast at c1 c2
      have mul_106 : (g : ℝ) * (G^[7] g * ω.filtered_finite_place_log_norm_sum z + G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|))
          ≤ G' g * ω.filtered_finite_place_log_norm_sum z + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right c1 hbc) (mul_le_mul_of_nonneg_right c2 (by linarith))
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 0 ≤ 1 / (g + 1 : ℝ) * logHeight z := mul_nonneg (by positivity) h_loc_20866
      nlinarith
  · right
    have h_ne_208 : z o ≠ 0 := fun h0 => hqz (by rw [h_loc_5649]; simp only [map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self h_ne_208
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact generating_point_field_extension_condition.polynomial_system_solution_property ω hρ hg z hzρ h_ne_208
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, generating_point_field_extension_condition.aeval_smul_of_is_homogeneous hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_ne_208)) hqz
    have hxh : aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 := by
      rw [← h_arg_2766 F _ x hxo, ← aeval_specialise]
      intro h0
      exact hxq (by rw [h_loc_5649, map_mul, h0, mul_zero])
    obtain ⟨block_witt_lift, hD, h_loc_5400, h_ne_zero_49⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F x hspec hxh
    have hD' : point_preserves_bounded_nonvanishing (G (G^[3] g)) y block_witt_lift := by rw [finite_prime_condition_of_max_valuation_diff]; exact hD
    have hmem : ∀ a, Alg_102 (G^[4] g) y a → a ∈ block_witt_lift.A := fun a ha => (hD a ha).1
    have h_loc_5377 : algebraMap k K θ ∈ block_witt_lift.A := hmem _ (alg_111 (by omega) (alg_of_size_of_bounded_relation hlo_122.2.1 y))
    have h_mem_2277 : ∀ l, ξ l ∈ block_witt_lift.A := fun l => hmem _ (alg_111 h_mem_2364 (hΦ.2.2.2.2.2.2 l).1)
    have h_loc_14846 : ∀ i, block_witt_lift.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => by
      rw [← hσ' i, (specialize_base_scalar block_witt_lift h_loc_5377 h_loc_5400 ξ h_mem_2277 (σ' i)).2]
      exact congrArg (fun f => aeval f (specialise_1 θ (σ' i))) (funext h_ne_zero_49)
    have hsize : ∀ b, ξ b ≠ 0 → ∀ p, mv_polynomial_parameter_condition g (fun _ : Unit => θ) p →
        Alg_102 (G^[3] g) y (aeval (fun l => ξ l / ξ b) p) := fun b hb p hp =>
      valuation_tuple_compatibility.alg_of_size_normalized_eval hT h_loc_21843 hΦ₁ hb (polynomial_condition_mono_3 hb1 hp)
    have h_ne_zero_572 : aeval x (σ i₀) ≠ 0 := by
      have hs := hsize o (by rw [h_loc_23709]; exact one_ne_zero) _ (sized_unit_family ⟨σ' i₀, h_arg_6706 i₀, hσ' i₀⟩)
      have h_loc_11991 : (fun l => ξ l / ξ o) = ξ := funext fun l => by rw [h_loc_23709, div_one]
      rw [h_loc_11991] at hs
      rw [← h_loc_14846]
      exact (hD _ (alg_111 h_mem_2364 hs)).2 hi₀
    have h_loc_84 : ∀ b, x b ≠ 0 → ξ b ≠ 0 ∧ ∀ l, ξ l / ξ b ∈ block_witt_lift.A ∧ block_witt_lift.val (ξ l / ξ b) = x l / x b := by
      intro b hxb
      have h_mem_1352 : ξ b ≠ 0 := fun h0 => hxb (by simpa using hspec (X b) (by simpa using h0))
      refine ⟨h_mem_1352, fun l => ?_⟩
      have hA : ξ l / ξ b ∈ block_witt_lift.A := hmem _ (by rw [← finite_prime_condition_of_max_valuation_diff]; exact valuation_tuple_compatibility.alg_of_size_selected_ratio hT hΦ h_mem_1352 l)
      refine ⟨hA, ?_⟩
      have hm := generating_point_field_extension_condition.residue_congr_mul block_witt_lift hA (h_mem_2277 b)
      rw [div_mul_cancel₀ _ h_mem_1352, h_ne_zero_49, h_ne_zero_49] at hm
      rw [eq_div_iff hxb]
      exact hm.symm
    have h_ne_zero_44 : ∀ b, x b ≠ 0 → ∀ i, block_witt_lift.val (aeval (fun l => ξ l / ξ b) (σ i)) =
        aeval (fun l => x l / x b) (σ i) := fun b hxb i => by
      obtain ⟨-, hc⟩ := h_loc_84 b hxb
      rw [← hσ' i, (specialize_base_scalar block_witt_lift h_loc_5377 h_loc_5400 _ (fun l => (hc l).1) (σ' i)).2]
      exact congrArg (fun f => aeval f (specialise_1 θ (σ' i))) (funext fun l => (hc l).2)
    obtain ⟨T₀, S, bounded_weighted_family_estimate, hT₀, hS, hsplit⟩ := generating_point_field_extension_condition.approximate_translation_weight_bound ω σ hσ x hxo i₀ h_ne_zero_572
    have h_exists_126 := h_arg_1371 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ h_loc_5482 ι' σ e hσ (hcard.trans lift_compatibility_of_intertwining) h_mem_537
      hno F block_witt_lift hD' T₀
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero h_ne_208)
    have h_loc_5318 : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, generating_point_field_extension_condition.aeval_smul_of_is_homogeneous (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero h_ne_208))
    have h_loc_11801 : ω.filtered_finite_place_log_norm_sum x = ω.filtered_finite_place_log_norm_sum z := by
      rw [hxs]
      exact generating_point_field_extension_condition.coordinate_height_smul ω z (inv_ne_zero h_ne_208)
    have h_cont_24 : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.filtered_finite_place_log_norm_sum z := by
      have h := ArithmeticExtensions_2.finite_place_comparison_of_empty_support ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      rw [← h_loc_11801]
      exact e1.symm.le.trans (by convert h)
    simp only [finite_place_height, HomogeneousCoefficientSystem.system_height, h_ne_zero_49, h_loc_14846, h_loc_5400, finite_prime_condition_of_max_valuation_diff, Fintype.sum_unique] at h_exists_126
    rw [hhx, h_loc_11801] at h_exists_126
    rw [hhx, h_loc_5318] at hsplit
    set AnalyticParametrization : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ x b ≠ 0 with hBs
    have h_loc_13642 : ∀ w ∈ S, bounded_weighted_family_estimate w ∈ AnalyticParametrization := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
    set cocharacter_continuity_condition : ℝ := ω.system_height G (G^[3] g) (fun _ : Unit => block_witt_lift.val (algebraMap k K θ)) fun l => block_witt_lift.val (ξ l) with h_le_4120
    have hint : ∀ b ∈ AnalyticParametrization, ∑ w ∈ S.filter (fun w => bounded_weighted_family_estimate w = b),
        -Real.log (⨆ i, w (aeval (fun l => x l / x (bounded_weighted_family_estimate w)) (σ i))) ≤ cocharacter_continuity_condition := by
      intro b hb
      obtain ⟨hΛ, hxb⟩ := (Finset.mem_filter.1 hb).2
      obtain ⟨h_mem_1352, hc⟩ := h_loc_84 b hxb
      have hI := h_loc_16411 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ b hΛ h_mem_1352 ι' σ (hcard.trans lift_compatibility_of_intertwining)
        (fun i => hsize b h_mem_1352 _ (sized_unit_family ⟨σ' i, h_arg_6706 i, hσ' i⟩))
        (generating_point_field_extension_condition.homogeneous_coefficient_system_bound_1 ω hρ hg.1 Φ h_mem_2244 hΛ h_mem_1352) F block_witt_lift hD' (S.filter fun w => bounded_weighted_family_estimate w = b)
        (fun w hw l => by
          obtain ⟨h_loc_23872, h_loc_8932⟩ := Finset.mem_filter.1 hw
          rw [(hc l).2, ← h_loc_8932]
          exact (hS w h_loc_23872).2.2.1 l)
      refine le_of_eq_of_le (Finset.sum_congr rfl fun w hw => ?_) hI
      rw [(Finset.mem_filter.1 hw).2]
      simp only [h_ne_zero_44 b hxb]
    have h_mem_2436 : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (bounded_weighted_family_estimate w)) (σ i))) ≤ (r + 1) * cocharacter_continuity_condition := by
      rw [← Finset.sum_fiberwise_of_maps_to h_loc_13642]
      refine (Finset.sum_le_sum hint).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h_ne_zero_1085 : 0 ≤ cocharacter_continuity_condition := by
        have a1 := logHeight_nonneg (fun l => block_witt_lift.val (ξ l))
        have a2 := ω.coordinate_height_nonneg (fun l => block_witt_lift.val (ξ l))
        have a3 : 0 ≤ ∑ _j : Unit, logHeight₁ (block_witt_lift.val (algebraMap k K θ)) :=
          Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
        have hL' := HomogeneousCoefficientSystem.one_le_one_add_log_discr F
        simp only [h_le_4120, HomogeneousCoefficientSystem.system_height]
        exact add_nonneg (add_nonneg (mul_nonneg (by positivity) a1) (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg a2 a3))) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      have h_loc_9729 : (AnalyticParametrization.card : ℝ) ≤ r + 1 := by
        have : AnalyticParametrization.card ≤ r + 1 := (Finset.card_le_univ AnalyticParametrization).trans (by simp)
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right h_loc_9729 h_ne_zero_1085
    have h_loc_6650 : cocharacter_continuity_condition = 1 / ((G^[3] g : ℕ) + 1 : ℝ) * logHeight z +
        (G^[4] g : ℕ) * (ω.filtered_finite_place_log_norm_sum z + logHeight₁ (algebraMap k F θ)) +
        (G (G^[3] g + finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
      simp only [h_le_4120, HomogeneousCoefficientSystem.system_height, h_ne_zero_49, h_loc_5400, finite_prime_condition_of_max_valuation_diff, Fintype.sum_unique]
      rw [hhx, h_loc_11801]
    rw [h_loc_6650] at h_mem_2436
    exact coordinate_representation_binop (n := G^[4] g) (g₂ := G^[3] g) (Gg := G g) (PairedRepresentationBounds := G (G^[3] g + finrank ℚ F)) (A := G' g)
      (B := faltings_coset_bound G' g (finrank ℚ F)) (d := finrank ℚ F) h_loc_21209 h_loc_13604 h_loc_13520 (by unfold faltings_coset_bound; exact h_arg_408) h_loc_20866 hbc hL
      (log_height_ratio_le_1 hT hlo_122.2.1 F) (zero_le_logHeight₁ _) h_cont_24 h_exists_126 h_mem_2436 hsplit

end Corollaries_1.LogCotangent_1.height_bound_of_growth_duality
