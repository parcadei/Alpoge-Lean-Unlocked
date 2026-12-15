import P.AdmissibleScale_M54950
import P.EventuallySiegelFamilyEstimate_M71891

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.polynomial_point_condition MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite)

private theorem inv_pow_six_le_residue {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ real_residue_estimate t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [real_residue_estimate, pow_succ, div_eq_mul_inv]
  gcongr

private theorem residue_le_inv_pow_five {t : ℝ} (ht : 1 ≤ t) : real_residue_estimate t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem residue_field_condition_of_prime_congruence : residue_field_of_prime_congruence := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide local_measure_eq hj hz hzJ hε₁ hε₂ h_le_6526 h_loc_679 h₁ h₂
  have ok := wide.ok
  have dependent_of_height_axioms := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, h_loc_874⟩ := w_arith.Pri_100.exists_eventual_arithmetic_bound (n := n) hA h₀ 4 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in w_arith.Pri_100.valuation_bound_of_canonical_data, P s) → P s := fun h => w_arith.Pri_100.eventually_iff_affine_relations.1 h s ok
  have h_loc_874 := ev h_loc_874
  have h_mem_558 := ev (w_arith.Pri_100.shifted_exponentials_ne n (C₀ := 10) (by omega))
  have hloc := ev (w_arith.Pri_100.dense_prime_measure_estimate n h₀ 1 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)))
  have lie_representation_subquotient := ev (w_arith.Pri_100.encoding_size_of_weight_bound n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := 10) (by omega))
  obtain ⟨-, h_le_7000⟩ := ev w_arith.Pri_100.eventually_scaled_lower_bound
  have hti := ev (w_arith.Pri_100.eventually_scale_multiple_le 8 6 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev w_arith.Pri_100.eventually_pos_and_antitone
  have hκ := ev (w_arith.Pri_100.aeval_bind_of_aeval_eq 2 7 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (by omega))
  have h_loc_1392 := ev (w_arith.Pri_100.eventually_mul_pow_le_scale 2 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)))
  obtain ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ := ev w_arith.Pri_100.eventually_scale_bounds
  have h_loc_19350 := ev (w_arith.Pri_100.eval_threshold_atom 16 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.lambda_pow_le_scale (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  have blo_104 : 16 ≤ s.J := h_loc_19350.trans (core_of_structural_hypotheses.trans h_le_2706)
  obtain ⟨hQ, -, exh_100⟩ := scale_index_log_bounds (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.EquivariantPeriodMap j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => period_map_at_one _ j
  have zero : ∀ p, (𝒮 p).T.EquivariantPeriodMap j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [Tow_100.EquivariantPeriodMap, cone_interpolate]
  set k := exists_balanced_sum_decomposition (hom_200 s) + 2 with hk
  have product_mem_shifted_level := exp_satisfies_measure_bound (J := s.J) (z := z / 2 + s.FinitePlacePairing n 10) (by linarith) (by linarith) 0
  have sY := exp_satisfies_measure_bound (J := s.J) (z := z - Real.log (nat_floor_exp_half z)) (by linarith) (by linarith) 1
  obtain ⟨witt_pullback, hg, hle_121⟩ := h_mem_558 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have exists_compatible_local_transform : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ hom_200 s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ hom_200 s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, exists_balanced_sum_decomposition, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (prime_ideal_extension_step k v) (by
    simpa [prime_ideal_extension_step] using (Nat.cast_le.2 v.2.le).trans exists_compatible_local_transform)
  choose E' hle_121 using hle_121
  choose E₁ E₂ eventually_norm_sub_fderiv_le_second_variable mab_100 hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.EquivariantPeriodMap j 1) ((𝒮 p).T.G j) _ _
    (nat_floor_exp_half z) (E' p) (equivariant_period_map_filtration _ hj m₁) (zero p ▸ equivariant_period_map_filtration _ hj m₀) (period_map_le _ hj m₁) (zero p ▸ period_map_le _ hj m₀) product_mem_shifted_level.exists_column_choice_for_det_product sY.exists_column_choice_for_det_product
    (lie_representation_subquotient z _ (by linarith) witt_pullback) (hle_121 p).1 (hle_121 p).2.1 (hle_121 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ product_mem_shifted_level
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : w_arith.Pri_100.ResidueDerivationData d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ := ⟨_, _, product_mem_shifted_level.exists_column_choice_for_det_product, sY.exists_column_choice_for_det_product, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    eventually_norm_sub_fderiv_le_second_variable, fun p v => filtration_exceptional_set_bound (by linarith) (eventually_norm_sub_fderiv_le_second_variable p) (mab_100 p) (hg v)⟩
  obtain ⟨w, log_height_rat_cast_le_1, h_loc_10644⟩ := fibre (Q := nat_floor_exp_half z) U hA wide local_measure_eq hj hQ (by linarith) hε₁ hε₂ h_le_6526 h_loc_679
  have t1 : 1 ≤ hom_200 s := by linarith
  have h_loc_7277 := inv_pow_six_le_residue t1
  have h_loc_20248 := residue_le_inv_pow_five t1
  have integral_polynomial_hypothesis_of_aux_conditions : (hom_200 s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (hom_200 s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (hom_200 s)⁻¹ ^ 5 ≤ (hom_200 s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have h_le_7388 : 8 * s.inu_100 1 ≤ real_residue_estimate (hom_200 s) := hti.trans h_loc_7277
  have exists_bounded_automorphy_factor_1 : finsum_over_fiber_eq_base_add_ite s * Real.log (nat_floor_exp_half z) ≤ s.lam * s.J :=
    mul_le_mul h_le_7000 (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have h_lt_852 := pos 1
  have hfin := h_loc_874 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * real_residue_estimate (hom_200 s)) _ _ w _ hj m₁ (by linarith) witt_pullback log_height_rat_cast_le_1 ?_ h_loc_10644 hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine w_arith.Pri_100.siegel_estimate_mono hfin le_rfl ?_
    have := add_powers_le_large_power (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using h_loc_1392
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : eval_append_rename_right s 5 = (hom_200 s)⁻¹ ^ 5 := rfl
    linarith

end w_arith.E.PrimeResidueEstimates
