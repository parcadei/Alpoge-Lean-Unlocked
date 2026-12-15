module

public import P.RootEnumerationApply_M23677
public import P.UltrascaleEpsilonEstimate_M44416
public import P.LeRpowInvOfPowLe_M70506
public import P.UniformExponentialScaleBound_M99222
public import P.WeightedErrorScaleBound_M03405
public import P.CardEquivariantDomainMapLe_M98020
public import P.SmulSumFamilyComparison_M97532
public import P.WeightedSumLeOfMargin_M06181
public import P.ExistsChartForParameterFiber_M97304
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

namespace NonnegativeLogBounds_1

theorem exists_residue_cell_transfer {w : FlatUltrafilterModel} {sc : RationalUltrascale} {q : ℕ} [NeZero q] {σ : Type}
    {F F' : σ → ℕ → ℝ → ℝ≥0} (hF : F = F') (ζ : ∀ α, ResidueCellEstimate w sc q (F α)) (hζ : ∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) :
    ∃ ζ' : ∀ α, ResidueCellEstimate w sc q (F' α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ' α)) ∧
      (fun α => (ζ' α).toInv_100) = fun α => (ζ α).toInv_100 := by
  subst hF
  exact ⟨ζ, hζ, rfl⟩

end NonnegativeLogBounds_1


theorem exists_residue_scale_constants (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (q q' q₁ : ℕ) [NeZero q] [NeZero q'] [NeZero q₁] (admissible_parameter_pair : ℕ)
      (D R o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) → 1 ≤ r →
    r ≤ m → (m : ℝ) ≤ sc.n → residue_family_bound η m g → 0 < η → η ≤ 1 / 10000 → Nonempty G → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ q₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log q) * Real.log sc.T) *
      (2 / 5 * h) ≤ admissible_parameter_pair → (admissible_parameter_pair : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : UniformModulusBoxApproximation w sc h η (G × Fin κ) g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ ζ₁ : ∀ α : (G × Fin κ) × Fin (r + 1), ResidueCellEstimate w sc q₁ ((root_enumeration_1 r η ⌊Real.log ε₁ / η⌋ α.2).concatenate_intervals h η),
      (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ₁ α)) →
      Le combine_residue_families_1 (residue_box_family r S.st.y q' (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair)
        (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 (1 / 2)) (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (ζ₁ α).toInv_100)))
        ((C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 9) *
          Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)))) := by
  obtain ⟨c₀, hTS⟩ := hT
  obtain ⟨C₁, hC₁, h_loc_1031⟩ := NonnegativeLogBounds_1.finite_residue_family_estimate
  refine ⟨max c₀ 20, fun ce hce => ?_⟩
  have h_le_1497 : c₀ ≤ ce := le_of_max_le_left hce
  have h_le_1902 : 20 ≤ ce := le_of_max_le_right hce
  obtain ⟨differentiability_condition_6, differential_continuity_condition_35, eq_zero_of_forall_lie_eq_zero, h_loc_9550⟩ := hTS ce h_le_1497
  obtain ⟨cG, h_loc_9531⟩ := NonnegativeLogBounds_1.ultrascale_epsilon_estimate c₀ eq_zero_of_forall_lie_eq_zero
  obtain ⟨h_arg_4840, h_exists_23⟩ := NonnegativeLogBounds_1.exists_rank_scale_threshold differential_continuity_condition_35 eq_zero_of_forall_lie_eq_zero
  obtain ⟨analytic_matrix_data, h_arg_6516, cN, hN⟩ := NonnegativeLogBounds_1.uniform_exponential_scale_bound differential_continuity_condition_35 eq_zero_of_forall_lie_eq_zero
  obtain ⟨extend_local_section, block_matrix_complexity_bound, hE⟩ := NonnegativeLogBounds_1.weighted_error_scale_bound differentiability_condition_6 differential_continuity_condition_35 C₁
  obtain ⟨C, integral_finset, h_le_6892, h_le_1955, hCE⟩ : ∃ C : ℝ, 1 ≤ C ∧ C₁ ≤ C ∧ analytic_matrix_data ≤ C ∧ extend_local_section ≤ C :=
    ⟨max (max (max C₁ analytic_matrix_data) extend_local_section) 1, le_max_right _ _,
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  obtain ⟨pre_100, hI⟩ := h_loc_1031 C h_le_6892 ce
  obtain ⟨c, combine_polynomial_atlases, h_loc_13345, hle_103, h_loc_15537, h_mem_2316⟩ : ∃ c : ℕ, cG ≤ c ∧ h_arg_4840 ≤ c ∧ cN ≤ c ∧ block_matrix_complexity_bound ≤ c ∧ pre_100 ≤ c :=
    ⟨cG + h_arg_4840 + cN + block_matrix_complexity_bound + pre_100, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨C, integral_finset, c, ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ q q' q₁ _ _ _ admissible_parameter_pair D R o ε U δ hS hSt hr1 hrm hmn hlo_138 hlt_103 h_le_3447 h_loc_18931 hε0
    congruent_one_pow h_le_7869 hκ hlo_172 h_loc_3603 h_arg_6969 h_arg_13046 h_arg_9810 h_le_5079 h_loc_10765 hD0 hD1 hR1 h_le_1001 h_le_1058 prime_bound_le hU S ζ₁ hζ₁
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < sc.T := by linarith
  have h_le_1161 : 0 < h := lt_of_lt_of_le (pow_pos h_loc_18580 c) hS.scale_pow_le_2
  have h_loc_15572 : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card G * κ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have h_lt_1250 : 1 ≤ Fintype.card G := Fintype.card_pos
  obtain ⟨h_loc_22471, transfer_invariant_valuation_predicate, h_mem_1242, h_loc_8429, h_lt_389, h_loc_2635, h_loc_16275, h_le_5658, h_le_4697⟩ :=
    h_loc_9531 c combine_polynomial_atlases ce h_le_1497 h_le_1902 B x Θ sc h η ε₁ _ hS hSt hε0 congruent_one_pow h_le_7869
  obtain ⟨h_loc_3961, h_loc_6687, h_le_1269, h_arg_9109, h_loc_18083, h_loc_16224, theta_pow_le_scale_1, ⟨R₀, h_loc_12370, h_loc_688⟩, h_mem_771, h_loc_5913, h_le_1469, hΛ, h_loc_20499⟩ :=
    h_exists_23 c h_loc_13345 Θ sc h η ε₁ r κ (Fintype.card G) _ hSt h_loc_15572 hr1 h_lt_1250 hε0 congruent_one_pow h_le_7869 hκ hS.scale_pow_le_2
  have h_le_2317 : 1 ≤ q₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  obtain ⟨N, hN1, h_loc_10425, hN2, size_le_theta_pow, polynomial_relations, polynomial_valuation_data⟩ :=
    hN C h_le_1955 c hle_103 sc.T ε₁ κ r q₁ q' h_loc_22210 hε0 congruent_one_pow hr1 h_le_1469 h_le_2317 h_arg_6969 h_arg_13046
  haveI : NeZero N := ⟨by omega⟩
  haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
  have h_loc_10235 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h5 : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by
      have abv_100 := mul_le_mul h1 h4 zero_le_one (by positivity)
      have h7 := mul_le_mul abv_100 h2 zero_le_one (by positivity)
      simpa using h7
    calc (q' : ℝ) = q' * 1 := (mul_one _).symm
      _ ≤ q' * (3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h5 h3
      _ = q' * 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hlo_172
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith [hSt.ge]
  have h_le_5243 : Real.log N ≤ max Θ differential_continuity_condition_35 := by
    have lie_103 : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log lie_103 (h_loc_10425.trans h_loc_10235)).trans (h_loc_3603.trans (le_max_left _ _))
  set kl : ℕ := ⌈Real.log ε₁⁻¹ / η⌉₊ with exists_compatible_local_transform
  set linear_approximation_filter : ℕ := ⌈Real.log 2 / η⌉₊ with h_loc_10353
  have h_loc_18581 : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  obtain ⟨𝓔, -, hinj, log_height_le_of_size_bound, szp_100⟩ := h_loc_9550 w sc transfer_invariant_valuation_predicate h_loc_2635 h_loc_16275 h_le_5658 h_le_4697 hS.eval_fderiv_eq_sum h_loc_22471 ε₁ (max Θ differential_continuity_condition_35) r κ hε0 congruent_one_pow
    (by rw [h_mem_1242]; linarith) hκ hr1 (hrm.trans (by exact_mod_cast hmn)) h_loc_3961 h_loc_6687 h_le_1269 (hSt.log_growth_bound_1.trans (le_max_left _ _)) h_loc_18083 h_loc_16224 theta_pow_le_scale_1
    (Real.toNNReal (2 / 5 * h)) kl kl linear_approximation_filter le_rfl (by rw [h_loc_8429]) (by rw [h_loc_18581, h_mem_1242, h_lt_389]) (by rw [h_mem_1242])
    (by rw [h_mem_1242]) N hN2 h_le_5243
  obtain ⟨-, -, -, height_linear_forms_le⟩ := szp_100 R₀ (by rw [h_loc_18581]; exact h_loc_12370) (by rw [h_loc_18581]; exact h_loc_688)
  have hF : (fun α : (G × Fin κ) × Fin (r + 1) => (root_enumeration_1 r η ⌊Real.log ε₁ / η⌋ α.2).concatenate_intervals h η) =
      fun α => SignedPairingIdentities.finite_ball_weight_3 transfer_invariant_valuation_predicate kl kl linear_approximation_filter (α.1.2, α.2) :=
    funext fun α => NonnegativeLogBounds_1.root_enumeration_apply transfer_invariant_valuation_predicate h η ε₁ r κ hr1 h_mem_1242 hε0 congruent_one_pow h_lt_389 α.1.2 α.2
  obtain ⟨ζ, h_arg_9444, h_loc_2327⟩ := NonnegativeLogBounds_1.exists_residue_cell_transfer hF ζ₁ hζ₁
  have h_le_7972 : (1 : ℝ) ≤ √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Fintype.card_pos
  have h_loc_22949 : (0 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_loc_5828 : Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ h_loc_20499
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h_loc_4883 : ∀ v : PrimeMeasureTheory.marked_geometric_fiber, FiniteIndexData.wit_102 (Inv_100.smul (Filter.bounded_weighted_family_estimate v)
      (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (replicate_siegel_family r S.st.y)))
      ((admissible_parameter_pair : ℝ) / ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ)) (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    intro v
    rw [h_loc_18581]
    exact hI c h_mem_2316 Θ B x w sc h η m r (G × Fin κ) g q q' admissible_parameter_pair D R o ε U δ hS hSt hr1 hrm hmn hlo_138 hlo_172 h_loc_3603 h_le_5079
      h_loc_10765 hD0 hD1 hR1 ⟨⟨Classical.arbitrary G, ⟨0, by omega⟩⟩⟩ h_le_1001 h_le_1058 prime_bound_le hU S v
  have hle : ∀ v : PrimeMeasureTheory.marked_geometric_fiber, Le (SignedPairingIdentities.equivariant_residue_action (G := G) 𝓔 N)
      (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (replicate_siegel_family r S.st.y))
      (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map ((0 : ℕ) : ℝ≥0) id (Filter.invariant_family_of_fiber (w := w) r v (Filter.domain_weight_vector 𝓔 N)))
      (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) := fun v =>
    FiniteIndexData.family_le_mono (by
      have hl := SignedPairingIdentities.SignedPairingCounts.injective_weight_vector_bound h_loc_22471 v 𝓔 N _ Θ hinj log_height_le_of_size_bound size_le_theta_pow h_loc_10235 h_loc_3603 hSt.ge 0
        (by simpa using h_le_3767) (by simpa using h_mem_771) h_loc_20499 (replicate_siegel_family r S.st.y)
      simpa only [Nat.cast_zero] using hl) (le_mul_of_one_le_right h_loc_22949 h_le_7972)
  have hx := height_linear_forms_le G (fun _ => q') (fun v => complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0
      (replicate_siegel_family r S.st.y)) (fun _ => 0) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) (Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ))) _ 0
    h_loc_5913 h_loc_5828 hΛ (fun _ => by simp only [Nat.cast_zero]; exact le_max_of_le_left h_le_3767) (fun _ => size_le_theta_pow)
    (fun v => complex_period_condition.analytic_bounds_coordinate_factor (q' := fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 _ le_rfl) admissible_parameter_pair
    (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) h_loc_4883 hle q₁ polynomial_relations polynomial_valuation_data ζ h_arg_9444
  have h2 := FiniteIndexData.le_smul hx ((10 * r : ℝ≥0)⁻¹)
  have hr0 : (r : ℝ≥0) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have ha : (10 * r : ℝ≥0)⁻¹ * (5 * r + SignedPairingIdentities.sum_eq_zero_of_moments_eq_zero fun _ : PrimeMeasureTheory.marked_geometric_fiber => ((0 : ℕ) : ℝ≥0)) = 1 / 2 := by
    simp only [SignedPairingIdentities.sum_eq_zero_of_moments_eq_zero, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    field_simp
    ring
  have hb : (10 * r : ℝ≥0)⁻¹ * (5 * r) = 1 / 2 := by
    field_simp
    ring
  have h3 := FiniteIndexData.le_of_square_corner_bounds h2 (NonnegativeLogBounds_1.smul_sum_family_comparison _ _ _ _ _ ha hb _)
  rw [h_loc_2327] at h3
  refine FiniteIndexData.family_le_mono h3 ?_
  have ha0 : (0 : ℝ) ≤ (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have harnack_imaginary_part : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
    rw [NNReal.coe_inv]
    push_cast
    apply inv_le_one_of_one_le₀
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  exact hE C hCE c h_loc_15537 sc Θ r ε₁ o _ _ hSt.ge hSt.pow_le hr1 hε0 h_le_1001 (Nat.cast_nonneg _) ha0 harnack_imaginary_part

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition
