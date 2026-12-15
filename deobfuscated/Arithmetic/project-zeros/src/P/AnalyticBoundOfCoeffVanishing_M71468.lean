module

public import P.HermitianPairingEqTwiceNormSq_M81139
public import P.PolynomialBackwardOrbitOfMatrix_M06294
public import P.ValMono_M81603
public import P.ResidueWeightEqSucc_M71103
public import P.BoundOfDisjointPrimeSupports_M79233
public import P.ExistsMaximalIdealOfValuation_M49636
public import P.EtaleSolutionProductRatio_M96269
public import P.MatrixFamilyPairingComm_M10674
public import P.RankGluedEqMul_M16932
public import P.LogQuadraticBound_M64423
public import P.FieldRangeLeOfRatiosGenerate_M75980

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMeasure_3

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialIntegrals_1 ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem step_indicator_expansion {κ : ℝ} (hκ : 0 < κ) {b local_pair_relation : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * local_pair_relation) (θ x : ℝ) :
    matrix_polynomial_weight κ b local_pair_relation θ x ^ 2 = ∑ i ∈ pair_prime_index_set local_pair_relation b, (2 * (i : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((i : ℝ) - local_pair_relation - θ))).indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨NatBoundIndex, hK⟩ := h_mem_1178
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < b := by exact_mod_cast hb
  have h_loc_16615 : 2 * local_pair_relation / b = NatBoundIndex := by rw [hK]; exact Nat.mul_div_cancel_left NatBoundIndex (by omega)
  have h_loc_5254 : (NatBoundIndex : ℝ) * b = 2 * (local_pair_relation : ℝ) := by
    have : ((2 * local_pair_relation : ℕ) : ℝ) = ((b * NatBoundIndex : ℕ) : ℝ) := by rw [hK]
    push_cast at this; linarith
  have hinj : Set.InjOn (· * b) (Finset.Icc 1 (2 * local_pair_relation / b) : Set ℕ) := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega) h
  unfold pair_prime_index_set
  have h_loc_14752 : Finset.Icc 1 NatBoundIndex = Finset.Ico 1 (NatBoundIndex + 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [Finset.sum_image hinj, h_loc_16615, h_loc_14752, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  set y : ℝ := x / κ + local_pair_relation + θ with hy
  set m : ℝ := min (max y 0) (2 * (local_pair_relation : ℝ)) with hm
  set k : ℤ := ⌊m / b⌋ with hk
  have hm0 : 0 ≤ m := le_min (le_max_right _ _) (by positivity)
  have h_loc_23855 : m ≤ 2 * (local_pair_relation : ℝ) := min_le_right _ _
  have matrix_comparison_of_local_data : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg hm0 analytic_polynomial_condition_of_special_linear.le)
  have h_le_8571 : k ≤ NatBoundIndex := by
    rw [hk, Int.floor_le_iff]
    have : m / b ≤ NatBoundIndex := by rw [div_le_iff₀ analytic_polynomial_condition_of_special_linear]; linarith
    push_cast; linarith
  have h_le_3629 : matrix_polynomial_weight κ b local_pair_relation θ x = b * k := rfl
  have key : ∀ t ∈ Finset.range NatBoundIndex, (2 * (((1 + t) * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - local_pair_relation - θ))).indicator (fun _ => (1 : ℝ)) x =
      if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0 := by
    intro t ht
    have backward_orbit_weight_2 : t < NatBoundIndex := Finset.mem_range.1 ht
    have hc0 : (0 : ℝ) < ((1 + t : ℕ) : ℝ) * b := by positivity
    have hcR : ((1 + t : ℕ) : ℝ) * b ≤ 2 * (local_pair_relation : ℝ) := by
      rw [← h_loc_5254]
      have : ((1 + t : ℕ) : ℝ) ≤ NatBoundIndex := by exact_mod_cast (by omega : 1 + t ≤ NatBoundIndex)
      exact mul_le_mul_of_nonneg_right this analytic_polynomial_condition_of_special_linear.le
    have hiff : x ∈ Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - local_pair_relation - θ)) ↔ (t : ℤ) < k := by
      rw [Set.mem_Ici]
      have e1 : κ * ((((1 + t) * b : ℕ) : ℝ) - local_pair_relation - θ) ≤ x ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hy]
        push_cast
        constructor
        · intro h
          have := (le_div_iff₀ hκ).2 (by linarith : ((1 + (t : ℝ)) * b - local_pair_relation - θ) * κ ≤ x)
          linarith
        · intro h
          have h' : (1 + (t : ℝ)) * b - local_pair_relation - θ ≤ x / κ := by linarith
          have := (le_div_iff₀ hκ).1 h'
          linarith
      have e2 : (t : ℤ) < k ↔ ((1 + t : ℕ) : ℝ) * b ≤ m := by
        rw [hk, Int.lt_iff_add_one_le, Int.le_floor, le_div_iff₀ analytic_polynomial_condition_of_special_linear]
        push_cast
        constructor <;> intro h <;> linarith
      have spe_100 : ((1 + t : ℕ) : ℝ) * b ≤ m ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hm, le_min_iff, le_max_iff]
        constructor
        · rintro ⟨h | h, -⟩
          · exact h
          · linarith
        · intro h
          exact ⟨Or.inl h, hcR⟩
      rw [e1, e2, spe_100]
    by_cases h : (t : ℤ) < k
    · rw [Set.indicator_of_mem (hiff.2 h), if_pos h]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (fun hx => h (hiff.1 hx)), if_neg h]
      ring
  rw [Finset.sum_congr rfl key]
  set norm_lt_one_of_trace_bounds : ℕ := k.toNat with analytic_bound_of_normalizer_reduction
  have h_loc_15947 : (norm_lt_one_of_trace_bounds : ℤ) = k := Int.toNat_of_nonneg matrix_comparison_of_local_data
  have h_le_2813 : norm_lt_one_of_trace_bounds ≤ NatBoundIndex := by omega
  rw [← Finset.sum_range_add_sum_Ico _ h_le_2813]
  have h1 : ∑ t ∈ Finset.range norm_lt_one_of_trace_bounds, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) =
      ∑ t ∈ Finset.range norm_lt_one_of_trace_bounds, ((((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2) :=
    Finset.sum_congr rfl fun t ht => if_pos (by have := Finset.mem_range.1 ht; omega)
  have h2 : ∑ t ∈ Finset.Ico norm_lt_one_of_trace_bounds NatBoundIndex, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (by have := (Finset.mem_Ico.1 ht).1; omega)
  rw [h1, h2, add_zero, Finset.sum_range_sub (fun t : ℕ => ((t : ℝ) * b) ^ 2) norm_lt_one_of_trace_bounds, h_le_3629]
  have : ((norm_lt_one_of_trace_bounds : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast h_loc_15947
  rw [this]
  push_cast
  ring

theorem polynomial_matrix_eq {κ : ℝ} (hκ : 0 < κ) {b local_pair_relation : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * local_pair_relation) {θ a : ℝ}
    (h0 : -κ * ((local_pair_relation : ℝ) + θ) ≤ a) (h1 : a < κ * ((local_pair_relation : ℝ) + b - θ)) :
    polynomial_scale_function κ b local_pair_relation θ a = matrix_polynomial_weight κ b local_pair_relation θ a := by
  obtain ⟨NatBoundIndex, hK⟩ := h_mem_1178
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < b := by exact_mod_cast hb
  have h_loc_5254 : (b : ℝ) * NatBoundIndex = 2 * (local_pair_relation : ℝ) := by
    have : ((2 * local_pair_relation : ℕ) : ℝ) = ((b * NatBoundIndex : ℕ) : ℝ) := by rw [hK]
    push_cast at this
    linarith
  unfold polynomial_scale_function matrix_polynomial_weight
  set y : ℝ := a / κ + local_pair_relation + θ with hy
  have hy0 : 0 ≤ y := by
    have : -((local_pair_relation : ℝ) + θ) ≤ a / κ := by
      rw [le_div_iff₀ hκ]
      linarith
    linarith
  have hy1 : y < 2 * (local_pair_relation : ℝ) + b := by
    have : a / κ < (local_pair_relation : ℝ) + b - θ := by
      rw [div_lt_iff₀ hκ]
      linarith
    linarith
  rw [max_eq_left hy0]
  rcases le_or_gt y (2 * (local_pair_relation : ℝ)) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le]
    have hR : 2 * (local_pair_relation : ℝ) / b = NatBoundIndex := by
      rw [← h_loc_5254]
      field_simp
    have hfl : ⌊y / b⌋ = ⌊2 * (local_pair_relation : ℝ) / b⌋ := by
      rw [hR, Int.floor_natCast, Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ analytic_polynomial_condition_of_special_linear]
        push_cast
        linarith
      · rw [div_lt_iff₀ analytic_polynomial_condition_of_special_linear]
        push_cast
        linarith
    rw [hfl]

theorem shifted_step_estimate (hM : M.paired_integrals_eq_diagonal = 1) (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b local_pair_relation : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * local_pair_relation) {θ : ℝ} (hθ : 0 ≤ θ) (h_loc_12994 : θ < b)
    (htop : ∀ x ≤ -κ * ((local_pair_relation : ℝ) - b), c.step x = SaturatedSiegelFamilyData.const ⊤)
    (hbot : ∀ x > κ * ((local_pair_relation : ℝ) - b), c.step x = SaturatedSiegelFamilyData.const ⊥) (q : ℕ) :
    isi_100 (hermitian_pairing_eq_twice_norm_sq c g hg hκ b local_pair_relation θ q) ^ 2 = q * model_sequence_weight local_pair_relation b (fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ))) := by
  set x : Mri_100 (M.Sub (Fin q)) := c.exists_glued_residue_data g hg q with hx
  haveI : MeasureTheory.IsFiniteMeasure (Mri_100.theta_add_two_smul x x) := (Mri_100.torsion_lattice_criterion x x).choose_spec.1
  haveI : MeasureTheory.IsFiniteMeasure x.exists_computable_theta_level := by unfold Mri_100.exists_computable_theta_level; infer_instance
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < b := by exact_mod_cast hb
  have exists_square_parameter_configuration : ∀ y, x.step y = (c.step y).exists_glued_residue_data g q := fun y => IsCompleteFiltration.step_eq_1 _ _
  have hlo : -κ * ((local_pair_relation : ℝ) + θ) ≤ -κ * ((local_pair_relation : ℝ) - b) := by nlinarith [mul_nonneg hκ.le hθ]
  have hhi : κ * ((local_pair_relation : ℝ) + b - θ) > κ * ((local_pair_relation : ℝ) - b) := by
    nlinarith [mul_pos hκ (by linarith : (0 : ℝ) < 2 * b - θ)]
  have hei_109 : x.exists_computable_theta_level.real (Set.Iio (-κ * ((local_pair_relation : ℝ) + θ))) = 0 := by
    rw [Mri_100.measure_below_eq_total_sub_step, Fin_101.val_eq_ratio_multiplier, exists_square_parameter_configuration, htop _ hlo, weighted_atlas_transform.SaturatedSiegelFamilyData.rank_glued_eq_mul _ hg, SaturatedSiegelFamilyData.const_rank_eq, Fin_101.rank_top_eq_card,
      Fin_101.paired_diagonal_sub_eq, Fintype.card_fin, Fintype.card_unit, hM]
    ring
  have h_loc_13721 : x.exists_computable_theta_level.real (Set.Ici (κ * ((local_pair_relation : ℝ) + b - θ))) = 0 := by
    rw [Mri_100.measure_ici_eq_step, Fin_101.val_eq_ratio_multiplier, exists_square_parameter_configuration, hbot _ hhi, weighted_atlas_transform.SaturatedSiegelFamilyData.rank_glued_eq_mul _ hg, SaturatedSiegelFamilyData.const_rank_eq, Fin_101.bottom_weight_eq_zero,
      mul_zero]
  have h_loc_13536 : x.exists_computable_theta_level (Set.Iio (-κ * ((local_pair_relation : ℝ) + θ)) ∪ Set.Ici (κ * ((local_pair_relation : ℝ) + b - θ))) = 0 :=
    MeasureTheory.measure_union_null
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 hei_109)
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 h_loc_13721)
  have hnot : ∀ᵐ a ∂x.exists_computable_theta_level, a ∉ Set.Iio (-κ * ((local_pair_relation : ℝ) + θ)) ∪ Set.Ici (κ * ((local_pair_relation : ℝ) + b - θ)) := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using h_loc_13536
  have hae : ∀ᵐ a ∂x.exists_computable_theta_level, polynomial_scale_function κ b local_pair_relation θ a ^ 2 = matrix_polynomial_weight κ b local_pair_relation θ a ^ 2 := by
    filter_upwards [hnot] with a ha
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ici, not_or, not_lt] at ha
    rw [polynomial_matrix_eq hκ hb h_mem_1178 ha.1 (not_le.1 ha.2)]
  have hmeas : Measurable (polynomial_scale_function κ b local_pair_relation θ) := (polynomial_backward_orbit_pair hκ b local_pair_relation θ).1.measurable
  rw [Mri_100.norm_sq_eq_integral_sq, hermitian_pairing_eq_twice_norm_sq, Mri_100.IntegralBounds_1.comp_level_eq_map,
    MeasureTheory.integral_map hmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable,
    MeasureTheory.integral_congr_ae hae]
  simp_rw [step_indicator_expansion hκ hb h_mem_1178 θ]
  rw [MeasureTheory.integral_finset_sum _ fun i _ =>
    ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul _]
  unfold model_sequence_weight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_const _ measurableSet_Ici,
    Mri_100.measure_ici_eq_step, smul_eq_mul, mul_one, Fin_101.val_eq_ratio_multiplier, exists_square_parameter_configuration, weighted_atlas_transform.SaturatedSiegelFamilyData.rank_glued_eq_mul _ hg]
  beta_reduce
  ring

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMeasure_3

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem analytic_bound_of_coeff_vanishing (hM : M.paired_integrals_eq_diagonal = 1) (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b local_pair_relation : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * local_pair_relation) {θ : ℝ} (hθ : 0 ≤ θ) (h_loc_12994 : θ < b)
    (htop : ∀ x ≤ -κ * ((local_pair_relation : ℝ) - b), c.step x = SaturatedSiegelFamilyData.const ⊤)
    (hbot : ∀ x > κ * ((local_pair_relation : ℝ) - b), c.step x = SaturatedSiegelFamilyData.const ⊥) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q) (subspace_complexity_filtration (0 : M.F) q) ≤
        √(q : ℝ) * (√(model_sequence_weight local_pair_relation b (fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ)))) + ε q) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, fun q _ => ?_⟩
  rw [add_zero, ← Real.sqrt_mul (Nat.cast_nonneg q)]
  have hd : dist (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q) (subspace_complexity_filtration (0 : M.F) q) = isi_100 (hermitian_pairing_eq_twice_norm_sq c g hg hκ b local_pair_relation θ q) := by
    rw [dist_comm]
    exact dist_add_right_1 _ _
  rw [hd]
  exact (le_abs_self _).trans
    (Real.abs_le_sqrt (ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMeasure_3.shifted_step_estimate hM c hg hκ hb h_mem_1178 hθ h_loc_12994 htop hbot q).le)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial
