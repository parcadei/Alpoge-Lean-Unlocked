module

public import P.CubicSplittingHeightData_M91463
public import P.UltrascaleParameterBounds_M71440
public import P.SqrtSumConstMulSqrtSq_M69331
public import P.ValuationComparisonOfLinearForms_M42529
public import P.ExistsRootCertificateThreshold_M94518
public import P.ExistsUltrascaleConstants_M48649
public import P.BijectiveCombineResidues_M09493
public import P.CubicHeightParameterBound_M77872
public import P.ResidueProfileOfLargeModulus_M44702
public import P.LeCongrOnUniformizations_M08787
public import P.TranslateCoordinatesBijective_M57399
public import P.ProfileSelfLe_M68962
public import P.NormLeDistAddNorm_M65007
public import P.RescaledIntervalsEqMin_M75229
public import P.SiegelUniformizationFstOfProd_M67785
public import P.AnalyticMatrixBoundsMono_M00916
public import P.ExistsBoundAfterMatrixMap_M59365
import P.DistEqCoordinateDist_M25890

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

theorem cubic_splitting_height_bound_1 {ce c : ℕ} {Θ B x : ℝ} {sc : RationalUltrascale} {h η : ℝ} {n m r : ℕ} {σ : Type} [Fintype σ]
    {N' eq eq₂ q₃ : ℕ} {k₀ : ℤ} {a b : σ → RootEnumerationCertificate} {D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ}
    (H : CubicSplittingHeightData ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em) :
    UltrascaleStepBounds ce c Θ B x sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq (double_root_certificate a) (sum_coordinate_modulus σ eq eq₂) U := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_loc_5346 : ((2 : ℝ) ^ eq₂) ≤ 2 ^ eq :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) H.secondary_pow_mul_le_main
  have hle : eq₂ ≤ eq := by
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hc
    linarith
  refine ⟨H.exists_normal_closure_valuations, H.n_eq, H.step, ⟨Sum.inl H.nonempty.some⟩, ?_, H.eight_le_level, H.period_index_le_exp, H.nat_abs_le_level_bound, ?_, ?_, ?_, H.measure_eq_1, H.eta_le_inv_log_cube, H.log_growth_le, H.hundred_le_u_of_scale_separation⟩
  · rw [Fintype.card_sum]
    push_cast
    linarith [H.step.names]
  · rintro (α | α)
    · exact ResidueWeights_2.FiniteWeightedSums.affine_relation_scale_root (H.box_parametrization_affine_relations α) _
    · exact ResidueWeights_2.FiniteWeightedSums.rescale_affine_relations_1 (H.box_parametrization_affine_relations α) _
  · rintro (α | α)
    · exact hle
    · exact le_rfl
  · rintro (α | α)
    · exact H.volume_le_secondary_pow
    · exact H.volume_le_secondary_pow.trans h_loc_5346

theorem exists_uniform_modulus_threshold_1 (hH : galois_field_measure_condition) : ∃ (h_arg_3977 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → RootEnumerationCertificate) (D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ModularRootFamilyData w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds h_arg_11968
      em →
    Nonempty (RationalBoxApproximation_1 w sc h η (σ × Fin N') (2 ^ eq₂) q₃ (fun α => root_certificate_sub_const (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, RootEnumerationCertificate.wt (rescale_root_certificate (a α) (1 / 2)) η m 0 (integer_scale η)) * (eq * Real.log 2)) +
        C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')))
      (C * e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9)
      (δ₁ + prime_power_residue_family_condition.neg_mul_error_bound sc 9) WeightedIrreducibilityBounds (C * N' * (h_arg_11968 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨c₀, h_le_487⟩ := CutOutInWeight_1.invariant_projector_estimate hH
  obtain ⟨h_arg_5780, h_le_8075⟩ := root_enumeration_bound c₀
  obtain ⟨h_arg_7824, h_mem_2078⟩ := exists_root_certificate_threshold hH c₀
  obtain ⟨h_arg_6316, C, finite_group_eq, -, h_loc_4948⟩ := exists_ultrascale_constants c₀ 2
  refine ⟨h_arg_5780 + h_arg_7824 + h_arg_6316, C, by linarith, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := h_le_8075 ce (by omega)
  obtain ⟨c₂, blo_104⟩ := h_mem_2078 ce (by omega)
  obtain ⟨c₄, hN⟩ := h_loc_4948 ce (by omega)
  refine ⟨c₁ + c₂ + c₄, ?_⟩
  intro Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H s
  have weighted_atlas_transform := cubic_splitting_height_bound_1 H
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hh : 0 < h := lt_of_lt_of_le (by positivity) H.exists_normal_closure_valuations.scale_pow_le_2
  have hη : 0 < η := H.inv_sq_pos
  have complex_coordinates : η ≤ 1 / 50 := H.scale_eq_4.trans (by norm_num)
  have hβ : (FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)).β = h := by simp [FinitePartition_3.interval_ball_data]
  obtain ⟨h_loc_22471, h_loc_4049, ⟨Ω, h_loc_19247⟩, h_loc_19177⟩ := hR _ (by omega) Θ B x w sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq
    (double_root_certificate a) (sum_coordinate_modulus σ eq eq₂) U hh hη complex_coordinates weighted_atlas_transform
  obtain ⟨h_loc_16021, hM1, hM2, hM3, contains_special_linear_2, h_loc_3603, h5, h_arg_12795, h_loc_13265⟩ := blo_104 _ (by omega) Θ B x w sc h η n m (σ ⊕ σ)
    (Fintype.card σ) N' eq (double_root_certificate a) (sum_coordinate_modulus σ eq eq₂) U weighted_atlas_transform
  have hqf : sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) = fun α => 2 ^ sum_coordinate_modulus σ eq eq₂ α := funext (sum_coordinate_two_pow eq eq₂)
  have h_loc_17421 : ExtendedRiemannHypothesis_1.Frame c₀ sc (FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)) (2 * Θ) (eq * Real.log 2) N'
      (double_root_weight h η a) (sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂)) Ω := by
    rw [hqf]
    exact h_loc_19247
  let J : ∀ α, w.InvariantPairApproximation sc (sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) α) (double_root_weight h η a α) := fun α =>
    Sum.rec (motive := fun α => w.InvariantPairApproximation sc (sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) α) (double_root_weight h η a α))
      (fun β => (h_loc_16021 (Sum.inl β)).some) (fun β => (h_loc_16021 (Sum.inr β)).some) α
  let M : σ ⊕ σ → ℕ := fun α => 2 ^ (sum_coordinate_modulus σ eq eq₂ α + 2 * sc.n)
  have h_loc_21332 : ∀ α, ((sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) α : ℕ) : ℝ) *
      ((FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)).β * sc.T) ^ c₀ ≤ M α := by
    intro α
    rw [hβ, sum_coordinate_two_pow]
    exact hM1 α
  have h_loc_14921 : ∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) α →
      Nonempty (w.InvariantPairApproximation sc Q (double_root_weight h η a α)) := by
    intro α Q _ h1 h2
    rw [sum_coordinate_two_pow] at h2
    exact hM3 α Q h1 h2
  let q' : σ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have h_loc_17531 : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have h_loc_10738 : ∀ i, (q' i : ℝ) * ((FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)).β * sc.T) ^ (2 * c₀) ≤
      sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) := by
    intro i
    rw [hβ, sum_coordinate_two_pow]
    push_cast [q']
    exact h_arg_12795 (Sum.inr i)
  let ζ' : ∀ i, ResidueCellEstimate w sc (q' i) (double_root_weight h η a (Sum.inr i)) := fun i => (h_loc_13265 (Sum.inr i)).choose
  have hζ' : ∀ i (X : characteristic_locus → ZMod (q' i)), siegel_uniformization_1 X →
      |isi_100 ((ζ' i).Y X) ^ 2 - profile_comparison sc.n (double_root_weight h η a (Sum.inr i)) (double_root_weight h η a (Sum.inr i))| ≤
        1 / sc.T := fun i X hX => (h_loc_13265 (Sum.inr i)).choose_spec.norm_sq_eq_step_sum X hX
  obtain ⟨h_arg_13010, h_arg_11793, h_loc_3135, h_loc_11328, h_loc_19040⟩ := s.mab_100
  have hν := cubic_height_parameter_bound ce (c₁ + c₂ + c₄) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em ν H s
  obtain ⟨⟨h_arg_4243, h_arg_13348, h_arg_6138, h_arg_3174, h_arg_5192⟩, ⟨continuity_condition_1, analytic_condition_3, h_arg_14280, h_arg_1667, h_arg_4823, h_arg_1503, h_arg_2726, h_arg_3938⟩, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube, triple_mul_le_cube, continuity_condition_9, h_ne_zero_678, h_le_1824, h_le_14,
    h_arg_4181, h_loc_20936, h_ne_zero_1115, h_arg_9663⟩ := hN _ (by omega) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H q'
    (fun _ => rfl) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T)
    (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) (e + 2 / sc.T) rfl rfl rfl rfl
  have h_lt_762 := cartier_image_repeat_bound (N := N') h_loc_19177 h_arg_13348 h_arg_6138 h_arg_3174 s.rat hν h_arg_5192 h_arg_4243
  have form_nonneg_of_mem := rational_box_error_bound (fun α => (h_arg_13010 α).toInv_100) (fun α => (h_arg_11793 α).toInv_100) N' h_loc_19040
  have h_loc_15676 : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ sum_coordinate_modulus σ eq eq₂ α : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.InvariantPairApproximation sc Q ((double_root_certificate a α).concatenate_intervals h η)) := fun α =>
    ⟨M α, inferInstance, (contains_special_linear_2 α).1, (contains_special_linear_2 α).2.2.2,
      hM3 α (M α) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have hcf : ∀ k : (σ ⊕ σ) × Fin N', SquareCornerBounds (sum_indexed_siegel_family (fun α => (h_arg_13010 α).toInv_100) (fun α => (h_arg_11793 α).toInv_100) N' k)
      ((J k.1).toEquivariantApproximation.toInv_100) (2 / sc.T) := by
    rintro ⟨α | α, i⟩
    · exact (residue_profile_of_large_modulus (q := 2 ^ eq₂) h_loc_22471 (h_loc_3603 (Sum.inl α)) (h_loc_15676 (Sum.inl α)) (h_arg_11793 α) (J (Sum.inl α))).1
    · exact (residue_profile_of_large_modulus (q := 2 ^ eq) h_loc_22471 (h_loc_3603 (Sum.inr α)) (h_loc_15676 (Sum.inr α)) (h_arg_13010 α) (J (Sum.inr α))).1
  have h_mem_733 := SquareCornerBounds.wei_100 hcf
  have hy₀ : ∀ X : characteristic_locus → ∀ k : (σ ⊕ σ) × Fin N', ZMod (sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) k.1), siegel_uniformization_1 X →
      w.WeightedFiberEstimate ((reindex_siegel_family N' s.y).Y X) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) *
        Real.log sc.T) (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) ∧
      dist ((reindex_siegel_family N' s.y).Y X) (w.invariant_pair_value N' J fun k ω => X ω k) ≤
        (e + 2 / sc.T) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) := fun X hX =>
    ⟨h_lt_762 X hX, le_trans (dist_triangle _ _ _) (le_trans (add_le_add (form_nonneg_of_mem X hX) (h_mem_733 X hX)) continuity_condition_9)⟩
  have hI : masked_coefficient_condition_1 w.A := fun ℓ x x' hx hx' => dist_eq_coordinate_dist w.exact ℓ hx hx'
  obtain ⟨bounded_range_condition, h_le_7275, y', -, hnr, exists_log_height_bound_of_monic, h_le_3771, hkp, h_cont_63⟩ := h_le_487 w hI sc (FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η))
    (2 * Θ) (eq * Real.log 2) h_loc_4049 σ σ N' (double_root_weight h η a) (sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂)) Ω h_loc_17421 J M h_loc_21332 hM2 h_loc_14921 q'
    h_loc_17531 h_loc_10738 ζ' hζ' (reindex_siegel_family N' s.y) _ _ _ (e + 2 / sc.T) hy₀ continuity_condition_1 analytic_condition_3 h_arg_14280 (by rw [hβ]; exact h_arg_1667) h_arg_4823 h_arg_1503 h_arg_2726 h_arg_3938
    ((h * sc.T) ^ 2) sc.T (1 / sc.T) h_loc_19177 polynomial_bound_by_sixth_power (by rw [hβ]; exact eight_mul_sq_le_add_three_cube) (by rw [hβ]; exact mixed_sum_le_cube)
  have hlo_101 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := Real.rpow_nonneg (by linarith) _
  have hmn : m ≤ sc.n := by
    have := H.nat_abs_le_level_bound
    rw [← H.n_eq] at this
    exact_mod_cast this
  have h_loc_10488 : ∀ k : σ × Fin N', (root_certificate_sub_const (a k.1) (1 / 2)).AffineRelationSystem m 0 (integer_scale η) := fun k =>
    ResidueWeights_2.FiniteWeightedSums.affine_relation_scale_root (H.box_parametrization_affine_relations k.1) _
  have h_loc_12550 : ∀ k : σ × Fin N', SquareCornerBounds ((J (Sum.inl k.1)).toEquivariantApproximation.toInv_100) ((h_arg_11793 k.1).toInv_100) (2 / sc.T) := fun k =>
    (residue_profile_of_large_modulus (q := 2 ^ eq₂) h_loc_22471 (h_loc_3603 (Sum.inl k.1)) (h_loc_15676 (Sum.inl k.1)) (h_arg_11793 k.1) (J (Sum.inl k.1))).2
  have h_loc_1052 : SquareCornerBounds y' (Inv_100.wei_100 fun k : σ × Fin N' => (h_arg_11793 k.1).toInv_100)
      ((e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) +
        Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2)) := fun X hX =>
    le_trans (dist_triangle _ _ _) (add_le_add (hnr X hX) (SquareCornerBounds.wei_100 h_loc_12550 X hX))
  have h_loc_2765 : prime_power_residue_family_condition.siegel_scale_bounds sc (fun k : (σ ⊕ σ) × Fin N' => double_root_weight h η a k.1) (reindex_siegel_family N' s.y)
      (3 * sc.n * Real.log sc.Y) U δ := by
    rw [concatenate_rescaled_certificates]
    exact pair_map_sum_equiv N' s.abv
  refine ⟨⟨y', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hβ] at exists_log_height_bound_of_monic
    exact cartier_image_condition_mono exists_log_height_bound_of_monic h_le_1824 h_ne_zero_678 h_le_14
  · by_cases hx : ∃ X : characteristic_locus → (Box fun _ : σ × Fin N' => 2 ^ eq₂), siegel_uniformization_1 X
    · obtain ⟨X, hX⟩ := hx
      refine (le_of_eq (siegel_value_eq_of_uniformization y' X hX)).trans ?_
      have e1 := FiniteResidueRing_1.norm_le_dist_add_norm (y'.Y X) ((Inv_100.wei_100 fun k : σ × Fin N' => (h_arg_11793 k.1).toInv_100).Y X)
      have e2 : isi_100 ((Inv_100.wei_100 fun k : σ × Fin N' => (h_arg_11793 k.1).toInv_100).Y X) ^ 2 ≤
          (m + 1) * Fintype.card (σ × Fin N') :=
        ResidueDistribution_4.affine_root_family_bound (q := 2 ^ eq₂) (a := fun k : σ × Fin N' => root_certificate_sub_const (a k.1) (1 / 2))
          pol_110 hh hη complex_coordinates hmn h_loc_10488 (fun k => h_arg_11793 k.1) (fun k => h_loc_11328 k.1) X hX
      have finite_prime_condition_of_max_valuation_diff : isi_100 ((Inv_100.wei_100 fun k : σ × Fin N' => (h_arg_11793 k.1).toInv_100).Y X) ≤
          Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := (le_abs_self _).trans (Real.abs_le_sqrt e2)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have integral_polynomial_hypothesis_of_aux_conditions : Real.sqrt (Fintype.card (σ × Fin N')) ≤ Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
      have eval_zero_combination_eq_sq := Real.sqrt_nonneg ((m + 1) * Fintype.card (σ × Fin N'))
      have spe_100 := (h_loc_1052 X hX).trans h_loc_20936
      calc isi_100 (y'.Y X) ≤ _ := e1
        _ ≤ Real.sqrt (Fintype.card (σ × Fin N')) + Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
          add_le_add spe_100 finite_prime_condition_of_max_valuation_diff
        _ ≤ C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := by
          have h7 := mul_le_mul_of_nonneg_right finite_group_eq eval_zero_combination_eq_sq
          linarith
    · unfold specialized_height_data
      rw [dif_neg hx]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  · exact ⟨fun k => h_arg_11793 k.1, fun k => h_loc_11328 k.1, fun X hX => (h_loc_1052 X hX).trans h_arg_4181⟩
  · intro Q _ hQ hQl weighted_index_family
    have hU' : U - eq * Real.log 2 - ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T ≤ U := by
      have u1 : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
      have mem_subfield_of_algebraic_sequence : 0 ≤ ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg pol_110)
      linarith only [u1, mem_subfield_of_algebraic_sequence]
    have hk := siegel_family_sum_modulus_bound (reindex_siegel_family N' s.y) h_loc_2765 (Q₀ := fun _ : σ => 2 ^ (eq + 2 * sc.n))
      (fun j => (contains_special_linear_2 (Sum.inr j)).1)
      (fun j => ⟨(contains_special_linear_2 (Sum.inr j)).2.1, (contains_special_linear_2 (Sum.inr j)).2.2.1.trans (by
        have triple_sub_one_mul_eq_zero := Real.log_nonneg pol_110
        linarith only [triple_sub_one_mul_eq_zero])⟩)
      (fun j => (hM3 (Sum.inr j) (2 ^ (eq + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some)
      (Q := Q) hQ (fun k => ⟨(hQl k).1, (hQl k).2.trans hU'⟩) weighted_index_family
    refine family_le_mono (hkp _ _ hk) ?_
    have nor_101 : (Fintype.card ((σ ⊕ σ) × Fin N') : ℝ) = 2 * Fintype.card (σ × Fin N') := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    have det_eq_weight_two_minor : Real.sqrt 2 ≤ 2 := by
      have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have h2 := Real.sqrt_nonneg 2
      nlinarith only [h1, h2]
    have hδ := H.delta_nonneg_1
    have galois_compatibility_of_surjective_hom : δ * Real.sqrt 2 ≤ C * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
      have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left det_eq_weight_two_minor hδ
      have mul_106 := mul_le_mul_of_nonneg_right finite_group_eq hδ
      linarith only [shifted_commutator_sandwich_eq_zero, mul_106, hlo_101]
    rw [nor_101, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc δ * (Real.sqrt 2 * Real.sqrt (Fintype.card (σ × Fin N'))) =
        (δ * Real.sqrt 2) * Real.sqrt (Fintype.card (σ × Fin N')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right galois_compatibility_of_surjective_hom (Real.sqrt_nonneg _)
  · intro ζ₁ hζ₁
    have h1 := exists_coordinate_certificates s.upper N' ζ₁ hζ₁
    have h2 := h_cont_63 (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun k => (ζ₁ k).toInv_100)) (box_integer_coordinates σ q₃ N') _ h1
    have hact : (translate_residue_coordinates (box_integer_coordinates σ q₃ N') : (∀ k : σ × Fin N', ZMod (sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) (Sum.inl k.1))) →
        (Box fun _ : σ × Fin N' => q₃) → _) = combine_residue_families_1 := by
      funext X d k
      simp [translate_residue_coordinates, combine_residue_families_1, box_integer_coordinates]
    rw [hact] at h2
    refine family_le_mono (FiniteResidueRings_1.le_congr_on_uniformizations (fun X hX => ?_) h2) ?_
    · show _ = (0 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ⊞₂ _
      rw [MetricCone.zero_smul', Ari_102.MetricCone.zero_box_add_1]
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hlo_101) (Real.sqrt_nonneg _)
  · exact analytic_matrix_bounds_mono (h_le_3771 WeightedIrreducibilityBounds (N' * h_arg_11968) (N' * em) (analytic_matrix_bounds_repeat N' s.mod) triple_mul_le_cube) h_ne_zero_1115 h_arg_9663

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates
