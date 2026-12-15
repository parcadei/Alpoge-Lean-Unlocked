module
public import P.EqZeroOfGridVanishing_M91130
public import P.MemBallIntervalIff_M72078
public import P.RowDependenceOrExistsInvertibleMinor_M27736
public import P.SquareCornerBoundsTrans_M83444
public import P.ExistsScaleThresholdOfGaloisMeasure_M95797
public import P.ExistsLogarithmicScaleExponent_M90802
public import P.SiegelUniformizationFstOfProd_M67785
public import P.UltrascaleBoundsAnti_M01033
public import P.MulAddTwoLeCube_M45241

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

theorem absorb_sqrt_error (A : ℝ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : RationalUltrascale) (Θ M : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    1 ≤ M → prime_power_residue_family_condition.neg_mul_error_bound sc 6 + 2 * (Θ ^ (-(A + 1)) * Real.sqrt M) ≤ Θ ^ (-A) * Real.sqrt M := by
  refine ⟨⌈729 * (|A| + 1)⌉₊, fun c hc sc Θ M hΘ hT hM => ?_⟩
  have h_le_3767 : 0 < Θ := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have hsq : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM
  have h_loc_24499 : 729 * (A + 1) ≤ (c : ℝ) :=
    le_trans (by linarith [le_abs_self A] : 729 * (A + 1) ≤ 729 * (|A| + 1)) (le_trans (Nat.le_ceil _) (by exact_mod_cast hc))
  have hu : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_le_3767 _
  have hsplit : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add h_le_3767, Real.rpow_neg_one, div_eq_mul_inv]
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ Θ ^ (-(A + 1)) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    have h_loc_18580 : 0 < Θ ^ c := pow_pos h_le_3767 c
    have h_loc_10254 : ((1 / 3 : ℝ) ^ 6) = 1 / 729 := by norm_num
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
          Real.rpow_le_rpow_of_nonpos h_loc_18580 hT (by norm_num)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 6))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767.le]
      _ ≤ Θ ^ (-(A + 1)) := Real.rpow_le_rpow_of_exponent_le h_le_5806 (by rw [h_loc_10254]; linarith)
  rw [hsplit] at hlo_101 ⊢
  have wed_100 : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 := div_le_div_of_nonneg_left hu.le (by norm_num) hΘ
  have h1 : Θ ^ (-A) / Θ * Real.sqrt M ≤ Θ ^ (-A) / 100 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right wed_100 (by linarith)
  have h2 : Θ ^ (-A) / 100 ≤ Θ ^ (-A) / 100 * Real.sqrt M := le_mul_of_one_le_right (by positivity) hsq
  have h3 : 0 ≤ Θ ^ (-A) * Real.sqrt M := mul_nonneg hu.le (by linarith)
  have h4 : Θ ^ (-A) / 100 * Real.sqrt M = Θ ^ (-A) * Real.sqrt M / 100 := by ring
  linarith

theorem eventually_plane_integral_estimate (hH : com_125.galois_field_measure_condition) (hT : residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ BoundedProjectionData cs : ℕ, ∀ A : ℝ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale)
    (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N], ∀ hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R,
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), weight_encoding_condition BoundedProjectionData 𝓔 N →
      ∀ e : ℕ, (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * (h * sc.T) ^ c ≤ 2 ^ e → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
        e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (2 ^ e) ((root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η),
        Le (translate_weight_coordinates 𝓔 N (2 ^ e)) (Inv_100.smul (m : ℝ≥0) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R)
          (Θ ^ (-A) * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m))) := by
  obtain ⟨h_arg_12463, period_coordinates_2⟩ := FiniteMeasure_2.exists_scale_threshold_of_galois_measure hH
  obtain ⟨h_arg_14243, hL2⟩ := FiniteMeasure_2.modular_estimate_of_residue_measure hH hT
  refine ⟨max h_arg_12463 h_arg_14243, fun ce hce BoundedProjectionData cs A => ?_⟩
  obtain ⟨C₁, hC₁⟩ := period_coordinates_2 ce (le_trans (le_max_left _ _) hce) BoundedProjectionData
  obtain ⟨C₂, hC₂⟩ := hL2 ce (le_trans (le_max_right _ _) hce) (A + 1)
  obtain ⟨c₁, hc₁⟩ := hC₁ (max C₁ C₂) (le_max_left _ _)
  obtain ⟨c₂, hc₂⟩ := hC₂ (max C₁ C₂) (le_max_right _ _)
  obtain ⟨c₃, hc₃⟩ := MeasurableBaseSets.eventual_index_bound_of_galois_measure hH ce (max C₁ C₂)
  obtain ⟨c₄, hc₄⟩ := absorb_sqrt_error A
  refine ⟨max C₁ C₂, max (max c₁ c₂) (max (max c₃ c₄) 4), ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS 𝓔 hE e ten_101 hlo height_linear_forms_le J
  have hx : 0 ≤ x := (Nat.ceil_pos.mp
    (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : 0 < 2) hS.log_bound) hS.exists_normal_closure_valuations.scale_error_le_fourth_pow)).le
  have h_loc_10947 : c₁ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_left _ _) (le_max_left _ _)
  have h_le_3537 : c₂ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_le_4408 : c₃ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_ne_zero_64 : c₄ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hlo_110 : 4 ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hη := hS.hη
  have h_loc_6797 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.hundred_le_theta])
  have hi₀ : ((⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg (max C₁ C₂)) h_loc_6797) hη.le)
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith [hS.complex_coordinates]
  obtain ⟨h_loc_3952, q, hq, hq₁, hq₂, ⟨J₀⟩⟩ := hc₃ _ h_le_4408 B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS _ hi₀ e height_linear_forms_le
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by linarith [hS.hundred_le_theta])) hS.finite_family_condition_35
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) hS.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_809 : (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * sc.T ^ 4 ≤ 2 ^ e := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ten_101
    calc sc.T ^ 4 ≤ sc.T ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) := pow_le_pow_right₀ pol_110 hlo_110
      _ ≤ (h * sc.T) ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) :=
          pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have period_coordinate_list := hc₁ B x w sc h η ε Θ m κ kl linear_approximation_filter N R (hS.mono hx le_rfl h_loc_10947) e q hlo height_linear_forms_le hq₁ hq₂
    (fun _ => Full_1.ball_weight_sequence (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates _ linear_approximation_filter)
      fun i => if i ∈ FiniteMeasure_2.approximation_indices η ⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ linear_approximation_filter then m else 0)
    (fun _ => h_loc_3952) (fun _ => J₀) 𝓔 hE h_loc_809
  have L2 := hc₂ B x w sc h η ε Θ m κ kl linear_approximation_filter N R (hS.mono hx le_rfl h_le_3537) _ le_rfl hi₀ e q hlo height_linear_forms_le hq₁ hq₂
    (fun _ => J₀) J
  have hκ : 0 < κ := by
    rw [hS.kappa_eq_ceil_inv_sq]
    exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (1 : ℝ) ≤ Fintype.card (NormalizedWeightCoordinates κ m) := by
    have : 0 < Fintype.card (NormalizedWeightCoordinates κ m) := Fintype.card_pos_iff.mpr ⟨(⟨0, hκ⟩, 0)⟩
    exact_mod_cast this
  exact family_le_mono (action_bound_of_square_error (projective_image_relation period_coordinate_list (5 * m)) L2) (hc₄ _ h_ne_zero_64 sc Θ _ hS.hundred_le_theta hS.finite_family_condition_35 hcard)

end ExtendedRiemannHypothesis_1.Base
