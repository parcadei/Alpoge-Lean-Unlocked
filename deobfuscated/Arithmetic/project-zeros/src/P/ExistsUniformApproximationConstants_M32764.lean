module

public import P.WeightedNormMulLe_M04716
public import P.GaloisPrimeWeight_M29208
public import P.IntegralCutoffProfileBound_M77031
public import P.IntegralMeshEstimate_M14861
public import P.TargetDecayBound_M85071
public import P.ProfileKernelMeasurableAndBounded_M08832
public import P.FiniteMeshEstimate_M75958
public import P.IntervalIntegrableOfBounded_M80473

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open Complex MeasureTheory IntegrableSums

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

set_option maxHeartbeats 800000 in
theorem exists_uniform_approximation_constants (hq : shift_family_condition sh) (h_loc_20222 : com_125.measure_profile_condition sh) (γ : ℝ) (ψ : G → ℂ)
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (m : ℕ) (β : ℝ), 4 ≤ m → 0 < β → β ≤ 1 / (4 * m) →
      ∃ (K0 : ℕ) (A C1 : ℝ), ∀ ε δ adjoint_relation_of_local_coordinates : ℝ, 0 < ε → ε < 1 / 8 → 0 < δ →
        ∃ T ≥ adjoint_relation_of_local_coordinates, ∃ F scaled_corrections_mem_valuation_subring BinaryPolynomial_1 : G → ℝ → ℝ,
          analytic_on_domain_1 T F ∧ (∀ τ u, 0 ≤ F τ u) ∧
          ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 ≤ C0 * (2 * ε * T) ∧
          (∀ τ u, F τ u = target γ ψ (2 * ε * T) T τ u + scaled_corrections_mem_valuation_subring τ u + BinaryPolynomial_1 τ u) ∧
          (∀ τ, IntervalIntegrable (scaled_corrections_mem_valuation_subring τ) volume 0 T ∧ IntervalIntegrable (BinaryPolynomial_1 τ) volume 0 T) ∧
          (∀ τ t, ‖truncated_transform_integrand T (scaled_corrections_mem_valuation_subring τ) t‖ ≤ C0 * m * integral_cutoff (2 * ε * T) T * β ∧
            (t ≠ 0 → ‖truncated_transform_integrand T (scaled_corrections_mem_valuation_subring τ) t‖ ≤ C0 * m * integral_cutoff (2 * ε * T) T / |t|)) ∧
          (∀ τ t, ‖truncated_transform_integrand T (BinaryPolynomial_1 τ) t‖ ≤ C0 * (1 + |γ|) * integral_cutoff (2 * ε * T) T / m ∧
            (t ≠ 0 → ‖truncated_transform_integrand T (BinaryPolynomial_1 τ) t‖ ≤ C0 * (1 + |γ|) * integral_cutoff (2 * ε * T) T / |t|)) ∧
          shifted_function_average sh K0 T (integral_transform_1 F) ≤
            interval_log_integral T (integral_transform_1 F) * paired_integrals_eq_diagonal T (integral_transform_1 F) / Fintype.card G +
              A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) +
                  δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  classical
  refine ⟨1100 * ((Fintype.card G : ℝ) + 1), by positivity, ?_⟩
  intro m β hm h_ne_zero_1056 h_mem_307
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h_le_1907 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_7025 : β ≤ 1 / 16 := by
    refine h_mem_307.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨c1, hc1, C1, K0, h_loc_7348⟩ := hq β h_ne_zero_1056 (by linarith)
  refine ⟨K0, 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1), C1, ?_⟩
  intro ε δ adjoint_relation_of_local_coordinates hε h_loc_5674 hδ
  obtain ⟨T, h_loc_10516, η, hη, h_le_2958, φ, h_loc_7993, h_loc_21117, h_measurable_34, hQ⟩ :=
    h_loc_7348 ε hε (by linarith) δ hδ (max adjoint_relation_of_local_coordinates (1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2))
  have h_le_6390 : adjoint_relation_of_local_coordinates ≤ T := le_trans (le_max_left _ _) h_loc_10516
  have h_le_4291 : 1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2 ≤ T := le_trans (le_max_right _ _) h_loc_10516
  have hle_124 : 0 ≤ Real.log (1 / ε + 1) := Real.log_nonneg (by
    have : 0 < 1 / ε := by positivity
    linarith)
  have h_loc_15680 : 0 < 1 / (2 * ε) := by positivity
  have polynomial_relation_iff : 2 ≤ T := by linarith
  have adj_101 : 0 < T := by linarith
  have hu0 : 1 ≤ 2 * ε * T := by
    have h1 : 1 / (2 * ε) ≤ T := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h_loc_16402 : 4 * Real.log (1 / ε + 1) ≤ T := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 1 / (m : ℝ) := ⟨_, rfl⟩
  have h_ne_zero_829 : 0 < Δ := by rw [hΔ]; positivity
  have h_loc_7337 : Δ ≤ 1 / 4 := by rw [hΔ, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have h_le_5024 : 4 * β ≤ Δ := by
    rw [hΔ]
    have h1 : β ≤ 1 / (4 * m) := h_mem_307
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ hm0]
    linarith
  have h_loc_14684 : (m : ℝ) = 1 / Δ := by rw [hΔ, one_div_one_div]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊T / Δ⌋₊ - 1 := ⟨_, rfl⟩
  have h_loc_3379 : 1 ≤ ⌊T / Δ⌋₊ := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ h_ne_zero_829]
    linarith
  have hRT : (R : ℝ) * Δ ≤ T := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub h_loc_3379]; ring
    have h2 : (⌊T / Δ⌋₊ : ℝ) * Δ ≤ T := by
      have := Nat.floor_le (show 0 ≤ T / Δ by positivity)
      rwa [le_div_iff₀ h_ne_zero_829] at this
    nlinarith
  have hTR : T ≤ ((R : ℝ) + 2) * Δ := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub h_loc_3379]; ring
    have h2 := Nat.lt_floor_add_one (T / Δ)
    rw [div_lt_iff₀ h_ne_zero_829] at h2
    nlinarith
  have hM1 : 1 ≤ integral_cutoff (2 * ε * T) T := by
    unfold integral_cutoff
    have h5 : (5 : ℝ) ≤ 1 + T / (2 * ε * T) := by
      rw [show T / (2 * ε * T) = 1 / (2 * ε) by field_simp]
      rw [le_div_iff₀ (by positivity)] at *
      have : 4 ≤ 1 / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hl : 1 ≤ Real.log (1 + T / (2 * ε * T)) := by
      have abv_100 : (1 : ℝ) ≤ Real.log 5 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9
        norm_num at this ⊢
        linarith
      exact abv_100.trans (Real.log_le_log (by norm_num) h5)
    nlinarith
  have h_loc_8965 := fun τ : G => IntegrableSums.integral_cutoff_profile_bound hψ (u0 := 2 * ε * T) (T := T) (Δ := Δ) (β := β)
    (R := R) τ hu0 h_ne_zero_829 h_loc_7337 h_ne_zero_1056 hRT hTR hM1
    (IntegrableSums.group_scale_profile φ η β ε T Δ τ) (IntegrableSums.weighted_group_error φ η β ε T Δ γ ψ τ)
    (fun r => IntegrableSums.weighted_sequence_bound_1 η β (IntegrableSums.group_profile_sequence φ ε T Δ τ r))
    (fun r => div_nonneg
      (intervalIntegral.integral_nonneg (by nlinarith) fun u _ =>
        ((IntegrableSums.target_decay_bound hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) adj_101.le τ).2.1 u).1)
      (intervalIntegral.integral_nonneg (by linarith) fun u _ =>
        ((IntegrableSums.profile_kernel_measurable_and_bounded hη h_le_2958 h_le_5024 (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (h_loc_7993 _ _ _ _).1) (fun k hk => h_loc_21117 _ _ _ _ hk)).2.1 u).1))
    (fun r => (IntegrableSums.profile_kernel_measurable_and_bounded hη h_le_2958 h_le_5024 (by linarith) (by positivity)
          (fun k => (h_loc_7993 _ _ _ _).1) (fun k hk => h_loc_21117 _ _ _ _ hk)).1)
    (fun r => (IntegrableSums.profile_kernel_measurable_and_bounded hη h_le_2958 h_le_5024 (by linarith) (by positivity)
          (fun k => (h_loc_7993 _ _ _ _).1) (fun k hk => h_loc_21117 _ _ _ _ hk)).2.1)
    (fun r => (IntegrableSums.profile_kernel_measurable_and_bounded hη h_le_2958 h_le_5024 (by linarith) (by positivity)
          (fun k => (h_loc_7993 _ _ _ _).1) (fun k hk => h_loc_21117 _ _ _ _ hk)).2.2.1)
    (fun r => (IntegrableSums.profile_kernel_measurable_and_bounded hη h_le_2958 h_le_5024 (by linarith) (by positivity)
          (fun k => (h_loc_7993 _ _ _ _).1) (fun k hk => h_loc_21117 _ _ _ _ hk)).2.2.2.2.1)
    (fun r => (IntegrableSums.profile_kernel_measurable_and_bounded hη h_le_2958 h_le_5024 (by linarith) (by positivity)
          (fun k => (h_loc_7993 _ _ _ _).1) (fun k hk => h_loc_21117 _ _ _ _ hk)).2.2.2.2.2.1)
    (fun r => (IntegrableSums.profile_kernel_measurable_and_bounded hη h_le_2958 h_le_5024 (by linarith) (by positivity)
          (fun k => (h_loc_7993 _ _ _ _).1) (fun k hk => h_loc_21117 _ _ _ _ hk)).2.2.2.2.2.2.1)
    (fun r hr => by
      have h_mem_771 : (r : ℝ) * Δ ≤ T := by
        have : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
        nlinarith
      obtain ⟨-, -, -, -, -, h_lt_530, -, -⟩ := IntegrableSums.finite_mesh_estimate (φ := φ) (c1 := c1) hη h_le_2958
        h_le_7025 hε h_loc_5674 hc1 h_ne_zero_829 hu0 h_loc_16402 h_loc_7993 h_measurable_34 h_mem_771 τ
      have h_loc_18941 := (IntegrableSums.profile_kernel_measurable_and_bounded hη h_le_2958 h_le_5024 (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (h_loc_7993 τ ⌊(r : ℝ) * Δ⌋₊ (IntegrableSums.finite_approximation_bound_1 ε T Δ r) k).1)
          (fun k hk => h_loc_21117 τ ⌊(r : ℝ) * Δ⌋₊ (IntegrableSums.finite_approximation_bound_1 ε T Δ r) k hk)).2.2.2.2.2.1
      have hI : 0 < ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, IntegrableSums.group_scale_profile φ η β ε T Δ τ r u :=
        lt_of_lt_of_le (by positivity) h_loc_18941
      show (IntegrableSums.weighted_group_error φ η β ε T Δ γ ψ τ r) * _ = _
      unfold IntegrableSums.weighted_group_error
      exact div_mul_cancel₀ _ hI.ne')
  have exists_square_parameter_configuration := fun τ : G => IntegrableSums.measurable_weighted_group_profile hψ (γ := γ) hu0 h_ne_zero_829 (by linarith) hRT hTR τ
  have denominator_mul_height_le_prod := fun τ : G => IntegrableSums.target_decay_bound hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) adj_101.le τ
  refine ⟨T, h_le_6390, weighted_group_profile φ η β ε T Δ γ ψ R,
    fun τ u => weighted_group_profile φ η β ε T Δ γ ψ R τ u - IntegrableSums.weighted_group_profile_1 γ ψ (2 * ε * T) T Δ R τ u,
    fun τ u => IntegrableSums.weighted_group_profile_1 γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    obtain ⟨h1, h2, h3, -⟩ := h_loc_8965 τ
    exact ⟨h1, h2, h3⟩
  · intro τ u
    exact ((h_loc_8965 τ).2.2.2.1 u).1
  · calc ∑ τ : G, ∫ u in (0 : ℝ)..T, weighted_group_profile φ η β ε T Δ γ ψ R τ u ^ 2 ≤ ∑ τ : G, 512 * (2 * ε * T) :=
          Finset.sum_le_sum fun τ _ => (h_loc_8965 τ).2.2.2.2.1
      _ = (Fintype.card G : ℝ) * (512 * (2 * ε * T)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1100 * ((Fintype.card G : ℝ) + 1) * (2 * ε * T) := by nlinarith
  · intro τ u
    ring
  · intro τ
    have h_le_6508 : ∀ u, 0 ≤ weighted_group_profile φ η β ε T Δ γ ψ R τ u ∧ weighted_group_profile φ η β ε T Δ γ ψ R τ u ≤ 16 :=
      fun u => (h_loc_8965 τ).2.2.2.1 u
    have h_monic_9 := (h_loc_8965 τ).1
    obtain ⟨h_loc_542, hPb, -, -, -⟩ := exists_square_parameter_configuration τ
    have htm := (denominator_mul_height_le_prod τ).1
    have h_measurable_45 : Measurable (fun u => weighted_group_profile φ η β ε T Δ γ ψ R τ u - IntegrableSums.weighted_group_profile_1 γ ψ (2 * ε * T) T Δ R τ u) := by
      have : (fun u => weighted_group_profile φ η β ε T Δ γ ψ R τ u - IntegrableSums.weighted_group_profile_1 γ ψ (2 * ε * T) T Δ R τ u) =
          fun u => weighted_group_profile φ η β ε T Δ γ ψ R τ u - target γ ψ (2 * ε * T) T τ u -
            (IntegrableSums.weighted_group_profile_1 γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u) := by
        funext u; ring
      rw [this]
      exact (h_monic_9.sub htm).sub h_loc_542
    constructor
    · refine IntegrableSums.interval_integrable_of_measurable_bounded_1 h_measurable_45 (K := 22) (fun u => ?_) 0 T
      obtain ⟨h_le_8729, h1b⟩ := h_le_6508 u
      obtain ⟨h_loc_13632, h2b⟩ := abs_le.1 (hPb u)
      obtain ⟨h3a, h_le_2024⟩ := (denominator_mul_height_le_prod τ).2.1 u
      have h4 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      rw [abs_le]
      constructor <;> linarith
    · exact IntegrableSums.interval_integrable_of_measurable_bounded_1 h_loc_542 hPb 0 T
  · intro τ t
    obtain ⟨-, -, -, -, -, h_arg_5754, h_le_3929⟩ := h_loc_8965 τ
    have first_period_eq : 0 ≤ integral_cutoff (2 * ε * T) T := by linarith
    have hC : (128 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
      have : (0 : ℝ) ≤ Fintype.card G := by positivity
      nlinarith
    have hmM : 0 ≤ (m : ℝ) * integral_cutoff (2 * ε * T) T := by positivity
    constructor
    · refine (h_arg_5754 t).trans ?_
      rw [← h_loc_14684]
      have := mul_le_mul_of_nonneg_right hC (mul_nonneg hmM h_ne_zero_1056.le)
      nlinarith
    · intro ht
      refine (h_le_3929 t ht).trans ?_
      rw [← h_loc_14684]
      have hC' : (208 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
        have : (0 : ℝ) ≤ Fintype.card G := by positivity
        nlinarith
      have := mul_le_mul_of_nonneg_right hC' hmM
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      nlinarith
  · intro τ t
    obtain ⟨h_loc_542, hPb, hPi, h_arg_8700, h_mem_1051⟩ := exists_square_parameter_configuration τ
    have hγ : 0 ≤ |γ| := abs_nonneg γ
    have hM := hM1
    have hcard : (0 : ℝ) ≤ Fintype.card G := by positivity
    constructor
    · refine (IntegrableSums.norm_truncated_integrand_le_integral adj_101.le
        (IntegrableSums.interval_integrable_of_measurable_bounded_1 h_loc_542 hPb 0 T) t).trans ?_
      refine hPi.trans ?_
      rw [show 1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * integral_cutoff (2 * ε * T) T / (m : ℝ) =
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * integral_cutoff (2 * ε * T) T) by
        rw [hΔ]; ring]
      have h1 : 8 * (1 + |γ|) * Δ * (1 + integral_cutoff (2 * ε * T) T) ≤
          16 * (1 + |γ|) * (Δ * integral_cutoff (2 * ε * T) T) := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 8 * (1 + |γ|) * Δ by positivity)
        nlinarith
      have h2 : 16 * (1 + |γ|) * (Δ * integral_cutoff (2 * ε * T) T) ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * integral_cutoff (2 * ε * T) T) := by
        have : 0 ≤ (1 + |γ|) * (Δ * integral_cutoff (2 * ε * T) T) := by positivity
        nlinarith
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := by ring
    · intro ht
      refine (IntegrableSums.norm_truncated_integrand_le_variation adj_101.le h_loc_542 h_arg_8700 (fun u _ => hPb u) ht).trans ?_
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      have h1 : 2 * (2 * 4 + (eVariationOn (fun u => IntegrableSums.weighted_group_profile_1 γ ψ (2 * ε * T) T Δ R τ u -
          target γ ψ (2 * ε * T) T τ u) (Set.Icc 0 T)).toReal) ≤
          96 * (1 + |γ|) * integral_cutoff (2 * ε * T) T := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 20 * (1 + |γ|) by positivity)
        nlinarith
      have h2 : 96 * (1 + |γ|) * integral_cutoff (2 * ε * T) T ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * integral_cutoff (2 * ε * T) T := by
        have : 0 ≤ (1 + |γ|) * integral_cutoff (2 * ε * T) T := by positivity
        nlinarith
      exact h1.trans h2
  · exact IntegrableSums.integral_mesh_estimate (m := m) hm hΔ hη h_le_2958 h_mem_307 hRT hψ hε h_loc_5674 hc1 hδ hu0 h_loc_16402 h_loc_7993 h_loc_21117 h_measurable_34 hQ
      (fun τ u => (h_loc_8965 τ).2.2.2.1 u)

end ExtendedRiemannHypothesis_1
