module

public import P.EqZeroOfGridVanishing_M91130
public import P.AdmissibleScaleOfSmallParameters_M09247
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.HeightLeRadiusAddError_M43701
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.CombineResidueCoordinatesBijective_M11926
public import P.InverseScaleErrorBounds_M05341
public import P.IndexedModulusApproximationBound_M10658
public import P.MeasureValLtLe_M34013
public import P.ExistsModularScaleParameters_M68584

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter

private theorem linear_exponent_absorption {n prime_exponent h_le_7708 height_one_prime_weight h_loc_2072 c cS : ℝ} (hn : 2 ≤ n) (hT : 0 ≤ h_le_7708) (h_mem_621 : 0 ≤ cS) (hc : 3 * cS ≤ c)
    (hle_103 : c * h_le_7708 ≤ height_one_prime_weight) (h_loc_1709 : height_one_prime_weight ≤ h_loc_2072) (hlo : 3 * n * prime_exponent ≤ h_loc_2072) : (n + 2) * prime_exponent + cS * h_le_7708 ≤ h_loc_2072 := by
  have h1 : 3 * cS * h_le_7708 ≤ c * h_le_7708 := mul_le_mul_of_nonneg_right hc hT
  have h2 : 0 ≤ cS * h_le_7708 := mul_nonneg h_mem_621 hT
  rcases le_or_gt 0 prime_exponent with hY | hY
  · have h3 : (n + 2) * prime_exponent ≤ 2 * n * prime_exponent := by nlinarith
    nlinarith
  · have h3 : (n + 2) * prime_exponent ≤ 0 := by nlinarith
    nlinarith

private theorem root_certificate_affine_relation {η : ℝ} (hη : 0 < η) {m i kl linear_approximation_filter : ℕ} (hm : 1 ≤ m) (h_loc_10353 : linear_approximation_filter = ⌈Real.log 2 / η⌉₊) :
    (root_enumeration_certificate_at_scale η m i).AffineRelationSystem m (-(kl : ℤ)) linear_approximation_filter := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · intro j j' hjj'
    simp only [root_enumeration_certificate_at_scale]
    split_ifs
    · simp only [matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
      apply Real.toNNReal_le_toNNReal
      have : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have : ((i : ℝ) + j) / m ≤ ((i : ℝ) + j') / m := by gcongr
      linarith
    · exact le_rfl
  · simp only [root_enumeration_certificate_at_scale]
    split_ifs
    · simp only [matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
      apply Real.toNNReal_le_one.mpr
      have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · simp only [root_enumeration_certificate_at_scale]
    split_ifs
    · simp only [matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
      apply Real.toNNReal_eq_zero.mpr
      have : (m : ℝ) ≤ (i : ℝ) + j := by
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      have : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by rw [le_div_iff₀ hm0]; linarith
      linarith
    · rfl
  · have hb : matrix_family_prime_weight_condition.admissible_scale_index η k := by
      by_contra hk
      exact eva_108 (by simp [root_enumeration_certificate_at_scale, hk])
    obtain ⟨h1, h2⟩ := hb
    have matrix_comparison_of_local_data : (0 : ℤ) ≤ k := by
      by_contra hk
      have val_151 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have : Real.exp (k * η) < 1 := by
        have h0 : Real.exp (k * η) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
        rwa [Real.exp_zero] at h0
      linarith
    refine ⟨le_trans (by simp) matrix_comparison_of_local_data, ?_⟩
    have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact h2
    have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have abv_100 : Real.log 2 / η ≤ (linear_approximation_filter : ℝ) := by rw [h_loc_10353]; exact Nat.le_ceil _
    have h7 : (k : ℝ) < (linear_approximation_filter : ℝ) := by linarith
    exact_mod_cast h7


theorem modular_scale_family_estimate (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N],
    ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : NormalizedWeightCoordinates κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      cartier_image_condition y R' D o → dist_le_of_observable_family_close y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc W ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η), (∀ α, ResidueMomentBounds (ζ α)) →
        Le combine_residue_families_1 y (Inv_100.wei_100 fun α => (ζ α).toInv_100) e₁) →
      siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η) (exists_algebraically_closed_lift 1 (fun _ : NormalizedWeightCoordinates κ m => q) y)
        (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + neg_mul_error_bound sc 2) := by
  obtain ⟨h_arg_9433, hS⟩ := FiniteLogWeights.WeightLogBounds.exists_modular_scale_parameters hH
  refine ⟨h_arg_9433, fun ce hce => ?_⟩
  obtain ⟨cS, h_arg_2297, hsup⟩ := hS ce hce
  refine ⟨1, max (max h_arg_2297 (3 * cS)) 3000, fun C c hC hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hSt W q q₁ _ _ _ h_loc_14161 hqW h_loc_4636 _ y R' D o U δ e₁ Λ e _ _ _ _ _ _ _ _ _ _
    dedekind_valuation double_le_scaled_pow _ _ h_loc_18341 _
  have hlo_125 := hsup C c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) B x w sc h η ε Θ m κ kl linear_approximation_filter
    N R hSt
  clear hsup hS
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have h_mem_621 : 3 * cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hSt.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_loc_7234
  have ten_101 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 hc3) hSt.finite_family_condition_35
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_5806) ten_101
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ (1 / 1000 : ℝ) with hs
  have h_le_7763 : Θ ^ 3 ≤ s := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [hs, show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 adj_101.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact ten_101
  have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ h_le_5806) h_le_7763
  have h_loc_23778 : s ≤ sc.T / 4 := by
    have hTs : sc.T = s ^ 1000 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
      norm_num
    have h4 : (4 : ℝ) ≤ s :=
      le_trans (le_trans (by linarith : (4 : ℝ) ≤ Θ) (le_self_pow₀ h_le_5806 (by norm_num))) h_le_7763
    have : s * 4 ≤ s ^ 1000 := by
      calc s * 4 ≤ s * s ^ 999 := mul_le_mul_of_nonneg_left (le_trans h4 (le_self_pow₀ hs1 (by norm_num)))
            (by linarith)
        _ = s ^ 1000 := by ring
    rw [hTs]
    linarith
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) hSt.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_3903 : Real.log sc.T ≤ Θ := by
    exact le_trans (Real.log_le_log adj_101 (le_mul_of_one_le_left adj_101.le h_le_3732)) hSt.linear_relation
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_3391 : 620 * Θ ≤ Θ ^ 3 := by
    have h2 : (620 : ℝ) ≤ Θ ^ 2 := by nlinarith
    calc 620 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = Θ ^ 3 := by ring
  have hσ : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ s := by
    have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by
      simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have hκ : (κ : ℝ) ≤ Θ := hSt.local_log_condition
    have hm : (m : ℝ) + 1 ≤ 2 * Θ := by have := hSt.log_eq; linarith
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ hm (by positivity) (by linarith)
    have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 := by
      calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
        _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = Θ ^ 3 := by ring
    linarith
  have hUT : U + 30 * Real.log sc.T ≤ s := by linarith
  have h_mem_2319 : Real.log N + 30 * Real.log sc.T ≤ U := by
    have := hSt.period_index_le_exp
    linarith
  have integral_base_eq : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ pol_110
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h_loc_10654 : (q : ℝ) * sc.T ^ 4 ≤ N := by
    have h1 : (q : ℝ) * sc.T ^ 4 ≤ q * sc.T ^ 10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) tan_101
    have h2 : (W : ℝ) ≤ W * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243
    linarith
  have h_le_2560 : sc.T ^ c ≤ (N : ℝ) := by
    have hε : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hSt.ε_pos]
      have : (1 : ℝ) ≤ C := by exact_mod_cast hC
      have := hSt.epsilon_le_one_div_hundred
      linarith
    have h_le_1469 : (1 : ℝ) ≤ κ := by
      have : 1 ≤ κ := by
        rw [hSt.kappa_eq_ceil_inv_sq]
        apply Nat.one_le_iff_ne_zero.mpr
        intro h0
        rw [Nat.ceil_eq_zero] at h0
        have : (0 : ℝ) < ε⁻¹ ^ 2 := by have := hSt.ε_pos; positivity
        linarith
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hSt.m_pos
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ hε
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_1469 hm1)
    have h3 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le h1 h2
    have h4 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    calc sc.T ^ c = 1 * sc.T ^ c := (one_mul _).symm
      _ ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := mul_le_mul_of_nonneg_right h3 h4
      _ ≤ N := hSt.eight_le_level
  have h_le_5243 : (c : ℝ) * Real.log sc.T ≤ Real.log N := by
    have lie_103 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h_le_2560
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_le_2560
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.log_bound
  refine prime_power_residue_family_condition.separated_moduli_estimate hSt.exists_small_power_specialization hσ hUT (fun _ => h_loc_10654) (fun _ => h_mem_2319) y ?_ h_loc_18341
  intro Q _ hQ h_loc_16921 α
  have h_loc_7882 := hQ α
  obtain ⟨hlo, hhi⟩ := h_loc_16921 α
  have h_ne_zero_368 : (0 : ℝ) < Q α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (Q α)))
  have h_loc_1709 : (N : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) h_loc_7882
  have h_loc_2990 : Real.log N ≤ Real.log (Q α) :=
    Real.log_le_log (lt_of_lt_of_le (by positivity) h_le_2560) h_loc_1709
  have h_mem_895 : (3 * cS : ℝ) ≤ c := by exact_mod_cast h_mem_621
  refine (hlo_125 (root_enumeration_certificate_at_scale η m α.2) (root_certificate_affine_relation hSt.hη hSt.m_pos hSt.steps_eq_ceil_log_two)).1 (Q α) ?_ (by linarith)
  exact linear_exponent_absorption hn2 h_le_5037 (Nat.cast_nonneg _) h_mem_895 h_le_5243 h_loc_2990 hlo

end ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility
