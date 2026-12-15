module

public import P.FinitePlaceSumPermLe_M41889
public import P.CubicSplittingHeightData_M17872
public import P.RationalMatrixAlgebraConditions_M91135
public import P.ScaledInterlacedFamilyBound_M47271
public import P.FamilyBoundSmul_M43210
public import P.SumFiltrationIncrementsCongr_M91076
public import P.PeriodicFamilyOfInjectiveResidues_M38030
public import P.PrimeConeSummability_M96020
public import P.MatrixSplittingShear_M71721
public import P.EventuallyNormSubFderivLeSecondVariabl_M32731
public import P.FinitePointModificationZero_M91008
public import P.ConcatenateIntervalsBound_M72443
public import P.CubicHeightEstimate_M12678

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ProjectiveResidues

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]


theorem scaled_step_family_apply (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η μ : ℝ} (hμ : 0 < μ) (α : σ) (j : ℕ) :
    root_window_weight h η (root_certificate_family A f) α j μ = A * (if j < f α (⌈Real.log (μ / h) / η⌉ - 1) then 1 else 0) := by
  simp only [root_window_weight, RootEnumerationCertificate.concatenate_intervals, hμ, ↓reduceIte, root_certificate_family, scale_root_certificates_2, RootEnumerationCertificate.exists_refined_invariant_approximation]

theorem root_window_weight_of_nonpos (P : σ → RootEnumerationCertificate) {h η μ : ℝ} (hμ : μ ≤ 0) (α : σ) (j : ℕ) : root_window_weight h η P α j μ = 0 := by
  simp [root_window_weight, RootEnumerationCertificate.concatenate_intervals, not_lt.2 hμ]

theorem certificate_upper_eval (e : endpoint_order_condition Pl h_arg_11590 σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    root_window_weight h η (endpoint_root_certificate e h η lam A f) (e.up π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then root_window_weight h η (root_certificate_family A f) (e.up π) j μ - endpoint_order_condition.exists_scaled_comparison_maps h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else root_window_weight h η (root_certificate_family A f) (e.up π) j μ := by
  simp only [root_window_weight, RootEnumerationCertificate.concatenate_intervals, hμ, ↓reduceIte, endpoint_root_certificate, endpoint_order_condition.weighted_root_certificates, endpoint_order_condition.up, Equiv.symm_apply_apply]

theorem certificate_lower_eval (e : endpoint_order_condition Pl h_arg_11590 σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    root_window_weight h η (endpoint_root_certificate e h η lam A f) (e.lo π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then root_window_weight h η (root_certificate_family A f) (e.lo π) j μ + endpoint_order_condition.exists_scaled_comparison_maps h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else root_window_weight h η (root_certificate_family A f) (e.lo π) j μ := by
  simp only [root_window_weight, RootEnumerationCertificate.concatenate_intervals, hμ, ↓reduceIte, endpoint_root_certificate, endpoint_order_condition.weighted_root_certificates, endpoint_order_condition.lo, Equiv.symm_apply_apply]
  rfl


theorem exp_grid_brackets {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set x := Real.log (μ / h) / η with hx
  have h1 : ((⌈x⌉ - 1 : ℤ) : ℝ) < x := by
    push_cast; linarith [Int.ceil_lt_add_one x]
  have h2 : x ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil x]
  have h_loc_12434 : 0 < μ / h := div_pos hμ hh
  have hl : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  constructor
  · have : ((⌈x⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by rw [hl]; exact mul_lt_mul_of_pos_right h1 hη
    have := Real.exp_lt_exp.2 this
    rw [Real.exp_log h_loc_12434] at this
    rw [lt_div_iff₀ hh] at this
    linarith
  · have : Real.log (μ / h) ≤ (((⌈x⌉ - 1 : ℤ) : ℝ) + 1) * η := by rw [hl]; exact mul_le_mul_of_nonneg_right h2 hη.le
    have := Real.exp_le_exp.2 this
    rw [Real.exp_log h_loc_12434, div_le_iff₀ hh] at this
    linarith

theorem measurable_level_set_bound {h η μ H lam : ℝ} (hh : 0 < h) (hη : 0 < η) (hle_101 : H * Real.exp (-η) < μ) (hle_122 : μ ≤ H)
    (h_arg_5370 : H ≤ 1.9 * h) (homogeneous_pred : 16 * h ≤ lam) : 0 ≤ (H - μ) / lam ∧ (H - μ) / lam ≤ η / 4 := by
  have h_le_6593 : 0 < lam := by linarith
  have he : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have h_loc_6085 : Real.exp (-η) < 1 := by
    have := Real.exp_lt_exp.2 (show -η < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h_ne_zero_173 : 0 ≤ H := by nlinarith [Real.exp_pos (-η)]
  constructor
  · exact div_nonneg (by linarith) h_le_6593.le
  · rw [div_le_iff₀ h_le_6593]
    have : H - μ ≤ H * η := by nlinarith
    nlinarith


theorem cubic_splitting_height_data {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)) :
    j < m ∧ h < μ ∧ μ ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) * Real.exp (-η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
  have h_lt_269 : (0 : ℝ) < t := by exact_mod_cast hH.prime_measure_estimate_pos
  have hh : 0 < h := lt_of_lt_of_le h_lt_269 hH.le_of_maximal_lie_bound
  have hη := hH.inv_sq_pos
  obtain ⟨hb1, hb2⟩ := exp_grid_brackets hh hη hμ
  rw [← hκ] at hb1 hb2
  have h_ne_zero_861 : A ≠ 0 := by
    intro h0
    have := hH.le_auxiliary_bound
    rw [h0] at this
    norm_num at this
  have eva_108 : root_certificate_family A f (e.up π) j κ ≠ 0 := by
    simp only [root_certificate_family, scale_root_certificates_2, RootEnumerationCertificate.exists_refined_invariant_approximation, (hD.1 ▸ hD.2 : j < f (e.up π) κ), ↓reduceIte, mul_one]
    exact h_ne_zero_861
  obtain ⟨matrix_comparison_of_local_data, val_151⟩ := (hH.ok (e.up π)).2.2.2 j κ eva_108
  have hjm : j < m := lt_of_lt_of_le (hD.1 ▸ hD.2) (hH.valuation_eval_le_one _ _)
  have h_le_331 : (0 : ℝ) ≤ κ := by exact_mod_cast le_trans hH.zero_le_zero_eq matrix_comparison_of_local_data
  have h_loc_5511 : (κ : ℝ) + 1 ≤ k₁ := by exact_mod_cast val_151
  have h_le_5400 : 1 ≤ Real.exp ((κ : ℝ) * η) := Real.one_le_exp (mul_nonneg h_le_331 hη.le)
  have h_le_3087 : Real.exp (((κ : ℝ) + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_loc_5511 hη.le)) hH.ratio
  have hsplit : Real.exp (((κ : ℝ) + 1) * η) * Real.exp (-η) = Real.exp ((κ : ℝ) * η) := by
    rw [← Real.exp_add]; ring_nf
  refine ⟨hjm, ?_, ?_, ?_, ?_, hb2⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [mul_assoc, hsplit]; exact hb1

theorem cubic_split_weight_bound {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • root_window_weight h η (root_certificate_family A f) (e.up π) - Cone.combined_scale_bound k (t • root_window_weight h η (root_certificate_family A f) (e.up π))
        (t • root_window_weight h η (root_certificate_family A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (root_window_weight h η (endpoint_root_certificate e h η lam A f) (e.up π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • root_window_weight h η (root_certificate_family A f) (e.up π) - Cone.combined_scale_bound k (t • root_window_weight h η (root_certificate_family A f) (e.up π))
        (t • root_window_weight h η (root_certificate_family A f) (e.lo π)))) j μ ≠ root_window_weight h η (endpoint_root_certificate e h η lam A f) (e.up π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have h_lt_269 : (0 : ℝ) < t := by exact_mod_cast hH.prime_measure_estimate_pos
  have exc_101 : t ≠ 0 := ne_of_gt hH.prime_measure_estimate_pos
  have h_loc_23530 : 0 ≤ η / 4 := by linarith [hH.inv_sq_pos]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Cone.combined_scale_bound]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [root_window_weight_of_nonpos _ hμ, h_loc_23530]
  rw [certificate_upper_eval e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, h_arg_1780, h_arg_13043, h_arg_5370, h_arg_4277, h_arg_12577⟩ := cubic_splitting_height_data hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with h_arg_11003
    have h_ne_zero_861 : A ≠ 0 := by
      intro h0
      have := hH.le_auxiliary_bound
      rw [h0] at this
      norm_num at this
    have hA2 : (1 / 2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hH.le_auxiliary_bound
    have hX : root_window_weight h η (root_certificate_family A f) (e.up π) j μ = A := by
      rw [scaled_step_family_apply A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : root_window_weight h η (root_certificate_family A f) (e.lo π) j μ = 0 := by
      rw [scaled_step_family_apply A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have eva_108 : ¬ (t * A = t * 0) := by simp [exc_101, h_ne_zero_861]
    rw [if_neg eva_108]
    have matrix_comparison_of_local_data : (0 : ℝ) < k := by have := hH.scale_pow_le_current_index_1; exact_mod_cast (by omega : 0 < k)
    have homogeneous_pred := hH.log_node_product_eq_sum
    have h_le_4524 := hH.scale_product_le_lambda
    have hh : 0 < h := lt_of_lt_of_le h_lt_269 hH.le_of_maximal_lie_bound
    have h_loc_20222 : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have h_le_2081 : μ.toNNReal / (k : ℝ≥0) ≤ t * A := by
      rw [← NNReal.coe_le_coe, h_loc_20222, NNReal.coe_mul, div_le_iff₀ matrix_comparison_of_local_data]
      nlinarith
    have h_loc_10227 : ((endpoint_order_condition.exists_scaled_comparison_maps h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [endpoint_order_condition.exists_scaled_comparison_maps, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have h_le_1992 : endpoint_order_condition.exists_scaled_comparison_maps h η lam κ ≤ A := by
      rw [← NNReal.coe_le_coe, h_loc_10227, div_le_iff₀ (by linarith)]
      nlinarith
    have com_102 : ((t⁻¹ * (t * A - μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((A - endpoint_order_condition.exists_scaled_comparison_maps h η lam κ : ℝ≥0) : ℝ) =
        (H - μ) / lam := by
      rw [NNReal.coe_mul, NNReal.coe_sub h_le_2081, NNReal.coe_sub h_le_1992, h_loc_20222, h_loc_10227, NNReal.coe_inv, NNReal.coe_mul, homogeneous_pred]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := measurable_level_set_bound hh hH.inv_sq_pos h_arg_4277 h_arg_12577 h_arg_5370 h_le_4524
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [com_102, abs_of_nonneg hg0]
    exact hg1
  · have heq : root_window_weight h η (root_certificate_family A f) (e.up π) j μ = root_window_weight h η (root_certificate_family A f) (e.lo π) j μ := by
      rw [scaled_step_family_apply A f hμ, scaled_step_family_apply A f hμ]
      congr 1
      have mat_106 := hH.energy_gap_le_perturbed_norm_sq π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 mat_106.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, exc_101, h_loc_23530]

theorem cubic_split_error_bound {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • root_window_weight h η (root_certificate_family A f) (e.lo π) + Cone.combined_scale_bound k (t • root_window_weight h η (root_certificate_family A f) (e.up π))
        (t • root_window_weight h η (root_certificate_family A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (root_window_weight h η (endpoint_root_certificate e h η lam A f) (e.lo π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • root_window_weight h η (root_certificate_family A f) (e.lo π) + Cone.combined_scale_bound k (t • root_window_weight h η (root_certificate_family A f) (e.up π))
        (t • root_window_weight h η (root_certificate_family A f) (e.lo π)))) j μ ≠ root_window_weight h η (endpoint_root_certificate e h η lam A f) (e.lo π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have h_lt_269 : (0 : ℝ) < t := by exact_mod_cast hH.prime_measure_estimate_pos
  have exc_101 : t ≠ 0 := ne_of_gt hH.prime_measure_estimate_pos
  have h_loc_23530 : 0 ≤ η / 4 := by linarith [hH.inv_sq_pos]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Cone.combined_scale_bound]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [root_window_weight_of_nonpos _ hμ, h_loc_23530]
  rw [certificate_lower_eval e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, h_arg_1780, h_arg_13043, h_arg_5370, h_arg_4277, h_arg_12577⟩ := cubic_splitting_height_data hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with h_arg_11003
    have h_ne_zero_861 : A ≠ 0 := by
      intro h0
      have := hH.le_auxiliary_bound
      rw [h0] at this
      norm_num at this
    have hX : root_window_weight h η (root_certificate_family A f) (e.up π) j μ = A := by
      rw [scaled_step_family_apply A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : root_window_weight h η (root_certificate_family A f) (e.lo π) j μ = 0 := by
      rw [scaled_step_family_apply A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have eva_108 : ¬ (t * A = t * 0) := by simp [exc_101, h_ne_zero_861]
    rw [if_neg eva_108]
    have matrix_comparison_of_local_data : (0 : ℝ) < k := by have := hH.scale_pow_le_current_index_1; exact_mod_cast (by omega : 0 < k)
    have homogeneous_pred := hH.log_node_product_eq_sum
    have h_le_4524 := hH.scale_product_le_lambda
    have hh : 0 < h := lt_of_lt_of_le h_lt_269 hH.le_of_maximal_lie_bound
    have h_loc_20222 : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have h_loc_10227 : ((endpoint_order_condition.exists_scaled_comparison_maps h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [endpoint_order_condition.exists_scaled_comparison_maps, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have com_102 : ((t⁻¹ * (t * 0 + μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((0 + endpoint_order_condition.exists_scaled_comparison_maps h η lam κ : ℝ≥0) : ℝ) =
        -((H - μ) / lam) := by
      rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_add, h_loc_20222, h_loc_10227, NNReal.coe_inv, NNReal.coe_mul, homogeneous_pred]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := measurable_level_set_bound hh hH.inv_sq_pos h_arg_4277 h_arg_12577 h_arg_5370 h_le_4524
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [com_102, abs_neg, abs_of_nonneg hg0]
    exact hg1
  · have heq : root_window_weight h η (root_certificate_family A f) (e.up π) j μ = root_window_weight h η (root_certificate_family A f) (e.lo π) j μ := by
      rw [scaled_step_family_apply A f hμ, scaled_step_family_apply A f hμ]
      congr 1
      have mat_106 := hH.energy_gap_le_perturbed_norm_sq π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 mat_106.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, exc_101, h_loc_23530]

end ExtendedRiemannHypothesis_1.ProjectiveResidues
