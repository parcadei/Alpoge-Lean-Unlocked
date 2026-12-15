module
public import P.MultiplicityWeight_M91486
public import P.CompareLocalSections_M34196
public import P.ResidueConditionMono_M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J h_loc_16945 h_loc_13620 lo U h_arg_14128 h_arg_7959 h_arg_12489 h_arg_1311 PrimitiveIdempotentData bounded_linear_family AnalyticMatrixFamilies h_arg_5878 h_loc_20139 h_arg_6206 h_arg_8231 h_arg_14116 h_arg_9892 h_arg_10162 h_arg_7696 h_arg_3802 h_arg_4338 h_arg_8589 : ℝ}

namespace FinitePrefixPermutation

def iterate_indices (e : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => e
  | k + 1 => shifted_index_sequence (iterate_indices e k) k

theorem measure_finset_succ (e : ℕ → ℕ) (k : ℕ) : iterate_indices e (k + 1) = shifted_index_sequence (iterate_indices e k) k := rfl

theorem endpoint_adjustment_apply (e : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    iterate_indices e k j = if j = 0 then e 0 - 1 else if j = k then e k + 1 else e j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | matrix_comparison_of_local_data
    · rw [measure_finset_succ]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [iterate_indices, shifted_index_sequence]
      · rcases eq_or_ne j 1 with rfl | hj1
        · simp [iterate_indices, shifted_index_sequence]
        · simp [iterate_indices, shifted_index_sequence, Function.update_apply, hj0, hj1]
    · have h_le_331 : k ≠ 0 := matrix_comparison_of_local_data.ne'
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [measure_finset_succ, shifted_index_sequence, Function.update_apply, ih matrix_comparison_of_local_data, h_le_331, h_le_331.symm]
      · rcases eq_or_ne j k with rfl | hjk
        · simp [measure_finset_succ, shifted_index_sequence, Function.update_apply, ih matrix_comparison_of_local_data, hj0, h_le_331]
        · rcases eq_or_ne j (k + 1) with rfl | h_arg_9532
          · simp [measure_finset_succ, shifted_index_sequence, Function.update_apply, ih matrix_comparison_of_local_data, h_le_331]
          · simp [measure_finset_succ, shifted_index_sequence, Function.update_apply, ih matrix_comparison_of_local_data, hj0, hjk, h_arg_9532]

theorem multiplicity_weight_mono (hη : 0 ≤ η) {a b : ℕ} (hab : a ≤ b) : multiplicity_weight η m f a ≤ multiplicity_weight η m f b := by
  unfold multiplicity_weight RootEnumerationCertificate.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
  simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
  split_ifs <;> simp <;> omega

theorem multiplicity_weight_nonneg (hη : 0 ≤ η) (s : ℕ) : 0 ≤ multiplicity_weight η m f s := by
  unfold multiplicity_weight RootEnumerationCertificate.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))

theorem log_terms_le_fractional_powers {e : ℕ → ℕ} (he0 : 1 ≤ e 0) (h_loc_2028 : ∀ α ≤ m, h_loc_16945 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_loc_13620) (k : ℕ) :
    ∀ α ≤ m, h_loc_16945 ≤ iterate_indices e k α ∧ (iterate_indices e k α : ℝ) + 1 ≤ h_loc_13620 := by
  intro α hα
  obtain ⟨h1, h2⟩ := h_loc_2028 α hα
  rcases Nat.eq_zero_or_pos k with rfl | matrix_comparison_of_local_data
  · exact ⟨by simp only [iterate_indices]; linarith, by simp only [iterate_indices]; linarith⟩
  · rw [endpoint_adjustment_apply e matrix_comparison_of_local_data α]
    split_ifs with ha0 hak
    · subst ha0
      rw [Nat.cast_sub he0]; push_cast
      exact ⟨by linarith, by linarith⟩
    · subst hak; push_cast
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

theorem pow_two_index_step_le {e : ℕ → ℕ} {S k : ℕ} (weight_difference_bound : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (h_mem_802 : k < S) : Hn * J * 2 ^ iterate_indices e k k ≤ (2 : ℝ) ^ iterate_indices e k (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | matrix_comparison_of_local_data
  · have hg := weight_difference_bound 0 h_mem_802
    show Hn * J * 2 ^ e 0 ≤ (2 : ℝ) ^ e (0 + 1)
    have hp : (0 : ℝ) < 2 ^ e 0 := by positivity
    have hq : (0 : ℝ) < 2 ^ e (0 + 1) := by positivity
    rw [pow_succ] at hg
    by_cases h_le_8722 : 0 ≤ Hn * J
    · linarith [mul_nonneg h_le_8722 hp.le]
    · linarith [mul_neg_of_neg_of_pos (not_le.mp h_le_8722) hp]
  · rw [endpoint_adjustment_apply e matrix_comparison_of_local_data k, endpoint_adjustment_apply e matrix_comparison_of_local_data (k + 1)]
    simpa [matrix_comparison_of_local_data.ne'] using weight_difference_bound k h_mem_802

theorem eventual_branched_fiber_bound {A : ℝ≥0} {S k : ℕ} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A) (hk : k ≤ S) :
    ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) = A - 2 * k * θ := by
  have h_le_3296 : (k : ℝ) ≤ S := by exact_mod_cast hk
  have hle : 2 * (k : ℝ≥0) * θ ≤ A := by
    rw [← NNReal.coe_le_coe]; push_cast
    have := mul_le_mul_of_nonneg_right h_le_3296 θ.coe_nonneg
    linarith
  rw [NNReal.coe_sub hle]; push_cast; ring

theorem weighted_norm_mul_le (hh : 0 ≤ h) (hη : 0 ≤ η) {A : ℝ≥0} (hA1 : A ≤ 1) {S k : ℕ} (hk : k ≤ S) :
    (A : ℝ) * h * (multiplicity_weight η m f k - multiplicity_weight η m f 0) * Real.log 2 ≤ h * multiplicity_weight η m f S * Real.log 2 := by
  have exh_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_13224 : (A : ℝ) ≤ 1 := by exact_mod_cast hA1
  have hx : 0 ≤ multiplicity_weight η m f k - multiplicity_weight η m f 0 := sub_nonneg.2 (multiplicity_weight_mono hη (Nat.zero_le k))
  have h_mem_802 := multiplicity_weight_mono (m := m) (f := f) hη hk
  have hlo_200 := multiplicity_weight_nonneg (m := m) (f := f) hη 0
  calc (A : ℝ) * h * (multiplicity_weight η m f k - multiplicity_weight η m f 0) * Real.log 2
      = A * (h * (multiplicity_weight η m f k - multiplicity_weight η m f 0) * Real.log 2) := by ring
    _ ≤ 1 * (h * (multiplicity_weight η m f k - multiplicity_weight η m f 0) * Real.log 2) :=
        mul_le_mul_of_nonneg_right h_loc_13224 (mul_nonneg (mul_nonneg hh hx) exh_100.le)
    _ ≤ h * multiplicity_weight η m f S * Real.log 2 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hh) exh_100.le

theorem log_bound_of_nonneg (h_mem_2460 : ultrascale_idempotent_data w sc h η m f θ Hn J h_loc_16945 h_loc_13620 lo U h_arg_14128 h_arg_7959 h_arg_12489 h_arg_1311 PrimitiveIdempotentData bounded_linear_family AnalyticMatrixFamilies h_arg_5878 h_loc_20139 h_arg_6206 h_arg_4338)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (h_loc_22687 : S ≤ m)
    (weight_difference_bound : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (h_loc_2028 : ∀ α ≤ m, h_loc_16945 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_loc_13620) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * multiplicity_weight η m f S * Real.log 2 + S * PrimitiveIdempotentData + h_arg_8231 ≤ h_arg_14128) (hR : R + S * bounded_linear_family + h_arg_14116 ≤ h_arg_7959)
    (h_le_1001 : 0 ≤ o) (ho : o + S * AnalyticMatrixFamilies + h_arg_9892 ≤ h_arg_12489) (hε0 : 0 ≤ ε) (hε : ε + S * h_arg_5878 ≤ h_arg_1311)
    (h_le_1210 : 0 ≤ AnalyticMatrixFamilies) (h_loc_19339 : 0 ≤ h_arg_5878) (h_loc_6184 : 0 ≤ PrimitiveIdempotentData) (h_arg_4067 : 0 ≤ h_arg_8231) (hKr : 0 ≤ bounded_linear_family) (h_arg_1918 : 0 ≤ h_arg_14116)
    (h_arg_11910 : 0 ≤ h_arg_9892) (hUc : Uc ≤ U) (hU : h_loc_13620 * Real.log 2 + h_arg_4338 + h_arg_8589 + S * h_loc_20139 + h_arg_7696 ≤ Uc)
    (hKu : 0 ≤ h_loc_20139) (h_arg_6523 : 0 ≤ h_arg_7696) (h_arg_2057 : 0 ≤ h_arg_8589) (st : ultrascale_family w sc h η m f e A D R o ε) (k : ℕ)
    (hk : k ≤ S) :
    ∃ st' : ultrascale_family w sc h η m f (iterate_indices e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (multiplicity_weight η m f k - multiplicity_weight η m f 0) * Real.log 2 + k * PrimitiveIdempotentData) (R + k * bounded_linear_family) (o + k * AnalyticMatrixFamilies)
      (ε + k * h_arg_5878),
      ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 A (indexed_root_certificate m f))) st.y lo Uc δ →
        prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 (A - 2 * (k : ℝ≥0) * θ) (indexed_root_certificate m f))) st'.y lo (Uc - k * h_loc_20139)
          (δ + k * h_arg_6206) := by
  have exh_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  induction k with
  | zero =>
    have h0 : A - 2 * ((0 : ℕ) : ℝ≥0) * θ = A := by simp
    rw [h0]
    obtain ⟨s', hs'⟩ := RationalBoxApproximation.mono
      (D' := D + A * h * (multiplicity_weight η m f 0 - multiplicity_weight η m f 0) * Real.log 2 + ((0 : ℕ) : ℝ) * PrimitiveIdempotentData)
      (R' := R + ((0 : ℕ) : ℝ) * bounded_linear_family) (o' := o + ((0 : ℕ) : ℝ) * AnalyticMatrixFamilies) (ε' := ε + ((0 : ℕ) : ℝ) * h_arg_5878)
      (by simp) (by simp) (by simp) (by simp) st
    refine ⟨s', fun δ hδ => ?_⟩
    rw [hs']
    exact residue_condition_mono (by simp) (by simp) hδ
  | succ k ih =>
    have h_mem_802 : k < S := hk
    obtain ⟨sk, hsk⟩ := ih h_mem_802.le
    have h_loc_15873 := eventual_branched_fiber_bound (θ := θ) hA h_mem_802.le
    have h_le_3296 : (k : ℝ) + 1 ≤ S := by exact_mod_cast hk
    have global_bound_of_local_estimates_1 : k < m := lt_of_lt_of_le h_mem_802 h_loc_22687
    have h1 : 1 ≤ iterate_indices e k k := by
      rcases Nat.eq_zero_or_pos k with rfl | matrix_comparison_of_local_data
      · exact he0
      · rw [endpoint_adjustment_apply e matrix_comparison_of_local_data]; split_ifs <;> omega
    have harnack_imaginary_part : 1 / 2 + 2 * (θ : ℝ) ≤ ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) := by
      rw [h_loc_15873]
      have := mul_le_mul_of_nonneg_right h_le_3296 h_ne_zero_1249
      linarith
    have polynomial_differentiation : A - 2 * (k : ℝ≥0) * θ ≤ 1 := tsub_le_self.trans hA1
    have hx : 0 ≤ multiplicity_weight η m f k - multiplicity_weight η m f 0 := sub_nonneg.2 (multiplicity_weight_mono hη (Nat.zero_le k))
    have h_le_6805 : 0 ≤ D + A * h * (multiplicity_weight η m f k - multiplicity_weight η m f 0) * Real.log 2 + k * PrimitiveIdempotentData := by
      have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hx) exh_100.le
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_loc_6184
      linarith
    have h_loc_1874 : D + A * h * (multiplicity_weight η m f k - multiplicity_weight η m f 0) * Real.log 2 + k * PrimitiveIdempotentData
        + h * multiplicity_weight η m f (k + 1) * Real.log 2 + PrimitiveIdempotentData ≤ h_arg_14128 := by
      have e1 := weighted_norm_mul_le (m := m) (f := f) hh hη hA1 h_mem_802.le
      have e2 : h * multiplicity_weight η m f (k + 1) * Real.log 2 ≤ h * multiplicity_weight η m f S * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (multiplicity_weight_mono hη hk) hh) exh_100.le
      have spe_100 := mul_le_mul_of_nonneg_right h_le_3296 h_loc_6184
      linarith
    have h_loc_23653 : R + k * bounded_linear_family + bounded_linear_family ≤ h_arg_7959 := by
      have := mul_le_mul_of_nonneg_right h_le_3296 hKr; linarith
    have h_le_3686 : 0 ≤ o + k * AnalyticMatrixFamilies := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_le_1210; linarith
    have h_le_6575 : o + k * AnalyticMatrixFamilies + AnalyticMatrixFamilies ≤ h_arg_12489 := by
      have := mul_le_mul_of_nonneg_right h_le_3296 h_le_1210; linarith
    have h_le_3289 : 0 ≤ ε + k * h_arg_5878 := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_loc_19339; linarith
    have h_le_6740 : ε + k * h_arg_5878 ≤ h_arg_1311 := by
      have := mul_le_mul_of_nonneg_right h_le_3296 h_loc_19339; linarith
    have h_le_7656 : Uc - k * h_loc_20139 ≤ U := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hKu; linarith
    have h_loc_10156 : h_loc_13620 * Real.log 2 + h_arg_4338 ≤ Uc - k * h_loc_20139 := by
      have := mul_le_mul_of_nonneg_right h_le_3296 hKu; linarith
    obtain ⟨s1, hs1⟩ := h_mem_2460 k (iterate_indices e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (multiplicity_weight η m f k - multiplicity_weight η m f 0) * Real.log 2 + k * PrimitiveIdempotentData) (R + k * bounded_linear_family) (o + k * AnalyticMatrixFamilies)
      (ε + k * h_arg_5878) (Uc - k * h_loc_20139) global_bound_of_local_estimates_1 h1 (pow_two_index_step_le weight_difference_bound h_mem_802) (log_terms_le_fractional_powers he0 h_loc_2028 k) harnack_imaginary_part polynomial_differentiation h_le_6805 h_loc_1874 h_loc_23653 h_le_3686 h_le_6575 h_le_3289 h_le_6740
      h_le_7656 h_loc_10156 sk
    have h_loc_4851 : A - 2 * (k : ℝ≥0) * θ - 2 * θ = A - 2 * ((k + 1 : ℕ) : ℝ≥0) * θ := by
      rw [tsub_tsub]; congr 1; push_cast; ring
    rw [← h_loc_4851, measure_finset_succ]
    have hD' : D + A * h * (multiplicity_weight η m f k - multiplicity_weight η m f 0) * Real.log 2 + k * PrimitiveIdempotentData +
        ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) * h * (multiplicity_weight η m f (k + 1) - multiplicity_weight η m f k) * Real.log 2 + PrimitiveIdempotentData ≤
        D + A * h * (multiplicity_weight η m f (k + 1) - multiplicity_weight η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * PrimitiveIdempotentData := by
      rw [h_loc_15873]
      have hΔ : 0 ≤ h * (multiplicity_weight η m f (k + 1) - multiplicity_weight η m f k) * Real.log 2 :=
        mul_nonneg (mul_nonneg hh (sub_nonneg.2 (multiplicity_weight_mono hη (Nat.le_succ k)))) exh_100.le
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_ne_zero_1249) hΔ
      push_cast
      linarith
    obtain ⟨s2, det_eq_weight_two_minor⟩ := RationalBoxApproximation.mono
      (D' := D + A * h * (multiplicity_weight η m f (k + 1) - multiplicity_weight η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * PrimitiveIdempotentData)
      (R' := R + ((k + 1 : ℕ) : ℝ) * bounded_linear_family) (o' := o + ((k + 1 : ℕ) : ℝ) * AnalyticMatrixFamilies)
      (ε' := ε + ((k + 1 : ℕ) : ℝ) * h_arg_5878) hD' (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) s1
    refine ⟨s2, fun δ hδ => ?_⟩
    rw [det_eq_weight_two_minor]
    exact residue_condition_mono (by push_cast; linarith) (by push_cast; linarith) (hs1 (δ + k * h_arg_6206) (hsk δ hδ))

end FinitePrefixPermutation

open FinitePrefixPermutation in
theorem log_profile_implication (h_mem_2460 : ultrascale_idempotent_data w sc h η m f θ Hn J h_loc_16945 h_loc_13620 lo U h_arg_14128 h_arg_7959 h_arg_12489 h_arg_1311 PrimitiveIdempotentData bounded_linear_family AnalyticMatrixFamilies h_arg_5878 h_loc_20139 h_arg_6206 h_arg_4338)
    (h_loc_1327 : ultrascale_matrix_condition w sc h η m f h_loc_16945 h_loc_13620 lo U h_arg_14128 h_arg_7959 h_arg_12489 h_arg_8231 h_arg_14116 h_arg_9892 h_arg_10162 h_arg_7696 h_arg_3802 h_arg_8589)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (hS1 : 1 ≤ S) (h_loc_22687 : S ≤ m)
    (weight_difference_bound : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (h_loc_2028 : ∀ α ≤ m, h_loc_16945 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_loc_13620) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * multiplicity_weight η m f S * Real.log 2 + S * PrimitiveIdempotentData + h_arg_8231 ≤ h_arg_14128) (hR : R + S * bounded_linear_family + h_arg_14116 ≤ h_arg_7959)
    (h_le_1001 : 0 ≤ o) (ho : o + S * AnalyticMatrixFamilies + h_arg_9892 ≤ h_arg_12489) (hε0 : 0 ≤ ε) (hε : ε + S * h_arg_5878 ≤ h_arg_1311)
    (h_le_1210 : 0 ≤ AnalyticMatrixFamilies) (h_loc_19339 : 0 ≤ h_arg_5878) (h_loc_6184 : 0 ≤ PrimitiveIdempotentData) (h_arg_4067 : 0 ≤ h_arg_8231) (hKr : 0 ≤ bounded_linear_family) (h_arg_1918 : 0 ≤ h_arg_14116) (h_arg_11910 : 0 ≤ h_arg_9892) (hUc : Uc ≤ U) (hU : h_loc_13620 * Real.log 2 + h_arg_4338 + h_arg_8589 + S * h_loc_20139 + h_arg_7696 ≤ Uc)
    (hKu : 0 ≤ h_loc_20139) (h_arg_6523 : 0 ≤ h_arg_7696) (h_arg_10076 : 0 ≤ h_arg_4338) (h_arg_2057 : 0 ≤ h_arg_8589) (st : ultrascale_family w sc h η m f e A D R o ε) :
    ∃ st' : ultrascale_family w sc h η m f (compare_local_sections e S) (A - 2 * S * θ)
        (D + A * h * multiplicity_weight η m f S * Real.log 2 + S * PrimitiveIdempotentData + h_arg_8231) (R + S * bounded_linear_family + h_arg_14116) (o + S * AnalyticMatrixFamilies + h_arg_9892)
        (ε + S * h_arg_5878 + h_arg_10162),
      ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 A (indexed_root_certificate m f))) st.y lo Uc δ →
        prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 (A - 2 * S * θ) (indexed_root_certificate m f))) st'.y lo (Uc - S * h_loc_20139 - h_arg_7696)
          (δ + S * h_arg_6206 + h_arg_3802) := by
  have exh_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_15499 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  obtain ⟨complex_transform, hsS⟩ := log_bound_of_nonneg h_mem_2460 hh hη he0 h_loc_22687 weight_difference_bound h_loc_2028 hA hA1 hD0 hD hR h_le_1001 ho hε0 hε h_le_1210 h_loc_19339 h_loc_6184 h_arg_4067
    hKr h_arg_1918 h_arg_11910 hUc hU hKu h_arg_6523 h_arg_2057 st S le_rfl
  have h_le_2096 : D + A * h * (multiplicity_weight η m f S - multiplicity_weight η m f 0) * Real.log 2 + S * PrimitiveIdempotentData + h_arg_8231 ≤ h_arg_14128 := by
    have e1 := weighted_norm_mul_le (m := m) (f := f) hh hη hA1 (le_refl S)
    have e2 : 0 ≤ h * multiplicity_weight η m f S * Real.log 2 :=
      mul_nonneg (mul_nonneg hh (multiplicity_weight_nonneg hη S)) exh_100.le
    linarith
  have h_le_7846 : 0 ≤ D + A * h * (multiplicity_weight η m f S - multiplicity_weight η m f 0) * Real.log 2 + S * PrimitiveIdempotentData := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh)
      (sub_nonneg.2 (multiplicity_weight_mono (m := m) (f := f) hη (Nat.zero_le S)))) exh_100.le
    have := mul_nonneg h_loc_15499 h_loc_6184
    linarith
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, h_le_7763⟩ := h_loc_1327 (e 0) (iterate_indices e S) (A - 2 * (S : ℝ≥0) * θ)
    (D + A * h * (multiplicity_weight η m f S - multiplicity_weight η m f 0) * Real.log 2 + S * PrimitiveIdempotentData) (R + S * bounded_linear_family) (o + S * AnalyticMatrixFamilies)
    (ε + S * h_arg_5878) (Uc - S * h_loc_20139) (log_terms_le_fractional_powers he0 h_loc_2028 S)
    ⟨by linarith [(h_loc_2028 0 (Nat.zero_le m)).1], by linarith [(h_loc_2028 0 (Nat.zero_le m)).2]⟩
    (tsub_le_self.trans hA1) h_le_7846 h_le_2096 hR (by have := mul_nonneg h_loc_15499 h_le_1210; linarith) ho
    (by have := mul_nonneg h_loc_15499 hKu; linarith) (by linarith) complex_transform
  have h_loc_3012 : Function.update (iterate_indices e S) 0 (e 0) = compare_local_sections e S := by
    funext j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [compare_local_sections, (show S ≠ 0 by omega).symm]
    · simp [compare_local_sections, Function.update_apply, endpoint_adjustment_apply e hS1, hj0]
  rw [← h_loc_3012]
  have hfin : D + A * h * (multiplicity_weight η m f S - multiplicity_weight η m f 0) * Real.log 2 + S * PrimitiveIdempotentData + h_arg_8231 ≤
      D + A * h * multiplicity_weight η m f S * Real.log 2 + S * PrimitiveIdempotentData + h_arg_8231 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) (multiplicity_weight_nonneg (m := m) (f := f) hη 0)) exh_100.le
    linarith
  obtain ⟨determinant_product_equations_of_pos, h_le_1065⟩ := RationalBoxApproximation.mono (D' := D + A * h * multiplicity_weight η m f S * Real.log 2 + S * PrimitiveIdempotentData + h_arg_8231)
    (R' := R + S * bounded_linear_family + h_arg_14116) (o' := o + S * AnalyticMatrixFamilies + h_arg_9892) (ε' := ε + S * h_arg_5878 + h_arg_10162) hfin le_rfl le_rfl le_rfl mul_vec_eq_zero_of_det_ne_zero
  refine ⟨determinant_product_equations_of_pos, fun δ hδ => ?_⟩
  rw [h_le_1065]
  exact h_le_7763 _ (hsS δ hδ)

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
