module

public import P.CubicSplittingHeightData_M17872
public import P.CombineResidueCoordinatesSpec_M58629
public import P.WeightedLogSumNonneg_M60211

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open ContinuousMeasure_3

theorem endpoint_shift_comparison {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {sc : RationalUltrascale}
    {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t)
    (hη : η ≤ 1 / 100) :
    3 / 4 * Real.sqrt (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (root_certificate_family A f))) ≤
        Real.sqrt (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f))) ∧
      Real.sqrt (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f))) ≤
        Real.sqrt (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (root_certificate_family A f))) ∧
      BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (root_certificate_family A f)) ≤ m * Fintype.card σ ∧
      lam * (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (root_certificate_family A f)) - BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f))) / 2 ≤
        A * h * (∑ π, ((RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.up π))).wt η m k₀ k₁ - (RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.lo π))).wt η m k₀ k₁)) +
          2 * h * η * Fintype.card σ := by
  classical
  clear hη
  have hh : 0 < h := lt_of_lt_of_le (NNReal.coe_pos.2 hH.prime_measure_estimate_pos) hH.le_of_maximal_lie_bound
  have hlt_103 : 0 < η := hH.inv_sq_pos
  have homogeneous_pred : 0 < lam := by linarith [hH.scale_product_le_lambda]
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.le_auxiliary_bound
  have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.generated_subring_le
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k₀ := by exact_mod_cast hH.zero_le_zero_eq
  have hr : Real.exp (k₁ * η) ≤ 19 / 10 := by
    have h1 := hH.ratio
    have h_loc_4145 : (1.9 : ℝ) = 19 / 10 := by norm_num
    rw [h_loc_4145] at h1
    exact h1
  have val_151 : (k₁ : ℝ) * η ≤ 9 / 10 := by linarith [Real.add_one_le_exp ((k₁ : ℝ) * η)]
  set S := Finset.Ico k₀ k₁ with h_loc_17124
  have hcard : (S.card : ℝ) * η ≤ 9 / 10 := by
    rw [h_loc_17124, Int.card_Ico]
    rcases le_or_gt k₀ k₁ with hle | hlt
    · have h1 : (((k₁ - k₀).toNat : ℤ) : ℝ) = (k₁ : ℝ) - k₀ := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      have h2 : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by exact_mod_cast h1
      rw [h2, sub_mul]; linarith [mul_nonneg matrix_comparison_of_local_data hlt_103.le]
    · rw [Int.toNat_eq_zero.2 (by omega)]; norm_num
  have number_field_polynomial_4 : ∀ k ∈ S, Real.exp ((k + 1) * η) ≤ 19 / 10 := by
    intro k hk
    rw [h_loc_17124] at hk
    have hk' := Finset.mem_Ico.1 hk
    have h1 : (k : ℝ) + 1 ≤ k₁ := by exact_mod_cast (show k + 1 ≤ k₁ by omega)
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 hlt_103.le)).trans hr
  have h_loc_13238 : ∀ k : ℤ, (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) = h * Real.exp ((k + 1) * η) / lam := fun k =>
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) homogeneous_pred.le)
  have h_le_170 : ∀ k : ℤ, (0 : ℝ) ≤ endpoint_order_condition.exists_scaled_comparison_maps h η lam k := fun k => (endpoint_order_condition.exists_scaled_comparison_maps h η lam k).2
  have h_mem_511 : ∀ k ∈ S, (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) ≤ 1 / 8 := by
    intro k hk
    rw [h_loc_13238, div_le_iff₀ homogeneous_pred]
    linarith [mul_le_mul_of_nonneg_left (number_field_polynomial_4 k hk) hh.le, hH.scale_product_le_lambda]
  have hlφ : ∀ k : ℤ, lam * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) = h * Real.exp ((k + 1) * η) := by
    intro k; rw [h_loc_13238]; field_simp
  have h_loc_18413 : ∀ α j k, (root_certificate_family A f α j k : ℝ) = A * (if j < f α k then 1 else 0) := by
    intro α j k
    simp only [root_certificate_family, scale_root_certificates_2, RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs <;> simp
  have h_mem_2232 : ∀ α j k, k ∉ S → root_certificate_family A f α j k = 0 := by
    intro α j k hk
    by_contra eva_108
    exact hk (Finset.mem_Ico.2 ((hH.ok α).2.2.2 j k eva_108))
  have h_mem_924 : ∀ π k, f (e.lo π) k < f (e.up π) k → k ∈ S := by
    intro π k hlt
    by_contra hk
    have h0 := h_mem_2232 (e.up π) (f (e.lo π) k) k hk
    have h1 : (root_certificate_family A f (e.up π) (f (e.lo π) k) k : ℝ) = A := by
      rw [h_loc_18413, if_pos hlt, mul_one]
    rw [h0, NNReal.coe_zero] at h1
    linarith
  have h_mem_1776 : ∀ α j k, k ∉ S → endpoint_root_certificate e h η lam A f α j k = 0 := by
    intro α j k hk
    by_cases hα : ∃ p, e (Sum.inl p) = α
    · obtain ⟨⟨π, i⟩, rfl⟩ := hα
      have hc : ¬ (j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k) := fun hc => hk (h_mem_924 π k hc.2)
      fin_cases i
      · show endpoint_root_certificate e h η lam A f (e.up π) j k = 0
        rw [endpoint_certificate_upper e h η lam A f π j k, if_neg hc]
        exact h_mem_2232 _ j k hk
      · show endpoint_root_certificate e h η lam A f (e.lo π) j k = 0
        rw [endpoint_certificate_lower e h η lam A f π j k, if_neg hc]
        exact h_mem_2232 _ j k hk
    · push_neg at hα
      rw [endpoint_certificate_off_pair e h η lam A f α hα]
      exact h_mem_2232 α j k hk
  have hP : BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (root_certificate_family A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (root_certificate_family A f α j k : ℝ) ^ 2 := by
    unfold BlockNormalForm.stage_measure_bound root_window_weight
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => profile_square_integral_eq_sum hh hlt_103 sc.n (root_certificate_family A f α) S (h_mem_2232 α)
  have hP' : BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (endpoint_root_certificate e h η lam A f α j k : ℝ) ^ 2 := by
    unfold BlockNormalForm.stage_measure_bound root_window_weight
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ =>
      profile_square_integral_eq_sum hh hlt_103 sc.n (endpoint_root_certificate e h η lam A f α) S (h_mem_1776 α)
  have h_loc_5629 : ∀ π k j,
      ((root_certificate_family A f (e.up π) j k : ℝ) ^ 2 - (endpoint_root_certificate e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        ((root_certificate_family A f (e.lo π) j k : ℝ) ^ 2 - (endpoint_root_certificate e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) - 2 * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) ^ 2 else 0 := by
    intro π k j
    rw [endpoint_certificate_upper e h η lam A f π j k, endpoint_certificate_lower e h η lam A f π j k]
    by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
    · rw [if_pos hc, if_pos hc, if_pos hc]
      obtain ⟨hc1, nor_101⟩ := hc
      have hu : (root_certificate_family A f (e.up π) j k : ℝ) = A := by
        rw [h_loc_18413, if_pos (by omega), mul_one]
      have hl : (root_certificate_family A f (e.lo π) j k : ℝ) = 0 := by
        rw [h_loc_18413, if_neg (by omega), mul_zero]
      have hφA : endpoint_order_condition.exists_scaled_comparison_maps h η lam k ≤ root_certificate_family A f (e.up π) j k := by
        rw [← NNReal.coe_le_coe, hu]; linarith [h_mem_511 k (h_mem_924 π k nor_101)]
      rw [NNReal.coe_sub hφA, NNReal.coe_add, hu, hl]
      ring
    · rw [if_neg hc, if_neg hc, if_neg hc]
      ring
  have h_mem_721 : ∀ π k, ∑ j ∈ Finset.range sc.n, (if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) - 2 * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) ^ 2 else 0) =
      if f (e.lo π) k < f (e.up π) k then
        2 * A * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) - 2 * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) ^ 2 else 0 := by
    intro π k
    by_cases hg : f (e.lo π) k < f (e.up π) k
    · rw [if_pos hg]
      simp only [hg, and_true]
      rw [Finset.sum_ite_eq' (Finset.range sc.n) (f (e.lo π) k), if_pos]
      rw [Finset.mem_range]
      have := hH.valuation_eval_le_one (e.up π) k
      have := hH.nat_abs_le_level_bound
      omega
    · rw [if_neg hg]
      exact Finset.sum_eq_zero fun j _ => if_neg fun hc => hg hc.2
  have hpi : ∀ π,
      (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (root_certificate_family A f (e.up π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (endpoint_root_certificate e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (root_certificate_family A f (e.lo π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (endpoint_root_certificate e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) - 2 * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) ^ 2 else 0) := by
    intro π
    calc _ = ∑ j ∈ Finset.range sc.n, ∑ k ∈ S,
            (((root_certificate_family A f (e.up π) j k : ℝ) ^ 2 - (endpoint_root_certificate e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((root_certificate_family A f (e.lo π) j k : ℝ) ^ 2 - (endpoint_root_certificate e h η lam A f (e.lo π) j k : ℝ) ^ 2)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ k ∈ S, ∑ j ∈ Finset.range sc.n,
            (((root_certificate_family A f (e.up π) j k : ℝ) ^ 2 - (endpoint_root_certificate e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((root_certificate_family A f (e.lo π) j k : ℝ) ^ 2 - (endpoint_root_certificate e h η lam A f (e.lo π) j k : ℝ) ^ 2)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_congr rfl fun j _ => h_loc_5629 π k j, h_mem_721 π k]
  have hinj : Function.Injective (fun π : Pl => e.up π) := fun a b hab =>
    congrArg Prod.fst (Sum.inl_injective (e.injective hab))
  have hsplit : ∀ Z : σ → ℝ, (∀ α, (∀ p, e (Sum.inl p) ≠ α) → Z α = 0) →
      ∑ α, Z α = ∑ π, (Z (e.up π) + Z (e.lo π)) := by
    intro Z int_109
    have hι : Function.Injective (fun p : Pl × Fin 2 => e (Sum.inl p)) :=
      e.injective.comp Sum.inl_injective
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p : Pl × Fin 2 => e (Sum.inl p))) ?_]
    · rw [Finset.sum_image (by intro x _ y _ hxy; exact hι hxy), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun π _ => Fin.sum_univ_two _
    · intro α _ hα
      apply int_109
      intro p hp
      exact hα (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩)
  have h_loc_19255 : ∀ Z : σ → ℝ, (∀ α, 0 ≤ Z α) → ∑ π, Z (e.up π) ≤ ∑ α, Z α := by
    intro Z int_109
    calc ∑ π, Z (e.up π) = ∑ α ∈ Finset.univ.image (fun π : Pl => e.up π), Z α :=
          (Finset.sum_image (by intro x _ y _ hxy; exact hinj hxy)).symm
      _ ≤ ∑ α, Z α := Finset.sum_le_univ_sum_of_nonneg int_109
  have hXY : (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (root_certificate_family A f α j k : ℝ) ^ 2) -
      (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (endpoint_root_certificate e h η lam A f α j k : ℝ) ^ 2) =
      ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) - 2 * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) ^ 2 else 0) := by
    rw [← Finset.sum_sub_distrib, hsplit _ ?_]
    · exact Finset.sum_congr rfl fun π _ => hpi π
    · intro α hα
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [endpoint_certificate_off_pair e h η lam A f α hα j k]
  set Q := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (root_certificate_family A f α j k : ℝ) ^ 2 with h_loc_22225
  set Q' := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (endpoint_root_certificate e h η lam A f α j k : ℝ) ^ 2 with h_arg_3443
  set IndependentResidueFamily := ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) - 2 * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) ^ 2 else 0) with h_arg_13476
  have h_ne_zero_368 : 0 ≤ Q := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have h_loc_6145 : 0 ≤ IndependentResidueFamily := Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun k hk => by
    split_ifs
    · exact weighted_log_sum_nonneg (h_le_170 k) (by linarith [h_mem_511 k hk])
    · exact le_refl 0
  have h_loc_24363 : ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) ≤ Q := by
    refine le_trans (Finset.sum_le_sum fun π _ => ?_)
      (h_loc_19255 (fun α => ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (root_certificate_family A f α j k : ℝ) ^ 2)
        fun α => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
    beta_reduce
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hg
    · have hmem : f (e.lo π) k ∈ Finset.range sc.n := by
        rw [Finset.mem_range]
        have := hH.valuation_eval_le_one (e.up π) k
        have := hH.nat_abs_le_level_bound
        omega
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => sq_nonneg _) hmem)
      show (A : ℝ) ^ 2 = (root_certificate_family A f (e.up π) (f (e.lo π) k) k : ℝ) ^ 2
      rw [h_loc_18413, if_pos hg, mul_one]
    · exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have h_le_2629 : IndependentResidueFamily ≤ 7 / 16 * Q := by
    calc IndependentResidueFamily ≤ ∑ π, ∑ k ∈ S, 7 / 16 * (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) :=
          Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun k hk => by
            split_ifs
            · exact local_log_height_sum_bound hA2 (h_le_170 k) (h_mem_511 k hk)
            · norm_num
      _ = 7 / 16 * ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) := by
          simp only [Finset.mul_sum]
      _ ≤ 7 / 16 * Q := mul_le_mul_of_nonneg_left h_loc_24363 (by norm_num)
  have h_le_8419 : ∀ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (root_certificate_family A f α j k : ℝ) ^ 2 ≤ S.card * m := by
    intro α
    rw [Finset.sum_comm]
    calc ∑ k ∈ S, ∑ j ∈ Finset.range sc.n, (root_certificate_family A f α j k : ℝ) ^ 2
        ≤ ∑ k ∈ S, (m : ℝ) := Finset.sum_le_sum fun k _ => by
          calc ∑ j ∈ Finset.range sc.n, (root_certificate_family A f α j k : ℝ) ^ 2
              ≤ ∑ j ∈ Finset.range sc.n, (if j < f α k then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun j _ => by
                  rw [h_loc_18413]
                  split_ifs
                  · rw [mul_one]; exact pow_le_one₀ (NNReal.coe_nonneg A) hA1
                  · norm_num
            _ ≤ m := sum_range_indicator_le (hH.valuation_eval_le_one α k)
      _ = S.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_loc_22335 : Q ≤ Fintype.card σ * (S.card * m) := by
    calc Q ≤ ∑ _α : σ, ((S.card : ℝ) * m) := Finset.sum_le_sum fun α _ => h_le_8419 α
      _ = Fintype.card σ * (S.card * m) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW : ∀ π, (RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.up π))).wt η m k₀ k₁ - (RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.lo π))).wt η m k₀ k₁ =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) := by
    intro π
    rw [interval_sum_eq_exp_sum _ (hH.valuation_eval_le_one (e.up π)), interval_sum_eq_exp_sum _ (hH.valuation_eval_le_one (e.lo π)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp := hH.energy_gap_le_perturbed_norm_sq π k
    split_ifs with hg
    · have h1 : f (e.up π) k = f (e.lo π) k + 1 := by omega
      rw [h1]; push_cast; ring
    · have h1 : f (e.up π) k = f (e.lo π) k := by omega
      rw [h1]; ring
  have hiv : ∀ π, ∀ k ∈ S, lam * η * (if f (e.lo π) k < f (e.up π) k then
        2 * A * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) - 2 * (endpoint_order_condition.exists_scaled_comparison_maps h η lam k : ℝ) ^ 2 else 0) / 2 ≤
      A * h * (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) +
        h * η * (19 / 10 * η) := by
    intro π k hk
    split_ifs with hg
    · have h_le_2303 : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
        rw [← Real.exp_add]; congr 1; ring
      have h_loc_4963 : Real.exp (k * η) = Real.exp ((k + 1) * η) * Real.exp (-η) := by
        rw [← Real.exp_add]; congr 1; ring
      exact log_scale_assignment_bound hlt_103 hh (NNReal.coe_nonneg A) hA1 (h_le_170 k) (hlφ k) (number_field_polynomial_4 k hk) (Real.exp_pos _) h_le_2303 h_loc_4963
    · have hpos := mul_pos (mul_pos hh hlt_103) (mul_pos (by norm_num : (0 : ℝ) < 19 / 10) hlt_103)
      simp only [mul_zero, zero_div, zero_add]
      exact hpos.le
  have hsum : lam * η * IndependentResidueFamily / 2 ≤ ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) := by
    rw [h_arg_13476, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun k hk => hiv π k hk
  have h_loc_15115 : ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) =
      A * h * ∑ π, ((RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.up π))).wt η m k₀ k₁ - (RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.lo π))).wt η m k₀ k₁) +
        Fintype.card Pl * (S.card * (h * η * (19 / 10 * η))) := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have h_loc_11059 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  have h_le_3159 : 0 ≤ h * η := (mul_pos hh hlt_103).le
  have nor_101 := scaled_error_le_twice_product h_le_3159 hcard (Nat.cast_nonneg (Fintype.card Pl)) h_loc_11059
  have h_loc_969 : 9 / 16 * Q ≤ Q' := by linarith
  rw [hP, hP']
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sqrt_lower_bound_of_ratio hlt_103.le h_loc_969
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hlt_103.le)
  · exact eta_mul_le_mass_mul hlt_103.le h_loc_22335 hcard (Nat.cast_nonneg m) (Nat.cast_nonneg _)
  · have hL : lam * (η * Q - η * Q') / 2 = lam * η * IndependentResidueFamily / 2 := by rw [← hXY]; ring
    rw [hL]
    linarith [hsum, h_loc_15115, nor_101]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound
