module

public import P.RealSliceIndexUnique_M15119
public import P.AeStronglyMeasurableLogRatio_M74424

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace ExtendedRiemannHypothesis_1.ArithmeticDistributions

open BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem integral_weight_support_bound (E : BlowupSequenceOpenCover L) {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (ha : 0 < a₀) (hnn : ∀ k τ u, 0 ≤ S k τ u) (log_height_nat_cast_le_finrank_mul : ∀ k τ u, ∃ m : ℕ, S k τ u = m)
    (h_loc_8207 : ∀ τ u, ∑ k, S k τ u ≤ n)
    (hsupp : ∀ k τ u, S k τ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁))
    (h_exists_118 : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
      ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u')
    (m : ℕ) :
    ∑ k, galois_weight_pairing_1 m (fun τ => nonnegative_profile_sequence a₀ (S k τ)) (E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.preserves_product_and_polynomial * E.g.η + J * (E.arithmetic_measure_constant + 2 * E.g.η)) := by
  classical
  choose s hs qua_113 using h_exists_118
  have hβ := E.g.beta_condition
  have hη := E.g.inv_sq_pos
  have h_loc_20 : 0 ≤ E.arithmetic_measure_constant := mul_nonneg (by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
    linarith) hη.le
  have hpos : ∀ j, 0 < E.measure_scale_2 j := fun j => mul_pos hβ (Real.exp_pos _)
  have hAs : ∀ k τ d μ, (nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.measure_scale_2 E.preserves_product_and_polynomial := by
    intro k τ d μ eva_108
    have hμ : 0 < μ := by
      by_contra hle
      apply eva_108
      unfold nonnegative_profile_sequence
      rw [if_neg (fun h' => hle h'.1)]
      simp
    rw [coe_nonnegative_profile_sequence hμ] at eva_108
    have hS : S k τ (Real.log (a₀ / μ)) ≠ 0 := by
      intro h0
      apply eva_108
      rw [h0, if_neg (not_lt.2 (Nat.cast_nonneg d))]
    obtain ⟨h1, h2⟩ := hsupp k τ _ hS
    have h_le_3748 : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
      field_simp
    rw [h_le_3748] at h1 h2
    exact ⟨h1, h2.trans (ArithmeticDistributions.measure_scale_mono_2 E (Nat.sub_le _ _))⟩
  have hBs : ∀ k τ d μ, (E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.measure_scale_2 E.preserves_product_and_polynomial := by
    intro k τ d μ eva_108
    by_cases hμ : ∃ j < E.preserves_product_and_polynomial, μ ∈ E.real_slice j
    · obtain ⟨j, hj, h_loc_6509⟩ := hμ
      exact ArithmeticDistributions.real_slice_subset_interval E hj h_loc_6509
    · push_neg at hμ
      exact absurd (ArithmeticDistributions.slice_indicator_eq_zero E _ τ d hμ) eva_108
  have h_le_8354 : ∀ k τ d μ, 0 ≤ (nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) ∧ (nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    unfold nonnegative_profile_sequence
    split_ifs <;> simp
  have h_loc_22019 : ∀ k τ d μ, 0 ≤ (E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ : ℝ) ∧
      (E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    by_cases hμ : ∃ j < E.preserves_product_and_polynomial, μ ∈ E.real_slice j
    · obtain ⟨j, hj, h_loc_6509⟩ := hμ
      rw [ArithmeticDistributions.slice_indicator_apply E _ τ d hj h_loc_6509]
      split_ifs <;> norm_num
    · push_neg at hμ
      rw [ArithmeticDistributions.slice_indicator_eq_zero E _ τ d hμ]
      norm_num
  have habs : ∀ x : ℝ, 0 ≤ x ∧ x ≤ 1 → |x| ≤ 1 := fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2
  have h_measurable_7 : ∀ k τ d, AEStronglyMeasurable (fun μ => (nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (ae_strongly_measurable_log_ratio (b := 0) ha (qua_113 τ k)
      (fun x => if (d : ℝ) < x then (1 : ℝ) else 0)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
    simp only [sub_zero]
    rw [coe_nonnegative_profile_sequence hμ]
  have weight_le : ∀ k τ d, AEStronglyMeasurable (fun μ => (E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (Measurable.coe_nnreal_real ?_).aestronglyMeasurable
    show Measurable fun μ => ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
      (if d < polynomial_list_bounds_of_roots E a₀ (S k) τ j then (E.real_slice j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hd : d < polynomial_list_bounds_of_roots E a₀ (S k) τ j
    · simp only [hd, if_true]
      exact measurable_one.indicator (ArithmeticDistributions.measurable_set_real_slice E j)
    · simp only [hd, if_false]
      exact measurable_const
  have idempotent_1 : ∀ k τ d, IntegrableOn (fun μ => (nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) * nonnegative_profile_sequence a₀ (S k τ) d μ / μ)
      (Set.Ioi 0) := fun k τ d => bounded_integral_comparison hβ (h_measurable_7 k τ d) (h_measurable_7 k τ d)
        (fun μ => habs _ (h_le_8354 k τ d μ)) (fun μ => habs _ (h_le_8354 k τ d μ)) (hAs k τ d)
  have h_ne_zero_1195 : ∀ k τ d, IntegrableOn (fun μ => (E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ : ℝ) *
      E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => bounded_integral_comparison hβ (weight_le k τ d)
        (weight_le k τ d) (fun μ => habs _ (h_loc_22019 k τ d μ)) (fun μ => habs _ (h_loc_22019 k τ d μ)) (hBs k τ d)
  have hab : ∀ k τ d, IntegrableOn (fun μ => (nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) *
      E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => bounded_integral_comparison hβ (h_measurable_7 k τ d)
        (weight_le k τ d) (fun μ => habs _ (h_le_8354 k τ d μ)) (fun μ => habs _ (h_loc_22019 k τ d μ)) (hAs k τ d)
  have h_diff_20 : ∀ k τ d, IntegrableOn (fun μ => ((nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) -
      E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ) ^ 2 / μ) (Set.Ioi 0) := by
    intro k τ d
    refine (((idempotent_1 k τ d).add (h_ne_zero_1195 k τ d)).sub ((hab k τ d).const_mul 2)).congr (ae_of_all _ fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  set good : (L ≃ₐ[ℚ] L) → Finset ℕ := fun τ => (Finset.range E.preserves_product_and_polynomial).filter (fun j =>
    ∀ v ∈ s τ, v < Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ∨ Real.log (a₀ / E.measure_scale_2 j) < v) with hlo_168
  set R : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ μ =>
    (n : ℝ) * ((Set.Ioc E.g.β (E.measure_scale_2 E.preserves_product_and_polynomial)).indicator (1 : ℝ → ℝ) μ * 1 / μ) -
      ∑ j ∈ good τ, (n : ℝ) * ((Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)).indicator
        (1 : ℝ → ℝ) μ * 1 / μ) with hR
  have h_integrable_31 : ∀ τ, IntegrableOn (R τ) (Set.Ioi 0) := fun τ =>
    ((integrable_on_indicator_div hβ).const_mul _).sub
      (integrable_finset_sum _ fun j _ => (integrable_on_indicator_div (hpos j)).const_mul _)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ τ, ∀ μ ∈ Set.Ioi (0 : ℝ), ∑ k, ∑ d ∈ Finset.range m,
      ((nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) - E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ) ^ 2 / μ ≤ R τ μ := by
    intro τ μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have key : ∑ k, ∑ d ∈ Finset.range m,
        ((nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) - E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ) ^ 2 ≤
        (n : ℝ) * (Set.Ioc E.g.β (E.measure_scale_2 E.preserves_product_and_polynomial)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)).indicator
            (1 : ℝ → ℝ) μ := by
      by_cases hg : ∃ j₀ ∈ good τ, μ ∈ E.real_slice j₀
      · obtain ⟨j₀, degree_budget, h_loc_6509⟩ := hg
        have h_lt_1252 : j₀ < E.preserves_product_and_polynomial := Finset.mem_range.1 (Finset.mem_filter.1 degree_budget).1
        have wed_100 := (Finset.mem_filter.1 degree_budget).2
        have house_zero_2 : ∀ k d, ((nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) - E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ) = 0 := by
          intro k d
          rw [coe_nonnegative_profile_sequence hμ0, ArithmeticDistributions.slice_indicator_apply E _ τ d h_lt_1252 h_loc_6509]
          have hc := slice_indicator_of_constant (a₀ := a₀) (log_height_nat_cast_le_finrank_mul k) h_loc_6509 (ArithmeticDistributions.log_slice_dichotomy E ha (qua_113 τ k) wed_100 h_loc_6509)
          rw [← hc]
          by_cases hd : d < polynomial_list_bounds_of_roots E a₀ (S k) τ j₀ <;> simp [hd]
        have hL : ∑ k, ∑ d ∈ Finset.range m,
            ((nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) - E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => by rw [house_zero_2 k d]; norm_num
        have hmem : μ ∈ Set.Ioc E.g.β (E.measure_scale_2 E.preserves_product_and_polynomial) := ArithmeticDistributions.real_slice_subset_interval E h_lt_1252 h_loc_6509
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)).indicator
            (1 : ℝ → ℝ) μ = n := by
          rw [Finset.sum_eq_single j₀]
          · rw [← ArithmeticDistributions.real_slice_index_unique_1 E, Set.indicator_of_mem h_loc_6509, Pi.one_apply, mul_one]
          · intro j _ eva_108
            rw [← ArithmeticDistributions.real_slice_index_unique_1 E, Set.indicator_apply,
              if_neg (fun h' => eva_108 (ArithmeticDistributions.real_slice_index_unique E h' h_loc_6509)), mul_zero]
          · intro h'
            exact absurd degree_budget h'
        rw [hL, hsum, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, sub_self]
      · push_neg at hg
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)).indicator
            (1 : ℝ → ℝ) μ = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [← ArithmeticDistributions.real_slice_index_unique_1 E, Set.indicator_apply, if_neg (hg j hj), mul_zero]
        rw [hsum, sub_zero]
        by_cases hmem : μ ∈ Set.Ioc E.g.β (E.measure_scale_2 E.preserves_product_and_polynomial)
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          have hle : ∀ k d, ((nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) - E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ) ^ 2 ≤
              (nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) := by
            intro k d
            have hBA : (E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ : ℝ) ≤ nonnegative_profile_sequence a₀ (S k τ) d μ := by
              by_cases hp : ∃ j < E.preserves_product_and_polynomial, μ ∈ E.real_slice j
              · obtain ⟨j, hj, h_loc_6509⟩ := hp
                rw [ArithmeticDistributions.slice_indicator_apply E _ τ d hj h_loc_6509, coe_nonnegative_profile_sequence hμ0]
                have hf := slice_lower_bound_le_value (a₀ := a₀) (hnn k) τ h_loc_6509
                by_cases hd : d < polynomial_list_bounds_of_roots E a₀ (S k) τ j
                · have hd' : (d : ℝ) < S k τ (Real.log (a₀ / μ)) :=
                    lt_of_lt_of_le ((Nat.cast_lt (α := ℝ)).2 hd) hf
                  rw [if_pos hd, if_pos hd']
                · rw [if_neg hd]
                  split_ifs <;> norm_num
              · push_neg at hp
                rw [ArithmeticDistributions.slice_indicator_eq_zero E _ τ d hp]
                exact (h_le_8354 k τ d μ).1
            have hA := h_le_8354 k τ d μ
            have hB := h_loc_22019 k τ d μ
            set A := (nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ)
            set B := (E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ : ℝ)
            nlinarith [mul_nonneg (sub_nonneg.2 hBA) (show (0 : ℝ) ≤ 1 - (A - B) by linarith [hA.2, hB.1])]
          calc ∑ k, ∑ d ∈ Finset.range m,
                ((nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) - E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ) ^ 2
              ≤ ∑ k, ∑ d ∈ Finset.range m, (nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun d _ => hle k d
            _ ≤ ∑ k, S k τ (Real.log (a₀ / μ)) := Finset.sum_le_sum fun k _ => by
                obtain ⟨M, hM⟩ := log_height_nat_cast_le_finrank_mul k τ (Real.log (a₀ / μ))
                simp only [coe_nonnegative_profile_sequence hμ0, hM]
                exact sum_range_indicator_le m M
            _ ≤ n := h_loc_8207 τ _
        · rw [Set.indicator_apply, if_neg hmem, mul_zero]
          refine le_of_eq (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => ?_)
          have h_ne_zero_861 : (nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) = 0 := by
            by_contra eva_108
            exact hmem (hAs k τ d μ eva_108)
          have hB0 : (E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ : ℝ) = 0 := by
            by_contra eva_108
            exact hmem (hBs k τ d μ eva_108)
          rw [h_ne_zero_861, hB0]
          norm_num
    calc ∑ k, ∑ d ∈ Finset.range m,
          ((nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) - E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ) ^ 2 / μ
        = (∑ k, ∑ d ∈ Finset.range m,
            ((nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) - E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ) ^ 2) * μ⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => div_eq_mul_inv _ _
      _ ≤ ((n : ℝ) * (Set.Ioc E.g.β (E.measure_scale_2 E.preserves_product_and_polynomial)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)).indicator
            (1 : ℝ → ℝ) μ) * μ⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hμ0.le)
      _ = R τ μ := by
          simp only [hR]
          rw [sub_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ => by ring
  have h_le_4988 : E.g.β ≤ E.measure_scale_2 E.preserves_product_and_polynomial :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) hη.le))
  have hI1 : ∫ μ in Set.Ioi 0, (Set.Ioc E.g.β (E.measure_scale_2 E.preserves_product_and_polynomial)).indicator (1 : ℝ → ℝ) μ * 1 / μ =
      E.preserves_product_and_polynomial * E.N₁ * E.g.η := by
    rw [integral_indicator_div_eq_log hβ h_le_4988]
    simp only [measure_scale_2]
    rw [mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]
  have hI2 : ∀ j, ∫ μ in Set.Ioi 0, (Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)).indicator
      (1 : ℝ → ℝ) μ * 1 / μ = E.arithmetic_measure_constant := by
    intro j
    rw [integral_indicator_div_eq_log (hpos j) (le_mul_of_one_le_right (hpos j).le (Real.one_le_exp h_loc_20)),
      mul_div_cancel_left₀ _ (hpos j).ne', Real.log_exp]
  have hint : ∀ τ, ∫ μ in Set.Ioi 0, R τ μ = n * (E.preserves_product_and_polynomial * E.N₁ * E.g.η) - (good τ).card * (n * E.arithmetic_measure_constant) := by
    intro τ
    simp only [hR]
    rw [integral_sub ((integrable_on_indicator_div hβ).const_mul _)
      (integrable_finset_sum _ fun j _ => (integrable_on_indicator_div (hpos j)).const_mul _),
      integral_finset_sum _ fun j _ => (integrable_on_indicator_div (hpos j)).const_mul _]
    simp only [integral_const_mul, hI1, hI2, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ τ, (E.preserves_product_and_polynomial : ℝ) ≤ (good τ).card + J := by
    intro τ
    set reduction_of_canonical_height_hypotheses := (Finset.range E.preserves_product_and_polynomial).filter (fun j => ¬ ∀ v ∈ s τ,
      v < Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ∨ Real.log (a₀ / E.measure_scale_2 j) < v) with h_loc_9509
    have hsub : Finset.range E.preserves_product_and_polynomial ⊆ good τ ∪ reduction_of_canonical_height_hypotheses := by
      intro j hj
      by_cases hP : ∀ v ∈ s τ, v < Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ∨
          Real.log (a₀ / E.measure_scale_2 j) < v
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, hP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, hP⟩)
    have h_le_8239 : reduction_of_canonical_height_hypotheses.card ≤ J := by
      refine le_trans ?_ (hs τ)
      have hex : ∀ j ∈ reduction_of_canonical_height_hypotheses, ∃ v ∈ s τ, Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ≤ v ∧
          v ≤ Real.log (a₀ / E.measure_scale_2 j) := by
        intro j hj
        have hj' := (Finset.mem_filter.1 hj).2
        push_neg at hj'
        exact hj'
      refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s τ,
          Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ≤ v ∧ v ≤ Real.log (a₀ / E.measure_scale_2 j)
        then hj.choose else 0) ?_ ?_
      · intro j hj
        have he := hex j (Finset.mem_coe.1 hj)
        simp only [dif_pos he]
        exact Finset.mem_coe.2 he.choose_spec.1
      · intro j hj j' hj' heq
        have he := hex j (Finset.mem_coe.1 hj)
        have lie_bracket_eq_zero_of_ne := hex j' (Finset.mem_coe.1 hj')
        simp only [dif_pos he, dif_pos lie_bracket_eq_zero_of_ne] at heq
        have c1 := he.choose_spec.2
        have c2 := lie_bracket_eq_zero_of_ne.choose_spec.2
        rw [← heq] at c2
        exact ArithmeticDistributions.log_slice_overlap_unique E ha c1.1 c1.2 c2.1 c2.2
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    have h2 : ((E.preserves_product_and_polynomial : ℕ) : ℝ) ≤ ((good τ).card + reduction_of_canonical_height_hypotheses.card : ℕ) := by exact_mod_cast h1
    have h3 : (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ J := by exact_mod_cast h_le_8239
    push_cast at h2
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ∑ k, galois_weight_pairing_1 m (fun τ => nonnegative_profile_sequence a₀ (S k τ)) (E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)))
      = ∑ k, ∑ τ, ∑ d ∈ Finset.range m, ∫ μ in Set.Ioi 0,
          ((nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) - E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ) ^ 2 / μ :=
        Finset.sum_congr rfl fun k _ => galois_weight_integral_comparison m _ _ (idempotent_1 k) (h_ne_zero_1195 k) (hab k)
    _ = ∑ τ, ∫ μ in Set.Ioi 0, ∑ k, ∑ d ∈ Finset.range m,
          ((nonnegative_profile_sequence a₀ (S k τ) d μ : ℝ) - E.exists_multiple_of_eigenvalue_mem (polynomial_list_bounds_of_roots E a₀ (S k)) τ d μ) ^ 2 / μ := by
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun τ _ => ?_)
        symm
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finset_sum]
          exact fun d _ => h_diff_20 k τ d
        · exact fun k _ => integrable_finset_sum _ fun d _ => h_diff_20 k τ d
    _ ≤ ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0, R τ μ := Finset.sum_le_sum fun τ _ =>
        setIntegral_mono_on (integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun d _ => h_diff_20 k τ d)
          (h_integrable_31 τ) measurableSet_Ioi (exists_ad_nilpotent_eigenvector_of_row_pairings τ)
    _ ≤ ∑ h_arg_5252 : L ≃ₐ[ℚ] L, (n : ℝ) * (E.preserves_product_and_polynomial * E.g.η + J * (E.arithmetic_measure_constant + 2 * E.g.η)) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [hint τ]
        have hL : E.arithmetic_measure_constant = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
        have hc := hcard τ
        have h1 : ((E.preserves_product_and_polynomial : ℝ) - (good τ).card) * E.arithmetic_measure_constant ≤ J * E.arithmetic_measure_constant :=
          mul_le_mul_of_nonneg_right (by linarith) h_loc_20
        have h3 : (n : ℝ) * (E.preserves_product_and_polynomial * E.N₁ * E.g.η) - (good τ).card * (n * E.arithmetic_measure_constant) =
            n * (E.preserves_product_and_polynomial * E.g.η) + n * (((E.preserves_product_and_polynomial : ℝ) - (good τ).card) * E.arithmetic_measure_constant) := by
          rw [hL]; ring
        nlinarith [mul_le_mul_of_nonneg_left h1 hn, mul_nonneg (mul_nonneg hn (Nat.cast_nonneg J)) hη.le]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ExtendedRiemannHypothesis_1.ArithmeticDistributions
