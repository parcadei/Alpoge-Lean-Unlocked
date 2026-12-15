module

public import P.PolynomialListSizeBounds_M65761
public import P.GaloisIndexStepSpec_M77663
public import P.MulLeOfLtConjugateIndex_M09494
public import P.IntervalIndexUnique_M63853
public import P.GaloisWeightLeArithmeticSum_M35616
public import P.SqrtErrorLeInvDouble_M00742
public import P.BoundedGaloisParameterEstimate_M31280
public import P.EncodingBoundsOfSmallRange_M23469
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem index (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (n m F : ℕ) (f : ι → PolynomialListBounds L) (Λ : ℝ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ n → n ≤ m → F ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ a τ j, f a τ j ≤ n) → (∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.preserves_product_and_polynomial) →
      (∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0) →
      (∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.galois_index_step x = E.galois_index_step y → x = y) →
      (∀ V, E.conjugate_index_1 (combine_polynomial_list_bounds f) V ≤ F) → (∀ a τ j, f a τ j ≠ 0 → E.measure_scale_2 (j + 1) ≤ Λ) →
      (F : ℝ) * Λ / E.P ≤ E.A → 0 ≤ Λ →
      ∃ σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ, (∀ V j, 0 ≤ σ V j) ∧ (∀ V j, σ V j ≤ F * Λ / E.P) ∧
        galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F)) ∧ E.galois_weight_bound_1 m F (E.Z ^ k)⁻¹ (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F)) ∧
        ∀ (q : ℕ) [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension E.w.D q), SmallRangeSequence E.w E.sc m q → E.arithmetic_parameter_condition_1 m (2 * F) q →
          (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → siegel_uniformization_1 X →
          (E.A : ℝ) * galois_weight_bound_2 m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F)) + E.PairedCoordinateIndices (combine_polynomial_list_bounds f) -
              (Real.sqrt E.N₁)⁻¹ * ∑ a, ∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
                isi_100 (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ j (f a τ j))) q X) * isi_100 (E.scaled_coordinate_measure (σ (E.galois_index_step (τ, j))) F X) -
              E.g.β * (E.Z ^ k)⁻¹ ≤
            ∑ a, E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f a)) q X) (E.S.exists_fixed_tripotent_of_idempotent (E.A • E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F)) q X)) := by
  intro κ k
  obtain ⟨nat_matrix_to_real, hR⟩ := frame_power_series_condition hH k
  obtain ⟨coordinate_field_const, hP⟩ := coordinate_extension_estimate_1 hH (k + κ + 4)
  obtain ⟨cS, hS⟩ := bounded_galois_parameter_estimate hH (k + κ + 4)
  obtain ⟨cN, hN⟩ := power_basis_vanishing_and_distance_bound (L := L)
  refine ⟨max (max nat_matrix_to_real coordinate_field_const) (max cS (max cN (k + 4))), ?_⟩
  intro E hE ι _ _ n m F f Λ hcard hn hnm h_monic_9 h_loc_17113 hmn h_linIndep_45 hbelow hdisj bounded_field_representation_one h_loc_18428 height_linear_forms_le h_loc_12586 hΛ
  classical
  have h : E.PolynomialListSizeBounds f n m F Λ :=
    ⟨hn, hnm, h_monic_9, h_loc_17113, hmn, h_linIndep_45, hbelow, hdisj, bounded_field_representation_one, h_loc_18428, height_linear_forms_le, h_loc_12586, hΛ⟩
  have hR' := hR E (hE.mono (le_max_of_le_left (le_max_left _ _))) f n m F Λ h
  have hu : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hu0 : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.beta_condition
  have hT : E.Z ^ (k + 4) ≤ E.sc.T :=
    (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))).2.1
  have hmem : ∀ τ j, j < E.preserves_product_and_polynomial → E.galois_index_step (τ, j) ∈ E.configuration_weight_sum := by
    intro τ j hj
    unfold configuration_weight_sum
    exact Finset.mem_image.2 ⟨(τ, j), by simp [hj], rfl⟩
  let σ' : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ := fun V => if V ∈ E.configuration_weight_sum then E.conjugate_bound_sequence (combine_polynomial_list_bounds f) V else 0
  have h_loc_11753 : ∀ V j, 0 ≤ σ' V j := by
    intro V j
    by_cases hV : V ∈ E.configuration_weight_sum
    · simp only [σ', if_pos hV]
      exact Local_1.finite_norm_estimate.finite_support_sigma_sum_nonneg (fun i _ => E.conjugate_polynomial_bound_nonneg _ V i) j
    · simp only [σ', if_neg hV, Pi.zero_apply, le_refl]
  have h_loc_11049 : ∀ V j, σ' V j ≤ F * Λ / E.P := by
    intro V j
    by_cases hV : V ∈ E.configuration_weight_sum
    · simp only [σ', if_pos hV]
      exact E.combined_conjugate_bound_le h hV j
    · simp only [σ', if_neg hV, Pi.zero_apply]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hΛ) (Nat.cast_nonneg _)
  have h_loc_3150 : E.prime_data_of_galois_weights σ' F = E.prime_data_of_galois_weights (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F := by
    funext τ j l
    unfold prime_data_of_galois_weights
    by_cases h1 : j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) ∧ l < F
    · have hV : (τ, j) ∈ E.configuration_weight_sum := by
        have := hmem τ j h1.1
        rwa [h1.2.1] at this
      simp only [if_pos h1, σ', if_pos hV]
    · simp only [if_neg h1]
  refine ⟨σ', h_loc_11753, h_loc_11049, h_loc_3150 ▸ hR'.1, h_loc_3150 ▸ hR'.2, ?_⟩
  intro q _ X hadm h_arg_6583 hq hX
  rw [h_loc_3150]
  have h_le_3117 : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
      isi_100 (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ j (f a τ j))) q X) * isi_100 (E.scaled_coordinate_measure (σ' (E.galois_index_step (τ, j))) F X) =
        ∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, isi_100 (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ j (f a τ j))) q X) *
          isi_100 (E.scaled_coordinate_measure (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) (E.galois_index_step (τ, j))) F X) := by
    intro a
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
    simp only [σ', if_pos (hmem τ j (Finset.mem_range.1 hj))]
  simp only [h_le_3117]
  set Θ := E.prime_data_of_galois_weights (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F with hΘ
  set n0 := E.S.exists_fixed_tripotent_of_idempotent (E.A • E.ℛ.pow_100 (E.frame_vanishing_and_independence Θ) q X) with form_nonneg_of_mem
  have h_loc_1003 : E.EncodingSizeBounds m (E.frame_vanishing_and_independence Θ) q := ⟨le_trans hn hnm, hmn, h_loc_17113, hR'.1, hadm⟩
  obtain ⟨hvol, hdist⟩ := hN E (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    m q (E.frame_vanishing_and_independence Θ) X h_loc_1003 hX
  have h_le_8100 : E.RelativeDifferentialPointData m F q := E.relative_differential_of_arithmetic h_arg_6583
  have polynomial_data_16 : (F : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F : ℝ) ≤ m := by exact_mod_cast h_monic_9
    have h2 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  set x := E.g.β * (E.Z ^ (k + κ + 4))⁻¹ with hx
  have h_mem_1036 : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
      E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ j (f a τ j))) q X) n0 - x ≤ E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f a)) q X) n0 := by
    intro a
    exact hS E (hE.mono (le_max_of_le_right (le_max_left _ _))) m F q (f a) X n0 (le_trans hn hnm) polynomial_data_16
      (fun τ j => le_trans (h_linIndep_45 a τ j) hnm) (bounded_field_representation_one a)
      (fun V => le_trans (E.conjugate_mono (fun τ j =>
        Finset.single_le_sum (f := fun b => f b τ j) (fun b _ => Nat.zero_le _) (Finset.mem_univ a)) V)
        (h_loc_18428 V))
      (E.encoding_bounds_of_small_range (f a) (fun τ j => le_trans (h_linIndep_45 a τ j) hnm) (le_trans hn hnm) hmn h_loc_17113 hadm)
      h_le_8100 hX hvol hdist
  have h_loc_8839 : ∀ a τ j, E.arithmetic_measure_constant * ∑ l ∈ Finset.range (f a τ j),
        E.polynomial_list_profile (combine_polynomial_list_bounds f) (E.galois_index_step (τ, j)) (E.measure_index j) l -
      (Real.sqrt E.N₁)⁻¹ * (isi_100 (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ j (f a τ j))) q X) *
        isi_100 (E.scaled_coordinate_measure (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) (E.galois_index_step (τ, j))) F X)) - x ≤
      E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ j (f a τ j))) q X) n0 := by
    intro a τ j
    by_cases hz : f a τ j = 0
    · rw [hz, E.different_bound_zero_order, E.pairing_zero_left_2, E.local_height_zero_2]
      have : 0 < x := by positivity
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul]
      linarith
    · have := hP E (hE.mono (le_max_of_le_left (le_max_right _ _))) f n m F Λ q X a τ j h hz hadm h_arg_6583 hq hX
      rw [← mul_assoc]
      exact this
  have h_loc_17797 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.range E.preserves_product_and_polynomial) => h_loc_8839 a τ j
  have h_loc_4651 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h_mem_1036 a
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at h_loc_17797 h_loc_4651
  have hreg := E.sum_over_polynomial_slices h (fun V k l => E.polynomial_list_profile (combine_polynomial_list_bounds f) V k l)
  have hst := E.configuration_sum_upper_bound (combine_polynomial_list_bounds f) h_loc_18428
  have h_loc_18941 := E.galois_weight_le_arithmetic_sum σ' h_monic_9 h_loc_11753 (fun V j => le_trans (h_loc_11049 V j) h_loc_12586)
  rw [h_loc_3150] at h_loc_18941
  have h_loc_17351 : ∑ V ∈ E.configuration_weight_sum, E.arithmetic_measure_constant * ∑ j ∈ Finset.range F, σ' V j =
      E.arithmetic_measure_constant * ∑ V ∈ E.configuration_weight_sum, ∑ j ∈ Finset.range F, E.conjugate_bound_sequence (combine_polynomial_list_bounds f) V j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    simp only [σ', if_pos hV]
  rw [h_loc_17351] at h_loc_18941
  obtain ⟨hc1, nor_101, hlo_200, level_ne_one⟩ := E.arithmetic_measure_bounds (ι := ι) κ hcard
  have key : ∀ (y : ℝ) (κ' j : ℕ), 0 ≤ y → y ≤ E.Z ^ κ' → y * (E.Z ^ (j + κ'))⁻¹ ≤ (E.Z ^ j)⁻¹ := by
    intro y κ' j hy0 hy
    rw [pow_add, mul_inv]
    calc y * ((E.Z ^ j)⁻¹ * (E.Z ^ κ')⁻¹) = (E.Z ^ j)⁻¹ * (y * (E.Z ^ κ')⁻¹) := by ring
      _ ≤ (E.Z ^ j)⁻¹ * 1 := by
        gcongr
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        exact hy
      _ = (E.Z ^ j)⁻¹ := mul_one _
  have e1 : (Fintype.card ι : ℝ) * x ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have hc : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 2) := le_trans hcard (pow_le_pow_right₀ (by linarith) (by omega))
    have := key _ (κ + 2) (k + 2) (Nat.cast_nonneg _) hc
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)
        = E.g.β * ((Fintype.card ι : ℝ) * (E.Z ^ (k + κ + 4))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have e2 : (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.preserves_product_and_polynomial : ℝ) * x)) ≤
      E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have := key _ (κ + 2) (k + 2) (by positivity) hc1
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.preserves_product_and_polynomial : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)))
        = E.g.β * ((Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.preserves_product_and_polynomial * (E.Z ^ (k + κ + 4))⁻¹) := by
          ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have root_relations : ∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ) ≤ E.Z ^ 3 := by
    calc ∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ) ≤ ∑ _V ∈ E.configuration_weight_sum, (F : ℝ) :=
          Finset.sum_le_sum fun V _ => by exact_mod_cast h_loc_18428 V
      _ = (E.configuration_weight_sum.card : ℝ) * F := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ E.Z ^ 2 * E.Z := by
          have h1 : (F : ℝ) ≤ E.Z := le_trans (by exact_mod_cast h_monic_9) h_loc_17113
          exact mul_le_mul nor_101 h1 (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ 3 := by ring
  have spe_100 : E.arithmetic_measure_constant * (E.g.β / E.sc.T * ∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have adj_101 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) hT
    have hs0 : 0 ≤ ∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : E.g.β / E.sc.T * ∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
      have h2 : E.g.β / E.sc.T ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ := by
        rw [div_eq_mul_inv]
        gcongr
      have h3 := key (∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ)) 3 (k + 1) hs0 root_relations
      rw [show k + 1 + 3 = k + 4 by ring] at h3
      calc E.g.β / E.sc.T * ∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ)
          ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ * ∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ) :=
            mul_le_mul_of_nonneg_right h2 hs0
        _ = E.g.β * ((∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ)) * (E.Z ^ (k + 4))⁻¹) := by ring
        _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
    have h4 : 0 ≤ E.g.β / E.sc.T * ∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ) := by positivity
    calc E.arithmetic_measure_constant * (E.g.β / E.sc.T * ∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ))
        ≤ 1 * (E.g.β / E.sc.T * ∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ)) :=
          mul_le_mul_of_nonneg_right level_ne_one h4
      _ = E.g.β / E.sc.T * ∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ) := one_mul _
      _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := h1
  have finite_prime_condition_of_max_valuation_diff : 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 1 := by rw [pow_one]; linarith
    have h1 := key 2 1 (k + 1) (by norm_num) hZ2
    rw [show k + 1 + 1 = k + 2 by ring] at h1
    have h3 : 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
      have h5 : (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ / 2 := by
        have := key 2 1 k (by norm_num) hZ2
        linarith
      have abv_100 : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by linarith
      linarith
    calc 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹
        = E.g.β * (2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
  rw [hreg] at h_loc_17797
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
