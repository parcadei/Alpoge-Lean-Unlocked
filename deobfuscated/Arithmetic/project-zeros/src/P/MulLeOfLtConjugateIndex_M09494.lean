module

public import P.PolynomialListSizeBounds_M65761
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : BlowupSequenceOpenCover L)

namespace GlobalFieldMeasure_1

open Classical

theorem coordinate_between_bounds {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) : V.2 < E.preserves_product_and_polynomial ∧ E.preserves_product_and_polynomial ≤ V.2 + E.m₁ := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hV
  have hx2 : x.2 < E.preserves_product_and_polynomial := Finset.mem_range.mp (Finset.mem_product.mp hx).2
  have hm := E.one_le_initial_index
  have h1 := Nat.div_add_mod' (E.preserves_product_and_polynomial - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.preserves_product_and_polynomial - 1 - x.2) (show E.m₁ > 0 by omega)
  simp only [galois_index_step]
  omega

theorem mul_le_of_lt_conjugate_index_1 {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.conjugate_index V) : k * E.m₁ ≤ V.2 := by
  have h : k ≤ V.2 / E.m₁ := by unfold conjugate_index at hk; omega
  exact (Nat.mul_le_mul h le_rfl).trans (Nat.div_mul_le_self _ _)

theorem conjugate_index_quotient_eq {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) {k : ℕ} (hk : k < E.conjugate_index V) :
    (E.preserves_product_and_polynomial - 1 - (V.2 - k * E.m₁)) / E.m₁ = k := by
  obtain ⟨h1, h2⟩ := coordinate_between_bounds E hV
  have h3 := mul_le_of_lt_conjugate_index_1 E hk
  have hm := E.one_le_initial_index
  have e : E.preserves_product_and_polynomial - 1 - (V.2 - k * E.m₁) = (E.preserves_product_and_polynomial - 1 - V.2) + k * E.m₁ := by omega
  rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

theorem galois_step_base_change {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) {k : ℕ} (hk : k < E.conjugate_index V) :
    E.galois_index_step (E.base_change_coordinate_map V k) = V := by
  have h3 := mul_le_of_lt_conjugate_index_1 E hk
  have hq := conjugate_index_quotient_eq E hV hk
  show (E.DifferentialGeneratingSystem⁻¹ ^ ((E.preserves_product_and_polynomial - 1 - (V.2 - k * E.m₁)) / E.m₁) * (E.DifferentialGeneratingSystem ^ k * V.1),
      V.2 - k * E.m₁ + (E.preserves_product_and_polynomial - 1 - (V.2 - k * E.m₁)) / E.m₁ * E.m₁) = V
  rw [hq]
  refine Prod.ext ?_ ?_
  · simp only [inv_pow, inv_mul_cancel_left]
  · exact Nat.sub_add_cancel h3

theorem sequence_index_le_conjugate_index {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) (f : PolynomialListBounds L) :
    Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) (E.conjugate_index V) ≤ E.conjugate_index_1 f V := by
  have hm := E.one_le_initial_index
  have hT := coordinate_between_bounds E hV
  have e1 : Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) (E.conjugate_index V) =
      ∑ k ∈ Finset.range (E.conjugate_index V), f (E.base_change_coordinate_map V k).1 (E.base_change_coordinate_map V k).2 := by
    unfold Local_1.finite_norm_estimate.sequence_index
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold galois_polynomial_bound
    exact if_pos (Finset.mem_range.mp hk)
  have hinj : ∀ a ∈ Finset.range (E.conjugate_index V), ∀ b ∈ Finset.range (E.conjugate_index V),
      E.base_change_coordinate_map V a = E.base_change_coordinate_map V b → a = b := by
    intro a ha b hb hab
    have ha' := mul_le_of_lt_conjugate_index_1 E (Finset.mem_range.mp ha)
    have hb' := mul_le_of_lt_conjugate_index_1 E (Finset.mem_range.mp hb)
    have h2 : V.2 - a * E.m₁ = V.2 - b * E.m₁ := congrArg Prod.snd hab
    have h4 : a * E.m₁ = b * E.m₁ := by omega
    exact Nat.eq_of_mul_eq_mul_right (show 0 < E.m₁ by omega) h4
  rw [e1]
  calc ∑ k ∈ Finset.range (E.conjugate_index V), f (E.base_change_coordinate_map V k).1 (E.base_change_coordinate_map V k).2
      = ∑ x ∈ (Finset.range (E.conjugate_index V)).image (E.base_change_coordinate_map V), f x.1 x.2 := (Finset.sum_image (f := fun x => f x.1 x.2) hinj).symm
    _ ≤ E.conjugate_index_1 f V := by
      unfold conjugate_index_1
      apply Finset.sum_le_sum_of_subset
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk' := Finset.mem_range.mp hk
      have h1 := mul_le_of_lt_conjugate_index_1 E hk'
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩,
        galois_step_base_change E hV hk'⟩
      show V.2 - k * E.m₁ < E.preserves_product_and_polynomial
      omega

def conjugate_index_set : Finset ((L ≃ₐ[ℚ] L) × ℕ × ℕ) :=
  (Finset.univ ×ˢ (Finset.range E.preserves_product_and_polynomial ×ˢ Finset.Icc 1 E.preserves_product_and_polynomial)).filter (fun x => x.2.1 + x.2.2 * E.m₁ < E.preserves_product_and_polynomial)

def galois_polynomial_weight (f : PolynomialListBounds L) (x : (L ≃ₐ[ℚ] L) × ℕ × ℕ) : ℝ :=
  E.measure_scale_2 x.2.1 * (f (E.DifferentialGeneratingSystem ^ x.2.2 * x.1) x.2.1 : ℝ) * f x.1 (x.2.1 + x.2.2 * E.m₁)

theorem paired_indices_eq_weighted_sum (f : PolynomialListBounds L) : E.PairedCoordinateIndices f = E.arithmetic_measure_constant * ∑ x ∈ conjugate_index_set E, galois_polynomial_weight E f x := by
  unfold PairedCoordinateIndices conjugate_index_set galois_polynomial_weight
  simp only [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

theorem galois_step_mem_configuration : ∀ x ∈ conjugate_index_set E, E.galois_index_step (x.1, x.2.1 + x.2.2 * E.m₁) ∈ E.configuration_weight_sum := by
  intro x hx
  simp only [conjugate_index_set, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    Finset.mem_Icc, true_and] at hx
  exact Finset.mem_image.mpr ⟨(x.1, x.2.1 + x.2.2 * E.m₁),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hx.2⟩, rfl⟩

theorem sequence_index_eq_fiber_sum {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) (f : PolynomialListBounds L) :
    ∑ k ∈ Finset.range (E.conjugate_index V),
        (E.galois_polynomial_bound f V k : ℝ) * E.conjugate_polynomial_bound f V k * (Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) k : ℝ) =
      ∑ x ∈ (conjugate_index_set E).filter (fun x => E.galois_index_step (x.1, x.2.1 + x.2.2 * E.m₁) = V), galois_polynomial_weight E f x := by
  have hm := E.one_le_initial_index
  have hT := coordinate_between_bounds E hV
  have step : ∀ k ∈ Finset.range (E.conjugate_index V),
      (E.galois_polynomial_bound f V k : ℝ) * E.conjugate_polynomial_bound f V k * (Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) k : ℝ) =
        ∑ k' ∈ Finset.range k, (E.galois_polynomial_bound f V k : ℝ) * E.measure_scale_2 (V.2 - k * E.m₁) * E.galois_polynomial_bound f V k' := by
    intro k _
    simp only [Local_1.finite_norm_estimate.sequence_index, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    by_cases hz : E.galois_polynomial_bound f V k' = 0
    · simp [hz]
    · have exists_bounded_automorphy_factor_1 : E.conjugate_polynomial_bound f V k = E.measure_scale_2 (V.2 - k * E.m₁) := by
        unfold conjugate_polynomial_bound
        exact if_neg fun h => hz (h k' (Finset.mem_range.mp hk'))
      rw [exists_bounded_automorphy_factor_1]
  rw [Finset.sum_congr rfl step, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p : (_ : ℕ) × ℕ => (E.DifferentialGeneratingSystem ^ p.2 * V.1, V.2 - p.1 * E.m₁, p.1 - p.2))
    (fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => (⟨(E.preserves_product_and_polynomial - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁ + x.2.2,
      (E.preserves_product_and_polynomial - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := mul_le_of_lt_conjugate_index_1 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have h3 : k * 1 ≤ k * E.m₁ := Nat.mul_le_mul le_rfl hm
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have ht := galois_step_base_change E hV (show k' < E.conjugate_index V by omega)
    unfold base_change_coordinate_map at ht
    rw [← hs] at ht
    simp only [conjugate_index_set, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and]
    exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, ht⟩
  · rintro ⟨τ, j, d⟩ hx
    simp only [conjugate_index_set, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩, hc⟩, rfl⟩ := hx
    simp only [Finset.mem_sigma, Finset.mem_range, conjugate_index, galois_index_step]
    generalize (E.preserves_product_and_polynomial - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : j + d * E.m₁ + q * E.m₁ = j + (d + q) * E.m₁ := by ring
    rw [e, Nat.add_mul_div_right _ _ (by omega)]
    generalize j / E.m₁ = r
    omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := mul_le_of_lt_conjugate_index_1 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hn := conjugate_index_quotient_eq E hV (show k' < E.conjugate_index V by omega)
    have e : k' + (k - k') = k := by omega
    dsimp only
    rw [hs, hn, e]
  · rintro ⟨τ, j, d⟩ hx
    simp only [conjugate_index_set, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩, hc⟩, rfl⟩ := hx
    simp only [galois_index_step]
    generalize (E.preserves_product_and_polynomial - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : (q + d) * E.m₁ = q * E.m₁ + d * E.m₁ := add_mul _ _ _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [inv_pow, mul_inv_cancel_left]
    · dsimp only
      rw [e]
      omega
    · dsimp only
      omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := mul_le_of_lt_conjugate_index_1 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hF : E.DifferentialGeneratingSystem ^ (k - k') * (E.DifferentialGeneratingSystem ^ k' * V.1) = E.DifferentialGeneratingSystem ^ k * V.1 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk'.le]
    have scaled_product_le : E.galois_polynomial_bound f V k = f (E.DifferentialGeneratingSystem ^ k * V.1) (V.2 - k * E.m₁) := by
      unfold galois_polynomial_bound
      exact if_pos hk
    have h_loc_7594 : E.galois_polynomial_bound f V k' = f (E.DifferentialGeneratingSystem ^ k' * V.1) (V.2 - k' * E.m₁) := by
      unfold galois_polynomial_bound
      exact if_pos (by omega)
    simp only [galois_polynomial_weight, hs, hF, scaled_product_le, h_loc_7594]
    ring

end GlobalFieldMeasure_1

open Classical in
theorem weighted_sequence_sum_eq_paired_indices (f : PolynomialListBounds L) :
    E.arithmetic_measure_constant * ∑ V ∈ E.configuration_weight_sum, ∑ k ∈ Finset.range (E.conjugate_index V),
      (E.galois_polynomial_bound f V k : ℝ) * E.conjugate_polynomial_bound f V k * (Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) k : ℝ) = E.PairedCoordinateIndices f := by
  rw [GlobalFieldMeasure_1.paired_indices_eq_weighted_sum E f, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => E.galois_index_step (x.1, x.2.1 + x.2.2 * E.m₁)) (GlobalFieldMeasure_1.galois_step_mem_configuration E)]
  congr 1
  exact Finset.sum_congr rfl fun V hV => GlobalFieldMeasure_1.sequence_index_eq_fiber_sum E hV f

theorem configuration_sum_upper_bound (f : PolynomialListBounds L) {F : ℕ} (hF : ∀ V, E.conjugate_index_1 f V ≤ F) :
    E.arithmetic_measure_constant * ∑ V ∈ E.configuration_weight_sum, ∑ j ∈ Finset.range F, E.conjugate_bound_sequence f V j + E.PairedCoordinateIndices f -
        E.arithmetic_measure_constant * (E.g.β / E.sc.T * ∑ V ∈ E.configuration_weight_sum, (E.conjugate_index_1 f V : ℝ)) ≤
      E.arithmetic_measure_constant * ∑ V ∈ E.configuration_weight_sum, ∑ k ∈ Finset.range (E.conjugate_index V), ∑ j ∈ Finset.range (E.galois_polynomial_bound f V k),
        E.polynomial_list_profile f V k j := by
  have hβ := E.g.beta_condition
  have hP : (0 : ℝ) < (E.P : ℝ) := by
    have h5 : 5 ≤ E.P := E.five_le_of_matrix_bound
    exact_mod_cast (show 0 < E.P by omega)
  have ht : 0 < E.g.β / E.sc.T := div_pos hβ (by linarith [E.sc.hundred_le_thirtieth_power])
  have blo_104 : 0 ≤ E.arithmetic_measure_constant := by
    unfold arithmetic_measure_constant
    have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
    exact mul_nonneg (by linarith) E.g.inv_sq_pos.le
  have hμ : ∀ V k, 0 ≤ E.conjugate_polynomial_bound f V k := by
    intro V k
    have hl : 0 < E.measure_scale_2 (E.base_change_coordinate_map V k).2 := mul_pos hβ (Real.exp_pos _)
    unfold conjugate_polynomial_bound
    split_ifs
    · exact div_nonneg hl.le hP.le
    · exact hl.le
  have key : ∀ V ∈ E.configuration_weight_sum,
      ∑ j ∈ Finset.range F, E.conjugate_bound_sequence f V j +
          ∑ k ∈ Finset.range (E.conjugate_index V),
            (E.galois_polynomial_bound f V k : ℝ) * E.conjugate_polynomial_bound f V k * (Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) k : ℝ) -
          E.g.β / E.sc.T * (E.conjugate_index_1 f V : ℝ) ≤
        ∑ k ∈ Finset.range (E.conjugate_index V), ∑ j ∈ Finset.range (E.galois_polynomial_bound f V k), E.polynomial_list_profile f V k j := by
    intro V hV
    simp only [conjugate_bound_sequence, polynomial_list_profile]
    have h_loc_21540 : ∀ i < E.conjugate_index V, 0 ≤ E.conjugate_polynomial_bound f V i := fun i _ => hμ V i
    have weight_difference_bound := Local_1.finite_norm_estimate.finsum_eq_weighted_index_sum (h := E.conjugate_index V) (f := E.galois_polynomial_bound f V) (μ := E.conjugate_polynomial_bound f V) h_loc_21540
    have hei_109 : ∀ k ∈ Finset.range (E.conjugate_index V),
        ∑ j ∈ Finset.range (E.galois_polynomial_bound f V k),
            Local_1.finite_norm_estimate.tangent_1 (E.conjugate_index V) (E.galois_polynomial_bound f V) (E.conjugate_polynomial_bound f V) k j -
          (E.galois_polynomial_bound f V k : ℝ) * (E.g.β / E.sc.T) ≤
        ∑ j ∈ Finset.range (E.galois_polynomial_bound f V k),
          Local_1.finite_norm_estimate.interval_pair_weight (E.conjugate_index V) (E.galois_polynomial_bound f V) (E.conjugate_polynomial_bound f V) (E.g.β / E.sc.T) k j :=
      fun k _ => Local_1.finite_norm_estimate.sum_tangent_sub_le ht (hμ V k)
    have h_loc_3292 := Finset.sum_le_sum hei_109
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h_loc_3292
    have hc : (∑ k ∈ Finset.range (E.conjugate_index V), (E.galois_polynomial_bound f V k : ℝ)) =
        (Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) (E.conjugate_index V) : ℝ) := by
      simp [Local_1.finite_norm_estimate.sequence_index]
    rw [hc] at h_loc_3292
    have hcs : (Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) (E.conjugate_index V) : ℝ) ≤ E.conjugate_index_1 f V := by
      exact_mod_cast GlobalFieldMeasure_1.sequence_index_le_conjugate_index E hV f
    have hct := mul_le_mul_of_nonneg_left hcs ht.le
    have hσ : ∑ j ∈ Finset.range F, Local_1.finite_norm_estimate.finsum_sigma_of_finite_support (E.conjugate_index V) (E.galois_polynomial_bound f V) (E.conjugate_polynomial_bound f V) j ≤
        ∑ j ∈ Finset.range (Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) (E.conjugate_index V)),
          Local_1.finite_norm_estimate.finsum_sigma_of_finite_support (E.conjugate_index V) (E.galois_polynomial_bound f V) (E.conjugate_polynomial_bound f V) j := by
      rcases le_total F (Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) (E.conjugate_index V)) with hle | hle
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          fun j _ _ => Local_1.finite_norm_estimate.finite_support_sigma_sum_nonneg h_loc_21540 j
      · have e := Finset.sum_range_add_sum_Ico
          (fun j => Local_1.finite_norm_estimate.finsum_sigma_of_finite_support (E.conjugate_index V) (E.galois_polynomial_bound f V) (E.conjugate_polynomial_bound f V) j) hle
        have hz : ∑ j ∈ Finset.Ico (Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) (E.conjugate_index V)) F,
            Local_1.finite_norm_estimate.finsum_sigma_of_finite_support (E.conjugate_index V) (E.galois_polynomial_bound f V) (E.conjugate_polynomial_bound f V) j = 0 :=
          Finset.sum_eq_zero fun j hj => Local_1.finite_norm_estimate.finsum_zero_of_index_le (Finset.mem_Ico.mp hj).1
        linarith
    linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← weighted_sequence_sum_eq_paired_indices E f, ← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hsum blo_104

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
