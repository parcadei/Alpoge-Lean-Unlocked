module

public import P.AevalMapSubring_M08949
public import P.FiniteFamilyErrorTransfer_M57710
public import P.CoefficientZeroAboveThreshold_M26423

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open com_125 com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.IntegralArithmetic

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def galois_weight_function (D : IndexedGrowthParameters F) (h_loc_4083 : ℕ) (η : ℝ) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) : (L ≃ₐ[ℚ] L) → ℝ → ℝ :=
  scaled_interval_sum η (polynomial_representation_bound (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ) scaled_pair_sum num start

structure GaloisSupportBounds (D : IndexedGrowthParameters F) (h_loc_4083 K0 : ℕ) (η β₀ : ℝ) : Prop where
  inv_sq_pos : 0 < η
  standard_growth_le : ∀ n t k, D.g n t k ≤ n
  aux_index_le : ∀ n t b k, D.g' n t b k ≤ n
  g_supp : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083
  support_index_bounds : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083
  weight_sequence_bounds : (h_loc_4083 : ℝ) * η ≤ β₀
  beta_le_one_tenth : β₀ ≤ Real.log 2
  beta_le_one : β₀ ≤ 1

theorem sum_shifted_function_average (D : IndexedGrowthParameters F) (e : ι → F) (he : Function.Injective e)
    (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_loc_4083 K0 : ℕ} {η β₀ T : ℝ}
    (h_loc_2816 : GaloisSupportBounds D h_loc_4083 K0 η β₀) (sh : (L ≃ₐ[ℚ] L) → ℕ → ℝ) :
    ∑ b, shifted_function_average sh K0 T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b) =
      (Fintype.card F : ℝ) ^ 2 * shifted_function_average sh K0 T (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start) := by
  classical
  rw [Fintype.sum_sum_type]
  have hball : ∀ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Int_101 (num k))),
      shifted_function_average sh K0 T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083)
        (.inr x)) = 0 := by
    rintro ⟨k, a, r, t⟩
    rw [affine_difference_galois_weight, shifted_average_eq_diagonal_pairing]
    have hz := fun τ : L ≃ₐ[ℚ] L => measurable_extrapolation_bound h_loc_2816.inv_sq_pos h_loc_2816.weight_sequence_bounds
      (h_loc_2816.support_index_bounds (num k) t (decide (τ = scaled_pair_sum k))) (h_loc_2816.aux_index_le (num k) t (decide (τ = scaled_pair_sum k)))
      (start k)
    exact truncated_pairing_eq_zero sh T h_loc_2816.beta_le_one_tenth (fun τ u hu => (hz τ).2.2.2 u hu)
      (fun τ u hu => (hz τ).2.2.2 u hu)
  rw [Finset.sum_eq_zero (fun x _ => hball x), add_zero]
  have key := kernel_support_of_cutoff sh K0 T h_loc_2816.inv_sq_pos h_loc_2816.beta_le_one_tenth (fun n => Fin (D.is_admissible_complex_vector n))
    (galois_coordinate_value D h_loc_4083) D.ρ (fun n t j hj => coefficient_zero_above_threshold h_loc_2816.inv_sq_pos h_loc_2816.weight_sequence_bounds (h_loc_2816.g_supp n t) j hj)
    (fun n t j => by
      show |(aeval_map_subring h_loc_4083 (D.g n t) j : ℝ)| ≤ n
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h_loc_2816.standard_growth_le n t ((h_loc_4083 : ℤ) - 1 - j)) scaled_pair_sum num start e he
  calc ∑ norm_bound_operator_action : F × F, shifted_function_average sh K0 T
        (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inl norm_bound_operator_action))
      = ∑ norm_bound_operator_action : F × F, shifted_function_average sh K0 T (paired_integrand e
          (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start) norm_bound_operator_action) := by
        refine Finset.sum_congr rfl fun norm_bound_operator_action _ => ?_
        obtain ⟨a, b⟩ := norm_bound_operator_action
        rw [indexed_exponent_profile L D e he scaled_pair_sum num start h_loc_4083 η a b]
    _ = _ := by rw [sum_eq_card_sq_mul_average, key]; rfl

theorem exists_galois_error_bound (D : IndexedGrowthParameters F) (e : ι → F) (he : Function.Injective e)
    (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_loc_4083 K0 : ℕ} {η β₀ T : ℝ}
    (h_loc_2816 : GaloisSupportBounds D h_loc_4083 K0 η β₀) (hT : 0 ≤ T) :
    ∃ E : ℝ, 0 ≤ E ∧
      E ≤ ∑ k, (Fintype.card F * D.Q (num k) * D.Int_101 (num k) : ℕ) * (num k : ℝ) * β₀ *
        Real.exp (-((start k : ℝ) * η)) * Fintype.card (L ≃ₐ[ℚ] L) ∧
      ∑ b, interval_log_integral T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b) =
        (Fintype.card F : ℝ) ^ 2 * interval_log_integral T (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start) + E := by
  classical
  have hL := fun i => shifted_exponent_sum L D h_loc_2816.inv_sq_pos h_loc_2816.weight_sequence_bounds h_loc_2816.standard_growth_le h_loc_2816.g_supp scaled_pair_sum num start T i
  have hB := exponent_profile_bound L D e scaled_pair_sum num start h_loc_2816.inv_sq_pos h_loc_2816.weight_sequence_bounds h_loc_2816.aux_index_le h_loc_2816.support_index_bounds T
  refine ⟨∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Int_101 (num k))),
      interval_log_integral T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inr x)),
    Finset.sum_nonneg fun x _ => (hB x).1 hT, ?_, ?_⟩
  · calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Int_101 (num k))),
          (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η))) :=
          Finset.sum_le_sum fun x _ => (le_abs_self _).trans (hB x).2.1
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  · rw [Fintype.sum_sum_type]
    congr 1
    calc ∑ norm_bound_operator_action : F × F, interval_log_integral T
          (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inl norm_bound_operator_action))
        = ∑ norm_bound_operator_action : F × F, interval_log_integral T (paired_integrand e
            (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start) norm_bound_operator_action) := by
          refine Finset.sum_congr rfl fun norm_bound_operator_action _ => ?_
          obtain ⟨a, b⟩ := norm_bound_operator_action
          rw [indexed_exponent_profile L D e he scaled_pair_sum num start h_loc_4083 η a b]
      _ = _ := by
          rw [diagonal_eq_card_sq_mul_integral T e _ fun i u => (hL i).1 u, scaled_interval_sum_reindex_1]
          rfl

theorem sum_galois_log_integrals (D : IndexedGrowthParameters F) (e : ι → F) (he : Function.Injective e)
    (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_loc_4083 K0 : ℕ} {η β₀ T : ℝ}
    (h_loc_2816 : GaloisSupportBounds D h_loc_4083 K0 η β₀) (hT : 0 ≤ T) :
    ∑ b, interval_log_integral T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b) *
        paired_integrals_eq_diagonal T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b) ≤
      (Fintype.card F : ℝ) ^ 2 * (interval_log_integral T (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start) *
          paired_integrals_eq_diagonal T (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start)) +
        ∑ k, (Fintype.card F * D.Q (num k) *
            (D.is_admissible_complex_vector (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.Int_101 (num k)) : ℕ) *
          (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) := by
  classical
  have hL := fun i => shifted_exponent_sum L D h_loc_2816.inv_sq_pos h_loc_2816.weight_sequence_bounds h_loc_2816.standard_growth_le h_loc_2816.g_supp scaled_pair_sum num start T i
  have hB := exponent_profile_bound L D e scaled_pair_sum num start h_loc_2816.inv_sq_pos h_loc_2816.weight_sequence_bounds h_loc_2816.aux_index_le h_loc_2816.support_index_bounds T
  set cG := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with combine_polynomial_atlases
  set cF := (Fintype.card F : ℝ) with hcF
  have hc : cF ≠ 0 := by rw [hcF]; exact_mod_cast Fintype.card_ne_zero
  have hw : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) h_loc_2816.inv_sq_pos.le) h_loc_2816.weight_sequence_bounds
  rw [Fintype.sum_sum_type]
  have h_loc_17868 : ∑ norm_bound_operator_action : F × F, interval_log_integral T
        (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inl norm_bound_operator_action)) *
        paired_integrals_eq_diagonal T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inl norm_bound_operator_action)) ≤
      cF ^ 2 * (interval_log_integral T (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start) * paired_integrals_eq_diagonal T (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start)) +
        ∑ k, cF * ((D.is_admissible_complex_vector (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    have hm := pairing_eq_product_integrals T hT e he
      (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start)
      (fun i u => (hL i).1 u) (fun i u => (hL i).2.1 u)
    rw [scaled_interval_sum_reindex_1] at hm
    calc _ = ∑ norm_bound_operator_action : F × F, interval_log_integral T (paired_integrand e
            (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start) norm_bound_operator_action) *
          paired_integrals_eq_diagonal T (paired_integrand e
            (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start) norm_bound_operator_action) := by
          refine Finset.sum_congr rfl fun norm_bound_operator_action _ => ?_
          obtain ⟨a, b⟩ := norm_bound_operator_action
          rw [indexed_exponent_profile L D e he scaled_pair_sum num start h_loc_4083 η a b]
      _ = cF ^ 2 * pair_integral (fun norm_bound_operator_action => interval_log_integral T (paired_integrand e
            (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start) norm_bound_operator_action) *
          paired_integrals_eq_diagonal T (paired_integrand e
            (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start) norm_bound_operator_action)) :=
          sum_eq_card_sq_mul_average _
      _ ≤ cF ^ 2 * (interval_log_integral T (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start) *
            paired_integrals_eq_diagonal T (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start) +
          ∑ i, cF⁻¹ * ∑ u, interval_log_integral T (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ
              scaled_pair_sum num start i u) * paired_integrals_eq_diagonal T (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083)
              D.ρ scaled_pair_sum num start i u)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
          rw [mul_add, Finset.mul_sum]
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]
          exact mul_le_mul_of_nonneg_left (hL i).2.2 (by positivity)
  have hball : ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Int_101 (num k))),
        interval_log_integral T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inr x)) *
        paired_integrals_eq_diagonal T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inr x)) ≤
      ∑ k, ((Fintype.card F * D.Q (num k) * D.Int_101 (num k) : ℕ) : ℝ) *
        (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Int_101 (num k))),
          cG ^ 2 * ((num x.1 : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start x.1 : ℝ) * η))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          obtain ⟨-, h1, h2⟩ := hB x
          calc _ ≤ |interval_log_integral T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1)
                  (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inr x)) * paired_integrals_eq_diagonal T (galois_weight_function_1 L η (affine_difference_map D e num)
                  (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inr x))| := le_abs_self _
            _ = _ := abs_mul _ _
            _ ≤ (cG * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η)))) * (cG * (num x.1 * β₀)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hw) (Real.exp_pos _).le))
            _ = _ := by ring
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have heq : ∑ k, ((Fintype.card F * D.Q (num k) *
        (D.is_admissible_complex_vector (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.Int_101 (num k)) : ℕ) : ℝ) *
        (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) =
      ∑ k, cF * ((D.is_admissible_complex_vector (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) +
        ∑ k, ((Fintype.card F * D.Q (num k) * D.Int_101 (num k) : ℕ) : ℝ) *
          (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcF, combine_polynomial_atlases]
    push_cast
    ring
  rw [heq]
  linarith

theorem affine_difference_weight_estimate (D : IndexedGrowthParameters F) (e : ι → F) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) {h_loc_4083 K0 : ℕ} {η β₀ T : ℝ} (h_loc_2816 : GaloisSupportBounds D h_loc_4083 K0 η β₀) :
    ∑ b, interval_log_integral T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b) =
      ∑ k, ∑ a : F, ∑ r : Fin (D.Q (num k)), ∑ ν : Fin (D.is_admissible_complex_vector (num k)) ⊕ Fin (D.Int_101 (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, ∫ u in (0 : ℝ)..T,
          distance_sq_extrapolation_bound η (fun j => (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  classical
  rw [sum_galois_weight_integrals L T η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083)
    (indexed_growth_sum_bound L D num scaled_pair_sum start h_loc_2816.inv_sq_pos h_loc_2816.weight_sequence_bounds h_loc_2816.standard_growth_le h_loc_2816.aux_index_le h_loc_2816.g_supp h_loc_2816.support_index_bounds)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem centroid_index_bound (D : IndexedGrowthParameters F) (num start : ι → ℕ) (η : ℝ) :
    ∑ n : growth_parameter_space D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) =
      ∑ k, (Fintype.card F * D.Q (num k) * (D.is_admissible_complex_vector (num k) + D.Int_101 (num k)) : ℕ) *
        ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η))) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

open Classical in
theorem start_scale_bound (D : IndexedGrowthParameters F) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_loc_4083 K0 K : ℕ}
    {η β₀ h x : ℝ} (h_loc_2816 : GaloisSupportBounds D h_loc_4083 K0 η β₀) (hx : 0 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + h_loc_4083 ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k))) :
    galois_scale_error h η K (start k) h_loc_4083 * ∑ ν : Fin (D.is_admissible_complex_vector (num k)) ⊕ Fin (D.Int_101 (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_galois_weights L (D.g (num k)) (D.g' (num k)) (scaled_pair_sum k) ν τ'))
          η (num k) 0 h_loc_4083 =
      h * x * ∑ ν : Fin (D.is_admissible_complex_vector (num k)) ⊕ Fin (D.Int_101 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
        ∫ u in (0 : ℝ)..Real.log x,
          distance_sq_extrapolation_bound η (fun j => (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  obtain ⟨hle, hsupp⟩ := exponent_support_bound L D h_loc_2816.standard_growth_le h_loc_2816.aux_index_le h_loc_2816.g_supp h_loc_2816.support_index_bounds (num k)
    (scaled_pair_sum k) ν τ'
  rw [galois_exponent_apply, galois_scale_error, mul_assoc, exp_weighted_index_bound hx h_loc_2816.inv_sq_pos hK (hs k) _ hsupp hle, mul_assoc]

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

