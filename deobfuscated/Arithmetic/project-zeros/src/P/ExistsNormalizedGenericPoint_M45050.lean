module

public import P.EventuallyPlaneIntegralEstimate_M27293
public import P.AntitoneWeightSupportEstimate_M02404
public import P.ArithmeticParameterDouble_M77517
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_step_fixed_iff (E : BlowupSequenceOpenCover L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.preserves_product_and_polynomial) :
    E.galois_index_step (τ, j) = (τ, j) ↔ E.preserves_product_and_polynomial - E.m₁ ≤ j := by
  have hm := E.one_le_initial_index
  have h_loc_22619 := E.first_index_le
  constructor
  · intro h
    have h2 : j + (E.preserves_product_and_polynomial - 1 - j) / E.m₁ * E.m₁ = j := congrArg Prod.snd h
    by_contra hc
    push_neg at hc
    have hpos : 0 < (E.preserves_product_and_polynomial - 1 - j) / E.m₁ := Nat.div_pos (by omega) (by omega)
    have h3 : 0 < (E.preserves_product_and_polynomial - 1 - j) / E.m₁ * E.m₁ := Nat.mul_pos hpos (by omega)
    omega
  · intro h
    have hk : (E.preserves_product_and_polynomial - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by omega)
    show (E.DifferentialGeneratingSystem⁻¹ ^ ((E.preserves_product_and_polynomial - 1 - j) / E.m₁) * τ, j + (E.preserves_product_and_polynomial - 1 - j) / E.m₁ * E.m₁) = (τ, j)
    rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem configuration_card (E : BlowupSequenceOpenCover L) : (E.configuration_weight_sum.card : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) * E.m₁ := by
  classical
  have hm := E.one_le_initial_index
  have h_loc_22619 := E.first_index_le
  have ht : E.configuration_weight_sum = Finset.univ ×ˢ Finset.Ico (E.preserves_product_and_polynomial - E.m₁) E.preserves_product_and_polynomial := by
    ext ⟨τ, j⟩
    simp only [BlowupSequenceOpenCover.configuration_weight_sum, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨τ', j'⟩, hj', he⟩
      have h2 : j' + (E.preserves_product_and_polynomial - 1 - j') / E.m₁ * E.m₁ = j := congrArg Prod.snd he
      have h1 := Nat.mod_add_div (E.preserves_product_and_polynomial - 1 - j') E.m₁
      have h3 := Nat.mod_lt (E.preserves_product_and_polynomial - 1 - j') (by omega : 0 < E.m₁)
      rw [mul_comm] at h1
      simp only at hj'
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨(τ, j), by simpa using h2, (galois_step_fixed_iff E τ h2).2 h1⟩
  rw [ht, Finset.card_product, Finset.card_univ, Nat.card_Ico, Nat.cast_mul,
    show E.preserves_product_and_polynomial - (E.preserves_product_and_polynomial - E.m₁) = E.m₁ by omega]

theorem card_galois_eq_card_domain (E : BlowupSequenceOpenCover L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
  have h := IsGalois.card_aut_eq_finrank ℚ L
  rw [← Module.finrank_eq_card_basis E.w.b, ← h]
  try simp [Nat.card_eq_fintype_card]

theorem configuration_log_weight (E : BlowupSequenceOpenCover L) :
    (E.N₁ : ℝ) * (E.arithmetic_measure_constant * (E.configuration_weight_sum.card : ℝ)) =
      ((E.N₁ : ℝ) - 1) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  have hD : (Fintype.card E.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
    exact_mod_cast (card_galois_eq_card_domain E).symm
  have h_loc_2841 : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.relation_term_weight
  rw [configuration_card, hD, ← h_loc_2841, BlowupSequenceOpenCover.arithmetic_measure_constant]
  ring

theorem four_inv_pow_le_inv_sq (E : BlowupSequenceOpenCover L) (k : ℕ) :
    4 * (E.Z ^ (2 * k + 2))⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
  have int_109 := E.number_field_measure_eq
  have h_lt_305 : 0 < E.Z := by linarith
  rw [inv_pow, ← pow_mul, pow_add, mul_inv, mul_comm k 2]
  have h1 : 0 ≤ (E.Z ^ (2 * k))⁻¹ := by positivity
  have h2 : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  nlinarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exi_109 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁)) →
      SmallRangeSequence E.w E.sc m q → E.arithmetic_parameter_condition_1 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → siegel_uniformization_1 X →
      dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) q X)) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) ≤
        (Real.sqrt E.N₁)⁻¹ * isi_100 (E.scaled_coordinate_measure σ r X) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, h₁⟩ := NumberFieldDistributions.eventually_plane_integral_estimate hH (2 * k + 2)
  obtain ⟨c₂, h₂⟩ := NumberFieldDistributions.antitone_weight_support_estimate (L := L) (2 * k + 2)
  obtain ⟨c₃, h₃⟩ := NumberFieldDistributions.arithmetic_parameter_double (L := L) (2 * k + 2)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE m r q _ σ X hm hrm h_loc_17113 hmn hσ h_loc_12459 hr exists_square_parameter_configuration hei_109 hq hs h_loc_5649 hX
  have h_loc_9427 := hE.mono (le_max_left _ _)
  have h_loc_11752 := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_loc_13482 := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlo := h₁ E h_loc_9427 m r q σ X hm hrm h_loc_17113 hmn hσ h_loc_12459 hr exists_square_parameter_configuration hei_109 hq hs h_loc_5649 hX
  have hrd := h₂ E h_loc_11752 m r q σ X hm hrm h_loc_17113 hmn hσ h_loc_12459 hr hq hX
  have hpi := h₃ E h_loc_13482 m r q σ X hσ h_loc_12459 hr hq hs hX
  have h_loc_1709 := NumberFieldDistributions.configuration_log_weight E
  have h_loc_20426 := NumberFieldDistributions.four_inv_pow_le_inv_sq E k
  set IsSymplecticLatticeComparison := E.A • E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) q X with h_loc_12931
  set projections_preserve_neg_eigenspace := E.scaled_coordinate_measure σ r X with hPc
  set e := E.g.β ^ 2 * (E.Z ^ (2 * k + 2))⁻¹ with he
  set S := ∑ j ∈ Finset.range r, σ j ^ 2 with hS
  set lie_word_valuation_family := (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) with hDL
  set Q := E.arithmetic_measure_constant * (E.configuration_weight_sum.card : ℝ) with hQ
  have hvol : E.S.compact_chart_density_gluing (E.S.exists_fixed_tripotent_of_idempotent projections_preserve_neg_eigenspace) = 0 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties projections_preserve_neg_eigenspace projections_preserve_neg_eigenspace).2.1
  have h_le_1971 : dist (E.S.exists_fixed_tripotent_of_idempotent projections_preserve_neg_eigenspace) ProjectiveKobayashiChain.o = isi_100 projections_preserve_neg_eigenspace.exists_maximal_ideal_of_valuation := E.S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value projections_preserve_neg_eigenspace
  have h_loc_9018 : dist (E.S.exists_fixed_tripotent_of_idempotent projections_preserve_neg_eigenspace) (E.S.exists_fixed_tripotent_of_idempotent IsSymplecticLatticeComparison) ^ 2 ≤ isi_100 projections_preserve_neg_eigenspace.exists_maximal_ideal_of_valuation ^ 2 + isi_100 IsSymplecticLatticeComparison.exists_maximal_ideal_of_valuation ^ 2 - 2 * E.S.b IsSymplecticLatticeComparison (E.S.exists_fixed_tripotent_of_idempotent projections_preserve_neg_eigenspace) := by
    have h := (E.S.exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le IsSymplecticLatticeComparison projections_preserve_neg_eigenspace).2 (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent projections_preserve_neg_eigenspace) hvol
    first
      | (rw [E.S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value projections_preserve_neg_eigenspace] at h; exact h)
      | (erw [E.S.place.dist_basepoint_eq_filtration_value projections_preserve_neg_eigenspace] at h; exact h)
      | (erw [h_le_1971] at h; exact h)
  have h_le_7787 : isi_100 projections_preserve_neg_eigenspace.exists_maximal_ideal_of_valuation ^ 2 ≤ isi_100 projections_preserve_neg_eigenspace ^ 2 :=
    pow_le_pow_left₀ (matrix_norm_nonneg _) (Mri_100.size_le_of_bounded_filtration E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral projections_preserve_neg_eigenspace) 2
  have h_le_5849 : isi_100 IsSymplecticLatticeComparison.exists_maximal_ideal_of_valuation ^ 2 ≤ isi_100 IsSymplecticLatticeComparison ^ 2 :=
    pow_le_pow_left₀ (matrix_norm_nonneg _) (Mri_100.size_le_of_bounded_filtration E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral IsSymplecticLatticeComparison) 2
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
  have h_le_1119 : (0 : ℝ) < E.N₁ := by linarith
  have h_lt_305 : 0 < E.Z := by linarith [E.number_field_measure_eq]
  have he0 : 0 ≤ e := by
    rw [he]; exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_nonneg h_lt_305.le _))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg (σ j)
  have has_deriv_at_linear_mul_difference : dist (E.S.exists_fixed_tripotent_of_idempotent projections_preserve_neg_eigenspace) (E.S.exists_fixed_tripotent_of_idempotent IsSymplecticLatticeComparison) ^ 2 ≤ isi_100 projections_preserve_neg_eigenspace ^ 2 - Q * S + 3 * e := by linarith
  have h1 : ((E.N₁ : ℝ) - 1) * (isi_100 projections_preserve_neg_eigenspace ^ 2 - e) ≤ ((E.N₁ : ℝ) - 1) * (lie_word_valuation_family * S) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_loc_1758 := mul_le_mul_of_nonneg_left has_deriv_at_linear_mul_difference h_le_1119.le
  have h_loc_15147 : (E.N₁ : ℝ) * (Q * S) = ((E.N₁ : ℝ) - 1) * (lie_word_valuation_family * S) := by
    rw [← mul_assoc, h_loc_1709]; ring
  have key : (E.N₁ : ℝ) * dist (E.S.exists_fixed_tripotent_of_idempotent projections_preserve_neg_eigenspace) (E.S.exists_fixed_tripotent_of_idempotent IsSymplecticLatticeComparison) ^ 2 ≤ isi_100 projections_preserve_neg_eigenspace ^ 2 + 4 * E.N₁ * e := by
    linarith
  have grading_compatibility_of_conjugation : dist (E.S.exists_fixed_tripotent_of_idempotent projections_preserve_neg_eigenspace) (E.S.exists_fixed_tripotent_of_idempotent IsSymplecticLatticeComparison) ^ 2 ≤ isi_100 projections_preserve_neg_eigenspace ^ 2 / E.N₁ + 4 * e := by
    rw [← sub_nonneg]
    have hx : isi_100 projections_preserve_neg_eigenspace ^ 2 / E.N₁ + 4 * e - dist (E.S.exists_fixed_tripotent_of_idempotent projections_preserve_neg_eigenspace) (E.S.exists_fixed_tripotent_of_idempotent IsSymplecticLatticeComparison) ^ 2 =
        (isi_100 projections_preserve_neg_eigenspace ^ 2 + 4 * E.N₁ * e - E.N₁ * dist (E.S.exists_fixed_tripotent_of_idempotent projections_preserve_neg_eigenspace) (E.S.exists_fixed_tripotent_of_idempotent IsSymplecticLatticeComparison) ^ 2) / E.N₁ := by
      field_simp
    rw [hx]
    exact div_nonneg (by linarith) h_le_1119.le
  rw [dist_comm]
  have analytic_polynomial_condition_of_special_linear : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_nonneg E.g.beta_condition.le (inv_nonneg.2 (pow_nonneg h_lt_305.le _))
  have ha0 : 0 ≤ (Real.sqrt E.N₁)⁻¹ * isi_100 projections_preserve_neg_eigenspace := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (matrix_norm_nonneg _)
  refine (pow_le_pow_iff_left₀ dist_nonneg (add_nonneg ha0 analytic_polynomial_condition_of_special_linear) two_ne_zero).1 ?_
  have polynomial_differentiation : ((Real.sqrt E.N₁)⁻¹ * isi_100 projections_preserve_neg_eigenspace) ^ 2 = isi_100 projections_preserve_neg_eigenspace ^ 2 / E.N₁ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt h_le_1119.le]
    ring
  have hb2 : 4 * e ≤ (E.g.β * (E.Z ^ k)⁻¹) ^ 2 := by
    rw [he, mul_pow]
    linarith [mul_le_mul_of_nonneg_left h_loc_20426 (sq_nonneg E.g.β)]
  have hab := mul_nonneg ha0 analytic_polynomial_condition_of_special_linear
  rw [add_sq]
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
