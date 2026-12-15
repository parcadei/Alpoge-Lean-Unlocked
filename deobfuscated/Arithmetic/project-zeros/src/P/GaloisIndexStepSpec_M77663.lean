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

private theorem measure_scale_nonneg_1 (j : ℕ) : 0 ≤ E.measure_scale_2 j := by
  unfold measure_scale_2
  have := E.g.beta_condition
  positivity

private theorem beta_le_measure_scale (j : ℕ) : E.g.β ≤ E.measure_scale_2 j := by
  unfold measure_scale_2
  have hb := E.g.beta_condition
  have hη := E.g.inv_sq_pos
  have h1 : 1 ≤ Real.exp (j * E.N₁ * E.g.η) := Real.one_le_exp (by positivity)
  nlinarith

private theorem measure_scale_mono {i j : ℕ} (h : i ≤ j) : E.measure_scale_2 i ≤ E.measure_scale_2 j := by
  unfold measure_scale_2
  have hb := E.g.beta_condition
  have hη := E.g.inv_sq_pos
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  gcongr

private theorem five_le_prime : (5 : ℝ) ≤ E.P := by
  have := E.five_le_of_matrix_bound
  exact_mod_cast this

private theorem measure_scale_add_period (j : ℕ) : E.measure_scale_2 (j + E.m₁) = E.P * E.measure_scale_2 j := by
  unfold measure_scale_2
  have hP : (0 : ℝ) < E.P := by linarith [five_le_prime E]
  push_cast
  rw [show ((j : ℝ) + E.m₁) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + E.N₁ * E.m₁ * E.g.η by ring, Real.exp_add,
    E.relation_term_weight, Real.exp_log hP]
  ring

private theorem remaining_index_lt_period {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) :
    V.2 < E.preserves_product_and_polynomial ∧ E.preserves_product_and_polynomial - 1 - V.2 < E.m₁ := by
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hV
  have hx2 : x.2 < E.preserves_product_and_polynomial := Finset.mem_range.1 (Finset.mem_product.1 hx).2
  have hm : 0 < E.m₁ := E.one_le_initial_index
  have h1 := Nat.div_add_mod (E.preserves_product_and_polynomial - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.preserves_product_and_polynomial - 1 - x.2) hm
  simp only [galois_index_step]
  rw [mul_comm] at h1
  generalize (E.preserves_product_and_polynomial - 1 - x.2) / E.m₁ * E.m₁ = M at h1 ⊢
  omega

private theorem mul_le_of_lt_conjugate_index {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.conjugate_index V) : k * E.m₁ ≤ V.2 := by
  unfold conjugate_index at hk
  exact (Nat.le_div_iff_mul_le E.one_le_initial_index).1 (by omega)

private theorem measure_index_base_change {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) {k : ℕ}
    (hk : k < E.conjugate_index V) : E.measure_index (E.base_change_coordinate_map V k).2 = k := by
  obtain ⟨hV2, hVr⟩ := remaining_index_lt_period E hV
  have global_bound_of_local_estimates_1 := mul_le_of_lt_conjugate_index E hk
  have hm : 0 < E.m₁ := E.one_le_initial_index
  simp only [measure_index, base_change_coordinate_map]
  have e : E.preserves_product_and_polynomial - 1 - (V.2 - k * E.m₁) = (E.preserves_product_and_polynomial - 1 - V.2) + k * E.m₁ := by
    generalize k * E.m₁ = M at global_bound_of_local_estimates_1 ⊢
    omega
  rw [e, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hVr, zero_add]

private theorem exists_sequence_interval (f : ℕ → ℕ) {h j : ℕ} (hj : j < Local_1.finite_norm_estimate.sequence_index f h) :
    ∃ i < h, Local_1.finite_norm_estimate.sequence_index f i ≤ j ∧ j < Local_1.finite_norm_estimate.sequence_index f (i + 1) := by
  induction h with
  | zero => simp [Local_1.finite_norm_estimate.sequence_index] at hj
  | succ h ih =>
    by_cases hlt : j < Local_1.finite_norm_estimate.sequence_index f h
    · obtain ⟨i, hi, h1, h2⟩ := ih hlt
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨h, by omega, by omega, hj⟩

private theorem conjugate_bound_mem_interval (f : PolynomialListBounds L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) :
    E.measure_scale_2 (E.base_change_coordinate_map V k).2 / E.P ≤ E.conjugate_polynomial_bound f V k ∧
      E.conjugate_polynomial_bound f V k ≤ E.measure_scale_2 (E.base_change_coordinate_map V k).2 := by
  have hP : (1 : ℝ) ≤ E.P := by linarith [five_le_prime E]
  have h0 := measure_scale_nonneg_1 E (E.base_change_coordinate_map V k).2
  have hd : E.measure_scale_2 (E.base_change_coordinate_map V k).2 / E.P ≤ E.measure_scale_2 (E.base_change_coordinate_map V k).2 := div_le_self h0 hP
  unfold conjugate_polynomial_bound
  split_ifs
  · exact ⟨le_rfl, hd⟩
  · exact ⟨hd, le_rfl⟩

theorem base_change_coordinate_spec {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) {k : ℕ} (hk : k < E.conjugate_index V) :
    E.galois_index_step (E.base_change_coordinate_map V k) = V ∧ (E.base_change_coordinate_map V k).2 < E.preserves_product_and_polynomial := by
  obtain ⟨hV2, -⟩ := remaining_index_lt_period E hV
  have global_bound_of_local_estimates_1 := mul_le_of_lt_conjugate_index E hk
  have hn := measure_index_base_change E hV hk
  refine ⟨?_, ?_⟩
  · change (E.DifferentialGeneratingSystem⁻¹ ^ E.measure_index (E.base_change_coordinate_map V k).2 * (E.base_change_coordinate_map V k).1,
      (E.base_change_coordinate_map V k).2 + E.measure_index (E.base_change_coordinate_map V k).2 * E.m₁) = V
    rw [hn]
    simp only [base_change_coordinate_map]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, inv_mul_cancel_left]
    · exact Nat.sub_add_cancel global_bound_of_local_estimates_1
  · simp only [base_change_coordinate_map]
    exact lt_of_le_of_lt (Nat.sub_le _ _) hV2

theorem galois_index_step_spec (x : (L ≃ₐ[ℚ] L) × ℕ) (hx : x.2 < E.preserves_product_and_polynomial) :
    E.base_change_coordinate_map (E.galois_index_step x) (E.measure_index x.2) = x ∧ E.measure_index x.2 < E.conjugate_index (E.galois_index_step x) := by
  have hm : 0 < E.m₁ := E.one_le_initial_index
  refine ⟨?_, ?_⟩
  · simp only [base_change_coordinate_map, galois_index_step, measure_index]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, mul_inv_cancel_left]
    · exact Nat.add_sub_cancel _ _
  · simp only [conjugate_index, galois_index_step, measure_index]
    rw [Nat.add_mul_div_right _ _ hm]
    generalize x.2 / E.m₁ = A
    generalize (E.preserves_product_and_polynomial - 1 - x.2) / E.m₁ = B
    omega

theorem conjugate_index_polynomial (f : PolynomialListBounds L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) :
    Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) (E.conjugate_index V) = E.conjugate_index_1 f V := by
  unfold Local_1.finite_norm_estimate.sequence_index conjugate_index_1
  refine Finset.sum_nbij' (E.base_change_coordinate_map V) (fun x => E.measure_index x.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k < E.conjugate_index V := Finset.mem_range.1 hk
    obtain ⟨h1, h2⟩ := base_change_coordinate_spec E hV hk'
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨h2, h1⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (galois_index_step_spec E x hx.1).2
    rw [hx.2] at h
    exact Finset.mem_range.2 h
  · intro k hk
    exact measure_index_base_change E hV (Finset.mem_range.1 hk)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (galois_index_step_spec E x hx.1).1
    rw [hx.2] at h
    exact h
  · intro k hk
    simp only [galois_polynomial_bound, if_pos (Finset.mem_range.1 hk)]

theorem conjugate_polynomial_bound_nonneg (f : PolynomialListBounds L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : 0 ≤ E.conjugate_polynomial_bound f V k := by
  exact le_trans (div_nonneg (measure_scale_nonneg_1 E _) (Nat.cast_nonneg _)) (conjugate_bound_mem_interval E f V k).1

theorem conjugate_bound_antitone (f : PolynomialListBounds L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) {k k' : ℕ} (h_le_515 : k ≤ k')
    (hk' : k' < E.conjugate_index V) : E.conjugate_polynomial_bound f V k' ≤ E.conjugate_polynomial_bound f V k := by
  have hP : (0 : ℝ) < E.P := by linarith [five_le_prime E]
  have hkm' := mul_le_of_lt_conjugate_index E hk'
  have hkk' : k * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ h_le_515
  have hle : E.measure_scale_2 (E.base_change_coordinate_map V k').2 ≤ E.measure_scale_2 (E.base_change_coordinate_map V k).2 :=
    measure_scale_mono E (Nat.sub_le_sub_left hkk' _)
  unfold conjugate_polynomial_bound
  split_ifs with h1 h2 h2
  · exact div_le_div_of_nonneg_right hle hP.le
  · exact absurd (fun k'' hk'' => h1 k'' (lt_of_lt_of_le hk'' h_le_515)) h2
  · have hlt : k < k' := by
      rcases lt_or_eq_of_le h_le_515 with h | h
      · exact h
      · subst h
        exact absurd h2 h1
    have val_151 : (k + 1) * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at val_151
    simp only [base_change_coordinate_map]
    have e1 : V.2 - k * E.m₁ = (V.2 - k * E.m₁ - E.m₁) + E.m₁ := by
      generalize k * E.m₁ = M at val_151 hkk' ⊢
      generalize k' * E.m₁ = M' at val_151 hkk' hkm' ⊢
      omega
    have e2 : V.2 - k' * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
      generalize k * E.m₁ = M at val_151 hkk' ⊢
      generalize k' * E.m₁ = M' at val_151 hkk' hkm' ⊢
      omega
    rw [e1, measure_scale_add_period, le_div_iff₀ hP]
    have := measure_scale_mono E e2
    nlinarith
  · exact hle

theorem conjugate_sequence_eq_zero (f : PolynomialListBounds L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) {j : ℕ}
    (hj : E.conjugate_index_1 f V ≤ j) : E.conjugate_bound_sequence f V j = 0 := by
  unfold conjugate_bound_sequence
  apply Local_1.finite_norm_estimate.finsum_zero_of_index_le
  rw [conjugate_index_polynomial E f hV]
  exact hj

theorem conjugate_bounds_nonneg (f : PolynomialListBounds L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) :
    Antitone (E.conjugate_bound_sequence f V) ∧ ∀ j, 0 ≤ E.conjugate_bound_sequence f V j := by
  have hμ : ∀ i < E.conjugate_index V, 0 ≤ E.conjugate_polynomial_bound f V i := fun i _ => conjugate_polynomial_bound_nonneg E f V i
  exact ⟨Local_1.finite_norm_estimate.antitone_weighted_finsum hμ, fun j => Local_1.finite_norm_estimate.finite_support_sigma_sum_nonneg hμ j⟩

theorem conjugate_bound_zero_or_ge (f : PolynomialListBounds L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.preserves_product_and_polynomial) (h_le_7061 : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) (j : ℕ) :
    (E.conjugate_bound_sequence f V j - E.conjugate_bound_sequence f V (j + 1) = 0 ∨
        E.g.β / E.sc.T ≤ E.conjugate_bound_sequence f V j - E.conjugate_bound_sequence f V (j + 1)) ∧
      E.conjugate_bound_sequence f V j - E.conjugate_bound_sequence f V (j + 1) ≤ E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁) := by
  have h_loc_11658 := five_le_prime E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.beta_condition
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have h_loc_24493 := measure_scale_nonneg_1 E (E.preserves_product_and_polynomial - E.m₁)
  unfold conjugate_bound_sequence
  by_cases hj : Local_1.finite_norm_estimate.sequence_index (E.galois_polynomial_bound f V) (E.conjugate_index V) ≤ j
  · rw [Local_1.finite_norm_estimate.finsum_zero_of_index_le hj, Local_1.finite_norm_estimate.finsum_zero_of_index_le (le_trans hj (Nat.le_succ j))]
    exact ⟨Or.inl (by ring), by linarith⟩
  · push_neg at hj
    obtain ⟨i, hi, h1, h2⟩ := exists_sequence_interval (E.galois_polynomial_bound f V) hj
    rw [Local_1.finite_norm_estimate.finsum_succ_sub_eq_mass hi h1 h2]
    have hdi : E.galois_polynomial_bound f V i ≠ 0 := by
      rw [Local_1.finite_norm_estimate.sequence_index_succ] at h2
      omega
    have hfi : f (E.base_change_coordinate_map V i).1 (E.base_change_coordinate_map V i).2 ≠ 0 := by
      simpa only [galois_polynomial_bound, if_pos hi] using hdi
    have hbelow := hf _ _ hfi
    obtain ⟨hs1, det_eq_weight_two_minor⟩ := conjugate_bound_mem_interval E f V i
    refine ⟨Or.inr ?_, ?_⟩
    · have hbl := beta_le_measure_scale E (E.base_change_coordinate_map V i).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.measure_scale_2 (E.base_change_coordinate_map V i).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    · exact det_eq_weight_two_minor.trans (measure_scale_mono E (by omega))

theorem combined_conjugate_bound_le {ι : Type} [Fintype ι] {f : ι → PolynomialListBounds L} {n m F : ℕ} {Λ : ℝ}
    (h : E.PolynomialListSizeBounds f n m F Λ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) (j : ℕ) :
    E.conjugate_bound_sequence (combine_polynomial_list_bounds f) V j ≤ F * Λ / E.P := by
  have h_loc_11658 := five_le_prime E
  have hP : (0 : ℝ) < E.P := by linarith
  have hΛ := h.lambda_nonneg
  have height_linear_forms_le : ∀ k < E.conjugate_index V, E.galois_polynomial_bound (combine_polynomial_list_bounds f) V k ≠ 0 →
      E.measure_scale_2 ((E.base_change_coordinate_map V k).2 + 1) ≤ Λ := by
    intro k hk hdk
    have hsum : ∑ a, f a (E.base_change_coordinate_map V k).1 (E.base_change_coordinate_map V k).2 ≠ 0 := by
      simpa only [galois_polynomial_bound, if_pos hk, combine_polynomial_list_bounds] using hdk
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact h.normalized_error_le_neg_rpow a _ _ ha
  have h_loc_8839 : ∀ i < E.conjugate_index V, E.galois_polynomial_bound (combine_polynomial_list_bounds f) V i ≠ 0 → E.conjugate_polynomial_bound (combine_polynomial_list_bounds f) V i ≤ Λ / E.P := by
    intro i hi hdi
    unfold conjugate_polynomial_bound
    split_ifs with h_loc_15793
    · exact div_le_div_of_nonneg_right ((measure_scale_mono E (Nat.le_succ _)).trans (height_linear_forms_le i hi hdi)) hP.le
    · push_neg at h_loc_15793
      obtain ⟨k, hk, hdk⟩ := h_loc_15793
      have global_bound_of_local_estimates_1 := mul_le_of_lt_conjugate_index E hi
      have val_151 : (k + 1) * E.m₁ ≤ i * E.m₁ := Nat.mul_le_mul_right _ hk
      rw [add_mul, one_mul] at val_151
      have hk' := height_linear_forms_le k (lt_trans hk hi) hdk
      simp only [base_change_coordinate_map] at hk' ⊢
      have e1 : E.measure_scale_2 (V.2 - k * E.m₁) = E.P * E.measure_scale_2 (V.2 - k * E.m₁ - E.m₁) := by
        rw [← measure_scale_add_period]
        congr 1
        generalize k * E.m₁ = M at val_151 ⊢
        generalize i * E.m₁ = M' at val_151 global_bound_of_local_estimates_1 ⊢
        omega
      have e2 : V.2 - i * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
        generalize k * E.m₁ = M at val_151 ⊢
        generalize i * E.m₁ = M' at val_151 global_bound_of_local_estimates_1 ⊢
        omega
      have h3 := measure_scale_mono E e2
      have h4 := measure_scale_mono E (Nat.le_succ (V.2 - k * E.m₁))
      rw [le_div_iff₀ hP]
      nlinarith
  calc E.conjugate_bound_sequence (combine_polynomial_list_bounds f) V j ≤ E.conjugate_bound_sequence (combine_polynomial_list_bounds f) V 0 :=
        (conjugate_bounds_nonneg E (combine_polynomial_list_bounds f) hV).1 (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range (E.conjugate_index V), (E.galois_polynomial_bound (combine_polynomial_list_bounds f) V i : ℝ) * E.conjugate_polynomial_bound (combine_polynomial_list_bounds f) V i := by
        unfold conjugate_bound_sequence
        exact Local_1.finite_norm_estimate.smul_zero_eq_three
    _ ≤ ∑ i ∈ Finset.range (E.conjugate_index V), (E.galois_polynomial_bound (combine_polynomial_list_bounds f) V i : ℝ) * (Λ / E.P) := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hd : E.galois_polynomial_bound (combine_polynomial_list_bounds f) V i = 0
        · simp [hd]
        · exact mul_le_mul_of_nonneg_left (h_loc_8839 i (Finset.mem_range.1 hi) hd) (Nat.cast_nonneg _)
    _ = (E.conjugate_index_1 (combine_polynomial_list_bounds f) V : ℝ) * (Λ / E.P) := by
        rw [← Finset.sum_mul, ← conjugate_index_polynomial E (combine_polynomial_list_bounds f) hV]
        unfold Local_1.finite_norm_estimate.sequence_index
        push_cast
        rfl
    _ ≤ F * (Λ / E.P) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.flat_sum_le V) (div_nonneg hΛ hP.le)
    _ = F * Λ / E.P := by ring

theorem galois_polynomial_nonzero_criterion (f : PolynomialListBounds L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.preserves_product_and_polynomial) (h_le_7061 : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) {k : ℕ} (hk : k < E.conjugate_index V) (h_inj_122 : E.galois_polynomial_bound f V k ≠ 0) :
    (∀ j, E.polynomial_list_profile f V k j ≤ E.conjugate_bound_sequence f V j) ∧ (∀ j, E.conjugate_index_1 f V ≤ j → E.polynomial_list_profile f V k j = 0) ∧
      ∀ j, E.polynomial_list_profile f V k j - E.polynomial_list_profile f V k (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ E.polynomial_list_profile f V k j - E.polynomial_list_profile f V k (j + 1) ∧
          E.polynomial_list_profile f V k j - E.polynomial_list_profile f V k (j + 1) ≤ E.measure_scale_2 (E.base_change_coordinate_map V k).2) := by
  have h_loc_11658 := five_le_prime E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.beta_condition
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have hμ : ∀ i < E.conjugate_index V, 0 ≤ E.conjugate_polynomial_bound f V i := fun i _ => conjugate_polynomial_bound_nonneg E f V i
  have hanti : ∀ i k, i ≤ k → k < E.conjugate_index V → E.conjugate_polynomial_bound f V k ≤ E.conjugate_polynomial_bound f V i :=
    fun i k hik hk => conjugate_bound_antitone E f hV hik hk
  have hle : ∀ j, E.polynomial_list_profile f V k j ≤ E.conjugate_bound_sequence f V j := fun j =>
    (Local_1.finite_norm_estimate.rounded_tangent_le (hμ k hk) j).trans (Local_1.finite_norm_estimate.tangent_le_profile hμ hanti hk j)
  refine ⟨hle, fun j hj => ?_, fun j => ?_⟩
  · have h1 := hle j
    rw [conjugate_sequence_eq_zero E f hV hj] at h1
    have h0 : 0 ≤ E.polynomial_list_profile f V k j := le_max_left _ _
    linarith
  · have ht : 0 < E.g.β / E.sc.T := div_pos hb hT
    obtain ⟨hs1, det_eq_weight_two_minor⟩ := conjugate_bound_mem_interval E f V k
    have htμ : E.g.β / E.sc.T ≤ E.conjugate_polynomial_bound f V k := by
      have hbl := beta_le_measure_scale E (E.base_change_coordinate_map V k).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.measure_scale_2 (E.base_change_coordinate_map V k).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    rcases Local_1.finite_norm_estimate.rounded_tangent_step_cases hμ ht hk htμ j with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2.trans det_eq_weight_two_minor⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
