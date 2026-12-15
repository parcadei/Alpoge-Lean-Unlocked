module

public import P.SmallRangeSequence_M22798
public import P.FiniteUnionLeSum_M19182
public import P.NonnegativeFamilyBoundMono_M12532
public import P.LogScaleEstimate_M34058
public import P.IndexedPresentationEstimate_M73593
public import P.ApproximationExponentLe_M83637

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem rational_scale_comparison {rational_scale_1 : RationalUltrascale} (hω : rational_scale_1.ω = sc.ω) (hlo : rational_scale_1.lo = sc.lo) (hY : rational_scale_1.Y = sc.Y) {m q : ℕ}
    [NeZero q] (hm : rational_scale_1.n ≤ m) (he : rational_scale_1.e ≤ sc.e / sc.T ^ 2)
    (hd : (Fintype.card w.D : ℝ) ≤ rational_scale_1.τ * sc.lo) {a : galois_weight_type L}
    (J : w.scaled_measure_family rational_scale_1 q a) (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    dist (w.coordinate_measure J X) (R.pow_100 a q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have h_le_1780 := FieldDistribution_1.one_le_lower_scale ha
  obtain ⟨g, h_loc_2635, -, -⟩ := ha.2.2
  have h_lt_1085 : w.extension_set_of_finset ^ 10 ≤ sc.T := h_loc_2635.2.2.2
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have hc1 : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have h_loc_6340 : w.extension_set_of_finset ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans h_lt_1085
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have hep := sc.ramification_index_pos
  have h_loc_6344 := sc.linear_count_le_log_cube
  have he0 := rational_scale_1.ramification_index_pos
  have adj_101 := rational_scale_1.hundred_le_thirtieth_power
  have h_le_6183 := rational_scale_1.cubic_splitting_bound
  have h_loc_2166 := rational_scale_1.linear_count_le_log_cube
  have h_loc_18580 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_loc_6344.trans (by rw [div_le_one h_loc_18580]; linarith)
  have h_loc_19294 : rational_scale_1.e ≤ 1 := h_loc_2166.trans (by rw [div_le_one (by linarith)]; linarith)
  have prime_measure_eq_1 : ∀ τ : L ≃ₐ[ℚ] L, ∃ ζ : w.EquivariantApproximation sc.ω τ q rational_scale_1.n (a τ) rational_scale_1.G rational_scale_1.G rational_scale_1.e rational_scale_1.τ rational_scale_1.e,
      ζ.Y = (J τ).Y := by
    intro τ
    rw [← hω]
    exact ⟨(J τ).toEquivariantApproximation, rfl⟩
  choose ζ hζ using prime_measure_eq_1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : w.coordinate_measure J X = prime_power_fiber_scaling_finset_sum Finset.univ fun τ => (ζ τ).Y X := by
    simp only [com_125.Field.Quantitative_1.FlatUltrafilterModel.coordinate_measure, hζ]
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  obtain ⟨M, h_arg_5284⟩ : ∃ M : ℝ, M = max (rational_scale_1.G / rational_scale_1.e) (sc.G / sc.e) := ⟨_, rfl⟩
  have h_loc_3537 : rational_scale_1.G / rational_scale_1.e ≤ M := h_arg_5284 ▸ le_max_left _ _
  have hM₁ : sc.G / sc.e ≤ M := h_arg_5284 ▸ le_max_right _ _
  have h_le_3324 : rational_scale_1.G ≤ rational_scale_1.G / rational_scale_1.e := le_div_self (by linarith) he0 h_loc_19294
  have h_loc_10555 : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) hep he1
  have h_le_240 : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := by
    rcases le_total (rational_scale_1.G / rational_scale_1.e) (sc.G / sc.e) with h | h
    · rw [h_arg_5284, max_eq_right h]; exact sc.bound_trans_eq
    · rw [h_arg_5284, max_eq_left h, ← hω]; exact rational_scale_1.bound_trans_eq
  have h_le_7141 : 1 ≤ rational_scale_1.e * M ^ 3 := by
    have h1 : 1 ≤ M := by linarith
    have h2 : M ≤ M ^ 3 := le_self_pow₀ h1 (by norm_num)
    have h3 : rational_scale_1.e * (rational_scale_1.G / rational_scale_1.e) = rational_scale_1.G := by field_simp
    have h4 : rational_scale_1.e * M ≤ rational_scale_1.e * M ^ 3 := mul_le_mul_of_nonneg_left h2 he0.le
    have h5 : rational_scale_1.e * (rational_scale_1.G / rational_scale_1.e) ≤ rational_scale_1.e * M := mul_le_mul_of_nonneg_left h_loc_3537 he0.le
    linarith
  have h_mem_1342 : 1 ≤ sc.e * M := by
    have h5 : sc.e * (sc.G / sc.e) ≤ sc.e * M := mul_le_mul_of_nonneg_left hM₁ hep.le
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    linarith
  have hcM : w.extension_set_of_finset ≤ M := by linarith
  have h_loc_13828 : rational_scale_1.G ≤ M := by linarith
  have h_loc_3028 : sc.G ≤ M := by linarith
  obtain ⟨h_cont_51, h_le_6791⟩ := EquivariantLogBounds.log_scale_estimate (valuation_filtration_piece := rational_scale_1.G) (block_fractional_action := rational_scale_1.G) (e₁ := rational_scale_1.e) (e := sc.e) (G := sc.G)
    exists_normalized_moment_derivative hdc hcM (by linarith) h_loc_13828 (by linarith) h_loc_13828 he0 h_loc_19294 h_le_7141 hep he1 h_mem_1342 (by linarith) h_loc_3028 h_le_240 hΛ
    rfl rfl rfl
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_loc_6340
  have hde : (Fintype.card w.D : ℝ) * rational_scale_1.e ≤ sc.e / sc.T := by
    calc (Fintype.card w.D : ℝ) * rational_scale_1.e ≤ sc.T * (sc.e / sc.T ^ 2) := mul_le_mul h_loc_24193 he he0.le h_loc_18580.le
      _ = sc.e / sc.T := by field_simp
  have h_le_721 : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left hep.le (by norm_num) hT
  have hε : (Fintype.card w.D : ℝ) * rational_scale_1.e ≤ 1 / 20 := by linarith
  have hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ rational_scale_1.τ := by
    rw [div_le_iff₀ (by linarith)]; exact hd
  have h_loc_9143 := FieldDistribution_1.equivariant_arithmetic_family_bound R hc ha hq hm hX (fun τ => (ζ τ).Y X)
    (fun τ => ((ζ τ).preserved_under_nonneg_shift X hX).mul_volume_ball_le_lintegral_of_circle_average) (fun τ => (ζ τ).approx X hX) (fun τ => (ζ τ).names X hX)
    (fun τ => (J τ).concatenate_intervals) (by linarith) (by linarith) he0 h_loc_19294 he0.le he0.le hε hτ rfl rfl rfl h_cont_51 h_le_6791
  have polynomial_relation_iff : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have h_le_4170 := mul_le_mul_of_nonneg_left polynomial_relation_iff hep.le
  linarith

theorem bounded_weight_approximation_bound {m q n : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q)
    (hn : n ≤ m) {valuation_filtration_piece block_fractional_action e₁ τ₁ ε₁ : ℝ} (J : ∀ τ : L ≃ₐ[ℚ] L, w.EquivariantApproximation sc.ω τ q n (a τ) valuation_filtration_piece block_fractional_action e₁ τ₁ ε₁)
    (hst : ∀ τ, nonnegative_function_family_bound n (a τ)) (he₁ : e₁ ≤ 1)
    (hR : valuation_filtration_piece ≤ sc.G) (h_loc_7283 : block_fractional_action ≤ sc.G) (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    (hX : siegel_uniformization_1 X)
    (h_loc_11213 : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_lift_condition_1 P n τ₁ E (w.conjugate_integer_family τ X)) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ fun τ => (J τ).Y X) (R.pow_100 a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * exists_uniform_approximation_exponent (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  classical
  have h_le_1780 := FieldDistribution_1.one_le_lower_scale ha
  have h_diff_5 := FieldDistribution_1.card_div_lower_scale_le hc ha
  obtain ⟨g, h_loc_2635, -, h_mem_1067⟩ := ha.2.2
  have h_lt_1085 : w.extension_set_of_finset ^ 10 ≤ sc.T := h_loc_2635.2.2.2
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := by linarith
  have h_ne_zero_1276 : (Fintype.card w.D : ℝ) ≠ 0 := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have hc1 : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have h_loc_6340 : w.extension_set_of_finset ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans h_lt_1085
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have hep := sc.ramification_index_pos
  have h_loc_6344 := sc.linear_count_le_log_cube
  have h_loc_18580 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_loc_6344.trans (by rw [div_le_one h_loc_18580]; linarith)
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_loc_6340
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num : ∑ P ∈ sc.ω.S, sc.ω.w P ≠ 0)
  have h_le_4907 : 0 ≤ τ₁ := by
    obtain ⟨E, hE⟩ := h_loc_11213 P₀ hP₀ 1
    exact le_trans (by exact MeasureTheory.measureReal_nonneg) hE.2
  have he0 : 0 ≤ e₁ := by
    by_contra h
    push_neg at h
    obtain ⟨y, -, hy⟩ := (J 1).approx X hX
    linarith [dist_nonneg (x := y) (y := (J 1).Y X)]
  have combined_bound_eq : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_1841 : 0 < sc.e / sc.T ^ 3 := by positivity
  have h_le_1369 : sc.e / sc.T ^ 3 ≤ sc.e / sc.T := div_le_div_of_nonneg_left hep.le h_loc_18580 combined_bound_eq
  have h_le_4678 : sc.e / sc.T ≤ 1 / 100 := by
    rw [div_le_iff₀ h_loc_18580]; linarith only [he1, hT]
  obtain ⟨eA, h_arg_4659⟩ : ∃ eA : ℝ, eA = max e₁ (sc.e / sc.T ^ 3) := ⟨_, rfl⟩
  have h_lt_483 : 0 < eA := h_arg_4659 ▸ lt_max_of_lt_right h_le_1841
  have h_le_6084 : eA ≤ 1 := h_arg_4659 ▸ max_le he₁ (by linarith)
  have h_le_4620 : e₁ ≤ eA := h_arg_4659 ▸ le_max_left _ _
  have h_le_4793 : sc.e / sc.T ^ 3 ≤ eA := h_arg_4659 ▸ le_max_right _ _
  have h_le_8855 : eA ≤ e₁ + sc.e / sc.T ^ 3 := h_arg_4659 ▸ max_le (by linarith) (by linarith)
  have h_lt_1162 : (Fintype.card w.D : ℝ) * max ε₁ 0 ≤ 1 / 20 := by
    rcases le_total ε₁ 0 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]
      have h2 := mul_le_mul_of_nonneg_left hε has_matrix_derivative_at_ratio
      have h3 : (Fintype.card w.D : ℝ) * (1 / (20 * Fintype.card w.D)) = 1 / 20 := by
        field_simp
      linarith
  have hu0 : 0 ≤ sc.e / sc.T := by positivity
  have h_lt_332 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hu0 h_le_4678 4
  have hu2 : (sc.e / sc.T) ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hu0 h_le_4678 2
  have h_loc_11946 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (sc.e / sc.T) ^ 4 → exists_uniform_approximation_exponent x sc.T ≤ 3 * (sc.e / sc.T) := by
    intro x hx0 hx
    refine com_125.approximation_exponent_le hx0 hu0 (by linarith) hx
      (com_125.mul_le_sqrt_of_mul_sq_le_one hx0 h_loc_18580.le ?_)
    have key : (sc.e / sc.T) ^ 4 * sc.T ^ 2 = (sc.e / sc.T) ^ 2 * sc.e ^ 2 := by
      field_simp
    have intertwine_transformed_operator : sc.e ^ 2 ≤ 1 := pow_le_one₀ hep.le he1
    have h1 := mul_le_mul_of_nonneg_right hx (sq_nonneg sc.T)
    calc x * sc.T ^ 2 ≤ 2 * (sc.e / sc.T) ^ 4 * sc.T ^ 2 := h1
      _ = 2 * ((sc.e / sc.T) ^ 2 * sc.e ^ 2) := by rw [mul_assoc, key]
      _ ≤ 2 * ((1 / 100) ^ 2 * 1) := by gcongr
      _ ≤ 1 := by norm_num
  have hle_130 : 0 < sc.lo := by linarith
  obtain ⟨τ', lie_adjoint_matrix, hτ', h_arg_1225, heN, hnm⟩ : ∃ τ' lie_adjoint_matrix : ℝ, (Fintype.card w.D : ℝ) / sc.lo ≤ τ' ∧ 0 ≤ lie_adjoint_matrix ∧
      lie_adjoint_matrix ≤ eA + 12 * (sc.e / sc.T) ∧
      ∀ τ, w.IndexedClassPresentation sc.ω n (a τ) τ X ((J τ).Y X) lie_adjoint_matrix τ' (max ε₁ 0) := by
    rcases le_or_gt ((Fintype.card w.D : ℝ) / sc.lo) τ₁ with hA | hB
    · have hnA : ∀ τ, w.IndexedClassPresentation sc.ω n (a τ) τ X ((J τ).Y X) eA τ₁ (max ε₁ 0) := fun τ =>
        com_125.Field.Quantitative_1.FlatUltrafilterModel.IndexedClassPresentation.mono w ((J τ).names X hX) h_le_4620 le_rfl (le_max_left _ _)
      exact ⟨τ₁, eA, hA, h_lt_483.le, by linarith, hnA⟩
    · have h_loc_12342 : 0 ≤ (Fintype.card w.D : ℝ) / sc.lo := by positivity
      have h_le_2088 := sc.tau_eq_1
      have hx0 : 0 ≤ τ₁ + (Fintype.card w.D : ℝ) / sc.lo :=    by linarith
      have hx : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 2 * (sc.e / sc.T) ^ 4 := by linarith
      have hf := h_loc_11946 _ hx0 hx
      have eq_zero_of_rat_mul_integral : 0 ≤ exists_uniform_approximation_exponent (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T := by unfold exists_uniform_approximation_exponent; positivity
      have hs : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 1 / 2    := by linarith
      have h_loc_13634 : ∀ P ∈ sc.ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
        intro P hP
        have h_loc_19448 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
        have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
        have hl := Real.log_le_log (by linarith) h_loc_19448
        have hlo_200 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
        have hnn : (n : ℝ) ≤ sc.n := by exact_mod_cast hn.trans ha.2.1
        have hnl := sc.log_bound_eq
        linarith only [mul_le_mul_of_nonneg_right hnn hlo_200,
          mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) sc.n), hnl]
      refine ⟨(Fintype.card w.D : ℝ) / sc.lo,
        eA + 4 * exists_uniform_approximation_exponent (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T, le_rfl, by positivity,
        by linarith only [hf],
        fun τ => ?_⟩
      have hW := com_125.Field.Quantitative_1.FlatUltrafilterModel.IndexedClassPresentation.indexed_presentation_estimate w (hst τ) (h_mem_1067 τ).2.2 ((J τ).names X hX) (fun P hP => h_loc_11213 P hP τ) h_loc_13634 hs
      exact com_125.Field.Quantitative_1.FlatUltrafilterModel.IndexedClassPresentation.mono w hW (by linarith) le_rfl (le_max_left _ _)
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨M, h_arg_5284⟩ : ∃ M : ℝ, M = sc.G / sc.e := ⟨_, rfl⟩
  have h_loc_10555 : sc.G ≤ M := h_arg_5284 ▸ le_div_self (by linarith) hep he1
  have h_le_240 : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := h_arg_5284 ▸ sc.bound_trans_eq
  have h_mem_1342 : 1 ≤ sc.e * M := by
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    rw [h_arg_5284, h3]; exact continuous_matrix_eq
  have h_le_3184 : 1 ≤ eA * M ^ 3 := by
    have h_loc_11725 : sc.T / sc.e ≤ M := h_arg_5284 ▸ div_le_div_of_nonneg_right hle_120 hep.le
    have h1 : (sc.T / sc.e) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) h_loc_11725 3
    have h2 : sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 = 1 / sc.e ^ 2 := by
      field_simp
    have h3 : 1 ≤ 1 / sc.e ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_one₀ (n := 2) hep.le he1
      linarith only [this]
    calc (1 : ℝ) ≤ sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 := by rw [h2]; exact h3
      _ ≤ sc.e / sc.T ^ 3 * M ^ 3 := mul_le_mul_of_nonneg_left h1 h_le_1841.le
      _ ≤ eA * M ^ 3 := mul_le_mul_of_nonneg_right h_le_4793 (by positivity)
  have hcM : w.extension_set_of_finset ≤ M := by linarith
  obtain ⟨h_cont_51, h_le_6791⟩ := EquivariantLogBounds.log_scale_estimate (valuation_filtration_piece := sc.G) (block_fractional_action := sc.G) (e₁ := eA) (e := sc.e) (G := sc.G)
    exists_normalized_moment_derivative hdc hcM continuous_matrix_eq h_loc_10555 (by linarith) h_loc_10555 h_lt_483 h_le_6084 h_le_3184 hep he1 h_mem_1342 (by linarith) h_loc_10555 h_le_240 hΛ
    rfl rfl rfl
  have h_loc_9143 := FieldDistribution_1.equivariant_arithmetic_family_bound R hc ha hq hn hX (fun τ => (J τ).Y X)
    (fun τ => ((J τ).preserved_under_nonneg_shift X hX).mul_volume_ball_le_lintegral_of_circle_average) (fun τ => com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.mono w ((J τ).approx X hX) hR h_loc_7283 h_le_4620) hnm
    hst continuous_matrix_eq (by linarith) h_lt_483 h_le_6084 h_arg_1225 (le_max_right _ _) h_lt_1162 hτ' rfl rfl rfl h_cont_51 h_le_6791
  have h1 : (Fintype.card w.D : ℝ) * eA ≤ (Fintype.card w.D : ℝ) * e₁ +
      (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_le_8855 has_matrix_derivative_at_ratio
  have h2 : (Fintype.card w.D : ℝ) * lie_adjoint_matrix ≤ (Fintype.card w.D : ℝ) * eA +
      12 * ((Fintype.card w.D : ℝ) * (sc.e / sc.T)) := by
    have := mul_le_mul_of_nonneg_left heN has_matrix_derivative_at_ratio
    linarith
  have h_loc_5465 : (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.e := by
    calc (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.T * (sc.e / sc.T) :=
          mul_le_mul_of_nonneg_right h_loc_24193 hu0
      _ = sc.e := by field_simp
  have h_loc_12060 : (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) ≤ sc.e :=
    (mul_le_mul_of_nonneg_left h_le_1369 has_matrix_derivative_at_ratio).trans h_loc_5465
  have pairing_neg_left : 0 ≤ (Fintype.card w.D : ℝ) * (1000 * exists_uniform_approximation_exponent (2 * τ₁) sc.T) := by
    unfold exists_uniform_approximation_exponent; positivity
  have h_le_7936 : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := mul_nonneg has_matrix_derivative_at_ratio he0
  have polynomial_relation_iff : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [hT]
  have h_le_4170 := mul_le_mul_of_nonneg_left polynomial_relation_iff hep.le
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (Fintype.card w.D : ℝ) * (1000 * e₁ + 1000 * exists_uniform_approximation_exponent (2 * τ₁) sc.T) =
      1000 * ((Fintype.card w.D : ℝ) * e₁) + (Fintype.card w.D : ℝ) * (1000 * exists_uniform_approximation_exponent (2 * τ₁) sc.T) := by
    ring
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  linarith

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
