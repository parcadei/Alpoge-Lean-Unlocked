module

public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisFieldMeasureCondition_M09036
public import P.SubmoduleLeOfPrimeScale_M71765
public import P.GaloisPowerSeriesBound_M56326
public import P.WeightBoundOfPointwiseLe_M11702
public import P.ArithmeticParameterDouble_M77517
public import P.IntervalIndexUnique_M43692
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticPrimeMeasure

open Classical in
def witt_root_polynomial_bounds (E : BlowupSequenceOpenCover L) (r : ℕ) : PolynomialListBounds L := fun τ j => if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) then r else 0

open Classical in
def galois_polynomial_list_bounds (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) : PolynomialListBounds L := fun τ j => if (τ, j) = W then r else 0

theorem galois_index_step_fixed (E : BlowupSequenceOpenCover L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (h : E.preserves_product_and_polynomial - E.m₁ ≤ j) (hj : j < E.preserves_product_and_polynomial) :
    E.galois_index_step (τ, j) = (τ, j) := by
  have hk : (E.preserves_product_and_polynomial - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by have := E.one_le_initial_index; omega)
  show (E.DifferentialGeneratingSystem⁻¹ ^ ((E.preserves_product_and_polynomial - 1 - j) / E.m₁) * τ, j + (E.preserves_product_and_polynomial - 1 - j) / E.m₁ * E.m₁) = (τ, j)
  rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem exists_fixed_galois_index (E : BlowupSequenceOpenCover L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum) :
    V.2 < E.preserves_product_and_polynomial ∧ E.preserves_product_and_polynomial - E.m₁ ≤ V.2 ∧ E.galois_index_step V = V := by
  classical
  have hm := E.one_le_initial_index
  simp only [BlowupSequenceOpenCover.configuration_weight_sum, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range] at hV
  obtain ⟨⟨τ', j'⟩, hj', rfl⟩ := hV
  simp only at hj'
  have h1 := Nat.mod_add_div (E.preserves_product_and_polynomial - 1 - j') E.m₁
  have h3 := Nat.mod_lt (E.preserves_product_and_polynomial - 1 - j') (show 0 < E.m₁ by omega)
  rw [mul_comm] at h1
  have hlt : (E.galois_index_step (τ', j')).2 < E.preserves_product_and_polynomial := by
    show j' + (E.preserves_product_and_polynomial - 1 - j') / E.m₁ * E.m₁ < E.preserves_product_and_polynomial
    omega
  have has_independent_restrictions : E.preserves_product_and_polynomial - E.m₁ ≤ (E.galois_index_step (τ', j')).2 := by
    show E.preserves_product_and_polynomial - E.m₁ ≤ j' + (E.preserves_product_and_polynomial - 1 - j') / E.m₁ * E.m₁
    omega
  exact ⟨hlt, has_independent_restrictions, galois_index_step_fixed E _ has_independent_restrictions hlt⟩

theorem measure_scale_mono_2 (E : BlowupSequenceOpenCover L) {a b : ℕ} (h : a ≤ b) : E.measure_scale_2 a ≤ E.measure_scale_2 b := by
  unfold BlowupSequenceOpenCover.measure_scale_2
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) E.g.beta_condition.le
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  have hN : (0 : ℝ) ≤ E.N₁ := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hN) E.g.inv_sq_pos.le

open Classical in
theorem root_weight_apply (E : BlowupSequenceOpenCover L) (σ : ℕ → ℝ) (r : ℕ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.configuration_weight_sum)
    (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.transform_prime_data (E.prime_data_of_galois_weights (fun _ => σ) r) V τ j k =
      if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0 := by
  obtain ⟨h1, -, h3⟩ := exists_fixed_galois_index E hV
  simp only [BlowupSequenceOpenCover.transform_prime_data, BlowupSequenceOpenCover.prime_data_of_galois_weights]
  by_cases hx : (τ, j) = V
  · subst hx
    have h_loc_21736 : j < E.preserves_product_and_polynomial := h1
    by_cases hk : k < r
    · rw [if_pos h3, if_pos ⟨h_loc_21736, h3, hk⟩, if_pos ⟨rfl, hk⟩]
    · rw [if_pos h3, if_neg (fun h => hk h.2.2), if_neg (fun h => hk h.2)]
  · rw [if_neg (show ¬((τ, j) = V ∧ k < r) from fun h => hx h.1)]
    split_ifs with ha hb
    · exact (hx (hb.2.1.symm.trans ha)).elim
    · rfl
    · rfl

theorem frame_weight_le (E : BlowupSequenceOpenCover L) {v : PrimeSumParameters_1 L} {f : PolynomialListBounds L} (wed_100 : ∀ τ j k, v τ j k ≤ 1)
    (hf : ∀ τ j k, v τ j k ≠ 0 → k < f τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.frame_vanishing_and_independence v τ k μ ≤ E.exists_multiple_of_eigenvalue_mem f τ k μ := by
  simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence, BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hk : k < f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left zero_le (wed_100 τ j k)
  · have h0 : v τ j k = 0 := by
      by_contra h
      exact hk (hf τ j k h)
    rw [if_neg hk, h0, zero_mul]

theorem witt_conjugate_index_le (E : BlowupSequenceOpenCover L) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.conjugate_index_1 (witt_root_polynomial_bounds E r) V ≤ r := by
  classical
  unfold BlowupSequenceOpenCover.conjugate_index_1
  rw [Finset.sum_eq_single V]
  · simp only [witt_root_polynomial_bounds]
    split_ifs <;> omega
  · intro b hb h_mem_1614
    simp only [Finset.mem_filter] at hb
    simp only [witt_root_polynomial_bounds]
    rw [if_neg]
    rintro ⟨_, hfix⟩
    exact h_mem_1614 (hfix.symm.trans hb.2)
  · intro hV
    simp only [witt_root_polynomial_bounds]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr h1⟩, h2⟩)

theorem polynomial_list_conjugate_index_le (E : BlowupSequenceOpenCover L) (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.conjugate_index_1 (galois_polynomial_list_bounds W r) V ≤ r := by
  unfold BlowupSequenceOpenCover.conjugate_index_1
  simp only [galois_polynomial_list_bounds, Prod.mk.eta, Finset.sum_ite_eq', Finset.sum_ite_eq]
  split_ifs <;> omega

theorem relative_differential_of_arithmetic_condition (E : BlowupSequenceOpenCover L) {m r q : ℕ} (h : E.arithmetic_parameter_condition_1 m (2 * r) q) : E.RelativeDifferentialPointData m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_le_6670 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have h_le_8080 : E.Υ ^ 2 ≤ E.Υ ^ 4 := Nat.pow_le_pow_right h_le_6670 (by norm_num)
  refine ⟨?_, ?_, h3⟩
  · have h_loc_24373 : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := by exact_mod_cast h_le_8080
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    by_cases hY : 0 ≤ E.sc.Y ^ m
    · exact (mul_le_mul_of_nonneg_left h_loc_24373 hY).trans h1
    · push_neg at hY
      nlinarith [mul_nonneg (neg_nonneg.mpr hY.le) (sq_nonneg (E.Υ : ℝ))]
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ (2 * r) * E.Υ ^ 4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (by omega)) h_le_8080
      _ ≤ q := h2

end ArithmeticPrimeMeasure

open ArithmeticPrimeMeasure in
theorem eventually_plane_integral_estimate (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) →
      (∀ j, σ j - σ (j + 1) ≤ E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁)) →
      SmallRangeSequence E.w E.sc m q → E.arithmetic_parameter_condition_1 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → siegel_uniformization_1 X →
      E.arithmetic_measure_constant * (E.configuration_weight_sum.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 - E.g.β ^ 2 * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.A • E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) q X) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) := by
  intro k
  obtain ⟨k', c₁, hC⟩ := submodule_le_of_prime_scale hH (k + 4)
  obtain ⟨c₂, hR⟩ := galois_power_series_bound hH k'
  obtain ⟨c₃, hU⟩ := arithmetic_parameter_bound_2 hH (k + 2)
  obtain ⟨c₄, hN⟩ := arithmetic_parameter_double (L := L) 0
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r q _ σ X hm hrm h_loc_17113 hmn hanti h_loc_12459 h_le_6533 exists_square_parameter_configuration hei_109 h_loc_5708
    integral_polynomial_data_1 h_loc_1951 hX => ?_⟩
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (by omega)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (by omega)
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono (by omega)
  have h_ne_zero_608 : E.AffineRelationSystem c₄ := hE.mono (by omega)
  have hβ := E.g.beta_condition
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) = _
    exact Real.coe_toNNReal _ (mul_pos hβ h_diff).le
  have h_ne_zero_1198 : (0 : ℝ) < E.A := by rw [hA]; exact mul_pos hβ h_diff
  have h_ne_zero_861 : (E.A : ℝ) ≠ 0 := h_ne_zero_1198.ne'
  have h_le_2733 : ∀ j, 0 ≤ σ j := by
    intro j
    by_cases hj : j < r
    · have := hanti hj.le
      rw [h_le_6533 r le_rfl] at this
      exact this
    · rw [h_le_6533 j (by omega)]
  have h_linIndep_34 : (r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hrm) h_loc_17113
  have h_loc_19593 : (r : ℝ) ≤ E.Z ^ 3 := h_linIndep_34.trans (by nlinarith)
  have h_loc_23479 : E.RelativeDifferentialPointData m r q := relative_differential_of_arithmetic_condition E integral_polynomial_data_1
  have h_le_5969 : ∀ V ∈ E.configuration_weight_sum, E.arithmetic_measure_constant * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) - E.g.β * (E.Z ^ (k + 4))⁻¹ ≤
      E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.transform_prime_data (E.prime_data_of_galois_weights (fun _ => σ) r) V)) q X) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) := by
    intro V hV
    obtain ⟨τ, i⟩ := V
    obtain ⟨hi, hlo, -⟩ := exists_fixed_galois_index E hV
    have hi' : i < E.preserves_product_and_polynomial := hi
    have h_loc_22453 : E.preserves_product_and_polynomial - E.m₁ ≤ i := hlo
    have hv1 : ∀ τ' j k, E.transform_prime_data (E.prime_data_of_galois_weights (fun _ => σ) r) (τ, i) τ' j k ≤ 1 := by
      intro τ' j k
      rw [root_weight_apply E σ r hV]
      split_ifs
      · rw [← Real.toNNReal_one]
        exact Real.toNNReal_le_toNNReal ((div_le_one h_ne_zero_1198).mpr (h_loc_12459 k))
      · exact zero_le_one
    have h_loc_12304 : ∀ τ' j k, E.transform_prime_data (E.prime_data_of_galois_weights (fun _ => σ) r) (τ, i) τ' j (k + 1) ≤
        E.transform_prime_data (E.prime_data_of_galois_weights (fun _ => σ) r) (τ, i) τ' j k := by
      intro τ' j k
      rw [root_weight_apply E σ r hV, root_weight_apply E σ r hV]
      split_ifs with h1 h2 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (hanti (Nat.le_succ k)) h_ne_zero_1198.le)
      · exact (h2 ⟨h1.1, Nat.lt_of_succ_lt h1.2⟩).elim
      · exact zero_le
      · exact le_rfl
    have hvm : ∀ τ' j k, m ≤ k → E.transform_prime_data (E.prime_data_of_galois_weights (fun _ => σ) r) (τ, i) τ' j k = 0 := by
      intro τ' j k hk
      rw [root_weight_apply E σ r hV, if_neg]
      rintro ⟨_, hk'⟩
      omega
    have h_loc_11883 := NumberFieldMeasures_1.frame_power_series_condition_1 E hv1 h_loc_12304 hvm
    have hvf : ∀ τ' j k, E.transform_prime_data (E.prime_data_of_galois_weights (fun _ => σ) r) (τ, i) τ' j k ≠ 0 →
        k < galois_polynomial_list_bounds (τ, i) r τ' j := by
      intro τ' j k h
      rw [root_weight_apply E σ r hV] at h
      split_ifs at h with hc
      · simp only [galois_polynomial_list_bounds]
        rw [if_pos hc.1]
        exact hc.2
      · exact (h rfl).elim
    have h_loc_23210 := hR E h_loc_11752 m r _ (galois_polynomial_list_bounds (τ, i) r) hm h_loc_17113 hmn h_loc_19593
      (fun τ' j => by simp only [galois_polynomial_list_bounds]; split_ifs <;> omega) h_loc_11883
      (fun τ' j μ => frame_weight_le E hv1 hvf τ' j μ) (fun V' => polynomial_list_conjugate_index_le E (τ, i) r V')
    have hst : ∀ j, σ j - σ (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ σ j - σ (j + 1) ∧ σ j - σ (j + 1) ≤ E.measure_scale_2 i) := by
      intro j
      by_cases hj : j < r
      · rcases exists_square_parameter_configuration j hj with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, (hei_109 j).trans (measure_scale_mono_2 E h_loc_22453)⟩
      · left
        rw [h_le_6533 j (by omega), h_le_6533 (j + 1) (by omega), sub_zero]
    have hc := hC E h_loc_9427 m m r q σ σ τ i _ X hm le_rfl hrm h_loc_17113 hmn hi' hanti
      (fun j => (h_loc_12459 j).trans_eq hA) h_le_6533 h_le_6533 (fun _ => le_rfl) hst ⟨hm, hmn, h_loc_17113, h_loc_11883, h_loc_5708⟩ h_loc_23210 h_loc_23479
      h_loc_1951 hX
    have hs : ∑ j ∈ Finset.range r,
        σ j * ((E.transform_prime_data (E.prime_data_of_galois_weights (fun _ => σ) r) (τ, i) τ i j : ℝ≥0) : ℝ) =
        (∑ j ∈ Finset.range r, σ j ^ 2) / E.A := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [root_weight_apply E σ r hV, if_pos ⟨rfl, Finset.mem_range.mp hj⟩,
        Real.coe_toNNReal _ (div_nonneg (h_le_2733 j) h_ne_zero_1198.le)]
      ring
    rw [hs] at hc
    exact hc
  have hvol : E.S.compact_chart_density_gluing (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) = 0 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties (E.scaled_coordinate_measure σ r X) (E.scaled_coordinate_measure σ r X)).2.1
  have h_loc_5084 := hN E h_ne_zero_608 m r q σ X hanti h_loc_12459 h_le_6533 h_loc_5708 integral_polynomial_data_1 hX
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast (show 0 < E.P from E.p.1.P.prop.pos)
    have h1 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
      Real.log_le_log (by positivity) E.pow_le
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos h_diff
    linarith
  have h_le_110 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ E.P from E.p.1.P.prop.one_lt.le))
  have finite_place_sum_le_height_add_error : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.Z * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ j ∈ Finset.range r, (E.A : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (h_le_2733 j) (h_loc_12459 j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ E.Z * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h_linIndep_34 (by positivity)
  have hs0 : 0 ≤ ∑ j ∈ Finset.range r, σ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h_loc_6445 : isi_100 (E.scaled_coordinate_measure σ r X) ≤ E.A * E.Z ^ 2 := by
    rw [pow_zero, inv_one, mul_one] at h_loc_5084
    have hD0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
    have h1 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤
        E.Z * (E.Z * (E.A : ℝ) ^ 2) :=
      mul_le_mul hd finite_place_sum_le_height_add_error hs0 h_diff.le
    have h_le_3501 : E.g.β ≤ E.A := by rw [hA]; nlinarith
    have h_loc_2926 : E.g.β ^ 2 ≤ (E.A : ℝ) ^ 2 := pow_le_pow_left₀ hβ.le h_le_3501 2
    have hZ2 : 2 * E.Z ^ 2 ≤ E.Z ^ 4 := by nlinarith
    have h_le_1240 : (E.A : ℝ) ^ 2 * (2 * E.Z ^ 2) ≤ (E.A : ℝ) ^ 2 * E.Z ^ 4 :=
      mul_le_mul_of_nonneg_left hZ2 (sq_nonneg _)
    have hA1 : (E.A : ℝ) ^ 2 ≤ (E.A : ℝ) ^ 2 * E.Z ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    have form_nonneg_of_mem : 0 ≤ isi_100 (E.scaled_coordinate_measure σ r X) := matrix_norm_nonneg _
    by_contra hcon
    push_neg at hcon
    have := mul_self_lt_mul_self (by positivity) hcon
    nlinarith
  have hdist : dist (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ 2 := by
    have h0 := E.S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value (E.scaled_coordinate_measure σ r X)
    calc dist (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) ProjectiveKobayashiChain.o = isi_100 (E.scaled_coordinate_measure σ r X).exists_maximal_ideal_of_valuation := h0
      _ ≤ isi_100 (E.scaled_coordinate_measure σ r X) := Mri_100.size_le_of_bounded_filtration E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral _
      _ ≤ E.A * E.Z ^ 2 := h_loc_6445
  have h_le_5931 : ∀ τ j k, E.prime_data_of_galois_weights (fun _ => σ) r τ j k ≤ 1 :=
    fun τ j k => NumberFieldMeasures_1.galois_weight_le_one E (σ := fun _ => σ) r (fun _ _ k => h_loc_12459 k) τ j k
  have h_loc_23433 : ∀ τ j k, E.prime_data_of_galois_weights (fun _ => σ) r τ j (k + 1) ≤ E.prime_data_of_galois_weights (fun _ => σ) r τ j k :=
    fun τ j k => NumberFieldMeasures_1.prime_data_succ_le E (σ := fun _ => σ) r (fun _ _ => hanti) τ j k
  have h_loc_1755 : ∀ τ j k, m ≤ k → E.prime_data_of_galois_weights (fun _ => σ) r τ j k = 0 :=
    fun τ j k hk => NumberFieldMeasures_1.prime_data_eq_zero_of_le E _ (by omega : r ≤ k) τ j
  have h_loc_733 := NumberFieldMeasures_1.frame_power_series_condition_1 E h_le_5931 h_loc_23433 h_loc_1755
  have h_loc_11873 : ∀ τ j k, E.prime_data_of_galois_weights (fun _ => σ) r τ j k ≠ 0 → k < witt_root_polynomial_bounds E r τ j := by
    intro τ j k h
    simp only [BlowupSequenceOpenCover.prime_data_of_galois_weights] at h
    split_ifs at h with hc
    · simp only [witt_root_polynomial_bounds]
      rw [if_pos ⟨hc.1, hc.2.1⟩]
      exact hc.2.2
    · exact (h rfl).elim
  have h_mem_1589 := hU E h_loc_13482 m r q (E.prime_data_of_galois_weights (fun _ => σ) r) (witt_root_polynomial_bounds E r) X (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) hm h_loc_17113 hmn h_loc_19593
    (fun τ j => by simp only [witt_root_polynomial_bounds]; split_ifs <;> omega) h_loc_733
    (fun τ j μ => frame_weight_le E h_le_5931 h_loc_11873 τ j μ) (fun V => witt_conjugate_index_le E r V) h_loc_5708 h_loc_23479 hX hvol hdist
  have h_mem_1889 := Finset.sum_le_sum h_le_5969
  rw [Finset.sum_const, nsmul_eq_mul] at h_mem_1889
  have hsum : (E.configuration_weight_sum.card : ℝ) * (E.arithmetic_measure_constant * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤
      E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) q X) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) := by
    linarith
  clear hC hR hU hN h_le_5969
  have aeval_smul_of_homogeneous_2 : E.S.b (E.A • E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) q X) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) =
      (E.A : ℝ) * E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) q X) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) := by
    have h := E.S.exists_alg_closed_valuation_extension.bound_smul E.A 0 (E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) q X) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X))
    rw [Mri_100.scalar_action_zero] at h
    exact h
  have ht : (E.configuration_weight_sum.card : ℝ) ≤ E.Z ^ 2 := NumberFieldMeasure_10.configuration_card_le_sq E
  have key : E.Z * ((E.configuration_weight_sum.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have h_loc_24338 : E.Z * ((E.configuration_weight_sum.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) =
        (E.Z ^ k)⁻¹ * (((E.configuration_weight_sum.card : ℝ) + E.Z ^ 2) / E.Z ^ 3) := by
      have h_lt_1098 : E.Z ^ k ≠ 0 := pow_ne_zero _ h_diff.ne'
      rw [pow_add, pow_add]
      field_simp
    rw [h_loc_24338]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    have h2 : E.Z ^ 2 * 2 ≤ E.Z ^ 2 * E.Z := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  have h_loc_15456 : (E.A : ℝ) * E.g.β = E.g.β ^ 2 * E.Z := by rw [hA]; ring
  have hlo_101 : (E.A : ℝ) * E.g.β * ((E.configuration_weight_sum.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤
      E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
    rw [h_loc_15456, mul_assoc]
    exact mul_le_mul_of_nonneg_left key (sq_nonneg _)
  have hAs : (E.A : ℝ) * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) = ∑ j ∈ Finset.range r, σ j ^ 2 := by
    field_simp
  have valuation_aeval_eq_one_map : (E.A : ℝ) * ((E.configuration_weight_sum.card : ℝ) * (E.arithmetic_measure_constant * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹) =
      E.arithmetic_measure_constant * (E.configuration_weight_sum.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 -
        (E.A : ℝ) * E.g.β * ((E.configuration_weight_sum.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) := by
    linear_combination (E.arithmetic_measure_constant * (E.configuration_weight_sum.card : ℝ)) * hAs
  have hfin := mul_le_mul_of_nonneg_left hsum h_ne_zero_1198.le
  rw [aeval_smul_of_homogeneous_2]
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions

end
