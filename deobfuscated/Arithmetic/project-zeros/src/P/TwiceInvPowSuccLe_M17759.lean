module

public import P.EvaluationConditionSmul_M42866
public import P.BaseChangeBoundMono_M26611
public import P.ArithmeticIndicesPowerSeriesCondition_M80163
public import P.ArithmeticIndexLtBound_M88853
public import P.BilinearFormLowerBound_M42036
public import P.PolarFamilyComparison_M02951
public import P.UniformizedPolarFamilyBound_M00967

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticNullSets

variable {E : BlowupSequenceOpenCover L}

theorem arithmetic_weight_zero_or_one (F : E.ArithmeticMeasureIndices) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : F.y τ k μ = 0 ∨ F.y τ k μ = 1 := by
  have hi : F.i < E.preserves_product_and_polynomial := by have := F.relfinrank_and_pow_lt_char; omega
  simp only [ArithmeticMeasureIndices.y, BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
  rw [Finset.sum_eq_single F.i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_range.mpr hi) h)]
  · split_ifs
    · by_cases hμ : μ ∈ E.real_slice F.i
      · right
        simp [Set.indicator_of_mem hμ]
      · left
        simp [Set.indicator_of_notMem hμ]
    · left
      rfl
  · simp [galois_polynomial_bounds, hj]

theorem arithmetic_weight_idempotent (F : E.ArithmeticMeasureIndices) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (F.y τ k μ : ℝ) * F.y τ k μ = F.y τ k μ := by
  rcases arithmetic_weight_zero_or_one F τ k μ with h | h <;> simp [h]

theorem weight_eq_self_pairing (F : E.ArithmeticMeasureIndices) (m : ℕ) : galois_weight_bound_2 m F.y = galois_weight_pairing_2 m F.y F.y := by
  simp only [galois_weight_bound_2, galois_weight_pairing_2, weight_family_integral, profile_comparison, arithmetic_weight_idempotent]

theorem galois_weight_zero (m : ℕ) : galois_weight_bound_2 m (0 : galois_weight_type L) = 0 := by
  simp [galois_weight_bound_2, weight_family_integral]

theorem bilinear_form_zero_right_1 (x : E.w.W.M.F) : matrix_family_bilinear_form x 0 = 0 := by
  simp [MetricCone.matrix_family_bilinear_form, MetricCone.isi_100]

theorem twice_inv_pow_succ_le (E : BlowupSequenceOpenCover L) (k : ℕ) : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have integral_linear_independence : 0 < (E.Z ^ k)⁻¹ := by positivity
  have h_le_744 : E.Z⁻¹ * 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ h_diff]
    linarith
  rw [pow_succ, mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left h_le_744 integral_linear_independence.le]

theorem mul_inv_pow_le_inv_pow_1 (E : BlowupSequenceOpenCover L) {M : ℝ} {κ : ℕ} (hM : M ≤ E.Z ^ κ) (k : ℕ) :
    M * (E.Z ^ (k + κ + 1))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  calc M * (E.Z ^ (k + κ + 1))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (E.Z ^ (k + 1))⁻¹ := by
        rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add]
        field_simp

end ArithmeticNullSets

open ArithmeticNullSets in
theorem distinguished_square_approximation (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.p) (E.S.dist_le_of_rare_residue_error F.distinguished_filtration) ≤ isi_100 F.distinguished_filtration ^ 2 + (E.Z ^ k)⁻¹ ∧ isi_100 F.distinguished_filtration ^ 2 ≤ matrix_family_bilinear_form F.p F.distinguished_filtration + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := uniform_coordinate_family_card_bound (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, h₂⟩ := galois_weight_bounds hH k'
  obtain ⟨c₃, h₃⟩ := exists_uniform_differential_point_bound_1 (L := L)
  obtain ⟨c₄, h₄⟩ := GlobalFieldMeasures.ArchimedeanPlace.PrimePlaceMeasure_1.matrix_family_lower_bound hH (k + κ + 1)
  refine ⟨c₁ + c₂ + c₃ + c₄ + κ + k + 3, ?_⟩
  intro E hE F hM
  obtain ⟨h_loc_15316, h_le_8100, h_loc_17165, h_loc_11792⟩ := h₃ E (hE.mono (by omega)) F
  obtain ⟨-, h_loc_23522⟩ := h₂ E (hE.mono (by omega)) F
  obtain ⟨-, hXs, -, h_loc_23015⟩ := arithmetic_indices_spec F
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have hc3 : 3 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < E.sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have h_loc_4200 : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h_loc_4200 (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have adj_101 : E.sc.T ≠ 0 := h_loc_18580.ne'
          field_simp
  have h_le_5885 : E.Z ^ (k + κ + 1) ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hE.2.1
  have h_loc_5928 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    have first_period_eq : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
    calc (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ F.M * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (h_loc_6344.trans (inv_anti₀ (by positivity) h_le_5885)) first_period_eq
      _ ≤ (E.Z ^ (k + 1))⁻¹ := mul_inv_pow_le_inv_pow_1 E hM k
  have h_loc_4741 := twice_inv_pow_succ_le E k
  let chart_coordinate_criterion : Option (Fin F.M) → galois_weight_type L := fun i => i.elim F.exists_rational_intertwiner_of_weight_vanishing fun _ => F.s
  let co : Option (Fin F.M) → galois_weight_type L := fun i => i.elim 0 fun _ => F.y
  have h_loc_3150 := h_loc_15316 F.exists_rational_intertwiner_of_weight_vanishing (by simp) F.q (by simp)
  have h_loc_20197 : galois_weight_type.power_series_evaluation_condition E.g F.m (0 : galois_weight_type L) := by
    have h := evaluation_condition_smul (GlobalFieldMeasures.ArithmeticMeasures_1.arithmetic_indices_power_series_condition F) (t := 0) zero_le_one
    rwa [zero_smul] at h
  have h_ne_zero_193 : ∀ i, E.EncodingSizeBounds F.m (chart_coordinate_criterion i) (F.measure_index_size i) := by
    intro i
    cases i with
    | none => exact h_loc_3150
    | some _ => exact h_loc_15316 F.s (by simp) F.q₁ (by simp)
  have hFc : ∀ i, E.EncodingSizeBounds F.m (co i) (F.measure_index_size i) := by
    intro i
    cases i with
    | none => exact ⟨h_loc_3150.1, h_loc_3150.2.1, h_loc_3150.2.2.1, h_loc_20197, h_loc_3150.2.2.2.2⟩
    | some _ => exact h_loc_15316 F.y (by simp) F.q₁ (by simp)
  have h_loc_24737 : E.galois_weight_bound_1 F.m (2 * F.r) (E.Z ^ k')⁻¹ (0 : galois_weight_type L) := by
    intro q q' _ _ X X' _ _ _ _ _
    show dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 0 q X)) (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 0 q' X')) ≤ _
    rw [E.ℛ.zero, E.ℛ.zero, dist_self]
    positivity
  have h_le_7125 : ∀ i, E.galois_weight_bound_1 F.m (2 * F.r) (E.Z ^ k')⁻¹ (co i) := by
    intro i
    cases i with
    | none => exact h_loc_24737
    | some _ => exact h_loc_23522
  have hSo : ∀ i, E.RelativeDifferentialPointData F.m (2 * F.r) (F.measure_index_size i) := by
    intro i
    cases i with
    | none => exact h_le_8100 F.q (by simp)
    | some _ => exact h_le_8100 F.q₁ (by simp)
  have h_loc_3358 : ∀ i, F.measure_index_size i * E.Υ ≤ E.top := by
    intro i
    cases i with
    | none => exact h_loc_17165
    | some _ => exact h_loc_11792
  have hUo : ∀ i, siegel_uniformization_1 (F.indexed_characteristic_locus i) := (joint_iff_marginals_and_independence.mp h_loc_23015).1
  have inertia_action_of_finite_order : ∀ {a : galois_weight_type L} {q : ℕ}, E.EncodingSizeBounds F.m a q → ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h.2.2.2.1⟩
  have h_le_2509 : ∀ i, mem_polar_cone_1 (E.ℛ.pow_100 (chart_coordinate_criterion i) (F.measure_index_size i) (F.indexed_characteristic_locus i)) :=
    fun i => E.ℛ.preserved_under_nonneg_shift _ (inertia_action_of_finite_order (h_ne_zero_193 i)) (h_ne_zero_193 i).2.2.2.2 (hUo i)
  have h_le_6741 : ∀ i, bou_100 (F.indexed_characteristic_locus i) (E.ℛ.pow_100 (chart_coordinate_criterion i) (F.measure_index_size i) (F.indexed_characteristic_locus i)) :=
    fun i => E.ℛ.fix _ (inertia_action_of_finite_order (h_ne_zero_193 i)) (h_ne_zero_193 i).2.2.2.2 (hUo i)
  have h_le_2560 : ∀ i, mem_polar_cone_1 (E.ℛ.pow_100 (co i) (F.measure_index_size i) (F.indexed_characteristic_locus i)) :=
    fun i => E.ℛ.preserved_under_nonneg_shift _ (inertia_action_of_finite_order (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have h_loc_8274 : ∀ i, bou_100 (F.indexed_characteristic_locus i) (E.ℛ.pow_100 (co i) (F.measure_index_size i) (F.indexed_characteristic_locus i)) :=
    fun i => E.ℛ.fix _ (inertia_action_of_finite_order (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have hp : E.residue_family_element chart_coordinate_criterion F.measure_index_size F.indexed_characteristic_locus = F.p := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_estimate h_loc_23015 _ h_le_2509 h_le_6741
  have uniform_points_of_torsion_orbit_sum : E.residue_family_element co F.measure_index_size F.indexed_characteristic_locus = F.distinguished_filtration := by
    refine (ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_estimate h_loc_23015 _ h_le_2560 h_loc_8274).trans ?_
    show E.ℛ.pow_100 0 F.q F.X ⊞₂ F.distinguished_filtration = F.distinguished_filtration
    rw [E.ℛ.zero, MetricCone.zero_box_add_1]
  have hfy := h_loc_15316 F.y (by simp) F.q₁ (by simp)
  have h_loc_3096 : ∀ j, siegel_uniformization_1 (F.sequence_index_bound j) := (joint_iff_marginals_and_independence.mp hXs).1
  have h_le_2894 : ∀ j, mem_polar_cone_1 (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) := fun j => E.ℛ.preserved_under_nonneg_shift _ (inertia_action_of_finite_order hfy) hfy.2.2.2.2 (h_loc_3096 j)
  have definable_irreducible_chart_criterion : ∀ j, bou_100 (F.sequence_index_bound j) (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) :=
    fun j => E.ℛ.fix _ (inertia_action_of_finite_order hfy) hfy.2.2.2.2 (h_loc_3096 j)
  have h_loc_20757 : isi_100 F.distinguished_filtration ^ 2 = ∑ j, isi_100 (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) ^ 2 := by
    rw [← MetricCone.pairing_self_eq_norm_sq]
    rw [show F.distinguished_filtration = prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j) from rfl]
    rw [ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 hXs _ _ h_le_2894 h_le_2894 definable_irreducible_chart_criterion definable_irreducible_chart_criterion]
    simp only [MetricCone.pairing_self_eq_norm_sq]
  constructor
  ·
    have hmm := h₁ E (hE.mono (by omega)) F.m (2 * F.r) chart_coordinate_criterion co F.measure_index_size F.indexed_characteristic_locus ?_ ?_ h_ne_zero_193 hFc h_le_7125 hSo h_loc_3358 h_loc_23015
    · rw [hp, uniform_points_of_torsion_orbit_sum, Fintype.sum_option] at hmm
      have hsum : ∑ j : Fin F.M, galois_weight_bound_2 F.m (co (some j)) = F.M * galois_weight_pairing_2 F.m F.y F.y := by
        show ∑ _j : Fin F.M, galois_weight_bound_2 F.m F.y = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, weight_eq_self_pairing]
      have h0 : galois_weight_bound_2 F.m (co none) = 0 := galois_weight_zero F.m
      rw [hsum, h0, zero_add] at hmm
      have h_loc_14487 : ∀ j, galois_weight_pairing_2 F.m F.y F.y - E.sc.e * E.sc.T ^ 2 ≤ isi_100 (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) ^ 2 := by
        intro j
        have h := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound E.ℛ (by omega) (by omega) (inertia_action_of_finite_order hfy) (inertia_action_of_finite_order hfy)
          hfy.2.2.2.2 (h_loc_3096 j)
        rw [MetricCone.pairing_self_eq_norm_sq] at h
        linarith [(abs_le.mp h).1]
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_loc_14487 j
      rw [Finset.sum_sub_distrib] at hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      rw [h_loc_20757]
      nlinarith [h_loc_5928, h_loc_4741]
    · rw [Fintype.card_option, Fintype.card_fin, pow_succ]
      push_cast
      have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
      nlinarith
    · have hr : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
      have hm := F.m_le_z
      have hZ2 : 2 ≤ E.Z * E.Z := by nlinarith
      push_cast
      nlinarith
  ·
    have hip : matrix_family_bilinear_form F.p F.distinguished_filtration = ∑ j, matrix_family_bilinear_form (E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j)) (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) := by
      rw [← hp, ← uniform_points_of_torsion_orbit_sum]
      unfold BlowupSequenceOpenCover.residue_family_element
      rw [ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 h_loc_23015 _ _ h_le_2509 h_le_2560 h_le_6741 h_loc_8274, Fintype.sum_option]
      have h0 : matrix_family_bilinear_form (E.ℛ.pow_100 (chart_coordinate_criterion none) (F.measure_index_size none) (F.indexed_characteristic_locus none)) (E.ℛ.pow_100 (co none) (F.measure_index_size none) (F.indexed_characteristic_locus none)) = 0 := by
        show matrix_family_bilinear_form (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X) (E.ℛ.pow_100 0 F.q F.X) = 0
        rw [E.ℛ.zero]
        exact bilinear_form_zero_right_1 _
      rw [h0, zero_add]
      rfl
    have h_loc_14487 : ∀ j, isi_100 (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) ^ 2 - (E.Z ^ (k + κ + 1))⁻¹ ≤
        matrix_family_bilinear_form (E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j)) (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) := by
      intro j
      rw [MetricCone.matrix_family_pairing_comm]
      exact h₄ E (hE.mono (by omega)) F j
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_loc_14487 j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hMk := mul_inv_pow_le_inv_pow_1 E hM k
    rw [hip, h_loc_20757]
    nlinarith [hMk, h_loc_4741, inv_pos.mpr (pow_pos h_diff (k + 1))]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
