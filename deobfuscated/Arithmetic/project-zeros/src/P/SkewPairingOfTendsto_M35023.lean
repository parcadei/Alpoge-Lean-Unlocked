module
public import P.EvaluationConditionSmul_M42866
public import P.GaloisPowerSeriesBound_M56326
public import P.BoundedParameterEstimate_M02706

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisDistribution_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ske_100 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → characteristic_locus → mem_of_coordinate_extension E.w.D E.top, E.coordinate_extension_condition W →
    (∀ i, thi_100 (fun ω => E.exists_residue_specialization (2 * F.r) (W i) ω ≠ E.matrix_prime_power_coordinates (augmented_integer_matrix_1 (Fin F.M)) (2 * F.r) F.indexed_characteristic_locus i ω) ≤
      E.sc.τ / 16) →
    ∀ (a₀ a₁ : galois_weight_type L) (w : Fin F.M → ℝ≥0), galois_weight_type.power_series_evaluation_condition E.g F.m a₀ → galois_weight_type.power_series_evaluation_condition E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a₀ F.q F.X ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 a₁ F.q₁ (F.sequence_index_bound k)))
        (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := galois_weight_matrix_estimate hH (κ + 1) k
  obtain ⟨c₂, h₂⟩ := exists_uniform_differential_point_bound_1 (L := L)
  obtain ⟨c₃, h₃⟩ := conjugate_index_bounds (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM W hW hres a₀ a₁ w ha₀ ha₁ h_le_71 hle₁ hw => ?_⟩
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_max_of_le_right (le_max_left _ _))
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono (le_max_of_le_right (le_max_right _ _))
  obtain ⟨h_loc_15316, h_le_8100, -, -⟩ := h₂ E h_loc_11752 F
  obtain ⟨combine_polynomial_atlases, h_gt_2, polynomial_criterion_of_level_bounds, hts', h_le_3987, hfm, hgm⟩ := h₃ E h_loc_13482 F
  have h_loc_20614 : E.EncodingSizeBounds F.m F.y F.q := h_loc_15316 F.y (by simp) F.q (by simp)
  have h_loc_2961 : E.EncodingSizeBounds F.m F.y F.q₁ := h_loc_15316 F.y (by simp) F.q₁ (by simp)
  have h_loc_4437 : E.EncodingSizeBounds F.m F.c E.top := h_loc_15316 F.c (by simp) E.top (by simp)
  let a : Option (Fin F.M) → galois_weight_type L := fun i => i.elim a₀ fun _ => a₁
  let cc : Option (Fin F.M) → galois_weight_type L := fun i => i.elim 0 fun j => w j • F.c
  have period_pairing_add_left_1 : ∀ i, E.EncodingSizeBounds F.m (a i) (F.measure_index_size i) := by
    intro i
    cases i with
    | none =>
      unfold BlowupSequenceOpenCover.EncodingSizeBounds
      exact ⟨h_loc_20614.1, h_loc_20614.2.1, h_loc_20614.2.2.1, ha₀, h_loc_20614.2.2.2.2⟩
    | some _ =>
      unfold BlowupSequenceOpenCover.EncodingSizeBounds
      exact ⟨h_loc_2961.1, h_loc_2961.2.1, h_loc_2961.2.2.1, ha₁, h_loc_2961.2.2.2.2⟩
  have hfc : ∀ i, E.EncodingSizeBounds F.m (cc i) E.top := by
    intro i
    cases i with
    | none =>
      have h0 : ((0 : ℝ≥0) • F.c) = 0 := zero_smul _ _
      have hon : galois_weight_type.power_series_evaluation_condition E.g F.m (0 : galois_weight_type L) := h0 ▸ evaluation_condition_smul h_loc_4437.2.2.2.1 zero_le_one
      unfold BlowupSequenceOpenCover.EncodingSizeBounds
      exact ⟨h_loc_4437.1, h_loc_4437.2.1, h_loc_4437.2.2.1, hon, h_loc_4437.2.2.2.2⟩
    | some j =>
      unfold BlowupSequenceOpenCover.EncodingSizeBounds
      exact ⟨h_loc_4437.1, h_loc_4437.2.1, h_loc_4437.2.2.1, evaluation_condition_smul h_loc_4437.2.2.2.1 (hw j), h_loc_4437.2.2.2.2⟩
  have hac : ∀ i τ j μ', a i τ j μ' ≤ E.exists_multiple_of_eigenvalue_mem F.indexed_polynomial_bounds τ j μ' := by
    intro i τ j μ'
    cases i with
    | none => exact h_le_71 τ j μ'
    | some _ => exact hle₁ τ j μ'
  have hcc : ∀ i τ j μ', cc i τ j μ' ≤ E.exists_multiple_of_eigenvalue_mem F.polynomial_bounds_of_measure_indices τ j μ' := by
    intro i τ j' μ'
    cases i with
    | none =>
      show (0 : ℝ≥0) ≤ _
      exact zero_le
    | some j =>
      show w j • F.c τ j' μ' ≤ _
      rw [smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le (hw j)).trans (combine_polynomial_atlases τ j' μ')
  have h_loc_18446 : ∀ i, E.RelativeDifferentialPointData F.m (2 * F.r) (F.measure_index_size i) := by
    intro i
    cases i with
    | none => exact h_le_8100 F.q (by simp)
    | some _ => exact h_le_8100 F.q₁ (by simp)
  have h_loc_9318 : ∀ _ : Option (Fin F.M), E.RelativeDifferentialPointData F.m (2 * F.r) E.top := fun _ => h_le_8100 E.top (by simp)
  have blo_104 : E.coordinate_extension_condition F.indexed_characteristic_locus := (arithmetic_indices_spec F).2.2.2
  have hcard : (Fintype.card (Option (Fin F.M)) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_option, Fintype.card_fin, pow_succ]
    have int_109 := E.number_field_measure_eq
    have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_cast_add_one
    have h_le_1571 : (0 : ℝ) ≤ E.Z ^ κ := le_trans (by positivity) hM
    have := mul_le_mul_of_nonneg_left int_109 h_le_1571
    push_cast
    linarith
  have hX' := joint_iff_marginals_and_independence.1 blo_104
  have hxo : ∀ i, mem_polar_cone_1 (E.ℛ.pow_100 (a i) (F.measure_index_size i) (F.indexed_characteristic_locus i)) ∧ bou_100 (F.indexed_characteristic_locus i) (E.ℛ.pow_100 (a i) (F.measure_index_size i) (F.indexed_characteristic_locus i)) := by
    intro i
    have hT : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (a i) :=
      ⟨(period_pairing_add_left_1 i).1, (period_pairing_add_left_1 i).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (period_pairing_add_left_1 i).2.2.2.1⟩
    exact ⟨E.ℛ.preserved_under_nonneg_shift (F.indexed_characteristic_locus i) hT (period_pairing_add_left_1 i).2.2.2.2 (hX'.1 i), E.ℛ.fix (F.indexed_characteristic_locus i) hT (period_pairing_add_left_1 i).2.2.2.2 (hX'.1 i)⟩
  have hsum : E.residue_family_element a F.measure_index_size F.indexed_characteristic_locus =
      E.ℛ.pow_100 a₀ F.q F.X ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 a₁ F.q₁ (F.sequence_index_bound k) :=
    NumberFieldMeasure_21.bounded_parameter_estimate blo_104 (fun i => E.ℛ.pow_100 (a i) (F.measure_index_size i) (F.indexed_characteristic_locus i)) (fun i => (hxo i).1)
      (fun i => (hxo i).2)
  have key := h₁ E h_loc_9427 F.m (2 * F.r) F.indexed_polynomial_bounds F.polynomial_bounds_of_measure_indices a cc (augmented_integer_matrix_1 (Fin F.M)) F.measure_index_size (fun _ => E.top) F.indexed_characteristic_locus W
    (Or.inr rfl) hcard F.one_le_m F.m_le_z F.m_le_n hfm hgm h_gt_2 h_le_3987 polynomial_criterion_of_level_bounds hts' period_pairing_add_left_1 hfc hac hcc h_loc_18446 h_loc_9318
    blo_104 hW hres
  rw [hsum] at key
  exact key

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisDistribution_1

end
