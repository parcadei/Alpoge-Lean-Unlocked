module

public import P.EvaluationConditionSmul_M42866
public import P.UniformLinearCombinationBound_M73301
public import P.TwiceInvPowSuccLe_M17759
public import P.CartanMatrixAPosDef_M25634
public import P.DifferentBoundLeScale_M81243
public import P.ExistsAffineErrorExponent_M28371
public import P.BilinearFormLowerBound_M42036
public import P.ResidueAlgebraMapMul_M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def ArithmeticMeasureIndices.exists_iterate_close_to_constant {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) (u : ℝ≥0) : galois_weight_type L := (1 - u) • F.y + u • F.s

namespace ArithmeticVolumeBounds_1

theorem different_bound {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) (u : ℝ≥0) :
    F.exists_iterate_close_to_constant u = E.frame_vanishing_and_independence fun τ j k => (1 - u) * (if k < galois_polynomial_bounds F.τ F.i F.f τ j then 1 else 0) +
      u * (if k < F.indexed_polynomial_bounds τ j then 1 else 0) := by
  funext τ k μ
  simp only [ArithmeticMeasureIndices.exists_iterate_close_to_constant, ArithmeticMeasureIndices.y, ArithmeticMeasureIndices.int_cast_scale_factorization, BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem, BlowupSequenceOpenCover.frame_vanishing_and_independence, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem power_series_evaluation_of_iterate {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) {u : ℝ≥0} (hu : u ≤ 1) : galois_weight_type.power_series_evaluation_condition E.g F.m (F.exists_iterate_close_to_constant u) := by
  have hy : ∀ τ j, galois_polynomial_bounds F.τ F.i F.f τ j ≤ F.m := fun τ j => by
    unfold galois_polynomial_bounds; split_ifs <;> [exact F.valuation_eval_le_one.trans F.r_le; exact Nat.zero_le _]
  have hs : ∀ τ j, F.indexed_polynomial_bounds τ j ≤ F.m := fun τ j => by
    have h := F.index_lt_upper
    simp only [ArithmeticMeasureIndices.indexed_polynomial_bounds, galois_polynomial_bounds, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.valuation_eval_le_one.trans F.r_le
    · simpa using F.r_le
    · simp
  have hle : ∀ k a : ℕ, (if k < a then (1 : ℝ≥0) else 0) ≤ 1 := fun k a => by split_ifs <;> simp
  have hmono : ∀ k a : ℕ, (if k + 1 < a then (1 : ℝ≥0) else 0) ≤ if k < a then 1 else 0 := fun k a => by
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  rw [different_bound]
  refine NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · calc (1 - u) * (if k < galois_polynomial_bounds F.τ F.i F.f τ j then 1 else 0) + u * (if k < F.indexed_polynomial_bounds τ j then 1 else 0)
        ≤ (1 - u) * 1 + u * 1 := add_le_add (mul_le_mul_of_nonneg_left (hle _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hle _ _) (by positivity))
      _ = 1 := by rw [mul_one, mul_one, tsub_add_cancel_of_le hu]
  · exact add_le_add (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity))
  · have h1 := hy τ j
    have h2 := hs τ j
    rw [if_neg (by omega), if_neg (by omega)]
    simp

theorem weighted_le_smul_uniform {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) {u : ℝ≥0} (hu : u ≤ 1) :
    ∀ τ j μ, F.exists_iterate_close_to_constant u τ j μ ≤ F.s τ j μ := by
  intro τ j μ
  have h := (residue_factorization_eq_sum F).1 τ j μ
  simp only [ArithmeticMeasureIndices.exists_iterate_close_to_constant, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (1 - u) * F.y τ j μ + u * F.s τ j μ ≤ (1 - u) * F.s τ j μ + u * F.s τ j μ := by gcongr
    _ = F.s τ j μ := by rw [← add_mul, tsub_add_cancel_of_le hu, one_mul]

variable {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices)

def scaled_different_family (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => 0
  | some k => (1 - u) • E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound k)

def optional_basis_element (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => u • E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X
  | some k => u • E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound k)

def scaled_observable_family (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => E.ℛ.pow_100 (u • F.exists_rational_intertwiner_of_weight_vanishing) F.q F.X
  | some k => E.ℛ.pow_100 (F.exists_iterate_close_to_constant u) F.q₁ (F.sequence_index_bound k)

theorem app_100 {z t M e D₁ D₂ : ℝ} {κ k : ℕ} (hz : 100 ≤ z) (exc_101 : 0 ≤ t) (ht : t ≤ z ^ κ) (first_period_eq : 0 ≤ M)
    (hM : M ≤ z ^ κ) (he0 : 0 ≤ e) (he : e ≤ (z ^ (3 * κ + 2 * k + 6))⁻¹) (h_le_6526 : 0 ≤ D₁) (h_loc_679 : 0 ≤ D₂)
    (h₁ : D₁ ^ 2 ≤ 4 * t * (z ^ (κ + 2 * k + 4))⁻¹) (h₂ : D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e)) :
    D₁ + (1 + t) * D₂ ≤ (z ^ k)⁻¹ := by
  have h_loc_8439 : 0 < z := by linarith
  simp only [← inv_pow] at h₁ he ⊢
  set y := z⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 h_loc_8439
  have hzy : z * y = 1 := mul_inv_cancel₀ h_loc_8439.ne'
  have hy1 : y ≤ 1 / 100 := by
    rw [hy, one_div]; exact inv_anti₀ (by norm_num) hz
  have integral_linear_independence : 1 ≤ z ^ κ := one_le_pow₀ (by linarith)
  have h_loc_18247 : t * y ^ κ ≤ 1 := by
    calc t * y ^ κ ≤ z ^ κ * y ^ κ := by gcongr
      _ = 1 := by rw [← mul_pow, hzy, one_pow]
  have h_le_1393 : y ^ 4 ≤ 1 / 10 ^ 8 := by
    calc y ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
      _ = 1 / 10 ^ 8 := by norm_num
  have hyk : 0 ≤ (y ^ k) ^ 2 := sq_nonneg _
  have hB₁ : D₁ ≤ y ^ k / 2 := by
    have h : D₁ ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc D₁ ^ 2 ≤ 4 * t * y ^ (κ + 2 * k + 4) := h₁
        _ = 4 * (t * y ^ κ) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ ≤ 4 * 1 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ h_le_6526 (by positivity)).1 h
  have hB₂ : (1 + t) * D₂ ≤ y ^ k / 2 := by
    have h1t : 1 + t ≤ 2 * z ^ κ := by linarith
    have hM1 : M + 1 ≤ 2 * z ^ κ := by linarith
    have h2' : D₂ ^ 2 ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) := by
      calc D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e) := h₂
        _ ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) :=
          mul_le_mul (by gcongr) (by linarith) (by linarith) (by positivity)
    have h : ((1 + t) * D₂) ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc ((1 + t) * D₂) ^ 2 = (1 + t) ^ 2 * D₂ ^ 2 := by ring
        _ ≤ (2 * z ^ κ) ^ 2 * (8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6))) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) h1t 2) h2' (sq_nonneg _) (by positivity)
        _ = 192 * (z * y) ^ (3 * κ + 2) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ = 192 * (y ^ k) ^ 2 * y ^ 4 := by rw [hzy, one_pow, mul_one]
        _ ≤ 192 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h
  linarith

end ArithmeticVolumeBounds_1

open ArithmeticVolumeBounds_1 in
theorem scaled_residue_distance (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ t : ℝ≥0, 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.dist_le_of_rare_residue_error F.distinguished_filtration ⊞₂ t • E.S.dist_le_of_rare_residue_error F.p)
          ((1 + t) • E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 ((t / (1 + t)) • F.exists_rational_intertwiner_of_weight_vanishing) F.q F.X ⊞₂
            prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 (F.exists_iterate_close_to_constant (t / (1 + t))) F.q₁ (F.sequence_index_bound k))) ≤ (E.Z ^ k)⁻¹ ∧
        galois_weight_type.power_series_evaluation_condition E.g F.m (F.exists_iterate_close_to_constant (t / (1 + t))) ∧ ∀ τ j μ, F.exists_iterate_close_to_constant (t / (1 + t)) τ j μ ≤ F.s τ j μ := by
  intro κ k
  obtain ⟨c1, h1⟩ := distinguished_square_approximation hH κ (κ + 2 * k + 4)
  obtain ⟨c2, h2⟩ := NumberFieldMeasure_15.encoding_size_of_differential_data (L := L)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := LocalMeasures.GaloisPrimeMeasure.exists_affine_error_exponent (L := L) (3 * κ + 2 * k + 6)
  obtain ⟨integer_ring_criterion_of_saturation, h4⟩ := NumberFieldIntegration_1.WittRootBounds.different_bound_le_scale (L := L)
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + 1, fun E hE F hM t mem_base_of_mem_dvr_localizations h_le_3558 => ?_⟩
  have number_field_polynomial_4 : E.AffineRelationSystem c1 := hE.mono (by omega)
  have double_block_equiv_1 : E.AffineRelationSystem c2 := hE.mono (by omega)
  have specialize_rename_eq_aeval : E.AffineRelationSystem curve_point_vanishing_of_fiber_hypotheses := hE.mono (by omega)
  have submodule_criterion_eq : E.AffineRelationSystem integer_ring_criterion_of_saturation := hE.mono (by omega)
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have h1t : (1 + t) ≠ 0 := by positivity
  set u : ℝ≥0 := t / (1 + t) with h_arg_6372
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  have finite_family_of_valuation_bound : (1 + t) * u = t := by rw [h_arg_6372]; field_simp
  have hs1 : (1 + t) * (1 - u) = 1 := by rw [mul_tsub, mul_one, finite_family_of_valuation_bound, add_tsub_cancel_right]
  refine ⟨?_, power_series_evaluation_of_iterate F hu1, weighted_le_smul_uniform F hu1⟩
  have inertia_action_of_finite_order : ∀ {a : galois_weight_type L} {q : ℕ}, E.EncodingSizeBounds F.m a q → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h.2.2.2.1⟩
  have hy : E.EncodingSizeBounds F.m F.y F.q := F.encoding_size_bounds_2
  have h_loc_3150 : E.EncodingSizeBounds F.m F.exists_rational_intertwiner_of_weight_vanishing F.q := F.encoding_size_bounds_intertwiner
  have hy₁ : E.EncodingSizeBounds F.m F.y F.q₁ := h2 E double_block_equiv_1 F.m 0 F.q F.q₁ F.y F.encoding_size_bounds_2 F.relative_differential_double F.first_modulus_le_top
  have hs₁ : E.EncodingSizeBounds F.m F.s F.q₁ := h2 E double_block_equiv_1 F.m 0 F.q F.q₁ F.s F.encoding_size_bounds_self F.relative_differential_double F.first_modulus_le_top
  have h_loc_706 : E.EncodingSizeBounds F.m (u • F.exists_rational_intertwiner_of_weight_vanishing) F.q := ⟨h_loc_3150.1, h_loc_3150.2.1, h_loc_3150.2.2.1, evaluation_condition_smul h_loc_3150.2.2.2.1 hu1, h_loc_3150.2.2.2.2⟩
  have huy : E.EncodingSizeBounds F.m ((1 - u) • F.y) F.q₁ :=
    ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, evaluation_condition_smul hy₁.2.2.2.1 tsub_le_self, hy₁.2.2.2.2⟩
  have hus : E.EncodingSizeBounds F.m (u • F.s) F.q₁ := ⟨hs₁.1, hs₁.2.1, hs₁.2.2.1, evaluation_condition_smul hs₁.2.2.2.1 hu1, hs₁.2.2.2.2⟩
  have h_le_8669 : E.EncodingSizeBounds F.m (F.exists_iterate_close_to_constant u) F.q₁ := ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, power_series_evaluation_of_iterate F hu1, hy₁.2.2.2.2⟩
  obtain ⟨hX, hXs, -, h_loc_23015⟩ := arithmetic_indices_spec F
  obtain ⟨h_loc_3096, -⟩ := (joint_iff_marginals_and_independence (E := F.sequence_index_bound)).1 hXs
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (3 * κ + 2 * k + 6))⁻¹ := h3 E specialize_rename_eq_aeval
  have hZ2 : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have h_loc_2407 : mem_polar_cone_1 (0 : E.w.W.M.F) := fun p _ => by simp
  have h_loc_12003 : ∀ {x : E.w.W.M.F} {a : ℝ≥0}, a ≤ 1 → isi_100 x ≤ E.Z ^ 2 → isi_100 (a • x) ≤ E.Z ^ 2 := fun ha hx => by
    rw [MetricCone.gauss_valuation_smul]
    exact le_trans (mul_le_of_le_one_left (matrix_norm_nonneg _) (by exact_mod_cast ha)) hx
  have h_analytic_42 : ∀ i, mem_polar_cone_1 (scaled_different_family F u i) := by
    rintro (_ | j)
    · exact h_loc_2407
    · exact (E.ℛ.preserved_under_nonneg_shift (F.sequence_index_bound j) (inertia_action_of_finite_order hy₁) hy₁.2.2.2.2 (h_loc_3096 j)).smul _
  have h_loc_7851 : ∀ i, mem_polar_cone_1 (optional_basis_element F u i) := by
    rintro (_ | j)
    · exact (E.ℛ.preserved_under_nonneg_shift F.X (inertia_action_of_finite_order h_loc_3150) F.adm hX).smul _
    · exact (E.ℛ.preserved_under_nonneg_shift (F.sequence_index_bound j) (inertia_action_of_finite_order hs₁) hs₁.2.2.2.2 (h_loc_3096 j)).smul _
  have h_subset_91 : ∀ i, mem_polar_cone_1 (scaled_observable_family F u i) := by
    rintro (_ | j)
    · exact E.ℛ.preserved_under_nonneg_shift F.X (inertia_action_of_finite_order h_loc_706) F.adm hX
    · exact E.ℛ.preserved_under_nonneg_shift (F.sequence_index_bound j) (inertia_action_of_finite_order h_le_8669) h_le_8669.2.2.2.2 (h_loc_3096 j)
  have hfA : ∀ i, bou_100 (F.indexed_characteristic_locus i) (scaled_different_family F u i) := by
    rintro (_ | j)
    · exact (box_cone_and_is_closed_of_bounded_parameters _).1.zero
    · exact (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (E.ℛ.fix (F.sequence_index_bound j) (inertia_action_of_finite_order hy₁) hy₁.2.2.2.2 (h_loc_3096 j))
  have hfB : ∀ i, bou_100 (F.indexed_characteristic_locus i) (optional_basis_element F u i) := by
    rintro (_ | j)
    · exact (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (E.ℛ.fix F.X (inertia_action_of_finite_order h_loc_3150) F.adm hX)
    · exact (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (E.ℛ.fix (F.sequence_index_bound j) (inertia_action_of_finite_order hs₁) hs₁.2.2.2.2 (h_loc_3096 j))
  have hfC : ∀ i, bou_100 (F.indexed_characteristic_locus i) (scaled_observable_family F u i) := by
    rintro (_ | j)
    · exact E.ℛ.fix F.X (inertia_action_of_finite_order h_loc_706) F.adm hX
    · exact E.ℛ.fix (F.sequence_index_bound j) (inertia_action_of_finite_order h_le_8669) h_le_8669.2.2.2.2 (h_loc_3096 j)
  have hnA : ∀ i, isi_100 (scaled_different_family F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · simpa [scaled_different_family] using hZ2
    · exact h_loc_12003 tsub_le_self (h4 E submodule_criterion_eq F.m F.q₁ F.y (F.sequence_index_bound j) hy₁ (h_loc_3096 j))
  have hnB : ∀ i, isi_100 (optional_basis_element F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact h_loc_12003 hu1 (h4 E submodule_criterion_eq F.m F.q F.exists_rational_intertwiner_of_weight_vanishing F.X h_loc_3150 hX)
    · exact h_loc_12003 hu1 (h4 E submodule_criterion_eq F.m F.q₁ F.s (F.sequence_index_bound j) hs₁ (h_loc_3096 j))
  have twice_const_le : ∀ i, isi_100 (scaled_observable_family F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact h4 E submodule_criterion_eq F.m F.q (u • F.exists_rational_intertwiner_of_weight_vanishing) F.X h_loc_706 hX
    · exact h4 E submodule_criterion_eq F.m F.q₁ (F.exists_iterate_close_to_constant u) (F.sequence_index_bound j) h_le_8669 (h_loc_3096 j)
  have hd : ∀ i, dist (scaled_different_family F u i ⊞₂ optional_basis_element F u i) (scaled_observable_family F u i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := by
    rintro (_ | j)
    · have d := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.uniformization_distance_bound E.ℛ hu1 hc1 (inertia_action_of_finite_order h_loc_3150) (inertia_action_of_finite_order h_loc_706) F.adm hX
      have he0 := le_trans dist_nonneg d
      simp only [scaled_different_family, optional_basis_element, scaled_observable_family, MetricCone.zero_box_add_1]
      rw [dist_comm]
      linarith
    · have d1 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.uniformization_distance_bound E.ℛ tsub_le_self hc1 (inertia_action_of_finite_order hy₁) (inertia_action_of_finite_order huy) hy₁.2.2.2.2 (h_loc_3096 j)
      have d2 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.uniformization_distance_bound E.ℛ hu1 hc1 (inertia_action_of_finite_order hs₁) (inertia_action_of_finite_order hus) hs₁.2.2.2.2 (h_loc_3096 j)
      have d3 : dist (E.ℛ.pow_100 (F.exists_iterate_close_to_constant u) F.q₁ (F.sequence_index_bound j)) (E.ℛ.pow_100 ((1 - u) • F.y) F.q₁ (F.sequence_index_bound j) ⊞₂
          E.ℛ.pow_100 (u • F.s) F.q₁ (F.sequence_index_bound j)) ≤ E.sc.e * E.sc.T ^ 2 :=
        ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.coordinate_extension_uniformization_2 E.ℛ hc1 (inertia_action_of_finite_order huy) (inertia_action_of_finite_order hus) (inertia_action_of_finite_order h_le_8669) hy₁.2.2.2.2 (h_loc_3096 j)
      have analytic_complexity_bound := MetricCone.dist_translate_scaled_sum ((1 - u) • E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) (u • E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j))
        (E.ℛ.pow_100 ((1 - u) • F.y) F.q₁ (F.sequence_index_bound j)) (E.ℛ.pow_100 (u • F.s) F.q₁ (F.sequence_index_bound j))
      have valuation_bound_of_zero_free_polydisc := dist_triangle ((1 - u) • E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j) ⊞₂ u • E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j))
        (E.ℛ.pow_100 ((1 - u) • F.y) F.q₁ (F.sequence_index_bound j) ⊞₂ E.ℛ.pow_100 (u • F.s) F.q₁ (F.sequence_index_bound j)) (E.ℛ.pow_100 (F.exists_iterate_close_to_constant u) F.q₁ (F.sequence_index_bound j))
      rw [dist_comm] at d1 d2 d3
      simp only [scaled_different_family, optional_basis_element, scaled_observable_family]
      linarith
  have hN := WittRootMetric.uniform_linear_combination_bound E.w F.indexed_characteristic_locus h_loc_23015 (scaled_different_family F u) (optional_basis_element F u) (scaled_observable_family F u) (E.Z ^ 2)
    (3 * (E.sc.e * E.sc.T ^ 2)) h_analytic_42 h_loc_7851 h_subset_91 hfA hfB hfC hnA hnB twice_const_le hd
  set DifferentialHeightData := E.ℛ.pow_100 (u • F.exists_rational_intertwiner_of_weight_vanishing) F.q F.X ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 (F.exists_iterate_close_to_constant u) F.q₁ (F.sequence_index_bound k) with h_loc_11380
  have hA : prime_power_fiber_scaling_finset_sum Finset.univ (scaled_different_family F u) = (1 - u) • F.distinguished_filtration := by
    rw [ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_estimate h_loc_23015 _ h_analytic_42 hfA]
    simp only [scaled_different_family, MetricCone.zero_box_add_1, ArithmeticMeasureIndices.distinguished_filtration, PrimeLocalAnalysis.smul_finset_sum_character]
  have hB : prime_power_fiber_scaling_finset_sum Finset.univ (optional_basis_element F u) = u • F.p := by
    rw [ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_estimate h_loc_23015 _ h_loc_7851 hfB]
    simp only [optional_basis_element, ArithmeticMeasureIndices.p, PrimeLocalAnalysis.smul_finset_sum_character, MetricCone.smul_metric_cone_box]
  have hC : prime_power_fiber_scaling_finset_sum Finset.univ (scaled_observable_family F u) = DifferentialHeightData := by
    rw [ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_estimate h_loc_23015 _ h_subset_91 hfC]
    simp only [scaled_observable_family, h_loc_11380]
  rw [hA, hB, hC, Fintype.card_option, Fintype.card_fin] at hN
  push_cast at hN
  have eval_weighted_homogeneous_smul_1 : (1 + t) • ((1 - u) • F.distinguished_filtration ⊞₂ u • F.p) = F.distinguished_filtration ⊞₂ t • F.p := by
    rw [MetricCone.smul_metric_cone_box, smul_smul, smul_smul, hs1, finite_family_of_valuation_bound, one_smul]
  have h_loc_2874 : dist (E.S.dist_le_of_rare_residue_error (F.distinguished_filtration ⊞₂ t • F.p)) ((1 + t) • E.S.dist_le_of_rare_residue_error DifferentialHeightData) ≤
      ((1 + t : ℝ≥0) : ℝ) * dist ((1 - u) • F.distinguished_filtration ⊞₂ u • F.p) DifferentialHeightData := by
    rw [← EquivariantResidueModel.NumberFieldGalois_8.residue_algebra_map_mul, ← eval_weighted_homogeneous_smul_1, ← MetricCone.dist_smul_smul]
    exact EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S _ _
  push_cast at h_loc_2874
  have hR := EquivariantResidueModel.NumberFieldGalois_8.bilinear_form_error_bound E.S F.distinguished_filtration (t • F.p)
  rw [EquivariantResidueModel.NumberFieldGalois_8.residue_algebra_map_mul, MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.matrix_family_bilinear_form_smul_right, dist_comm] at hR
  obtain ⟨h_arg_4856, h_arg_14776⟩ := h1 E number_field_polynomial_4 F hM
  have weight_difference_bound : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.distinguished_filtration) (E.S.dist_le_of_rare_residue_error F.p) - matrix_family_bilinear_form F.distinguished_filtration F.p ≤ 2 * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    rw [MetricCone.matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error F.distinguished_filtration), MetricCone.matrix_family_pairing_comm F.distinguished_filtration]
    linarith
  have exc_101 : (0 : ℝ) ≤ t := t.2
  have hD1 : dist (E.S.dist_le_of_rare_residue_error F.distinguished_filtration ⊞₂ t • E.S.dist_le_of_rare_residue_error F.p) (E.S.dist_le_of_rare_residue_error (F.distinguished_filtration ⊞₂ t • F.p)) ^ 2 ≤
      4 * t * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_left weight_difference_bound exc_101]
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 :=
    le_trans dist_nonneg (ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.uniformization_distance_bound E.ℛ hu1 hc1 (inertia_action_of_finite_order h_loc_3150) (inertia_action_of_finite_order h_loc_706) F.adm hX)
  have hfin := app_100 E.number_field_measure_eq exc_101 h_le_3558 (Nat.cast_nonneg F.M) hM he0 h_loc_6344 dist_nonneg dist_nonneg hD1 hN
  linarith [dist_triangle (E.S.dist_le_of_rare_residue_error F.distinguished_filtration ⊞₂ t • E.S.dist_le_of_rare_residue_error F.p) (E.S.dist_le_of_rare_residue_error (F.distinguished_filtration ⊞₂ t • F.p)) ((1 + t) • E.S.dist_le_of_rare_residue_error DifferentialHeightData)]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
