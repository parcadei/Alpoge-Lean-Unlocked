module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.GaloisFieldMeasureCondition_M09036
public import P.ClsEqOfEventuallyEq_M22297
public import P.OneLeLowerScale_M82776
public import P.RelativeDifferentialDataSplit_M26968
public import P.DetAugmentedIntegerMatrix_M15876

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ske_100 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : PolynomialListBounds L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.compatible_polynomial_bounds f f' →
      ((E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, SmallRangeSequence E.w E.sc m (q i)) →
      (∀ i, E.RelativeDifferentialPointData m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (q i)) → E.coordinate_extension_condition X →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨coordinate_field_const, hP⟩ := AdelicMeasure_10.relative_differential_data_split hH (κ + 4) (k + κ + 11)
  obtain ⟨continuous_dbar_norm_sq_sum, hD⟩ := AdelicMeasure_10.exists_uniform_affine_relation_bound_1 hH κ (k + κ + 11)
  obtain ⟨differential_coefficient_eval, hQ⟩ := AdelicMeasure_10.relative_differential_point_data_powers (L := L)
  obtain ⟨isa_101, valuation_test_element⟩ := AdelicMeasure_10.small_range_of_differential_data (L := L)
  refine ⟨max (max coordinate_field_const continuous_dbar_norm_sq_sum) (max differential_coefficient_eval isa_101), fun E hE => ?_⟩
  have h_loc_5202 : E.AffineRelationSystem coordinate_field_const := AffineRelationSystem.mono (le_trans (le_max_left coordinate_field_const continuous_dbar_norm_sq_sum) (le_max_left _ _)) hE
  have h_le_1681 : E.AffineRelationSystem continuous_dbar_norm_sq_sum := AffineRelationSystem.mono (le_trans (le_max_right coordinate_field_const continuous_dbar_norm_sq_sum) (le_max_left _ _)) hE
  have h_le_784 : E.AffineRelationSystem differential_coefficient_eval := AffineRelationSystem.mono (le_trans (le_max_left differential_coefficient_eval isa_101) (le_max_right _ _)) hE
  have h_loc_3274 : E.AffineRelationSystem isa_101 := AffineRelationSystem.mono (le_trans (le_max_right differential_coefficient_eval isa_101) (le_max_right _ _)) hE
  intro ι _ _ m f f' q _ X hcard hm1 h_loc_17113 hmn hf hf' h_mem_380 hlo_128 h_loc_5708 h_loc_23479 hX
  obtain ⟨F, hF, h_monic_44⟩ := AdelicMeasure_10.exists_bounded_matrix_chain E m f hf
  obtain ⟨F', hF', h_arg_8749⟩ := AdelicMeasure_10.exists_bounded_matrix_chain E m f' hf'
  have h_loc_24702 : AdelicMeasure_10.SmoothHomogeneousPresentation E m (E.lie_word_functional_of_graph_condition f) (E.lie_word_functional_of_graph_condition f') F F' :=
    ⟨hm1, h_loc_17113, hmn, hlo_128, hF, hF', AdelicMeasure_10.compatible_polynomial_bounds_congr E (fun τ j hj => (h_monic_44 τ j hj).symm)
      (fun τ j hj => (h_arg_8749 τ j hj).symm) h_mem_380⟩
  obtain ⟨e, hs1, det_eq_weight_two_minor, h_le_1065⟩ := hQ E h_le_784 m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') hm1 h_loc_17113 hmn (by exact_mod_cast hlo_128)
  haveI : NeZero (E.P ^ e) := ⟨pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.five_le_of_matrix_bound))⟩
  have hA1 := valuation_test_element E h_loc_3274 m _ _ hm1 h_loc_17113 hmn (by exact_mod_cast hlo_128) hs1
  have hA2 := valuation_test_element E h_loc_3274 m _ _ hm1 h_loc_17113 hmn (by exact_mod_cast hlo_128) det_eq_weight_two_minor
  have hp : E.polynomial_family_statistic F F' (fun _ => (E.lie_word_functional_of_graph_condition f, E.lie_word_functional_of_graph_condition f')) q X =
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f') q X)) := by
    show matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem (F (E.lie_word_functional_of_graph_condition f))) q X))
      (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem (F' (E.lie_word_functional_of_graph_condition f'))) q X)) = _
    rw [AdelicMeasure_10.cls_eq_of_eventually_eq E h_monic_44, AdelicMeasure_10.cls_eq_of_eventually_eq E h_arg_8749]
  rw [← hp]
  have h_loc_3991 : AdelicMeasure_10.MarkedSubalgebraFamily E m (E.lie_word_functional_of_graph_condition f) (E.lie_word_functional_of_graph_condition f') (fun _ : ι => (E.lie_word_functional_of_graph_condition f, E.lie_word_functional_of_graph_condition f')) q :=
    ⟨fun _ => ⟨le_rfl, le_rfl⟩, h_loc_23479, h_loc_5708⟩
  have hPQ : AdelicMeasure_10.MarkedSubalgebraFamily E m (E.lie_word_functional_of_graph_condition f) (E.lie_word_functional_of_graph_condition f') (fun _ : ι => (E.lie_word_functional_of_graph_condition f, E.lie_word_functional_of_graph_condition f'))
      (fun _ => E.P ^ e) := ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => hs1, fun _ => hA1⟩
  obtain ⟨X', hX', h1⟩ := hD E h_le_1681 m _ _ F F' _ q (fun _ => E.P ^ e) X hcard h_loc_24702 h_loc_3991 hPQ hX
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hu : 1 ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hw : 1 ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have h_lt_28 : (E.lie_word_functional_of_graph_condition f : ℝ) + E.lie_word_functional_of_graph_condition f' ≤ E.Z ^ 3 := by exact_mod_cast hlo_128
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ E.lie_word_functional_of_graph_condition f := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ E.lie_word_functional_of_graph_condition f' := Nat.cast_nonneg _
  have hK : ((Fintype.card ι + E.lie_word_functional_of_graph_condition f' + 1 : ℕ) : ℝ) ≤ E.Z ^ (κ + 4) := by
    have huw : E.Z ^ κ * E.Z ^ 3 * 100 ≤ E.Z ^ (κ + 4) := by
      rw [pow_add, show E.Z ^ 4 = E.Z ^ 3 * E.Z by ring]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ E.Z ^ κ) (by linarith : (0:ℝ) ≤ E.Z ^ 3))
        (sub_nonneg.mpr int_109)]
    have h_loc_21736 : E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_right (by linarith) hw
    have h2' : E.Z ^ 3 ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_left (by linarith) hu
    have h_loc_24669 : 1 ≤ E.Z ^ κ * E.Z ^ 3 := one_le_mul_of_one_le_of_one_le hu hw
    push_cast
    linarith
  have h2 := hP E h_loc_5202 m _ _ F F' (Fintype.card ι) (E.P ^ e) h_loc_24702 ⟨e, rfl⟩ hs1 det_eq_weight_two_minor h_le_1065 hA1 hA2 hK X' rfl hX'
  have prime_bound_le : 0 ≤ (E.Z ^ (k + κ + 11))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have t1 : ((E.lie_word_functional_of_graph_condition f : ℝ) + 1) * ((E.lie_word_functional_of_graph_condition f' : ℝ) + 1) ^ 2 ≤ (2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2 := by
    gcongr <;> linarith
  have t2 : (Fintype.card ι : ℝ) * (((E.lie_word_functional_of_graph_condition f : ℝ) + 1) * ((E.lie_word_functional_of_graph_condition f' : ℝ) + 1) ^ 2) ≤
      E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) := mul_le_mul hcard t1 (by positivity) (by positivity)
  have matrix_submodule_bound_combined : 12 * ((Fintype.card ι : ℝ) * (((E.lie_word_functional_of_graph_condition f : ℝ) + 1) * ((E.lie_word_functional_of_graph_condition f' : ℝ) + 1) ^ 2)) + 1 ≤
      E.Z ^ (κ + 11) := by
    have field_condition_of_matrix_valuation : E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) = 8 * E.Z ^ (κ + 9) := by ring
    have h_loc_8636 : E.Z ^ (κ + 11) = E.Z ^ (κ + 9) * E.Z ^ 2 := by ring
    have h_loc_102 : 1 ≤ E.Z ^ (κ + 9) := one_le_pow₀ (by linarith)
    have hZ2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    rw [h_loc_8636]
    nlinarith
  have hfin : E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ = (E.Z ^ k)⁻¹ := by
    have h_diff : E.Z ≠ 0 := by linarith
    rw [show k + κ + 11 = (κ + 11) + k by ring, pow_add E.Z (κ + 11) k, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_diff), one_mul]
  calc E.polynomial_family_statistic F F' (fun _ => (E.lie_word_functional_of_graph_condition f, E.lie_word_functional_of_graph_condition f')) q X
      ≤ E.polynomial_family_statistic F F' (fun _ => (E.lie_word_functional_of_graph_condition f, E.lie_word_functional_of_graph_condition f')) (fun _ => E.P ^ e) X' + (E.Z ^ (k + κ + 11))⁻¹ := h1
    _ ≤ 4 * (Fintype.card ι : ℝ) * ((E.lie_word_functional_of_graph_condition f : ℝ) + 1) * ((E.lie_word_functional_of_graph_condition f' : ℝ) + 1) ^ 2 *
          (3 * (E.Z ^ (k + κ + 11))⁻¹) + (E.Z ^ (k + κ + 11))⁻¹ := by linarith [h2]
    _ = (12 * ((Fintype.card ι : ℝ) * (((E.lie_word_functional_of_graph_condition f : ℝ) + 1) * ((E.lie_word_functional_of_graph_condition f' : ℝ) + 1) ^ 2)) + 1) *
          (E.Z ^ (k + κ + 11))⁻¹ := by ring
    _ ≤ E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ := mul_le_mul_of_nonneg_right matrix_submodule_bound_combined prime_bound_le
    _ = (E.Z ^ k)⁻¹ := hfin

theorem galois_weight_matrix_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : PolynomialListBounds L) (a c : Option μ → galois_weight_type L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)), G = 1 ∨ G = augmented_integer_matrix_1 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.compatible_polynomial_bounds f f' →
      ((E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.EncodingSizeBounds m (a i) (q i)) → (∀ i, E.EncodingSizeBounds m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.exists_multiple_of_eigenvalue_mem f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.exists_multiple_of_eigenvalue_mem f' τ j μ') →
      (∀ i, E.RelativeDifferentialPointData m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (q i)) → (∀ i, E.RelativeDifferentialPointData m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (q' i)) →
      E.coordinate_extension_condition X → E.coordinate_extension_condition W →
      (∀ i, thi_100 (fun ω => E.exists_residue_specialization (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') (W i) ω ≠
        E.matrix_prime_power_coordinates G (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') X i ω) ≤ E.sc.τ / 16) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) ≤ (E.Z ^ k)⁻¹ :=
  AdelicMeasure_10.galois_measure_affine_relation_estimate hH (ske_100 hH)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
