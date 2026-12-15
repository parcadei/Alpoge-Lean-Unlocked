module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.Core_M99929
public import P.NumField_Measure_M01237
public import P.ResidueFrobeniusPowSmul_M13864
public import P.NondivisibilityIndexBound_M49432
public import P.PolynomialListPairBound_M86260
public import P.SemilinearDegreeTransfer_M66125
public import P.FiniteScaleEstimate_M30266
public import P.MatrixDescentOfGenerators_M51694
public import P.PolynomialListPairBound_M66078
public import P.CoordinateErrorLeGaloisWeight_M24349
public import P.ExistsUniformAffineRelationBound_M90611
public import P.EncodingBoundsOfSmallRange_M23469
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eighth_root_decay {K Z T : ℝ} {k n₀ M k₀ : ℕ} (hK : K ≤ n₀) (hK1 : 1 ≤ K) (int_109 : 2 ≤ Z)
    (hk₀ : k₀ = 8 * (k + n₀ + M * n₀) + 1) (hT : Z ^ k₀ ≤ T) :
    K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ k)⁻¹ := by
  set B := k + n₀ + M * n₀ with hB
  have h_diff : 0 < Z := by linarith
  have map_zeta_ratio : 1 ≤ Z := by linarith
  have integral_linear_independence : 0 < Z ^ k₀ := pow_pos h_diff _
  have hs : (Z ^ k₀)⁻¹ + T⁻¹ ≤ ((Z ^ B) ^ 8)⁻¹ := by
    have h1 : T⁻¹ ≤ (Z ^ k₀)⁻¹ := inv_anti₀ integral_linear_independence hT
    have h2 : 2 * (Z ^ B) ^ 8 ≤ Z ^ k₀ := by
      rw [hk₀, ← pow_mul, pow_succ, mul_comm B 8]
      exact by nlinarith [pow_pos h_diff (8 * B)]
    have h3 : 0 < (Z ^ B) ^ 8 := by positivity
    calc (Z ^ k₀)⁻¹ + T⁻¹ ≤ 2 * (Z ^ k₀)⁻¹ := by linarith
      _ ≤ ((Z ^ B) ^ 8)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ integral_linear_independence, inv_mul_eq_div, le_div_iff₀ h3]; linarith
  have hs0 : 0 ≤ (Z ^ k₀)⁻¹ + T⁻¹ := by
    have : 0 < T := lt_of_lt_of_le integral_linear_independence hT
    positivity
  have scaled_root_bound : ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ B)⁻¹ := by
    calc ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (((Z ^ B)⁻¹) ^ 8) ^ ((1 : ℝ) / 8) := by
          rw [inv_pow]; exact Real.rpow_le_rpow hs0 hs (by norm_num)
      _ = (Z ^ B)⁻¹ := by
          rw [show ((1 : ℝ) / 8) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have hne_109 : K ≤ Z ^ n₀ := by
    have h1 : (n₀ : ℝ) ≤ 2 ^ n₀ := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (2 : ℝ) ^ n₀ ≤ Z ^ n₀ := pow_le_pow_left₀ (by norm_num) int_109 _
    linarith
  have h_mem_91 : (Z ^ M) ^ K ≤ Z ^ (M * n₀) := by
    calc (Z ^ M) ^ K ≤ (Z ^ M) ^ (n₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ map_zeta_ratio) hK
      _ = Z ^ (M * n₀) := by rw [Real.rpow_natCast, ← pow_mul]
  have hK0 : 0 ≤ K := by linarith
  have h_le_132 : 0 ≤ (Z ^ M) ^ K := Real.rpow_nonneg (by positivity) _
  calc K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8)
      ≤ Z ^ n₀ * Z ^ (M * n₀) * (Z ^ B)⁻¹ := by
        apply mul_le_mul (mul_le_mul hne_109 h_mem_91 h_le_132 (by positivity)) scaled_root_bound (Real.rpow_nonneg hs0 _) (by positivity)
    _ = (Z ^ k)⁻¹ := by
        rw [hB, pow_add, pow_add]
        field_simp

set_option maxHeartbeats 800000 in
open Classical in
theorem exists_witt_root_polynomial_exponent (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r₁ F → E.filtered_submodule_condition m r₂ F' → E.compatible_polynomial_bounds (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.RelativeDifferentialPointData m (r₁ + r₂) Q →
      E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, SmallRangeSequence E.w E.sc m (q z)) → E.coordinate_extension_condition X → j₁ < E.preserves_product_and_polynomial → j₂ < E.preserves_product_and_polynomial →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.polynomial_family_statistic F F' t q X ≤
        E.polynomial_family_statistic F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨K, hK1, hK⟩ := GaloisAction.log_height_embedding_le (L := L)
  obtain ⟨nat_matrix_to_real, hR⟩ := polynomial_list_pair_bound hH κ
  obtain ⟨tot_100, hC⟩ := conjugate_kernel_equality (L := L)
  obtain ⟨extension_set_of_finset, hL⟩ := IdealMeasure_1.finite_scale_estimate hH κ
  obtain ⟨scaled_observable_family, hM⟩ := IdealMeasure_1.mat_109 hH κ
  obtain ⟨cS, hS⟩ := IdealMeasure_1.polynomial_list_pair_bound_1 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨coordinate_field_const, hP⟩ := IdealMeasure_1.exists_polynomial_list_estimate hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨cN, hN⟩ := IdealMeasure_1.exists_uniform_affine_relation_bound hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  refine ⟨nat_matrix_to_real + tot_100 + extension_set_of_finset + scaled_observable_family + cS + coordinate_field_const + cN + (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1) + 10 * (2 * κ + 8),
    fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF' h_mem_380 hxy htx h_loc_18247 hle hQ hS1
    hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation
  set n₀ := ⌈K⌉₊ with hn₀
  set M := 2 * κ + 8 with hM'
  set k₀ := 8 * (k + n₀ + M * n₀) + 1 with hk₀
  have h_loc_852 : ∀ c' : ℕ, c' ≤ nat_matrix_to_real + tot_100 + extension_set_of_finset + scaled_observable_family + cS + coordinate_field_const + cN + k₀ + 10 * M → E.AffineRelationSystem c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZ2
  have h_diff : (0 : ℝ) < E.Z := by linarith
  obtain ⟨C, _, _, c₀, v₁, ul, adjoint_intertwiner_rigidity, h_loc_19773, h_loc_16043, h_le_3236, hinj, h_inj_67, hneg, h_gt_3, h_loc_2879⟩ :=
    hC E (h_loc_852 tot_100 (by omega)) τ τ' exists_det_difference_representation
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have h_mem_1465 : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have h_loc_15316 : ∀ (f : PolynomialListBounds L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem f) (q z) :=
    fun f z hf => E.encoding_bounds_of_small_range f hf hm1 hmn h_loc_17113 (h_loc_5708 z)
  have h_loc_17091 : E.RelativeDifferentialPointData m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, hDX, h_loc_1524, h_arg_6012, h_arg_9780, h_arg_11804, h_loc_13017, h_le_7121, h_le_828, h_arg_5847, h_arg_4905, hDF, h_arg_7306, h_arg_7906, h_arg_2173, h_arg_5742, h_arg_6065⟩ :=
    hR E (h_loc_852 nat_matrix_to_real (by omega)) m i F (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) x y Q q X τ j₁ C c₀ ul ∅ hcard hm1 h_loc_17113 hmn hxy
      hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [h_loc_18247]) hQ h_loc_6467 hqz h_loc_17091
      (fun z => h_loc_15316 _ z (hbF _ (hle z).1)) (by simp only [h_loc_18247]; exact h_loc_15316 _ x (hbF i (by omega)))
      (by simp only [htx]; exact h_loc_15316 _ y (hbF (i + 1) hi)) blo_104 (by simp) adjoint_intertwiner_rigidity h_loc_16043 h_le_3236 hinj hneg h_loc_2879
  obtain ⟨G, hGX, h_loc_23661, h_arg_11766, h_arg_5543, h_monic_3, h_loc_4488, h_loc_20863, h_loc_21739, h_arg_4124, h_arg_2866, h_loc_23403, h_arg_2153, h_arg_4914, h_arg_11241, h_arg_3042, h_arg_7536⟩ :=
    hR E (h_loc_852 nat_matrix_to_real (by omega)) m j F' (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y Q q X τ' j₂ C c₀ ul ∅ hcard hm1 h_loc_17113 hmn
      hxy hj₂ h_le_4490 (h_mem_1465 (j + 1) hj) (by simp only [htx]) (by simp only [h_loc_18247]) hQ h_loc_6467 hqz h_loc_17091
      (fun z => h_loc_15316 _ z (h_mem_1465 _ (hle z).2)) (by simp only [h_loc_18247]; exact h_loc_15316 _ x (h_mem_1465 j (by omega)))
      (by simp only [htx]; exact h_loc_15316 _ y (h_mem_1465 (j + 1) hj)) blo_104 (by simp) adjoint_intertwiner_rigidity h_loc_16043 h_le_3236 h_inj_67 h_gt_3 h_loc_2879
  obtain ⟨b, b', ind_103, h_le_1680, h_gt_2, hPb, h_loc_11322, h_arg_6680, h_le_1202, hβ, hlt_103, h_le_1717, h_le_3447⟩ :=
    hL E (h_loc_852 extension_set_of_finset (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF' h_mem_380 hxy htx h_loc_18247
      hle hQ hS1 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation
  obtain ⟨h_ne_zero_710, h_cont_63⟩ :=
    hM E (h_loc_852 scaled_observable_family (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF' h_mem_380 hxy htx h_loc_18247
      hle hQ hS1 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation
  have hst :=
    hS E (h_loc_852 cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF' h_mem_380 hxy htx h_loc_18247
      hle hQ hS1 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation
  obtain ⟨measure_element, log_growth_bound_1, elimination_ideal, h_arg_5075, self_adjoint_lie_projection_reindex, h_arg_2416, h_loc_13500, h_loc_11384, h_arg_8800, h_arg_9177, h_arg_7734, h_arg_2629, h_arg_6069, h_arg_6482, h_arg_4478, h_arg_7417⟩ :=
    hP E (h_loc_852 coordinate_field_const (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF' h_mem_380 hxy htx h_loc_18247
      hle hQ hS1 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation
  obtain ⟨h_loc_12229, hny, h_loc_6260, h_arg_11068, h_arg_4835, h_arg_1320, h_arg_5821, h_arg_7885, h_le_2578, h_loc_18744, h_loc_2018, h_loc_16553⟩ :=
    hN E (h_loc_852 cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_loc_17113 hmn hr hF hF' h_mem_380 hxy htx h_loc_18247
      hle hQ hS1 hS2 integral_polynomial_data_1 h_loc_6467 hqz h_loc_5708 blo_104 hj₁ hj₂ hFi h_le_4490 exists_det_difference_representation
  have hx0 : (Function.update X x (E.w.galois_translate 1 (X x) fun o => ul c₀ * E.w.conjugate_integer_family 1 (X y) o)) = X := by
    rw [adjoint_intertwiner_rigidity, h_ne_zero_710, Function.update_eq_self]
  have h_loc_11978 : (1 : ℝ) ≤ E.Z ^ M := one_le_pow₀ map_zeta_ratio
  have h_le_6563 : E.Z ^ 5 ≤ E.Z ^ M := pow_le_pow_right₀ map_zeta_ratio (by omega)
  have h_loc_23581 : E.Z ^ 3 ≤ E.Z ^ M := pow_le_pow_right₀ map_zeta_ratio (by omega)
  have h_le_6299 : E.Z ^ 2 ≤ E.Z ^ M := pow_le_pow_right₀ map_zeta_ratio (by omega)
  have h_le_6929 : E.Z ≤ E.Z ^ M := by simpa using pow_le_pow_right₀ map_zeta_ratio (show 1 ≤ M by omega)
  have h_mem_1604 : E.Z ^ k₀ ≤ E.sc.T := (h_loc_852 k₀ (by omega)).2.1
  have h_ne_zero_1243 : E.Z ^ (10 * M) ≤ E.sc.T := (h_loc_852 (10 * M) (by omega)).2.1
  let Q' : GaloisAction.UltrascaleBallData_1 E.w (RationalUltrascale.depth E.sc m) E.g E.nat_matrix_to_real (pair_index_type x y) (∀ z : pair_index_type x y, mem_of_coordinate_extension E.w.D (q z.1))
      (mem_of_coordinate_extension E.w.D (q y)) (q x) (extended_pair_modulus q x y) C E.S :=
    { D := D
      E := G
      X_eq := hGX.trans hDX.symm
      matrix_eq_period_product := h_loc_23661.trans h_loc_1524.symm
      initial_scale_eq := h_arg_11766.trans h_arg_6012.symm
      measure_identity_1 := h_arg_2866.trans h_arg_4905.symm
      arithmetic_measure_identity := h_arg_4124.trans h_arg_5847.symm
      coefficient_eq_beta_1 := h_arg_11804
      coefficient_eq_beta := h_monic_3
      b := b
      b' := b'
      node := by rw [h_loc_13017, h_loc_4488]; exact ind_103
      wide := by rw [h_le_7121, h_le_828, h_loc_20863, h_loc_21739, ← h_loc_16043]; exact h_le_1680
      exists_uniform_weight_relation := by rw [h_le_7121, h_le_828, h_loc_20863, h_loc_21739]; exact h_gt_2
      xs := fun v => E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q
        (Function.update X x (E.w.galois_translate 1 (X x) fun o => ul v * E.w.conjugate_integer_family 1 (X y) o))
      square_corner_bounds := fun v => by rw [h_arg_4905]; exact h_arg_5742 (ul v) (h_loc_2879 v)
      us := fun v => E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q
        (Function.update X x (E.w.galois_translate 1 (X x) fun o => ul v * E.w.conjugate_integer_family 1 (X y) o))
      square_corner_bounds_1 := fun v => by rw [h_arg_4905]; exact h_arg_3042 (ul v) (h_loc_2879 v)
      residue_test_eq_base := fun v => by rw [h_arg_5847]; exact ((h_cont_63 (ul v)).1).trans ((h_cont_63 (ul c₀)).1).symm
      residue_test_eq_base_1 := fun v => by rw [h_arg_5847]; exact ((h_cont_63 (ul v)).2.1).trans ((h_cont_63 (ul c₀)).2.1).symm
      independent_sum_matrix_estimate := fun v => by rw [h_arg_5847]; exact ((h_cont_63 (ul v)).2.2).trans ((h_cont_63 (ul c₀)).2.2).symm
      u' := E.residue_family_element (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) q X
      field_condition_at := h_arg_7536
      v₁ := v₁
      measure_parameter := (E.Z ^ k₀)⁻¹
      parameter_nonneg_3 := by positivity
      bilinear_form_le := by
        show matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element _ q _)) (E.S.ControlledFiberMap G.integer_index_set.X) ≤ _
        rw [hGX, h_arg_4914, h_loc_19773]; exact hst
      measure_element := measure_element
      log_growth_bound_1 := log_growth_bound_1
      matrix_galois_condition := by rw [hDX]; exact elimination_ideal
      auxiliary_galois_condition := h_arg_5075
      valuation_matrix_bound_6 := by rw [h_loc_1524]; exact self_adjoint_lie_projection_reindex
      log_exp_bound := h_arg_2416
      compatible_pair := by rw [hDX]; exact h_loc_13500
      valuation_log_compatible := by rw [h_loc_1524]; exact h_loc_11384
      weighted_input_at_x := by rw [hDX, h_arg_5847]; show Mri_100.weighted_witt_matrix_condition _ _ (E.residue_family_element _ q _); rw [hx0]; exact h_arg_8800
      weighted_output_at_x := by rw [hDX]; exact h_arg_9177
      weighted_input_at_y := by rw [h_loc_1524, h_arg_5847]; show Mri_100.weighted_witt_matrix_condition _ _ (E.residue_family_element _ q _); rw [hx0]; exact h_arg_7734
      weighted_matrix_condition_1 := by rw [h_loc_1524]; exact h_arg_2629
      input_form_x_le := by rw [hDX, h_arg_5847, h_arg_7306]; show matrix_family_bilinear_form (E.residue_family_element _ q _) _ ≤ _; rw [hx0]; exact h_arg_6069
      input_form_y_le := by rw [h_loc_1524, h_arg_5847, h_arg_7906]; show matrix_family_bilinear_form (E.residue_family_element _ q _) _ ≤ _; rw [hx0]; exact h_arg_6482
      output_form_x_le := by rw [hDX, h_arg_4914]; exact h_arg_4478
      output_form_y_le := by rw [h_loc_1524, h_arg_2153]; exact h_arg_7417
      residue_sq_sub_sq_abs_le := by rw [h_arg_5847]; show |isi_100 (E.S.dist_le_of_rare_residue_error _) ^ 2 - isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element _ q _)) ^ 2| ≤ _; rw [hx0]; exact h_loc_12229
      AnalyticActionHypotheses := E.Z ^ M
      one_le_action_parameter := h_loc_11978
      exp_factor_le_scale_sq := ⟨by rw [h_le_828]; nlinarith, by rw [h_loc_21739]; nlinarith⟩
      scaled_endpoints_le := ⟨by
          rw [h_le_828]
          have h0 : 0 ≤ E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant := by unfold BlowupSequenceOpenCover.measure_scale_2; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b * (E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul hPb h_arg_6680 h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left h_le_6563 hβ, by
          rw [h_loc_21739]
          have h0 : 0 ≤ E.measure_scale_2 j₂ * Real.exp E.arithmetic_measure_constant := by unfold BlowupSequenceOpenCover.measure_scale_2; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.measure_scale_2 j₂ * Real.exp E.arithmetic_measure_constant) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul h_loc_11322 h_le_1202 h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left h_le_6563 hβ⟩
      pow_le := ⟨le_trans hPb (le_trans h_loc_23581 (by simpa using pow_le_pow_right₀ h_loc_11978 (show 1 ≤ 3 by norm_num))),
        le_trans h_loc_11322 (le_trans h_loc_23581 (by simpa using pow_le_pow_right₀ h_loc_11978 (show 1 ≤ 3 by norm_num)))⟩
      exists_uniform_weight_power_bound := ⟨by rw [h_arg_5847]; show isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element _ q _)) ^ 2 ≤ _; rw [hx0]; exact hny,
        by rw [h_arg_5847]; show isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element _ q _)) ^ 2 ≤ _; rw [hx0]; exact h_loc_6260, h_arg_11068⟩
      inv_eta_le := le_trans h_le_1717 h_le_6929
      error_le_inv_two_pow := h_le_3447
      logarithmic_expression_le := ⟨by
          rw [h_arg_2173]; show galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F (t x).1)) + _ ≤ _; rw [htx]; exact h_arg_5821,
        by rw [h_arg_7906]; exact h_loc_18744, by rw [h_arg_7306]; exact h_le_2578, by
          rw [h_arg_11241]; show galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F' (t x).2)) + _ ≤ _; rw [htx]; exact h_arg_7885,
        by rw [h_arg_4914]; exact h_loc_16553,
        by rw [h_arg_2153]; exact h_loc_2018⟩
      action_le_tenth_root := by
        show E.Z ^ M ≤ E.sc.T ^ ((1 : ℝ) / 10)
        calc E.Z ^ M = ((E.Z ^ M) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
              (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
          _ ≤ E.sc.T ^ ((1 : ℝ) / 10) := by
              rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
              exact Real.rpow_le_rpow (by positivity) (by rw [← pow_mul, mul_comm]; exact h_ne_zero_1243) (by positivity)
      residue_model_values_eq := ⟨by rw [hDX]; exact h_arg_4835, by rw [h_loc_1524]; exact h_arg_1320⟩ }
  have hcmp : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q (Function.update X x (E.w.galois_translate 1 (X x) fun o => ul c₀ * E.w.conjugate_integer_family 1 (X y) o)))) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q (Function.update X x (E.w.galois_translate 1 (X x) fun o => ul c₀ * E.w.conjugate_integer_family 1 (X y) o)))) ≤
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q (Function.update X x (E.w.galois_translate 1 (X x) fun o => ul c₀ * E.w.conjugate_integer_family 1 (X y) o)))) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) q X)) +
        K * (E.Z ^ M) ^ K * ((E.Z ^ k₀)⁻¹ + E.sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
    rw [← h_arg_5847]
    exact hK E.w (RationalUltrascale.depth E.sc m) E.g E.nat_matrix_to_real (pair_index_type x y) _ _ (q x) (extended_pair_modulus q x y) C E.cp E.p E.S Q'
  rw [hx0] at hcmp
  have hlo_101 := eighth_root_decay (K := K) (T := E.sc.T) (k := k) (M := M) (Nat.le_ceil K) hK1 hZ2 rfl h_mem_1604
  have mem_base_of_mem_dvr_localizations : (fun z => E.exists_multiple_of_eigenvalue_mem (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [h_loc_18247]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, htx]
      · simp [Function.update_apply, hzy, hzx]
  have height_pair_one : (fun z => E.exists_multiple_of_eigenvalue_mem (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y := by
    funext z
    unfold transform_galois_weights
    by_cases hzy : z = y
    · subst hzy; simp [Function.update_apply, Ne.symm hxy, htx]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, h_loc_18247]
      · simp [Function.update_apply, hzy, hzx]
  unfold BlowupSequenceOpenCover.polynomial_family_statistic
  rw [mem_base_of_mem_dvr_localizations, height_pair_one]
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
