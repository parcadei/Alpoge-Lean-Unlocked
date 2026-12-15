module

public import P.SmoothHomogeneousPresentation_M15920
public import P.BoundedParameterEstimate_M02706
public import P.ExistsCoordinateFamilyCardBound_M23028
public import P.UniformizationOfEncodingBounds_M69489
public import P.WeightBoundOfPointwiseLe_M11702
public import P.BilinearFormLowerBound_M42036
public import P.ResidueAlgebraMapMul_M37888
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem specialization_dist_estimate (E : BlowupSequenceOpenCover L) (x y : E.w.W.M.F) : matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error x) (E.S.dist_le_of_rare_residue_error y) := by
  have h1 := EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S x
  have h2 := EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S y
  have h3 := EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S x y
  have h4 : 0 ≤ dist (E.S.dist_le_of_rare_residue_error x) (E.S.dist_le_of_rare_residue_error y) := dist_nonneg
  have h5 : dist (E.S.dist_le_of_rare_residue_error x) (E.S.dist_le_of_rare_residue_error y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h4 h3 2
  show (isi_100 x ^ 2 + isi_100 y ^ 2 - dist x y ^ 2) / 2 ≤
    (isi_100 (E.S.dist_le_of_rare_residue_error x) ^ 2 + isi_100 (E.S.dist_le_of_rare_residue_error y) ^ 2 - dist (E.S.dist_le_of_rare_residue_error x) (E.S.dist_le_of_rare_residue_error y) ^ 2) / 2
  rw [h1, h2]
  linarith

theorem dist_le_of_sq_le_sq {X : Type*} [MetricSpace X] {x y : X} {b : ℝ} (hb : 0 ≤ b) (h : dist x y ^ 2 ≤ b ^ 2) :
    dist x y ≤ b :=
  (pow_le_pow_iff_left₀ dist_nonneg hb (by norm_num)).1 h

theorem combined_error_le_inv_pow {Z u eT : ℝ} (κ k : ℕ) (int_109 : 100 ≤ Z) (hu : u = (Z ^ (k + κ + 3))⁻¹) (he : eT ≤ (Z ^ (k + 2))⁻¹) :
    eT + Z * (2 * u) + Z ^ (κ + 1) * (2 * u) + (Z ^ (κ + 1) + 2 * u) * (2 * u) ≤ (Z ^ k)⁻¹ := by
  have h_diff : 0 < Z := by linarith
  have map_zeta_ratio : 1 ≤ Z := by linarith
  set w := (Z ^ (k + 2))⁻¹ with hw
  have hsplit : Z ^ (k + κ + 3) = Z ^ (κ + 1) * Z ^ (k + 2) := by rw [← pow_add]; congr 1; omega
  have hP1 : 1 ≤ Z ^ (κ + 1) := one_le_pow₀ map_zeta_ratio
  have hP0 : 0 < Z ^ (κ + 1) := by positivity
  have hw0 : 0 ≤ w := by positivity
  have h_loc_14659 : Z ^ (κ + 1) * u = w := by
    rw [hu, hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul]
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huw : u ≤ w := by
    have : u = (Z ^ (κ + 1))⁻¹ * w := by rw [← h_loc_14659, ← mul_assoc, inv_mul_cancel₀ hP0.ne', one_mul]
    rw [this]
    exact mul_le_of_le_one_left hw0 (inv_le_one_of_one_le₀ hP1)
  have h_loc_8499 : Z * u ≤ w := by
    rw [← h_loc_14659]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ map_zeta_ratio (by omega)) hu0
  have hw1 : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ map_zeta_ratio)
  have h_ne_zero_489 : u * u ≤ w := by
    calc u * u ≤ w * 1 := mul_le_mul huw (huw.trans hw1) hu0 hw0
      _ = w := mul_one w
  have h_le_3285 : (Z ^ k)⁻¹ = Z ^ 2 * w := by
    rw [hw, pow_add, mul_inv, ← mul_assoc, mul_comm (Z ^ 2), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hZ2 : (11 : ℝ) ≤ Z ^ 2 := by nlinarith
  rw [h_le_3285]
  nlinarith [mul_le_mul_of_nonneg_right hZ2 hw0]

theorem option_polynomial_family_estimate (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) (t : Option ι → ℕ × ℕ)
      (q : Option ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)),
      (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ → SmoothHomogeneousPresentation E m r₁ r₂ F F' → MarkedSubalgebraFamily E m r₁ r₂ t q → E.coordinate_extension_condition X →
      E.polynomial_family_statistic F F' (fun z => t (some z)) (fun z => q (some z)) (fun z => X (some z)) ≤
        E.polynomial_family_statistic F F' t q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := NumberFieldCounting.exists_coordinate_family_card_bound (L := L) κ (2 * (k + κ + 3))
  obtain ⟨c₂, h₂⟩ := BlowupSequenceOpenCover.exists_uniform_index_card_bound (L := L) κ
  obtain ⟨c₃, h₃⟩ := BlowupSequenceOpenCover.exists_uniform_different_bound_1 (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + 4, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X hcard hS hP hX
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (by omega)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (by omega)
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono (by omega)
  obtain ⟨hcR, hZT, -⟩ := hE
  obtain ⟨hm1, h_loc_17113, hmn, -, hF, hF', -⟩ := hS
  obtain ⟨ht, -, hadm⟩ := hP
  have hU : ∀ z, siegel_uniformization_1 (X z) := NumberFieldMeasure_21.siegel_uniformization_apply hX
  have h_loc_880 : ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ j => hF.2.2 _ (ht z).1 τ j), hadm z⟩
  have h_loc_11428 : ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) (q z) := fun z =>
    ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ j => hF'.2.2 _ (ht z).2 τ j), hadm z⟩
  have inertia_action_of_finite_order : ∀ {a : galois_weight_type L} {qq : ℕ}, E.EncodingSizeBounds m a qq → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := by
    intro a qq h
    obtain ⟨h1, h2, -, h4, -⟩ := h
    exact ⟨h1, h2, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h4⟩
  have preserved_under_nonneg_shift : ∀ {a : galois_weight_type L} (z : Option ι), E.EncodingSizeBounds m a (q z) → mem_polar_cone_1 (E.ℛ.pow_100 a (q z) (X z)) := by
    intro a z h
    have ht' := inertia_action_of_finite_order h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.preserved_under_nonneg_shift (X z) ht' h5 (hU z)
  have fix : ∀ {a : galois_weight_type L} (z : Option ι), E.EncodingSizeBounds m a (q z) → bou_100 (X z) (E.ℛ.pow_100 a (q z) (X z)) := by
    intro a z h
    have ht' := inertia_action_of_finite_order h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.fix (X z) ht' h5 (hU z)
  have hsA : E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X =
      E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F (t none).1)) (q none) (X none) ⊞₂
        E.residue_family_element (fun i => E.exists_multiple_of_eigenvalue_mem (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) :=
    NumberFieldMeasure_21.bounded_parameter_estimate hX (fun z => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F (t z).1)) (q z) (X z)) (fun z => preserved_under_nonneg_shift z (h_loc_880 z))
      (fun z => fix z (h_loc_880 z))
  have hsB : E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X =
      E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F' (t none).2)) (q none) (X none) ⊞₂
        E.residue_family_element (fun i => E.exists_multiple_of_eigenvalue_mem (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) :=
    NumberFieldMeasure_21.bounded_parameter_estimate hX (fun z => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) (q z) (X z)) (fun z => preserved_under_nonneg_shift z (h_loc_11428 z))
      (fun z => fix z (h_loc_11428 z))
  have def_101 := NumberFieldMeasure_21.polar_family_comparison hX (fun z => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F (t z).1)) (q z) (X z)) (fun z => preserved_under_nonneg_shift z (h_loc_880 z)) (fun z => preserved_under_nonneg_shift z (h_loc_880 z))
    (fun z => fix z (h_loc_880 z)) (fun z => fix z (h_loc_880 z))
  have ist_100 := NumberFieldMeasure_21.polar_family_comparison hX (fun z => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) (q z) (X z)) (fun z => preserved_under_nonneg_shift z (h_loc_880 z)) (fun z => preserved_under_nonneg_shift z (h_loc_11428 z))
    (fun z => fix z (h_loc_880 z)) (fun z => fix z (h_loc_11428 z))
  have matrix_criterion_of_valuation_reduction := NumberFieldMeasure_21.polar_family_comparison hX (fun z => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F (t z).1)) (q z) (X z)) (fun z => preserved_under_nonneg_shift z (h_loc_11428 z)) (fun z => preserved_under_nonneg_shift z (h_loc_880 z))
    (fun z => fix z (h_loc_11428 z)) (fun z => fix z (h_loc_880 z))
  have parameter_product_le_1 := NumberFieldMeasure_21.polar_family_comparison hX (fun z => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) (q z) (X z)) (fun z => preserved_under_nonneg_shift z (h_loc_11428 z)) (fun z => preserved_under_nonneg_shift z (h_loc_11428 z))
    (fun z => fix z (h_loc_11428 z)) (fun z => fix z (h_loc_11428 z))
  have h_loc_24499 := h₁ E h_loc_9427 m (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X hcard h_loc_880 hX
  have h_loc_13642 := h₁ E h_loc_9427 m (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X hcard h_loc_11428 hX
  have n746359 := h₃ E h_loc_13482 m (q none) (E.exists_multiple_of_eigenvalue_mem (F (t none).1)) (X none) (h_loc_880 none) (hU none)
  have h_loc_13967 := h₂ E h_loc_11752 m (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X hcard h_loc_880 hU
  have h_loc_7775 := h₂ E h_loc_11752 m (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X hcard h_loc_11428 hU
  have hab := EquivariantArithmeticFamily.galois_pair_comparison E.ℛ (by omega : 1 ≤ E.nat_matrix_to_real) (inertia_action_of_finite_order (h_loc_880 none)) (inertia_action_of_finite_order (h_loc_11428 none)) (hadm none)
    (hadm none) (hU none) (hU none)
  rw [hsA] at h_loc_13967
  rw [hsB] at h_loc_7775
  unfold BlowupSequenceOpenCover.polynomial_family_statistic
  beta_reduce
  rw [hsA, hsB]
  set a := E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F (t none).1)) (q none) (X none) with ha
  set b := E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F' (t none).2)) (q none) (X none) with hb
  set Y := E.residue_family_element (fun i => E.exists_multiple_of_eigenvalue_mem (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) with hY
  set V := E.residue_family_element (fun i => E.exists_multiple_of_eigenvalue_mem (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) with hV
  have h_loc_21510 : matrix_family_bilinear_form a Y = 0 := def_101
  have h_loc_20121 : matrix_family_bilinear_form a V = 0 := ist_100
  have h_loc_18045 : matrix_family_bilinear_form b Y = 0 := matrix_criterion_of_valuation_reduction
  have h_loc_10 : matrix_family_bilinear_form b V = 0 := parameter_product_le_1
  set u := (E.Z ^ (k + κ + 3))⁻¹ with hu
  have int_109 : 100 ≤ E.Z := E.number_field_measure_eq
  have hu0 : 0 ≤ u := by positivity
  have hu2 : (E.Z ^ (2 * (k + κ + 3)))⁻¹ = u ^ 2 := by rw [hu, pow_mul', inv_pow]
  have h_loc_4555 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error a) (E.S.dist_le_of_rare_residue_error Y) ≤ u ^ 2 := hu2 ▸ h_loc_24499
  have h_le_4959 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error b) (E.S.dist_le_of_rare_residue_error V) ≤ u ^ 2 := hu2 ▸ h_loc_13642
  have dA : dist (E.S.dist_le_of_rare_residue_error (a ⊞₂ Y)) (E.S.dist_le_of_rare_residue_error a ⊞₂ E.S.dist_le_of_rare_residue_error Y) ≤ 2 * u := by
    apply dist_le_of_sq_le_sq (by positivity)
    have := EquivariantResidueModel.NumberFieldGalois_8.bilinear_form_error_bound E.S a Y
    rw [h_loc_21510] at this
    nlinarith
  have h_le_1636 : dist (E.S.dist_le_of_rare_residue_error (b ⊞₂ V)) (E.S.dist_le_of_rare_residue_error b ⊞₂ E.S.dist_le_of_rare_residue_error V) ≤ 2 * u := by
    apply dist_le_of_sq_le_sq (by positivity)
    have := EquivariantResidueModel.NumberFieldGalois_8.bilinear_form_error_bound E.S b V
    rw [h_loc_10] at this
    nlinarith
  have hab' : -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form a b := hab
  have h_loc_550 : isi_100 a ^ 2 ≤ E.Z ^ 2 := n746359
  have h_le_8829 : isi_100 (E.S.dist_le_of_rare_residue_error a) ≤ E.Z := by
    rw [EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S a]
    exact (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 h_loc_550
  have h_le_8092 : isi_100 (E.S.dist_le_of_rare_residue_error (a ⊞₂ Y)) ≤ E.Z ^ (κ + 1) := by rw [EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]; exact h_loc_13967
  have h_le_7594 : isi_100 (E.S.dist_le_of_rare_residue_error (b ⊞₂ V)) ≤ E.Z ^ (κ + 1) := by rw [EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]; exact h_loc_7775
  set valuation_algebra_map := E.S.dist_le_of_rare_residue_error a with h_le_1793
  set norm_leading_coeff_mul_le := E.S.dist_le_of_rare_residue_error b with computability_principle_3
  set card_root_scale := E.S.dist_le_of_rare_residue_error Y with h_loc_12364
  set h_loc_23216 := E.S.dist_le_of_rare_residue_error V with h_loc_11005
  set differential_height_family_condition := E.S.dist_le_of_rare_residue_error (a ⊞₂ Y) with hRA
  set matrix_differential_condition_3 := E.S.dist_le_of_rare_residue_error (b ⊞₂ V) with h_loc_13832
  have h_le_994 : isi_100 (valuation_algebra_map ⊞₂ card_root_scale) ≤ E.Z ^ (κ + 1) + 2 * u := by
    have h1 : dist (valuation_algebra_map ⊞₂ card_root_scale) 0 ≤ dist (valuation_algebra_map ⊞₂ card_root_scale) differential_height_family_condition + dist differential_height_family_condition 0 := dist_triangle _ _ _
    have h2 : dist (valuation_algebra_map ⊞₂ card_root_scale) differential_height_family_condition ≤ 2 * u := by rw [dist_comm]; exact dA
    have h3 : dist differential_height_family_condition 0 ≤ E.Z ^ (κ + 1) := h_le_8092
    show dist (valuation_algebra_map ⊞₂ card_root_scale) 0 ≤ _
    linarith
  have ist_101 : matrix_family_bilinear_form valuation_algebra_map (norm_leading_coeff_mul_le ⊞₂ h_loc_23216) + matrix_family_bilinear_form card_root_scale (norm_leading_coeff_mul_le ⊞₂ h_loc_23216) ≤ matrix_family_bilinear_form (valuation_algebra_map ⊞₂ card_root_scale) (norm_leading_coeff_mul_le ⊞₂ h_loc_23216) := by
    have := MetricCone.pairing_box_add_of_opposite (norm_leading_coeff_mul_le ⊞₂ h_loc_23216) valuation_algebra_map card_root_scale
    rwa [MetricCone.matrix_family_pairing_comm (norm_leading_coeff_mul_le ⊞₂ h_loc_23216) valuation_algebra_map, MetricCone.matrix_family_pairing_comm (norm_leading_coeff_mul_le ⊞₂ h_loc_23216) card_root_scale, MetricCone.matrix_family_pairing_comm (norm_leading_coeff_mul_le ⊞₂ h_loc_23216)] at this
  have ite_101 := MetricCone.pairing_box_add_of_opposite card_root_scale norm_leading_coeff_mul_le h_loc_23216
  have ite_102 : 0 ≤ matrix_family_bilinear_form card_root_scale norm_leading_coeff_mul_le := by
    have := specialization_dist_estimate E Y b
    rwa [MetricCone.matrix_family_pairing_comm Y b, h_loc_18045] at this
  have fou_104 := MetricCone.pairing_sub_le_dist_mul_norm valuation_algebra_map matrix_differential_condition_3 (norm_leading_coeff_mul_le ⊞₂ h_loc_23216)
  have iterate_five_apply : matrix_family_bilinear_form a b ≤ matrix_family_bilinear_form valuation_algebra_map matrix_differential_condition_3 := by
    have h1 := specialization_dist_estimate E a (b ⊞₂ V)
    have h2 := MetricCone.pairing_box_add_of_opposite a b V
    rw [h_loc_20121] at h2
    linarith
  have iterate_six_apply := MetricCone.pairing_sub_le_dist_mul_norm matrix_differential_condition_3 (valuation_algebra_map ⊞₂ card_root_scale) differential_height_family_condition
  rw [MetricCone.matrix_family_pairing_comm matrix_differential_condition_3 (valuation_algebra_map ⊞₂ card_root_scale), MetricCone.matrix_family_pairing_comm matrix_differential_condition_3 differential_height_family_condition] at iterate_six_apply
  have mul_le_two_pow := MetricCone.pairing_sub_le_dist_mul_norm (valuation_algebra_map ⊞₂ card_root_scale) (norm_leading_coeff_mul_le ⊞₂ h_loc_23216) matrix_differential_condition_3
  have e1 : isi_100 valuation_algebra_map * dist matrix_differential_condition_3 (norm_leading_coeff_mul_le ⊞₂ h_loc_23216) ≤ E.Z * (2 * u) :=
    mul_le_mul h_le_8829 h_le_1636 dist_nonneg (by linarith)
  have e2 : isi_100 matrix_differential_condition_3 * dist (valuation_algebra_map ⊞₂ card_root_scale) differential_height_family_condition ≤ E.Z ^ (κ + 1) * (2 * u) :=
    mul_le_mul h_le_7594 (by rw [dist_comm]; exact dA) dist_nonneg (by positivity)
  have spe_100 : isi_100 (valuation_algebra_map ⊞₂ card_root_scale) * dist (norm_leading_coeff_mul_le ⊞₂ h_loc_23216) matrix_differential_condition_3 ≤ (E.Z ^ (κ + 1) + 2 * u) * (2 * u) :=
    mul_le_mul h_le_994 (by rw [dist_comm]; exact h_le_1636) dist_nonneg (by positivity)
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.log_terms_le_fractional_powers
    have pol_110 : 1 ≤ E.sc.T := by linarith [E.sc.hundred_le_thirtieth_power]
    have adj_101 : 0 < E.sc.T := by linarith
    have h_le_5802 : E.Z ≤ E.sc.T :=
      (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + c₃ + k + 4 ≠ 0)).trans hZT
    have ten_101 : E.sc.T ^ (k + 2) * E.sc.T ^ 2 ≤ E.sc.T ^ E.nat_matrix_to_real := by
      rw [← pow_add]; exact pow_le_pow_right₀ pol_110 (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ (E.sc.T ^ (k + 2) * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ten_101) (by positivity)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) h_le_5802 _)
  have hB := combined_error_le_inv_pow κ k int_109 hu h_loc_6344
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10

end
