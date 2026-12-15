module

public import P.ResidueDerivationData_M44821
public import P.SupportedOnVariablesStep_M66723
public import P.BilinearFormLeOfStepBound_M35548
public import P.FiltrationLevelOfWeightBound_M52372
public import P.PairingActionInvariant_M21962
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M75220
public import P.ResidueMapPreservesInvariants_M93060
public import P.MapToResidueFieldSmul_M56492
public import P.ExistsMaximalIdealOfValuation_M27479

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace ResidueDerivationData

theorem ske_100 (U : ResidueDerivationData h p ℓ A ρ o) {γ : ℝ} (hγ : 2 * ρ * (U.e + 2 * U.θ) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ WeightReflectionOrbit h.toExt ℓ o → ∀ z : h.W.M.F, projective_point_field_condition h.toExt ρ z →
      quadruple_pair_condition h.toExt {y} {z} → ∀ o' : ℝ, 0 ≤ o' → BoundedProductRing h.toExt ρ o' z →
        matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error y) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error z) ≤ γ + ρ * o' := by
  intro y u h_loc_99 z hz hap o' ho' h_loc_21209
  simp only [WeightReflectionOrbit, Set.mem_setOf_eq] at h_loc_99
  obtain ⟨-, -, i, g, h_loc_14963, -⟩ := h_loc_99
  obtain ⟨z', h_arg_5656, h_arg_13252⟩ := h_loc_21209
  have hρ : 0 ≤ ρ := dist_nonneg.trans hz.2
  obtain ⟨k, I, J, h_loc_16021, -, hA, hB⟩ := finsupp_dual_coordinate_relation h.toExt hap g⁻¹ U.I₀
  obtain ⟨h_loc_646, -⟩ := hA y rfl
  have h_loc_22265 : supported_on_variables J (k • z) := hB z rfl
  have hnr : ∀ w : h.W.M.F, isi_100 (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error w) = isi_100 w := fun w => (U.s.differential_height_of_lattice_pairs.res.residue_map_preserves_invariants w).2
  have hip : ∀ a b : h.W.M.F,
      matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • a)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • b)) = matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error a) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error b) := by
    intro a b
    have hn : ∀ w : h.W.M.F, isi_100 (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • w)) = isi_100 (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error w) := fun w => by
      rw [hnr, hnr, ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisExtensions.invariant_smul]
    unfold matrix_family_bilinear_form
    rw [hn, hn, U.s.differential_height_of_lattice_pairs.compatible_valuation_smul, U.s.differential_height_of_lattice_pairs.compatible_valuation_smul, _root_.dist_smul]
  have h_le_7370 : dist (k • y) (U.galois_coordinate_eq i).1 ≤ U.θ := by
    rw [h_loc_646]
    have h1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have h2 := (U.mab_100 i).1
    calc dist (g⁻¹ • y) (U.galois_coordinate_eq i).1 ≤ dist (g⁻¹ • y) (ℓ i).1 + dist (ℓ i).1 (U.galois_coordinate_eq i).1 :=
          dist_triangle _ _ _
      _ ≤ U.θ := by rw [h1, dist_comm (ℓ i).1]; linarith
  have hnz : isi_100 (k • z) ≤ ρ := by rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisExtensions.invariant_smul]; exact hz.2
  have reduce_to_relatively_closed_field : matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • y)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • z)) ≤
      matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (U.galois_coordinate_eq i).1) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • z)) + ρ * U.θ := by
    have h1 := pairing_sub_profile_bound (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • z)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • y)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (U.galois_coordinate_eq i).1)
    rw [matrix_family_pairing_comm (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • z)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • y)),
      matrix_family_pairing_comm (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • z)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (U.galois_coordinate_eq i).1), hnr] at h1
    have hd := U.s.differential_height_of_lattice_pairs.res.dist_residue_map_le_1 (k • y) (U.galois_coordinate_eq i).1
    have h3 : isi_100 (k • z) * dist (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • y)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (U.galois_coordinate_eq i).1) ≤ ρ * U.θ :=
      mul_le_mul hnz (hd.trans h_le_7370) dist_nonneg hρ
    linarith [le_abs_self (matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • y)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • z)) -
      matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (U.galois_coordinate_eq i).1) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • z)))]
  have hR' : filtration_level_condition (k • z') ((ρ.toNNReal : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ hρ]
    exact com_125.Field.ArithmeticMeasure_6.filtration_level_action h.toExt k h_arg_5656
  have has_deriv_at_linear_mul_difference : dist (k • z) ((k • z).prime_weight_bound_of_uniform_estimate ρ.toNNReal) ≤ o' :=
    calc dist (k • z) ((k • z).prime_weight_bound_of_uniform_estimate ρ.toNNReal) ≤ dist (k • z) (k • z') := dist_approximation_le_1 _ _ _ hR'
      _ = dist z z' := _root_.dist_smul k z z'
      _ ≤ o' := h_arg_13252
  have weighted_and_affine_bounds : matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (U.galois_coordinate_eq i).1) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • z)) ≤
      matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (U.galois_coordinate_eq i).1) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error ((k • z).prime_weight_bound_of_uniform_estimate ρ.toNNReal)) + ρ * o' := by
    have h1 := pairing_sub_le_dist_mul_norm (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (U.galois_coordinate_eq i).1) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • z))
      (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error ((k • z).prime_weight_bound_of_uniform_estimate ρ.toNNReal))
    rw [hnr] at h1
    have hd := U.s.differential_height_of_lattice_pairs.res.dist_residue_map_le_1 (k • z) ((k • z).prime_weight_bound_of_uniform_estimate ρ.toNNReal)
    have h3 : isi_100 (U.galois_coordinate_eq i).1 * dist (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • z)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error ((k • z).prime_weight_bound_of_uniform_estimate ρ.toNNReal)) ≤
        ρ * o' := mul_le_mul (U.norm_le i).1 (hd.trans has_deriv_at_linear_mul_difference) dist_nonneg hρ
    linarith
  have h_loc_21451 : (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (U.galois_coordinate_eq i).1).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [(U.s.differential_height_of_lattice_pairs.res.residue_map_preserves_invariants _).1]
    exact GaloisMeasure_8.galois_coordinate_projection_eq_zero U i
  have h_loc_14039 : supported_on_variables J ((k • z).prime_weight_bound_of_uniform_estimate ρ.toNNReal) := supported_on_variables_weight_bound h_loc_22265 _
  have absolute_value_bound_of_fg : matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (U.galois_coordinate_eq i).1) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error ((k • z).prime_weight_bound_of_uniform_estimate ρ.toNNReal)) ≤
      2 * ρ * U.e := by
    refine GaloisMeasure_8.bilinear_form_le_of_step_bound hρ ?_ h_loc_21451 fun a => ?_
    · show filtration_level_condition (U.s.differential_height_of_lattice_pairs.res.map_105 ((k • z).prime_weight_bound_of_uniform_estimate ρ.toNNReal)) ρ
      rw [U.s.differential_height_of_lattice_pairs.res.map_prime_weight_bound]
      have h1 := filtration_level_of_weight_bound ρ.toNNReal (U.s.differential_height_of_lattice_pairs.res.map_105 (k • z))
      rwa [Real.coe_toNNReal _ hρ] at h1
    · show matrix_family_bilinear_form _ (Mri_100.algebraic_independent_of_adjoin_eq_top ((U.s.differential_height_of_lattice_pairs.res.map_105 ((k • z).prime_weight_bound_of_uniform_estimate ρ.toNNReal)).step a)).exists_maximal_ideal_of_valuation ≤ _
      rw [U.s.differential_height_of_lattice_pairs.res.map_to_residue_field_step]
      have h1 := GaloisMeasure_8.residual_independence_of_reduction U i h_loc_16021.symm h_loc_14039 a
      rwa [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.pairing_translate_left, h_loc_21451, neg_zero, zero_mul, add_zero] at h1
  have hθ : 0 ≤ ρ * U.θ := mul_nonneg hρ U.theta_pos_3.le
  calc matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error y) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error z) = matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • y)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (k • z)) :=
        (hip y z).symm
    _ ≤ 2 * ρ * U.e + ρ * U.θ + ρ * o' := by linarith
    _ ≤ γ + ρ * o' := by nlinarith

end ResidueDerivationData

end ExtendedRiemannHypothesis_1.Sub_100
