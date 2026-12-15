module
public import P.EvaluationConditionSmul_M42866
public import P.MulInvPowLeOfLogLe_M03310
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.WeightedSumOnCountFibre_M75290
public import P.UniformizedPolarFamilyBound_M00967
public import P.BilinearFormLowerBound_M42036
public import P.ResidueAlgebraMapMul_M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisDistribution_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem affine_relation_error_le (E : BlowupSequenceOpenCover L) (K : ℕ) (hE : E.AffineRelationSystem (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hcR : K + 2 ≤ E.nat_matrix_to_real := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ map_zeta_ratio (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.nat_matrix_to_real = E.sc.T ^ (E.nat_matrix_to_real - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.nat_matrix_to_real - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos map_zeta_ratio) _) (pow_le_pow_left₀ (by linarith) hZT K)

theorem coordinate_extension_some (E : BlowupSequenceOpenCover L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : Option ν → characteristic_locus → mem_of_coordinate_extension E.w.D Q) (h : E.coordinate_extension_condition W) : E.coordinate_extension_condition (fun j : ν => W (some j)) := by
  let f : (Option ν → mem_of_coordinate_extension E.w.D Q) →+ (ν → mem_of_coordinate_extension E.w.D Q) :=
    { toFun := fun x j => x (some j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun i => i.elim 0 y, rfl⟩
  exact Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.comp h (f := fun x j => x (some j)) (Ari_102.PrimeLocalAnalysis.prime_condition_of_surjective f hf)

theorem uniformization_family (E : BlowupSequenceOpenCover L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : ν → characteristic_locus → mem_of_coordinate_extension E.w.D Q) (h : E.coordinate_extension_condition W) (i : ν) : siegel_uniformization_1 (W i) :=
  Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.comp h (f := fun x => x i)
    (Ari_102.PrimeLocalAnalysis.prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : ν => mem_of_coordinate_extension E.w.D Q) i) (Function.surjective_eval i))

theorem mab_100 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → characteristic_locus → mem_of_coordinate_extension E.w.D E.top, E.coordinate_extension_condition W →
    (∀ j, thi_100 (fun ω => E.exists_residue_specialization (2 * F.r) (E.add_residue_representatives F.X (F.sequence_index_bound j)) ω ≠ E.exists_residue_specialization (2 * F.r) (W (some j)) ω) ≤
      E.sc.τ / 8) →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds w))
        (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.auxiliary_polynomial_weighted_sum_bound hH κ (k + 2)
  obtain ⟨c2, h2⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.card_residue_family_bound (L := L) κ (k + 2)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_differential_point_bound_1 (L := L)
  obtain ⟨integer_ring_criterion_of_saturation, h4⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.galois_weight_bounds hH (k + κ + 2)
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + k + κ + 4, ?_⟩
  intro E hE F hM W hW hres w hw
  haveI : NeZero F.q := F.hq
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : E.Z ≠ 0 := by positivity
  have h_ne_zero_1079 : 1 ≤ E.nat_matrix_to_real := by have := hE.1; omega
  obtain ⟨h_loc_15316, h_le_8100, -, -⟩ := h3 E (hE.mono (by omega)) F
  have hct : E.EncodingSizeBounds F.m F.c E.top := h_loc_15316 F.c (by simp) E.top (by simp)
  have h_loc_4901 : ∀ j, w j ≤ 1 := fun j => hw j
  have h_loc_17841 : ∀ j, E.EncodingSizeBounds F.m (w j • F.c) E.top := fun j =>
    ⟨hct.1, hct.2.1, hct.2.2.1, ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.evaluation_condition_smul hct.2.2.2.1 (h_loc_4901 j), hct.2.2.2.2⟩
  have h_loc_12022 : E.EncodingSizeBounds F.m 0 E.top := by
    have h0 : (0 : galois_weight_type L) = (0 : ℝ≥0) • F.c := (zero_smul _ _).symm
    rw [h0]
    exact ⟨hct.1, hct.2.1, hct.2.2.1, ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.evaluation_condition_smul hct.2.2.2.1 zero_le_one, hct.2.2.2.2⟩
  have h_loc_3113 : ∀ {a : galois_weight_type L} {q : ℕ}, E.EncodingSizeBounds F.m a q → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h.2.2.2.1⟩
  set a : Option (Fin F.M) → galois_weight_type L := fun i => i.elim 0 fun j => w j • F.c with ha
  have h_loc_8853 : ∀ i, E.EncodingSizeBounds F.m (a i) E.top := by
    intro i
    cases i with
    | none => exact h_loc_12022
    | some j => exact h_loc_17841 j
  have h_integrable_60 : ∀ i, siegel_uniformization_1 (W i) := uniformization_family E W hW
  have hsplit : E.residue_family_element a (fun _ => E.top) W =
      E.residue_family_element (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j)) := by
    have hb := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_estimate (w := E.w) (X := W) hW (fun i => E.ℛ.pow_100 (a i) E.top (W i))
      (fun i => E.ℛ.preserved_under_nonneg_shift (W i) (h_loc_3113 (h_loc_8853 i)) (h_loc_8853 i).2.2.2.2 (h_integrable_60 i))
      (fun i => E.ℛ.fix (W i) (h_loc_3113 (h_loc_8853 i)) (h_loc_8853 i).2.2.2.2 (h_integrable_60 i))
    have hz : E.ℛ.pow_100 (a none) E.top (W none) = 0 := E.ℛ.zero E.top (W none)
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun i => E.ℛ.pow_100 (a i) E.top (W i)) = _
    rw [hb, hz, MetricCone.zero_box_add_1]
    rfl
  have hR := h2 E (hE.mono (by omega)) F.m (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j))
    (by simpa using hM) (fun j => h_loc_17841 j) (coordinate_extension_some E W hW)
  have hG := h1 E (hE.mono (by omega)) F hM w hw
  set δ : ℝ := (E.Z ^ (k + κ + 2))⁻¹ with hδ
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ δ := affine_relation_error_le E (k + κ + 2) (hE.mono (by omega))
  have h_mem_1440 := (h4 E (hE.mono (by omega)) F).1
  have h_loc_5629 : ∀ j, dist (w j • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) (E.commute_or_bounded_common_multiple (w j • F.c) E.top (W (some j))) ≤ δ + δ := by
    intro j
    have exists_normalized_moment_derivative : dist (E.commute_or_bounded_common_multiple F.c F.q (E.add_residue_representatives F.X (F.sequence_index_bound j))) (E.commute_or_bounded_common_multiple F.c E.top (W (some j))) ≤ δ :=
      h_mem_1440 F.q E.top (E.add_residue_representatives F.X (F.sequence_index_bound j)) (W (some j)) (h_le_8100 F.q (by simp)) (h_le_8100 E.top (by simp))
        ((ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.arithmetic_indices_spec F).2.2.1 j) (h_integrable_60 (some j)) (hres j)
    have has_deriv_at_linear_mul_difference : dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 (w j • F.c) E.top (W (some j))))
        (E.S.dist_le_of_rare_residue_error (w j • E.ℛ.pow_100 F.c E.top (W (some j)))) ≤ E.sc.e * E.sc.T ^ 2 :=
      (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S _ _).trans
        (ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.uniformization_distance_bound E.ℛ (h_loc_4901 j) h_ne_zero_1079 (h_loc_3113 hct) (h_loc_3113 (h_loc_17841 j)) hct.2.2.2.2 (h_integrable_60 (some j)))
    have hwr : ((w j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h_loc_4901 j
    calc dist (w j • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) (E.commute_or_bounded_common_multiple (w j • F.c) E.top (W (some j)))
        ≤ dist (w j • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) (E.S.dist_le_of_rare_residue_error (w j • E.ℛ.pow_100 F.c E.top (W (some j)))) +
          dist (E.S.dist_le_of_rare_residue_error (w j • E.ℛ.pow_100 F.c E.top (W (some j)))) (E.commute_or_bounded_common_multiple (w j • F.c) E.top (W (some j))) :=
          dist_triangle _ _ _
      _ ≤ δ + δ := by
        refine add_le_add ?_ ?_
        · rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_algebra_map_mul, MetricCone.dist_smul_smul_1]
          exact (mul_le_of_le_one_left dist_nonneg hwr).trans exists_normalized_moment_derivative
        · rw [dist_comm]
          exact has_deriv_at_linear_mul_difference.trans h_loc_6344
  have hmid : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun j => w j • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.commute_or_bounded_common_multiple (w j • F.c) E.top (W (some j))) ≤ 2 * (E.Z ^ (k + 2))⁻¹ := by
    refine (ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.frame_relation_condition.dist_sum_le_sum_dist_1 _ _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => h_loc_5629 j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have prime_measure_eq_3 : E.Z ^ (k + κ + 2) = E.Z ^ (k + 2) * E.Z ^ κ := by ring
    calc (F.M : ℝ) * (δ + δ) ≤ E.Z ^ κ * (δ + δ) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 * (E.Z ^ (k + 2))⁻¹ := by rw [hδ, prime_measure_eq_3]; field_simp; ring
  have hfin : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have commuting_matrix_polynomial_relation : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by rw [pow_add, mul_inv]
    have h_loc_21848 : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hZ2
    have matrix_comparison_of_local_data : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    calc 4 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by rw [commuting_matrix_polynomial_relation]; ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_loc_21848 matrix_comparison_of_local_data
      _ = (E.Z ^ k)⁻¹ := mul_one _
  rw [hsplit]
  calc dist (E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds w)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j)))
      ≤ dist (E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds w)) (prime_power_fiber_scaling_finset_sum Finset.univ fun j => w j • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) +
        dist (prime_power_fiber_scaling_finset_sum Finset.univ fun j => w j • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j))
          (prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.commute_or_bounded_common_multiple (w j • F.c) E.top (W (some j))) +
        dist (prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.commute_or_bounded_common_multiple (w j • F.c) E.top (W (some j)))
          (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        refine add_le_add (add_le_add hG hmid) ?_
        rw [dist_comm]; exact hR
    _ = 4 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ (E.Z ^ k)⁻¹ := hfin

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisDistribution_1

end
