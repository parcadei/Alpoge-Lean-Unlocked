module

public import P.DistLeOfRareResidueError_M97387
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.NormalizeEqSelfOfZero_M27767
public import P.AverageDistanceRelativeBound_M14894
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.PreservedUnderNonnegShift_M98724
public import P.ResidueMapPreservesInvariants_M93060
public import P.MapToResidueFieldSmul_M56492
public import P.ModelTransformBounds_M87682
public import P.PairingSubLeDistMulNorm_M91284
public import P.LintegralWeightedMeasureLe_M36691
public import P.NormKroneckerEqMul_M07387

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel.GlobalMeasure_1
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L}
  (S : EquivariantResidueModel h c p)

theorem residue_pairing_le_neg {u u' : h.W.M.F} (hu : Quantitative_1.satisfies_masked_bounds h u) (hu' : Quantitative_1.satisfies_masked_bounds h u') (h_loc_8599 : Mri_100.compatible_ring_filtrations u u')
    (y : h.W.M.F) : matrix_family_bilinear_form (S.dist_le_of_rare_residue_error u) (S.dist_le_of_rare_residue_error y) ≤ -matrix_family_bilinear_form u' y := by
  have hu0 := Quantitative_1.satisfies_masked_bounds.projection_eq_zero_of_galois hu
  have h_ne_zero_415 := Quantitative_1.satisfies_masked_bounds.projection_eq_zero_of_galois hu'
  have hmM : paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral
  have h_loc_23855 : paired_integrals_eq_diagonal (S.R.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact S.res.diagonal_eq_one_1
  have h_loc_18058 : (S.res.map_105 u).mul_volume_ball_le_lintegral_of_circle_average = 0 := (GradedCoefficientSystem.residue_map_preserves_invariants S.res u).1.trans hu0
  have pt : ∀ U : h.W.M.Sub Unit, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.res.red U)) (S.res.map_105 u) ≤ -matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) u' := by
    intro U
    have e := reduction_algebraic_independence S.res u U
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨x', hx', rfl⟩ := hu'
    have hl := S.line x x' hx hx' h_loc_8599 (S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) (S.exists_alg_closed_valuation_extension.filtration_projection_properties (Mri_100.algebraic_independent_of_adjoin_eq_top U) (Mri_100.algebraic_independent_of_adjoin_eq_top U)).2.1
    have blm_100 := (S.exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le (h.W.F x') (Mri_100.algebraic_independent_of_adjoin_eq_top U)).1
    have c1 := Mri_100.bilinear_form_centered h_loc_23855 (S.res.map_105 (h.W.F x)) (Mri_100.algebraic_independent_of_adjoin_eq_top (S.res.red U))
    have c2 := Mri_100.bilinear_form_centered hmM (h.W.F x') (Mri_100.algebraic_independent_of_adjoin_eq_top U)
    rw [h_loc_18058, zero_mul, sub_zero] at c1
    rw [h_ne_zero_415, zero_mul, sub_zero] at c2
    rw [matrix_family_pairing_comm (Mri_100.algebraic_independent_of_adjoin_eq_top (S.res.red U)), matrix_family_pairing_comm (Mri_100.algebraic_independent_of_adjoin_eq_top U)]
    change S.exists_alg_closed_valuation_extension.b (h.W.F x) (S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) + S.exists_alg_closed_valuation_extension.b (h.W.F x') (S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) ≤ 0 at hl
    linarith
  have ftop : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.res.red ⊤)) (S.res.map_105 u) = 0 := by
    rw [S.res.red_top, Mri_100.pairing_top_eq, h_loc_18058]
  have adjoin_range_comp_eq_top : -matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (⊤ : h.W.M.Sub Unit)) u' = 0 := by
    rw [Mri_100.pairing_top_eq, h_ne_zero_415, neg_zero]
  have fin : ∀ z : h.W.M.F, (Set.range z.step).Finite → matrix_family_bilinear_form (S.res.map_105 u) (S.res.map_105 z) ≤ -matrix_family_bilinear_form u' z := by
    intro z hz
    have e1 : Mri_100.filtration_degree (fun T => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) (S.res.map_105 u)) (S.res.map_105 z) =
        Mri_100.filtration_degree (fun T => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.res.red T)) (S.res.map_105 u)) z := by
      unfold Mri_100.filtration_degree
      simp only [GradedCoefficientSystem.map_to_residue_field_step, S.res.red_top]
    have e2 : Mri_100.filtration_degree (fun T => -matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) u') z = -Mri_100.filtration_degree (fun T => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) u') z := by
      unfold Mri_100.filtration_degree
      have hr : ∀ a : ℝ, -matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step a)) u' - -matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ⊤) u' =
          -(matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step a)) u' - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ⊤) u') := fun a => by ring
      simp_rw [hr]
      rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg]
      ring
    have hm := MeasureDifferentiation.filtration_degree_mono_1 (f := fun T => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.res.red T)) (S.res.map_105 u))
      (g := fun T => -matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) u')
      (by simp only [GradedCoefficientSystem.reduction_bot_1, Mri_100.residual_bot, bilinear_form_zero_left])
      (by simp only [Mri_100.residual_bot, bilinear_form_zero_left, neg_zero]) hz
      (fun a _ => pt (z.step a)) (fun a _ => by simp only [ftop, adjoin_range_comp_eq_top, sub_zero]; exact pt (z.step a))
    rw [matrix_family_pairing_comm (S.res.map_105 u), Mri_100.bilinear_filtration_degree, e1, matrix_family_pairing_comm u', Mri_100.bilinear_filtration_degree, ← e2]
    exact hm
  show matrix_family_bilinear_form (S.res.map_105 u) (S.res.map_105 y) ≤ -matrix_family_bilinear_form u' y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := isi_100 u + isi_100 u' + 1 with hK
  have hK0 : 0 < K := by have := matrix_norm_nonneg u; have := matrix_norm_nonneg u'; positivity
  obtain ⟨y₀, hy₀, hfin⟩ := Metric.dense_iff.mp Mri_100.dense_finite_range_steps y (ε / K) (div_pos hε hK0)
  have hd : dist y₀ y < ε / K := hy₀
  have has_matrix_derivative_at_ratio : 0 ≤ dist y₀ y := dist_nonneg
  have h0 := fin y₀ hfin
  have h1 := com_125.pairing_sub_le_dist_mul_norm (S.res.map_105 y) (S.res.map_105 y₀) (S.res.map_105 u)
  have hdr : dist (S.res.map_105 y) (S.res.map_105 y₀) ≤ dist y₀ y := by
    rw [dist_comm y₀]; exact GradedCoefficientSystem.dist_residue_map_le_1 S.res y y₀
  rw [(GradedCoefficientSystem.residue_map_preserves_invariants S.res u).2] at h1
  have h2 := com_125.pairing_sub_le_dist_mul_norm y y₀ u'
  rw [dist_comm y y₀] at h2
  have h_loc_6260 := matrix_norm_nonneg u
  have h3 : dist (S.res.map_105 y) (S.res.map_105 y₀) * isi_100 u ≤ dist y₀ y * isi_100 u := mul_le_mul_of_nonneg_right hdr h_loc_6260
  have h4 : dist y₀ y * K ≤ ε := by
    have := mul_le_mul_of_nonneg_left hd.le hK0.le
    rw [mul_div_cancel₀ _ hK0.ne'] at this
    linarith [mul_comm K (dist y₀ y)]
  rw [matrix_family_pairing_comm (S.res.map_105 u) (S.res.map_105 y), matrix_family_pairing_comm (S.res.map_105 u) (S.res.map_105 y₀)] at *
  rw [matrix_family_pairing_comm u' y, matrix_family_pairing_comm u' y₀] at *
  have h5 : dist y₀ y * K = dist y₀ y * isi_100 u + dist y₀ y * isi_100 u' + dist y₀ y := by rw [hK]; ring
  have h_loc_21736 : matrix_family_bilinear_form (S.res.map_105 y) (S.res.map_105 u) - matrix_family_bilinear_form (S.res.map_105 y₀) (S.res.map_105 u) ≤
      dist (S.res.map_105 y) (S.res.map_105 y₀) * isi_100 u := h1
  have h2' : matrix_family_bilinear_form y u' - matrix_family_bilinear_form y₀ u' ≤ dist y₀ y * isi_100 u' := h2
  have h_loc_23187 : matrix_family_bilinear_form (S.res.map_105 y₀) (S.res.map_105 u) ≤ -matrix_family_bilinear_form y₀ u' := h0
  have s1 : matrix_family_bilinear_form (S.res.map_105 y) (S.res.map_105 u) ≤ matrix_family_bilinear_form (S.res.map_105 y₀) (S.res.map_105 u) + dist y₀ y * isi_100 u := by
    linarith [h_loc_21736, h3]
  have s2 : -matrix_family_bilinear_form y₀ u' ≤ -matrix_family_bilinear_form y u' + dist y₀ y * isi_100 u' := by linarith [h2']
  have mul_vec_eq_zero_of_det_ne_zero : dist y₀ y * isi_100 u + dist y₀ y * isi_100 u' ≤ ε := by linarith [h4, h5, has_matrix_derivative_at_ratio]
  show matrix_family_bilinear_form (S.res.map_105 y) (S.res.map_105 u) ≤ -matrix_family_bilinear_form y u' + ε
  linarith [s1, s2, mul_vec_eq_zero_of_det_ne_zero, h_loc_23187]

theorem masked_pair_compatibility {u u' : h.W.M.F} (hu : Quantitative_1.satisfies_masked_bounds h u) (hu' : Quantitative_1.satisfies_masked_bounds h u') (h_loc_8599 : Mri_100.compatible_ring_filtrations u u') :
    Mri_100.compatible_ring_filtrations (S.dist_le_of_rare_residue_error u) (S.dist_le_of_rare_residue_error u') := by
  have wed_100 : matrix_family_bilinear_form (S.res.map_105 u) (S.res.map_105 u') ≤ -matrix_family_bilinear_form u' u' := residue_pairing_le_neg S hu hu' h_loc_8599 u'
  have hk := (h_loc_8599.filtration_split_iff u').1 h_loc_8599.weighted_matrix_self
  unfold GradedCoefficientSystem.map_105 at wed_100
  have key := (Mri_100.pairing_le_and_norm_eq (S.res.red (κ := Unit)) (fun U => S.res.eventually_exists_bounded_ratio_multiplier_1 U) S.res.red_top u u').1
  have e : matrix_family_bilinear_form (Mri_100.ultraproduct_order_hom_transfer (S.res.red (κ := Unit)) (fun U => S.res.eventually_exists_bounded_ratio_multiplier_1 U) S.res.red_top u)
      (Mri_100.ultraproduct_order_hom_transfer (S.res.red (κ := Unit)) (fun U => S.res.eventually_exists_bounded_ratio_multiplier_1 U) S.res.red_top u') = matrix_family_bilinear_form u u' := by
    rw [matrix_family_pairing_comm u' u] at hk
    linarith
  show Mri_100.compatible_ring_filtrations (S.res.map_105 u) (S.res.map_105 u')
  unfold GradedCoefficientSystem.map_105
  exact h_loc_8599.ultraproduct_order_hom_transfer _ _ _ (Mri_100.dist_ultraproduct_transfer_1 _ _ _ e)

theorem weighted_matrix_condition_residue_1 {u u' y : h.W.M.F} (hu : Quantitative_1.satisfies_masked_bounds h u) (hu' : Quantitative_1.satisfies_masked_bounds h u') (h_loc_8599 : Mri_100.compatible_ring_filtrations u u')
    (hk : Mri_100.weighted_witt_matrix_condition u u' y) :
    Mri_100.weighted_witt_matrix_condition (S.dist_le_of_rare_residue_error u) (S.dist_le_of_rare_residue_error u') (S.dist_le_of_rare_residue_error y) ∧ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error y) (S.dist_le_of_rare_residue_error u) = matrix_family_bilinear_form y u ∧
      S.dist_le_of_rare_residue_error (y ⊞₂ u) = S.dist_le_of_rare_residue_error y ⊞₂ S.dist_le_of_rare_residue_error u := by
  have hr : Mri_100.compatible_ring_filtrations (S.res.map_105 u) (S.res.map_105 u') := masked_pair_compatibility S hu hu' h_loc_8599
  show Mri_100.weighted_witt_matrix_condition (S.res.map_105 u) (S.res.map_105 u') (S.res.map_105 y) ∧ matrix_family_bilinear_form (S.res.map_105 y) (S.res.map_105 u) = matrix_family_bilinear_form y u ∧
    S.res.map_105 (y ⊞₂ u) = S.res.map_105 y ⊞₂ S.res.map_105 u
  unfold GradedCoefficientSystem.map_105 at hr ⊢
  have key : ∀ a b : h.W.M.F, matrix_family_bilinear_form a b ≤ matrix_family_bilinear_form (Mri_100.ultraproduct_order_hom_transfer (S.res.red (κ := Unit)) (fun U => S.res.eventually_exists_bounded_ratio_multiplier_1 U) S.res.red_top a)
      (Mri_100.ultraproduct_order_hom_transfer (S.res.red (κ := Unit)) (fun U => S.res.eventually_exists_bounded_ratio_multiplier_1 U) S.res.red_top b) :=
    fun a b => (Mri_100.pairing_le_and_norm_eq _ (fun U => S.res.eventually_exists_bounded_ratio_multiplier_1 U) S.res.red_top a b).1
  have matrix_comparison_of_local_data := (h_loc_8599.filtration_split_iff y).1 hk
  have hle := hr.bilinear_le_adjoint_transform (Mri_100.ultraproduct_order_hom_transfer (S.res.red (κ := Unit)) (fun U => S.res.eventually_exists_bounded_ratio_multiplier_1 U) S.res.red_top y)
  have h1 := key y u
  have h2 := key y u'
  have hip : matrix_family_bilinear_form (Mri_100.ultraproduct_order_hom_transfer (S.res.red (κ := Unit)) (fun U => S.res.eventually_exists_bounded_ratio_multiplier_1 U) S.res.red_top y)
      (Mri_100.ultraproduct_order_hom_transfer (S.res.red (κ := Unit)) (fun U => S.res.eventually_exists_bounded_ratio_multiplier_1 U) S.res.red_top u) = matrix_family_bilinear_form y u := by linarith
  refine ⟨(hr.filtration_split_iff _).2 (by linarith), hip, ?_⟩
  exact Mri_100.transfer_cone_add _ (fun U => S.res.eventually_exists_bounded_ratio_multiplier_1 U) S.res.red_top y u hip

end ExtendedRiemannHypothesis_1.EquivariantResidueModel.GlobalMeasure_1
