module

public import P.AverageDistanceRelativeBound_M14894
public import P.ResidueDerivationData_M44821
public import P.ResidueMapPreservesInvariants_M93060
public import P.ModelTransformBounds_M87682
public import P.PairingSubLeDistMulNorm_M91284
public import P.FiltrationDegreeEqIntegral_M45105
public import P.ExistsUniformWeightPowerBound_M00188
public import P.BoundedFiltration_M26432
public import P.DistNormalizeLeOfZero_M88122
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.DistDiscretizationLe_M06609

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.GaloisMeasure_10

open MeasureTheory Set
open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L}

theorem projected_distance_error {cp : LocallyPermutationInducedMap h.toExt} (S : EquivariantResidueModel h cp p) {x z : h.W.M.F} (hxz : x.mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average)
    {v : h.W.M.F} {R : ℝ} (wed_100 : Mri_100.BoundedFiltration v R) (hfin : (range v.step).Finite) :
    matrix_family_bilinear_form (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error v) - matrix_family_bilinear_form (S.dist_le_of_rare_residue_error z) (S.dist_le_of_rare_residue_error v) =
      ∫ a, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.res.red (v.step a))) (S.dist_le_of_rare_residue_error x) - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.res.red (v.step a))) (S.dist_le_of_rare_residue_error z)) := by
  have h_le_8669 : (S.dist_le_of_rare_residue_error x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := (S.res.residue_map_preserves_invariants x).1
  have h_le_8158 : (S.dist_le_of_rare_residue_error z).mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average := (S.res.residue_map_preserves_invariants z).1
  have hanti : Antitone (S.dist_le_of_rare_residue_error v).step := (S.dist_le_of_rare_residue_error v).anti
  have hfr : (range (S.dist_le_of_rare_residue_error v).step).Finite := by
    have : range (S.dist_le_of_rare_residue_error v).step = S.res.red '' range v.step := by
      ext T; simp [S.res.map_to_residue_field_step]
    rw [this]; exact hfin.image _
  have low : ∀ a ≤ -R, (S.dist_le_of_rare_residue_error v).step a = ⊤ := fun a ha => by
    rw [GradedCoefficientSystem.map_to_residue_field_step, wed_100.low a ha]; exact S.res.red_top
  have high : ∀ a ≥ R + 1, (S.dist_le_of_rare_residue_error v).step a = ⊥ := fun a ha => by
    rw [GradedCoefficientSystem.map_to_residue_field_step, wed_100.high a (by linarith)]; exact GradedCoefficientSystem.reduction_bot_1 S.res
  have ist_101 := integrable_sub_step hanti hfr low high (fun T => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) (S.dist_le_of_rare_residue_error x))
    (by simp only [Mri_100.residual_bot, bilinear_form_zero_left])
  have ite_101 := integrable_sub_step hanti hfr low high (fun T => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) (S.dist_le_of_rare_residue_error z))
    (by simp only [Mri_100.residual_bot, bilinear_form_zero_left])
  rw [matrix_family_pairing_comm (S.dist_le_of_rare_residue_error x), matrix_family_pairing_comm (S.dist_le_of_rare_residue_error z), Mri_100.bilinear_filtration_degree (S.dist_le_of_rare_residue_error v) (S.dist_le_of_rare_residue_error x),
    Mri_100.bilinear_filtration_degree (S.dist_le_of_rare_residue_error v) (S.dist_le_of_rare_residue_error z), Mri_100.filtration_degree_eq_integral_2 ist_101, Mri_100.filtration_degree_eq_integral_2 ite_101,
    ← integral_sub ist_101 ite_101]
  congr 1
  funext a
  simp only [GradedCoefficientSystem.map_to_residue_field_step, Mri_100.pairing_top_eq, h_le_8669, h_le_8158, hxz]
  split_ifs <;> ring

theorem residue_comparison_of_bounded_steps {cp : LocallyPermutationInducedMap h.toExt} (S : EquivariantResidueModel h cp p) {x z w : h.W.M.F} {R c : ℝ} (hR : 0 ≤ R)
    (hw : Mri_100.BoundedFiltration w R) (hxz : x.mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average) (hc : 0 ≤ c)
    (step : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨
      S.b x (S.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top (w.step a))) ≤ S.b z (S.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top (w.step a))) + c) :
    matrix_family_bilinear_form (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error w) ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error z) (S.dist_le_of_rare_residue_error w) + 2 * R * c := by
  have h_loc_23855 : paired_integrals_eq_diagonal (S.R.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact S.res.diagonal_eq_one_1
  have hmM : paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral
  have h_le_8669 : (S.dist_le_of_rare_residue_error x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := (S.res.residue_map_preserves_invariants x).1
  have h_le_8158 : (S.dist_le_of_rare_residue_error z).mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average := (S.res.residue_map_preserves_invariants z).1
  have hχ : ∀ a, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.res.red (w.step a))) (S.dist_le_of_rare_residue_error x) -
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.res.red (w.step a))) (S.dist_le_of_rare_residue_error z) ≤ c := by
    intro a
    rcases step a with ht | hb | s
    · rw [ht, S.res.red_top, Mri_100.pairing_top_eq, Mri_100.pairing_top_eq, h_le_8669, h_le_8158, hxz, sub_self]; exact hc
    · rw [hb, GradedCoefficientSystem.reduction_bot_1, Mri_100.residual_bot, bilinear_form_zero_left, bilinear_form_zero_left, sub_self]; exact hc
    have e1 := EquivariantResidueModel.reduction_algebraic_independence S.res x (w.step a)
    have e2 := EquivariantResidueModel.reduction_algebraic_independence S.res z (w.step a)
    change S.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.b x (S.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top (w.step a))) ≤
      S.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.b z (S.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top (w.step a))) + c at s
    rw [e1, e2, Mri_100.bilinear_form_centered h_loc_23855, Mri_100.bilinear_form_centered h_loc_23855] at s
    change matrix_family_bilinear_form (S.dist_le_of_rare_residue_error x) _ - (S.dist_le_of_rare_residue_error x).mul_volume_ball_le_lintegral_of_circle_average * _ ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error z) _ - (S.dist_le_of_rare_residue_error z).mul_volume_ball_le_lintegral_of_circle_average * _ + c at s
    rw [h_le_8669, h_le_8158, hxz, matrix_family_pairing_comm (S.dist_le_of_rare_residue_error x), matrix_family_pairing_comm (S.dist_le_of_rare_residue_error z)] at s
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := isi_100 x + isi_100 z + 2 * c + 1 with hK
  have hK0 : 0 < K := by have := matrix_norm_nonneg x; have := matrix_norm_nonneg z; positivity
  set δ : ℝ := ε / K with h_arg_13908
  have hδ : 0 < δ := div_pos hε hK0
  set v : h.W.M.F := w.modular_transition δ 0 hδ with h_arg_12360
  have wed_100 : Mri_100.BoundedFiltration v (R + δ) := hw.modular_transition hδ
  have hfin : (range v.step).Finite := hw.finite_range_modular_transition hδ
  have exists_square_parameter_configuration : ∀ a, ∃ b, v.step a = w.step b := fun a => ⟨_, rfl⟩
  have I := projected_distance_error S hxz wed_100 hfin
  have J := Mri_100.BoundedFiltration.integral_step_le wed_100 (by positivity) hfin
    (fun T => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.res.red T)) (S.dist_le_of_rare_residue_error x) - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.res.red T)) (S.dist_le_of_rare_residue_error z))
    (by simp only [GradedCoefficientSystem.reduction_bot_1, Mri_100.residual_bot, bilinear_form_zero_left, sub_self])
    (by simp only [S.res.red_top, Mri_100.pairing_top_eq, h_le_8669, h_le_8158, hxz, sub_self])
    (c := c) (fun a => by obtain ⟨b, hb⟩ := exists_square_parameter_configuration a; rw [hb]; exact hχ b)
  have hd : dist (S.dist_le_of_rare_residue_error w) (S.dist_le_of_rare_residue_error v) ≤ δ := by
    refine (S.res.dist_residue_map_le_1 w v).trans ?_
    have := Mri_100.IntegralBounds_1.dist_discretization_le hδ (θ := 0) w
    rwa [hmM, Real.sqrt_one, mul_one] at this
  have l1 := com_125.pairing_sub_le_dist_mul_norm (S.dist_le_of_rare_residue_error w) (S.dist_le_of_rare_residue_error v) (S.dist_le_of_rare_residue_error x)
  have exists_square_decomposition_of_quartic := com_125.pairing_sub_le_dist_mul_norm (S.dist_le_of_rare_residue_error v) (S.dist_le_of_rare_residue_error w) (S.dist_le_of_rare_residue_error z)
  rw [dist_comm] at exists_square_decomposition_of_quartic
  rw [(S.res.residue_map_preserves_invariants x).2] at l1
  rw [(S.res.residue_map_preserves_invariants z).2] at exists_square_decomposition_of_quartic
  rw [matrix_family_pairing_comm (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error w), matrix_family_pairing_comm (S.dist_le_of_rare_residue_error z) (S.dist_le_of_rare_residue_error w)]
  rw [matrix_family_pairing_comm (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error v), matrix_family_pairing_comm (S.dist_le_of_rare_residue_error z) (S.dist_le_of_rare_residue_error v)] at I
  have hx0 := matrix_norm_nonneg x
  have h_loc_8439 := matrix_norm_nonneg z
  have m1 : dist (S.dist_le_of_rare_residue_error w) (S.dist_le_of_rare_residue_error v) * isi_100 x ≤ δ * isi_100 x := mul_le_mul_of_nonneg_right hd hx0
  have dot_product_singleton_words : dist (S.dist_le_of_rare_residue_error w) (S.dist_le_of_rare_residue_error v) * isi_100 z ≤ δ * isi_100 z := mul_le_mul_of_nonneg_right hd h_loc_8439
  have h_loc_19991 : δ * K = ε := by rw [h_arg_13908]; field_simp
  have : δ * isi_100 x + δ * isi_100 z + 2 * δ * c ≤ ε := by
    rw [← h_loc_19991, hK]; nlinarith
  nlinarith [I, J]

end ExtendedRiemannHypothesis_1.Sub_100.GaloisMeasure_10
