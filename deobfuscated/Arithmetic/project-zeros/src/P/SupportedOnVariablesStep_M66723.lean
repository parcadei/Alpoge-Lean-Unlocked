module

public import P.ResidueDerivationData_M44821
public import P.ExtendAlgebraicallyIndependentCoordina_M74942
public import P.AverageDistanceRelativeBound_M14894
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M75220
public import P.ExistsMaximalIdealOfValuation_M27479
public import P.DistFixedTripotentLe_M14136
public import P.IntegralBoundLeOne_M09622
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.GaloisMeasure_8

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

private theorem supported_on_variables_step_1 {J : Finset prime_measure_index} {x : h.W.M.F} (hx : supported_on_variables J x) (a : ℝ) :
    supported_on_variables J (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)) := by
  intro g I' hg hd
  have e : h.W.aeval_preserves_congruence g x = x := hx g I' hg hd
  show h.W.aeval_preserves_congruence g (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)) = Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)
  refine Mri_100.ext (funext fun b => ?_)
  rw [NormalizedMeasureAction.action_step, Mri_100.single_step_apply]
  split_ifs
  · simp
  · rw [← NormalizedMeasureAction.action_step, e]
  · simp

private theorem supported_on_variables_projection {J : Finset prime_measure_index} {w : h.W.M.F} (hw : supported_on_variables J w) : supported_on_variables J w.exists_maximal_ideal_of_valuation := by
  intro g I' hg hd
  have e : h.W.aeval_preserves_congruence g w = w := hw g I' hg hd
  show h.W.aeval_preserves_congruence g w.exists_maximal_ideal_of_valuation = w.exists_maximal_ideal_of_valuation
  unfold Mri_100.exists_maximal_ideal_of_valuation
  rw [NormalizedMeasureAction.permutation_scalar_action, e]

private theorem projection_pairing_difference (n : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.X) (z : h.W.M.F) :
    difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n z.exists_maximal_ideal_of_valuation = difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) n z := by
  unfold difference_eq_sum_self_pairings
  split_ifs with hb
  · simp only [Place_1.exists_fixed_tripotent_of_idempotent, Mri_100.valuation_projection_idem (com_125.Field.ArithmeticMeasure_6.pairing_singleton_eq_integral h.toExt)]
  · rfl

private theorem exists_common_finite_support (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset prime_measure_index, supported_on_variables I x) :
    ∃ J₀ : Finset prime_measure_index, ∀ x ∈ l, supported_on_variables J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, blo_104⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (blo_104 x hx).mono Finset.subset_union_right

theorem residual_independence_of_reduction (U : ResidueDerivationData h p ℓ A ρ o) (i : ι) {J : Finset prime_measure_index} (blo_104 : Disjoint U.I₀ J)
    {x : h.W.M.F} (hx : supported_on_variables J x) (a : ℝ) :
    matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (U.galois_coordinate_eq i).1).exists_maximal_ideal_of_valuation (Mri_100.algebraic_independent_of_adjoin_eq_top (U.s.differential_height_of_lattice_pairs.res.red (x.step a))).exists_maximal_ideal_of_valuation ≤ U.e := by
  have hm1 := com_125.Field.ArithmeticMeasure_6.pairing_singleton_eq_integral h.toExt
  rw [← ExtendedRiemannHypothesis_1.EquivariantResidueModel.reduction_algebraic_independence U.s.differential_height_of_lattice_pairs.res (U.galois_coordinate_eq i).1 (x.step a)]
  have wed_100 : U.s.differential_height_of_lattice_pairs.compact_chart_density_gluing (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a))) = 0 := com_125.Field.Quantitative_1.GaloisNumberField.chart_density_eq_zero _ _
  change U.s.differential_height_of_lattice_pairs.b (U.galois_coordinate_eq i).1 (U.s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a))) ≤ U.e
  rw [U.s.comap_height_valuation_bound_1 (U.galois_coordinate_eq i).1 wed_100, U.s.extension_point_image]
  obtain ⟨J₀, hJ₀⟩ := exists_common_finite_support U.s.bounded_complexity_polynomial_locus (fun z hz => let ⟨I', _, hI'⟩ := U.s.nonproportional_of_distinct_unit_residues z hz; ⟨I', hI'⟩)
  obtain ⟨σ, h_arg_11871, h_loc_2414, invariant_pair_approx, h_le_8549, -, h_le_3401⟩ := exists_permutation_fixing_field_range U.s J₀ hJ₀ blo_104
  have hind : supported_on_variables J (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)) := supported_on_variables_step_1 hx a
  have e1 := ExtendedRiemannHypothesis_1.Sub_100.MetricWeights.galois_action_pairing U.s σ h_arg_11871 ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1) ((sum_index_at h.toExt).φ (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)))
  rw [h_loc_2414 _ (U.support_condition i).1] at e1
  obtain ⟨symmetric_shear_conjugation, hg0⟩ := (sum_index_at h.toExt).spec J
  have hφ : (sum_index_at h.toExt).φ (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)) = symmetric_shear_conjugation • Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a) := hg0 _ hind
  have hI1 : filtration_level_condition (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)) 1 := by
    refine ⟨by rw [Mri_100.single_step_apply, if_pos (by norm_num)], fun b hb => ?_⟩
    rw [Mri_100.single_step_apply, if_neg (by linarith), if_neg (by linarith)]
  have analytic_compatibility_1 : filtration_level_condition (σ • (sum_index_at h.toExt).φ (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a))) 1 := by
    rw [hφ, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix]
    exact com_125.Field.ArithmeticMeasure_6.filtration_level_action h.toExt σ (com_125.Field.ArithmeticMeasure_6.filtration_level_action h.toExt symmetric_shear_conjugation hI1)
  have h_mem_119 : isi_100 (σ • (sum_index_at h.toExt).φ (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a))) ≤ 1 := by
    rw [hφ, ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisExtensions.invariant_smul, ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisExtensions.invariant_smul]
    exact Ari_102.PrimeLocalAnalysis.AverageEstimates.integral_bound_le_one hm1 _
  have hA : (σ • (sum_index_at h.toExt).φ (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a))).exists_maximal_ideal_of_valuation ∈ local_field_ball h.toExt U.r' := by
    refine ⟨Mri_100.filtration_invariant_eq_zero hm1 _, ⟨_, analytic_compatibility_1.represents_ultralimit_scalar_action _⟩, ?_, invariant_pair_approx, h_le_8549, supported_on_variables_projection (h_le_3401 _ hind)⟩
    exact (Mri_100.size_le_of_bounded_filtration hm1 _).trans (h_mem_119.trans U.one_le)
  have hμ : (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate (σ • (sum_index_at h.toExt).φ (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a))).exists_maximal_ideal_of_valuation ∈
      (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).reachable_vertex_lift (local_field_ball h.toExt U.r') U.s.field_range_le_of_ratios_generate 2 :=
    Or.inl (Or.inr ⟨U.s.field_range_le_of_ratios_generate, Set.mem_singleton _, _, hA, rfl⟩)
  have key := U.der_100.height_bound_of_local_bounds _ hμ _ (U.mem i).1
  have h_le_7125 : (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate (σ • (sum_index_at h.toExt).φ (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a))).exists_maximal_ideal_of_valuation =
      (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).R U.s.field_range_le_of_ratios_generate (σ • (sum_index_at h.toExt).φ (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a))) :=
    projection_pairing_difference _ _
  rw [h_le_7125, e1] at key
  exact key

theorem galois_coordinate_projection_eq_zero (U : ResidueDerivationData h p ℓ A ρ o) (i : ι) : (U.galois_coordinate_eq i).1.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hc : ((sum_index_at h.toExt).φ (U.galois_coordinate_eq i).1).mul_volume_ball_le_lintegral_of_circle_average = 0 := (U.presentation_polynomials.1 _ (U.mem i).1).1
  obtain ⟨symmetric_shear_conjugation, hg0⟩ := (sum_index_at h.toExt).spec U.I₀
  rw [hg0 _ (U.support_condition i).1, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.projection_coloring_invariant] at hc
  exact hc

end ExtendedRiemannHypothesis_1.Sub_100.GaloisMeasure_8
