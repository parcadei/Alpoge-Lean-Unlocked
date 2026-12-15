module

public import P.WeightedSumOnCountFibre_M34156
public import P.Core_M38654
public import P.ValLeVal_M50206
public import P.ConvolutionStepLe_M20347
import P.SquareCornerBounds_M24769

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.IntegrableFunctions_3

section len
variable {M : CompleteStrictRank.{0} ℚ}

theorem rel_sup_add_rel_inf {A B K : M.toint_102.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hA le_sup_left, M.rel_add (le_inf hA hB) inf_le_right (A := B), M.rel_sup_left,
    inf_comm, M.rel_inf_right]
  ring

theorem relative_join_le_add (A B S : M.toint_102.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  simpa using M.rel_sup_le_add A S B S

variable {A B S T : M.toint_102.Sub Unit} (W : SubobjectIntervalQuotient M A B)

theorem rel_read_eq (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T := by
  simpa [int_102.Sub.pow_unit_1, hS, hS', hT, hT'] using W.rel_read_eq Unit S T

theorem read_inf (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T := by
  simpa [int_102.Sub.pow_unit_1, hS, hS', hT, hT'] using W.read_inf Unit S T

theorem relative_read_value (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have hB := W.read_pow_eq_bot Unit
  rw [int_102.Sub.pow_unit_1] at hB
  rw [Fin_101.val_eq_ratio_multiplier, Fin_101.eta_100, ← hB, rel_read_eq W hS hS' le_rfl (hS.trans hS')]

theorem subobject_mass_eq_rel (h : B ≤ A) : paired_integrals_eq_diagonal (W.N.Sub Unit) = (M.rel A B).toReal := by
  have hA := W.read_pow_eq_top Unit
  rw [int_102.Sub.pow_unit_1] at hA
  rw [Ari_102.paired_integrals_eq_diagonal, ← hA, relative_read_value W h le_rfl]

theorem le_of_read_le (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← rel_read_eq W hS hS' hT hT']; exact W.N.ree_100 h)

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : FinitelyGeneratedRelAlgClosedBase E E}

section order
variable (ρ : MonotoneSubspacePair r)

theorem kernel_le_weighted_sum (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.weighted_sum_on_count_fibre e b a :=
  (ρ.is_glb_ray_sup _ _ _ _).2 fun _ ⟨_, _, hX⟩ => hX ▸ le_sup_right

theorem fiber_weight_le_sup (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.weighted_sum_on_count_fibre e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.is_glb_ray_sup _ _ _ _).1 ⟨y, hy, by simp [difference_eq_sum_self_pairings]⟩

theorem weighted_sum_zero_le_sup (e : E) (b c : ℝ) : ρ.weighted_sum_on_count_fibre e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using fiber_weight_le_sup ρ e b c le_rfl

theorem weighted_fibre_sum_le_sup (e : E) (b c : ℝ) : ρ.weighted_sum_on_count_fibre e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using fiber_weight_le_sup ρ e b (c + b) zero_le_one

theorem weighted_fiber_sum_mono (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.weighted_sum_on_count_fibre e b ⟨0, c⟩ ≤ ρ.weighted_sum_on_count_fibre e b' ⟨0, c'⟩ :=
  ρ.local_mean_square_mono _ _ hc hb

theorem fiber_sum_scaling (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) :
    ρ.weighted_sum_on_count_fibre (y • e) (y * b) ⟨0, c⟩ = ρ.weighted_sum_on_count_fibre e b ⟨0, c⟩ := by
  refine (ρ.is_glb_ray_sup _ _ _ _).unique ?_
  convert ρ.is_glb_ray_sup ⟨0, 0⟩ (difference_eq_sum_self_pairings 0 e) c b using 1
  ext X
  simp only [Set.mem_ofPred_eq, difference_eq_sum_self_pairings, zero_add, smul_smul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by rw [mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    rw [div_mul_cancel₀ _ hy.ne', ← mul_assoc, div_mul_cancel₀ _ hy.ne']

def chart_comparison_of_graded_generators (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem chart_comparison_nonneg (e : E) (b : ℝ) : 0 ≤ chart_comparison_of_graded_generators ρ e b :=
  ENNReal.toReal_nonneg

abbrev NumberFieldApproximationData : Type 1 := SubobjectIntervalQuotient ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : MatrixNormConvexity r) (ρ : MonotoneSubspacePair r)
include h

theorem relative_measure_join_eq_exp (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
      ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.rel_sup_right_1, ρ.eval_relations_eq_zero_iff, h.gauge_eq_exp_sq_dist, sub_zero, sub_zero]

theorem relative_join_eq_one : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by
  simpa using relative_measure_join_eq_exp h ρ 0 0

theorem number_field_approximation_data_nonempty : Nonempty (NumberFieldApproximationData ρ) :=
  exists_prime_rich_interval ρ.M _ _ le_sup_right (by rw [relative_join_eq_one h ρ]; exact ENNReal.one_ne_top)

theorem weighted_fibre_distance_ne_top (e : E) (b c : ℝ) : ρ.M.rel (ρ.weighted_sum_on_count_fibre e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.rel_monotone_left (weighted_sum_zero_le_sup ρ e b c) _)
  rw [relative_measure_join_eq_exp h ρ]
  exact ENNReal.ofReal_ne_top

theorem chart_comparison_relation_eq_fibre_relation (e : E) (b : ℝ) :
    ENNReal.ofReal (chart_comparison_of_graded_generators ρ e b) = ρ.M.rel (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (weighted_fibre_distance_ne_top h ρ e b 0)

theorem chart_comparison_antitone (e : E) : Antitone (chart_comparison_of_graded_generators ρ e) := by
  exact fun _ _ hb => ENNReal.toReal_mono (weighted_fibre_distance_ne_top h ρ e _ 0)
    (ρ.M.rel_monotone_left (weighted_fiber_sum_mono ρ e le_rfl hb) _)

theorem chart_comparison_le_one (e : E) (b : ℝ) : chart_comparison_of_graded_generators ρ e b ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top
    ((ρ.M.rel_monotone_left (weighted_sum_zero_le_sup ρ e b 0) _).trans (relative_join_eq_one h ρ).le)
  simpa [chart_comparison_of_graded_generators] using this

theorem lintegral_weighted_measure_le (e : E) (b : ℝ) : chart_comparison_of_graded_generators ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have hp := weighted_fibre_sum_le_sup ρ e b (-b)
  rw [neg_add_cancel] at hp
  refine le_of_le_of_eq (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ρ.M.rel_monotone_left hp _).trans (relative_measure_join_eq_exp h ρ e (-b)).le)) ?_
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, add_comm]

private theorem count_fiber_intersection_bound (e : E) (b b' : ℝ) : chart_comparison_of_graded_generators ρ e b + chart_comparison_of_graded_generators ρ (-e) b' =
    (ρ.M.rel (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩ ⊔ ρ.weighted_sum_on_count_fibre (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩ ⊓ ρ.weighted_sum_on_count_fibre (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  unfold chart_comparison_of_graded_generators
  rw [rel_sup_add_rel_inf (kernel_le_weighted_sum ρ e b _) (kernel_le_weighted_sum ρ (-e) b' _),
    ENNReal.toReal_add (weighted_fibre_distance_ne_top h ρ e b 0) (weighted_fibre_distance_ne_top h ρ _ _ 0)]

theorem chart_comparison_add_opposite (e : E) (b : ℝ) : 1 ≤ chart_comparison_of_graded_generators ρ e b + chart_comparison_of_graded_generators ρ (-e) (-b) := by
  rw [count_fiber_intersection_bound h ρ, h.sup_opposite_weights ρ, relative_join_eq_one h ρ, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (weighted_fibre_distance_ne_top h ρ e b 0) (ρ.M.rel_monotone_left inf_le_left _)),
    ENNReal.toReal_one]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem chart_comparison_add_neg_le_one (e : E) {b b' : ℝ} (hb : b' < b) : chart_comparison_of_graded_generators ρ e b + chart_comparison_of_graded_generators ρ (-e) (-b') ≤ 1 := by
  have hi : ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩ ⊓ ρ.weighted_sum_on_count_fibre (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.inf_sup_weighted_sums_le ρ e hb (fun _ : Unit => ⟨0, 0⟩) fun _ : Unit => ⟨0, 0⟩
  rw [count_fiber_intersection_bound h ρ, ρ.M.ree_100 hi, add_zero]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one ((ρ.M.rel_monotone_left (sup_le
    (weighted_sum_zero_le_sup ρ e b 0) (weighted_sum_zero_le_sup ρ _ _ 0)) _).trans_eq (relative_join_eq_one h ρ) |>.trans
    ENNReal.ofReal_one.ge)

theorem one_sub_chart_comparison_le_exp (e : E) (b : ℝ) : 1 - chart_comparison_of_graded_generators ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have := lintegral_weighted_measure_le h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at this
  linarith [chart_comparison_add_opposite h ρ e b]

variable {ρ} (W : NumberFieldApproximationData ρ)

theorem submodule_diagonal_mass_one : paired_integrals_eq_diagonal (W.N.Sub Unit) = 1 := by
  simp [subobject_mass_eq_rel W le_sup_right, relative_join_eq_one h ρ]

omit h in
theorem read_weighted_sum_zero (e : E) (b : ℝ) : val (W.read Unit (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩)) = chart_comparison_of_graded_generators ρ e b :=
  relative_read_value W (kernel_le_weighted_sum ρ e b _) (weighted_sum_zero_le_sup ρ e b 0)

omit h in
private theorem fiber_weight_read_antitone (e : E) : Antitone fun b => W.read Unit (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (weighted_fiber_sum_mono ρ e le_rfl hb)

private theorem read_eq_inf_below (e : E) (b : ℝ) :
    W.read Unit (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.weighted_sum_on_count_fibre e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb' => fiber_weight_read_antitone W e hb'.le) ?_
  obtain ⟨S, hS, hS', h_loc_17227⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.weighted_sum_on_count_fibre e b' ⟨0, 0⟩))
  rw [int_102.Sub.pow_unit_1] at hS hS'
  rw [← h_loc_17227]
  refine (W.read Unit).mono ((ρ.is_glb_of_matrix_norm_scaling h.matrix_norm_scaling_smul _ _ _ b).2 ?_)
  rintro _ ⟨b', hb', rfl⟩
  exact le_of_read_le W hS hS' (kernel_le_weighted_sum ρ e b' _) (weighted_sum_zero_le_sup ρ e b' 0)
    (h_loc_17227.trans_le (iInf₂_le b' hb'))

private theorem sup_read_eq_top (e : E) : ⨆ b, W.read Unit (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩) = ⊤ := by
  refine CompleteValuedLattice.eq_top_of_maximal_value (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := one_sub_chart_comparison_le_exp h ρ e (Real.log ε - ‖e‖ ^ 2 / 2)
  rw [← Real.exp_add, add_sub_cancel, Real.exp_log hε] at h1
  have := (read_weighted_sum_zero W e (Real.log ε - ‖e‖ ^ 2 / 2)).symm.trans_le
    (Con_101.val_le_val_1 (le_iSup (fun b => W.read Unit (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩)) _))
  rw [submodule_diagonal_mass_one h]
  linarith

private theorem inf_read_eq_bot (e : E) : ⨅ b, W.read Unit (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩) = ⊥ := by
  refine CompleteValuedLattice.eq_bot_of_val_nonpos (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := lintegral_weighted_measure_le h ρ e (‖e‖ ^ 2 / 2 - Real.log ε)
  rw [neg_sub, ← Real.exp_add, add_sub_cancel, Real.exp_log hε] at h1
  have := (Con_101.val_le_val_1 (iInf_le (fun b => W.read Unit (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩))
    (‖e‖ ^ 2 / 2 - Real.log ε))).trans_eq (read_weighted_sum_zero W e _)
  linarith

omit h in
private theorem integrable_mul_exp_neg (C : ℝ) :
    IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((Real.GammaIntegral_convergent two_pos).const_mul C)
    (fun a _ => ?_) measurableSet_Ioi
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  ring

private theorem integrable_weighted_positive_tail (e : E) : IntegrableOn (fun a => a * chart_comparison_of_graded_generators ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrable_mul_exp_neg (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (chart_comparison_antitone h ρ e).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have ha' : 0 ≤ a := le_of_lt ha
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha' (chart_comparison_nonneg ρ e a))]
  exact mul_le_mul_of_nonneg_left (lintegral_weighted_measure_le h ρ e a) ha'

private theorem integrable_weighted_negative_tail (e : E) : IntegrableOn (fun a => a * (1 - chart_comparison_of_graded_generators ρ e a)) (Iio 0) := by
  refine Integrable.mono' (IntegrableOn.comp_neg_Iio (c := 0)
    (by simpa using integrable_mul_exp_neg (Real.exp (‖e‖ ^ 2 / 2))))
    (measurable_id.mul (measurable_const.sub (chart_comparison_antitone h ρ e).measurable)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with a ha
  have ha' : a ≤ 0 := le_of_lt ha
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha'
    (sub_nonneg.2 (chart_comparison_le_one h ρ e a))), neg_neg, ← neg_mul]
  exact mul_le_mul_of_nonneg_left (one_sub_chart_comparison_le_exp h ρ e a) (neg_nonneg.2 ha')

theorem complete_filtration_of_bounded_weights (e : E) : IsCompleteFiltration fun b => W.read Unit (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩) := by
  exact ⟨fiber_weight_read_antitone W e, read_eq_inf_below h W e, sup_read_eq_top h W e, inf_read_eq_bot h W e,
    by simp only [read_weighted_sum_zero W]; exact integrable_weighted_positive_tail h e,
    by simp only [read_weighted_sum_zero W, submodule_diagonal_mass_one h W]; exact integrable_weighted_negative_tail h e⟩

def hom_congruence_of_trace_nondegenerate (e : E) : Mri_100 (W.N.Sub Unit) := Mri_100.reindex_bounded_family _ (complete_filtration_of_bounded_weights h W e)

theorem step_eq_read (e : E) (b : ℝ) : (hom_congruence_of_trace_nondegenerate h W e).step b = W.read Unit (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩) := rfl

theorem tail_measure_eq_chart_comparison (e : E) (b : ℝ) : (hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level.real (Ici b) = chart_comparison_of_graded_generators ρ e b :=
  (Mri_100.measure_ici_eq_step _ b).trans (read_weighted_sum_zero W e b)

instance (e : E) : IsProbabilityMeasure (hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level :=
  isProbabilityMeasure_iff_real.2 (by rw [Mri_100.measure_real_univ, submodule_diagonal_mass_one h])

instance (ξ η : E) : IsProbabilityMeasure (Mri_100.theta_add_two_smul (hom_congruence_of_trace_nondegenerate h W ξ) (hom_congruence_of_trace_nondegenerate h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [Mri_100.pair_measure_univ, submodule_diagonal_mass_one h])

end Ari_102.FiniteConfigurations.IntegrableFunctions_3
