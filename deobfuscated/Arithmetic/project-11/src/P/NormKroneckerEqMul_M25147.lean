module

public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
import P.ConeExtension_M28515
import P.ExistsProjectiveDataAtBlowupStage_M94229
import P.InfStepLeSumStep_M77897
import P.FgAdjoinAndIsTranscendenceBasis_M46146

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

structure Fin_102 (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [CompleteValuedLattice L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  cell_univ : cell Set.univ = ⊤
  cell_inter : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  cell_union : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  val_cell : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] Fin_102.fin
namespace Fin_102
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteValuedLattice L] (C : Fin_102 Ω L)
open MetricCone Mri_100
theorem cell_empty : C.cell ∅ = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos_1 (by rw [C.val_cell _ .empty]; simp)
theorem cell_mono_of_ae_le {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  refine Con_101.le_of_rel_nonpos (sub_nonpos.2 ?_)
  rw [← C.cell_inter E F hE hF, C.val_cell E hE, C.val_cell _ (hE.inter hF)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hE using ⟨hE, hω hE⟩
private theorem cell_mono {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.cell_mono_of_ae_le hE hF h.eventuallyLE
private theorem cell_eq_of_ae_eq {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E =ᵐ[C.ν] F) :
    C.cell E = C.cell F := (C.cell_mono_of_ae_le hE hF h.le).antisymm (C.cell_mono_of_ae_le hF hE h.symm.le)
private theorem weight_integral_eq_double_sum : paired_integrals_eq_diagonal L = C.ν.real Set.univ := by rw [paired_integrals_eq_diagonal, ← C.cell_univ, C.val_cell _ .univ]
private theorem cell_disjoint {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.cell_inter E F hE hF, h.inter_eq, C.cell_empty]
theorem cell_compl {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.cell_disjoint hE hE.compl disjoint_compl_right,
    by rw [codisjoint_iff, ← C.cell_union _ _ hE hE.compl, Set.union_compl_self, C.cell_univ]⟩
theorem cell_countable_union {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have mea_102 : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, C.cell (Set.accumulate E n) ≤ ⨆ n, C.cell (E n) := fun n => by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.accumulate_succ, C.cell_union _ _ (mea_102 n) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (Con_101.eq_of_le_of_val_ge (iSup_le fun n => C.cell_mono (hE n) (.iUnion hE) (Set.subset_iUnion E n))
    ?_).symm
  rw [C.val_cell _ (.iUnion hE)]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate)
    fun n => ?_
  exact (C.val_cell _ (mea_102 n)).ge.trans (Con_101.val_mono (finite n))
theorem cell_iinter {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have mea_102 : ∀ n, MeasurableSet (Set.dissipate E n) := fun n => .biInter (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E n) := fun n => by
    induction n with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.dissipate_succ, C.cell_inter _ _ (mea_102 n) (hE _)]
      exact le_inf ih (iInf_le (fun n => C.cell (E n)) _)
  refine Con_101.eq_of_le_of_val_ge (le_iInf fun n => C.cell_mono (.iInter hE) (hE n) (Set.iInter_subset E n)) ?_
  rw [C.val_cell _ (.iInter hE), ← Set.iInter_dissipate]
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (mea_102 n).nullMeasurableSet) Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)) fun n => ?_
  exact (Con_101.val_mono (finite n)).trans (C.val_cell _ (mea_102 n)).le
private theorem complete_filtration_of_mem_lp {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IsCompleteFiltration fun a => C.cell {ω | a ≤ g ω} := by
  refine ExtendedMeasureBounds.antitone_second_moment_bound (fun a b hab => C.cell_mono (hg measurableSet_Ici) (hg measurableSet_Ici)
    fun ω hω => hab.trans hω) (C.ν.map g) ?_ (fun a => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  · rw [map_measureReal_apply hg measurableSet_Ici]
    exact C.val_cell _ (hg measurableSet_Ici)
  · rw [map_measureReal_apply hg .univ]
    exact C.weight_integral_eq_double_sum
theorem complete_reindexed_filtration (f : Lp ℝ 2 C.ν) :
    IsCompleteFiltration fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.complete_filtration_of_mem_lp (Lp.aestronglyMeasurable f).measurable_mk
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
def norm_kronecker_eq_mul (f : Lp ℝ 2 C.ν) : Mri_100 L := Mri_100.reindex_bounded_family (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.complete_reindexed_filtration f)
theorem coordinate_relation_bound (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.norm_kronecker_eq_mul f).step a = C.cell {ω | a ≤ g ω} := by
  refine C.cell_eq_of_ae_eq ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici) (hg measurableSet_Ici) ?_
  filter_upwards [h, (Lp.aestronglyMeasurable f).ae_eq_mk] with ω h₁ h₂
  exact congrArg (a ≤ ·) (h₂.symm.trans h₁)
private theorem hom_congruence_of_trace_nondegenerate {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} := hg measurableSet_Ici
private theorem differential_cover_transform (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).measurable_mk, (Lp.aestronglyMeasurable f).ae_eq_mk⟩
private theorem ae_measurable_integral_profile_pair (f g : Lp ℝ 2 C.ν) : AEMeasurable (fun ω => (f ω, g ω)) C.ν :=
  (Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable
theorem joint_measure_as_pushforward (f g : Lp ℝ 2 C.ν) : theta_add_two_smul (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf, lie_generators_eq_smul⟩ := C.differential_cover_transform f
  obtain ⟨g', hg, eg⟩ := C.differential_cover_transform g
  rw [Measure.map_congr (lie_generators_eq_smul.prodMk eg)]
  refine joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  rw [map_measureReal_apply (hf.prodMk hg) (measurableSet_Ici.prod measurableSet_Ici), C.coordinate_relation_bound f hf lie_generators_eq_smul,
    C.coordinate_relation_bound g hg eg, ← C.cell_inter _ _ (hom_congruence_of_trace_nondegenerate hf a) (hom_congruence_of_trace_nondegenerate hg b), C.val_cell _ ((hom_congruence_of_trace_nondegenerate hf a).inter (hom_congruence_of_trace_nondegenerate hg b))]
  rfl
theorem kronecker_distribution_eq_map (f : Lp ℝ 2 C.ν) : (C.norm_kronecker_eq_mul f).exists_computable_theta_level = C.ν.map f := by
  rw [exists_computable_theta_level, joint_measure_as_pushforward, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (C.ae_measurable_integral_profile_pair f f)]
  rfl
theorem isometry_function_embedding : Isometry C.norm_kronecker_eq_mul := by
  refine .of_dist_eq fun f g => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [frame_dist_sq_eq_integral, joint_measure_as_pushforward, integral_map (C.ae_measurable_integral_profile_pair f g) (by fun_prop), dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
theorem zero_backward_orbit : C.norm_kronecker_eq_mul 0 = 0 := by
  ext a
  rw [C.coordinate_relation_bound 0 measurable_zero (Lp.coeFn_zero ..), zero_step]
  split_ifs with h <;> simp [h, C.cell_univ, C.cell_empty]
private theorem inner_preserving_and_nonneg_homogeneous (f g : Lp ℝ 2 C.ν) : C.norm_kronecker_eq_mul (f + g) = C.norm_kronecker_eq_mul f ⊞₂ C.norm_kronecker_eq_mul g ∧
    matrix_family_bilinear_form (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.norm_kronecker_eq_mul ((a : ℝ) • f) = a • C.norm_kronecker_eq_mul f :=
  cone_extension (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isometry_function_embedding.dist_eq v w) C.zero_backward_orbit trivial trivial
theorem second_derivative_add (f g : Lp ℝ 2 C.ν) : C.norm_kronecker_eq_mul (f + g) = C.norm_kronecker_eq_mul f ⊞₂ C.norm_kronecker_eq_mul g := (C.inner_preserving_and_nonneg_homogeneous f g).1
theorem kronecker_norm_nonneg_smul (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.norm_kronecker_eq_mul ((c : ℝ) • f) = c • C.norm_kronecker_eq_mul f := (C.inner_preserving_and_nonneg_homogeneous f f).2.2 c
theorem bilinear_form_eq_inner (f g : Lp ℝ 2 C.ν) : matrix_family_bilinear_form (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul g) = inner ℝ f g := (C.inner_preserving_and_nonneg_homogeneous f g).2.1
theorem compatible_pair_neg (f : Lp ℝ 2 C.ν) : compatible_ring_filtrations (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul (-f)) := by
  rw [compatible_ring_filtrations, ← second_derivative_add, add_neg_cancel, zero_backward_orbit]
theorem weighted_condition_neg_pair (f g : Lp ℝ 2 C.ν) : weighted_witt_matrix_condition (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul (-f)) (C.norm_kronecker_eq_mul g) :=
  ((C.compatible_pair_neg f).filtration_split_iff _).2 (by rw [bilinear_form_eq_inner, bilinear_form_eq_inner, inner_neg_right, add_neg_cancel])
def filtration_pair_compatible_1 (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem cell_compatible_of_measurable {E : Set Ω} (hE : MeasurableSet E) : C.filtration_pair_compatible_1 (C.cell E) := fun F hF => by
  rw [← C.cell_inter E F hE hF, ← C.cell_inter E _ hE hF.compl, ← C.cell_union _ _ (hE.inter hF) (hE.inter hF.compl),
    Set.inter_union_compl]
private theorem forall_truncated_iff_no_counterexample (S : L) {E : Set Ω} (hE : MeasurableSet E) :
    S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ ↔ val S ≤ val (S ⊓ C.cell E) + val (S ⊓ C.cell Eᶜ) :=
  ExtendedMeasureBounds.forall_truncated_iff_no_counterexample (C.cell_compl hE).disjoint S
private theorem cell_value_le_split_sum {S : L} {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : S = S ⊓ C.cell F ⊔ S ⊓ C.cell Fᶜ) :
    val (S ⊓ C.cell E) ≤ val (S ⊓ C.cell (E ∩ F)) + val (S ⊓ C.cell (E ∩ Fᶜ)) := by
  rw [C.cell_inter E F hE hF, C.cell_inter E _ hE hF.compl, ← inf_assoc, ← inf_assoc, ← C.forall_truncated_iff_no_counterexample _ hF]
  exact ExtendedMeasureBounds.inf_decomposition_of_disjoint (C.cell_compl hF).disjoint h (C.cell_compatible_of_measurable hE F hF)
private theorem val_inf_cell_union (S : L) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : val (S ⊓ C.cell E) + val (S ⊓ C.cell F) ≤ val (S ⊓ C.cell (E ∪ F)) := by
  rw [C.cell_union E F hE hF]
  exact ExtendedMeasureBounds.val_inf_supermodular (C.cell_disjoint hE hF h) S
private theorem exists_measure_of_compatible_cell {S : L} (h : C.filtration_pair_compatible_1 S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  have le : ∀ E, MeasurableSet E → val (S ⊓ C.cell E) ≤ C.ν.real E :=
    fun E hE => (Con_101.val_mono inf_le_right).trans (C.val_cell E hE).le
  obtain ⟨μ, _, hμ⟩ := exists_measure_of_dominated_additive_function C.ν (fun E => val (S ⊓ C.cell E)) (fun _ _ => CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _) le
    fun E F hE hF disjoint_span_image_1 => by
      refine le_antisymm ?_ (C.val_inf_cell_union S hE hF disjoint_span_image_1)
      have := C.cell_value_le_split_sum (hE.union hF) hE (h E hE)
      rwa [Set.union_inter_cancel_left, ← Set.sdiff_eq, Set.union_sdiff_cancel_left disjoint_span_image_1.le_bot] at this
  refine ⟨μ, Measure.le_iff.2 fun E hE => ?_, hμ⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hμ E hE).le.trans (le E hE))
private theorem pairing_eq_integral {S : L} {μ : Measure Ω} (le : μ ≤ C.ν)
    (hμ : ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E)) (f : Lp ℝ 2 C.ν) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) (C.norm_kronecker_eq_mul f) = ∫ ω, f ω ∂μ := by
  have := isFiniteMeasure_of_le C.ν le
  obtain ⟨g, hg, e⟩ := C.differential_cover_transform f
  have law : (exists_residue_specialization ⊥ S (C.norm_kronecker_eq_mul f)).exists_computable_theta_level = μ.map g := mee_100 _ fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, CompleteValuedLattice.interval_value_formula, quotient_filtration_step, CompleteValuedLattice.val_bot, sub_zero, sup_bot_eq,
      C.coordinate_relation_bound f hg e, inf_comm]
    exact hμ _ (hom_congruence_of_trace_nondegenerate hg a)
  have mean := specialization_value_eq_pairing_sub ⊥ S (C.norm_kronecker_eq_mul f)
  rw [residual_bot, bilinear_form_zero_left, sub_zero, Mri_100.mul_volume_ball_le_lintegral_of_circle_average, law, integral_map hg.aemeasurable (by fun_prop)] at mean
  rw [← mean]
  exact integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_eq e).symm
theorem com_101 (S : L) : C.filtration_pair_compatible_1 S ↔ ∀ f, Mri_100.filtration_pair_compatible_1 (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul (-f)) S := by
  refine ⟨fun h f => ?_, fun h E hE => ?_⟩
  · obtain ⟨μ, le, hμ⟩ := C.exists_measure_of_compatible_cell h
    rw [Mri_100.filtration_pair_compatible_1, C.pairing_eq_integral le hμ, C.pairing_eq_integral le hμ,
      integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_le (Lp.coeFn_neg f))]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  · let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top _ _) 1
    have mea_102 : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have lie_generators_eq_smul : f =ᵐ[C.ν] E.indicator fun _ => 1 := indicatorConstLp_coeFn
    have atom : (C.norm_kronecker_eq_mul f).exists_computable_theta_level {1 / 2} = 0 := by
      rw [kronecker_distribution_eq_map, Measure.map_congr lie_generators_eq_smul, Measure.map_apply mea_102 (measurableSet_singleton _)]
      refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
      by_cases h : ω ∈ E <;> norm_num [h] at hω
    have cut := ((C.compatible_pair_neg f).com_101 S).1 (h f) _ atom
    rw [C.coordinate_relation_bound f mea_102 lie_generators_eq_smul, C.coordinate_relation_bound (-f) mea_102.neg ((Lp.coeFn_neg f).trans lie_generators_eq_smul.neg)] at cut
    convert cut using 4 <;> ext ω <;> by_cases h : ω ∈ E <;> norm_num [h]
private theorem compatible_step_of_filtration_sum {z : Mri_100 L} (h : ∀ a, C.filtration_pair_compatible_1 (z.step a)) (f : Lp ℝ 2 C.ν) (a : ℝ) :
    C.filtration_pair_compatible_1 ((z ⊞₂ C.norm_kronecker_eq_mul f).step a) :=
  (C.com_101 _).2 fun k =>
    (C.compatible_pair_neg k).weighted_matrix_condition_add_2 (fun b => (C.com_101 _).1 (h b) k) (C.weighted_condition_neg_pair k f) a
section PairedFrameCondition
variable {z : Mri_100 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h_measurable_19 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h_measurable_19 hg eg
private theorem distribution_smul_add_eq_map : (z ⊞₂ C.norm_kronecker_eq_mul g).exists_computable_theta_level = μ.map fun p => p.2 + g' p.1 := by
  have pair : theta_add_two_smul z (C.norm_kronecker_eq_mul g) = μ.map fun p => (p.2, g' p.1) := joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.coordinate_relation_bound g hg eg, inf_comm,
      ← h_measurable_19 _ _ (hom_congruence_of_trace_nondegenerate hg b)]
    exact congrArg _ (Set.ext fun p => and_comm)
  rw [theta_level_add_eq_map, pair, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
private theorem measure_shifted_tail_le_step (h : ∀ a, C.filtration_pair_compatible_1 (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.norm_kronecker_eq_mul g).step b) := by
  have below : ∀ δ > 0, μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.norm_kronecker_eq_mul g).step (b - δ)) := by
    intro δ hδ
    obtain ⟨m, le, hm⟩ := C.exists_measure_of_compatible_cell (C.compatible_step_of_filtration_sum h g (b - δ))
    have := isFiniteMeasure_of_le C.ν le
    have dyadic_power_le_rpow := ExtendedMeasureBounds.measure_shifted_tail_le (μ := μ) (ν := m) hg (b := b - δ) hδ (fun s F hF hs => ?_) hE
    · rw [sub_add_cancel] at dyadic_power_le_rpow
      rw [inf_comm, ← hm E hE]
      exact ENNReal.toReal_mono (measure_ne_top _ _) dyadic_power_le_rpow
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((h_measurable_19 F _ hF).le.trans ?_)
    refine le_trans (Con_101.val_mono (le_inf ?_ inf_le_left)) (hm F hF).ge
    have add := inf_step_le_sum_step_1 z (C.norm_kronecker_eq_mul g) (b - δ - s) s
    rw [sub_add_cancel, C.coordinate_relation_bound g hg eg] at add
    exact (le_inf inf_le_right (inf_le_left.trans (C.cell_mono hF (hom_congruence_of_trace_nondegenerate hg s) hs))).trans add
  have lim := ((ExtendedMeasureBounds.tendsto_measure_closed_ray_from_left (ρ := (z ⊞₂ C.norm_kronecker_eq_mul g).exists_computable_theta_level) b).sub_const
    (val ((z ⊞₂ C.norm_kronecker_eq_mul g).step b))).const_add (val (C.cell E ⊓ (z ⊞₂ C.norm_kronecker_eq_mul g).step b))
  simp only [measure_ici_eq_step, sub_self, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have pos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  linarith [below _ pos, Con_101.inf_val_sub_le (C.cell E) ((z ⊞₂ C.norm_kronecker_eq_mul g).anti (sub_le_self b pos.le))]
private theorem measure_tail_eq_cell_inf (h : ∀ a, C.filtration_pair_compatible_1 (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.norm_kronecker_eq_mul g).step b) := by
  have sum : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have inside := C.measure_shifted_tail_le_step h_measurable_19 g hg eg h hE b
  have finite_exceptional_primes_1 := C.measure_shifted_tail_le_step h_measurable_19 g hg eg h hE.compl b
  have parts := (ExtendedMeasureBounds.val_inf_supermodular (C.cell_compl hE).disjoint ((z ⊞₂ C.norm_kronecker_eq_mul g).step b)).trans
    (Con_101.val_mono inf_le_left)
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {p | b ≤ p.2 + g' p.1}) (measurable_fst hE)
  rw [← measure_ici_eq_step, C.distribution_smul_add_eq_map h_measurable_19 g hg eg, map_measureReal_apply sum measurableSet_Ici, inf_comm _ (C.cell E),
    inf_comm _ (C.cell Eᶜ)] at parts
  rw [Set.sdiff_eq, Set.inter_comm, Set.inter_comm _ (_ᶜ)] at split
  exact le_antisymm inside (le_of_add_le_add_right (parts.trans (split.ge.trans (add_le_add le_rfl finite_exceptional_primes_1))))
end PairedFrameCondition
theorem exists_joint_measure_of_steps {z : Mri_100 L} (h : ∀ a, C.filtration_pair_compatible_1 (z.step a)) : ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.exists_computable_theta_level ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, theta_add_two_smul (C.norm_kronecker_eq_mul f) (z ⊞₂ C.norm_kronecker_eq_mul g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m le hm using fun a => C.exists_measure_of_compatible_cell (h a)
  have := fun a => isFiniteMeasure_of_le C.ν (le a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hm b E hE).le.trans ((Con_101.val_mono (inf_le_inf_right _ (z.anti hab))).trans (hm a E hE).ge))
  obtain ⟨μ, fst, hμ⟩ := ExtendedMeasureBounds.exists_measure_with_marginals le anti (ρ := z.exists_computable_theta_level)
    (fun a => by rw [hm a _ .univ, C.cell_univ, inf_top_eq, measure_ici_eq_step]) (by rw [measure_real_univ, C.weight_integral_eq_double_sum])
  have fin : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, fst]
    exact measure_lt_top _ _⟩
  have h_measurable_19 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) := fun E a hE => by
    rw [Measure.real, hμ E a hE, inf_comm]
    exact hm a E hE
  refine ⟨μ, fin, fst, (mee_100 z fun a => ?_).symm, h_measurable_19, fun f g => ?_⟩
  · rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod, h_measurable_19 _ _ .univ, C.cell_univ,
      top_inf_eq]
  obtain ⟨f', hf, lie_generators_eq_smul⟩ := C.differential_cover_transform f
  obtain ⟨g', hg, eg⟩ := C.differential_cover_transform g
  have e : (fun p : Ω × ℝ => (f p.1, p.2 + g p.1)) =ᵐ[μ] fun p => (f' p.1, p.2 + g' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, f ω = f' ω ∧ g ω = g' ω by rw [fst]; exact lie_generators_eq_smul.and eg)] with p hp
    rw [hp.1, hp.2]
  rw [Measure.map_congr e]
  refine joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.coordinate_relation_bound f hf lie_generators_eq_smul]
  exact C.measure_tail_eq_cell_inf h_measurable_19 g hg eg h (hom_congruence_of_trace_nondegenerate hf a) b
theorem compatible_filtration_add {z : Mri_100 L} (h : ∀ a, C.filtration_pair_compatible_1 (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.norm_kronecker_eq_mul f ⊞₂ C.norm_kronecker_eq_mul g = z ⊞₂ C.norm_kronecker_eq_mul (f + g) ∧ ∀ a, C.filtration_pair_compatible_1 ((z ⊞₂ C.norm_kronecker_eq_mul f).step a) :=
  ⟨by rw [(C.compatible_pair_neg g).independent_sum_assoc (fun a => (C.com_101 _).1 (h a) g) (C.weighted_condition_neg_pair g f), second_derivative_add],
    C.compatible_step_of_filtration_sum h f⟩
def map_cell_measure {L' : Type*} [CompleteValuedLattice L'] (φ : BoundedLatticeHom L L') (wed_100 : ∀ a, val (φ a) = val a) : Fin_102 Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  cell_univ := by rw [C.cell_univ]; exact φ.map_top'
  cell_inter E F hE hF := by rw [C.cell_inter E F hE hF]; exact φ.map_inf' _ _
  cell_union E F hE hF := by rw [C.cell_union E F hE hF]; exact φ.map_sup' _ _
  val_cell E hE := by rw [wed_100, C.val_cell E hE]
def exi_108 {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : Fin_102 Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  cell_univ := C.cell_univ
  cell_inter E F hE hF := C.cell_inter _ _ (hπ hE) (hπ hF)
  cell_union E F hE hF := C.cell_union _ _ (hπ hE) (hπ hF)
  val_cell E hE := by rw [C.val_cell _ (hπ hE), map_measureReal_apply hπ hE]
end Fin_102

end Ari_102
