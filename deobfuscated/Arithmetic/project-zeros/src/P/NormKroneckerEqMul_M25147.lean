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
private theorem eq_of_le_of_val_ge_1 {a b : L} (h : a ≤ b) (wed_100 : val b ≤ val a) : a = b :=
  (lt_or_eq_of_le h).resolve_left fun hl => absurd wed_100 (not_le.2 (Con_101.strict hl))

theorem cell_empty : C.cell ∅ = ⊥ :=
  (eq_of_le_of_val_ge_1 bot_le (by rw [C.val_cell _ .empty, measureReal_empty, CompleteValuedLattice.val_bot])).symm

private theorem cell_mono {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : C.cell E ≤ C.cell F :=
  inf_eq_left.1 (by rw [← C.cell_inter E F hE hF, Set.inter_eq_left.2 h])

theorem cell_mono_of_ae_le {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  rw [← inf_eq_left, ← C.cell_inter E F hE hF]
  exact eq_of_le_of_val_ge_1 (C.cell_mono (hE.inter hF) hE Set.inter_subset_left) (by
    rw [C.val_cell _ hE, C.val_cell _ (hE.inter hF)]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (h.mono fun _ h1 h2 => ⟨h2, h1 h2⟩)))

private theorem cell_eq_of_ae_eq {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E =ᵐ[C.ν] F) : C.cell E = C.cell F :=
  le_antisymm (C.cell_mono_of_ae_le hE hF h.le) (C.cell_mono_of_ae_le hF hE h.symm.le)

private theorem weight_integral_eq_double_sum : paired_integrals_eq_diagonal L = C.ν.real Set.univ := by
  rw [paired_integrals_eq_diagonal, ← C.cell_univ, C.val_cell _ MeasurableSet.univ]

private theorem cell_disjoint {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.cell_inter E F hE hF, Set.disjoint_iff_inter_eq_empty.1 h, C.cell_empty]

theorem cell_compl {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.cell_disjoint hE hE.compl disjoint_compl_right, codisjoint_iff.2 (by
    rw [← C.cell_union _ _ hE hE.compl, Set.union_compl_self, C.cell_univ])⟩

private theorem measurable_set_accumulate {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (k : ℕ) : MeasurableSet (Set.accumulate E k) :=
  .biUnion (Set.to_countable _) fun i _ => hE i

theorem cell_countable_union {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have hU := MeasurableSet.iUnion hE
  have step : ∀ k, C.cell (Set.accumulate E k) ≤ ⨆ n, C.cell (E n) := by
    intro k
    induction k with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ k ih =>
      rw [Set.accumulate_succ, C.cell_union _ _ (measurable_set_accumulate hE k) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (eq_of_le_of_val_ge_1 (iSup_le fun n => C.cell_mono (hE n) hU (Set.subset_iUnion E n)) ?_).symm
  rw [C.val_cell _ hU]
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iUnion_accumulate (μ := C.ν) (s := E))
  exact le_of_tendsto' t fun k => (C.val_cell _ (measurable_set_accumulate hE k)).symm.trans_le
    (Con_101.strict.monotone (step k))

theorem cell_iinter {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have hI := MeasurableSet.iInter hE
  have hD : ∀ k, MeasurableSet (Set.dissipate E k) := fun k =>
    .biInter (Set.to_countable _) fun i _ => hE i
  have step : ∀ k, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E k) := by
    intro k
    induction k with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le _ 0
    | succ k ih =>
      rw [Set.dissipate_succ, C.cell_inter _ _ (hD k) (hE _)]
      exact le_inf ih (iInf_le _ _)
  refine eq_of_le_of_val_ge_1 (le_iInf fun n => C.cell_mono hI (hE n) (Set.iInter_subset E n)) ?_
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iInter_atTop (μ := C.ν) (fun k => (hD k).nullMeasurableSet)
      Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)
  rw [Set.iInter_dissipate] at t
  rw [C.val_cell _ hI]
  exact ge_of_tendsto' t fun k => (Con_101.strict.monotone (step k)).trans_eq (C.val_cell _ (hD k))

private theorem hom_congruence_of_trace_nondegenerate {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} :=
  measurableSet_le measurable_const hg

private theorem integrable_on_weighted_tail {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IntegrableOn (fun a => a * C.ν.real {ω | a ≤ g ω}) (Set.Ioi 0) := by
  have hmeas : Measurable fun a : ℝ => a * C.ν.real {ω | a ≤ g ω} :=
    measurable_id.mul (Antitone.measurable fun a b hab =>
      measureReal_mono (fun ω hω => le_trans hab hω))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul C.ν (f := fun ω => max (g ω) 0)
    (Filter.Eventually.of_forall fun ω => le_max_right _ _) (hg.max measurable_const).aemeasurable
    two_pos
  have fin : ∫⁻ ω, ENNReal.ofReal (max (g ω) 0 ^ (2 : ℝ)) ∂C.ν < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) h.integrable_sq.hasFiniteIntegral
    rw [Real.rpow_two, Real.enorm_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      rcases le_total (g ω) 0 with hω | hω <;> simp [hω, sq_nonneg])
  rw [lc] at fin
  have e : ∫⁻ t in Set.Ioi 0, C.ν {a | t ≤ max (g a) 0} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
      ∫⁻ t in Set.Ioi 0, C.ν {ω | t ≤ g ω} * ENNReal.ofReal t := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    norm_num [le_max_iff, not_le.2 (Set.mem_Ioi.1 ht)]
  have iterate_growth_of_polynomial_relation := ENNReal.lt_top_of_mul_ne_top_right fin.ne (ENNReal.ofReal_pos.2 two_pos).ne'
  rw [e] at iterate_growth_of_polynomial_relation
  refine (le_of_eq ?_).trans_lt iterate_growth_of_polynomial_relation
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : 0 ≤ t := (Set.mem_Ioi.1 ht).le
  rw [Real.enorm_of_nonneg (mul_nonneg ht' measureReal_nonneg), ENNReal.ofReal_mul ht',
    ofReal_measureReal (measure_ne_top _ _), mul_comm]

private theorem complete_filtration_of_mem_lp {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IsCompleteFiltration fun a => C.cell {ω | a ≤ g ω} := by
  have lv := hom_congruence_of_trace_nondegenerate hg
  refine ⟨fun a b hab => C.cell_mono (lv b) (lv a) fun ω hω => le_trans hab hω, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a
    refine le_antisymm
      (le_iInf₂ fun b hb => C.cell_mono (lv a) (lv b) fun ω hω => le_trans (le_of_lt hb) hω) ?_
    have e : {ω | a ≤ g ω} = ⋂ n : ℕ, {ω | a - 1 / ((n : ℝ) + 1) ≤ g ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h n => (sub_le_self _ Nat.one_div_pos_of_nat.le).trans h, le_of_tendsto' (by
        simpa using (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat)⟩
    rw [e, C.cell_iinter fun n => lv _]
    exact le_iInf fun n => iInf₂_le _
      (by simp only [Set.mem_Iio]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  · refine top_unique ?_
    rw [← C.cell_univ,
      ← (Set.iUnion_eq_univ_iff (f := fun n : ℕ => {ω | -(n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_ge (-g ω)).imp fun _ hn => neg_le.1 hn, C.cell_countable_union fun n => lv _]
    exact iSup_le fun n => le_iSup (fun a => C.cell {ω | a ≤ g ω}) _
  · refine bot_unique ?_
    rw [← C.cell_empty,
      ← (Set.iInter_eq_empty_iff (f := fun n : ℕ => {ω | (n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_gt (g ω)).imp fun _ hn => not_le.2 hn, C.cell_iinter fun n => lv _]
    exact le_iInf fun n => iInf_le (fun a => C.cell {ω | a ≤ g ω}) _
  · exact (C.integrable_on_weighted_tail hg h).congr_fun (fun a _ => by rw [C.val_cell _ (lv a)])
      measurableSet_Ioi
  · have hG := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2
        (C.integrable_on_weighted_tail (g := fun ω => -g ω) hg.neg h.neg)
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext; simp] at hG
    have wed_100 : Antitone fun a => val (C.cell {ω | a ≤ g ω}) := fun a b hab =>
      Con_101.strict.monotone (C.cell_mono (lv b) (lv a) fun ω hω => le_trans hab hω)
    refine Integrable.mono hG
      (measurable_id.mul (measurable_const.sub wed_100.measurable)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2 (Filter.Eventually.of_forall fun a _ => ?_))
    have e : paired_integrals_eq_diagonal L - val (C.cell {ω | a ≤ g ω}) = C.ν.real {ω | a ≤ g ω}ᶜ := by
      rw [C.weight_integral_eq_double_sum, C.val_cell _ (lv a), measureReal_compl (lv a)]
    simp only [Function.comp_apply, e, norm_mul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω (hω : ¬ a ≤ g ω) =>
      show -a ≤ -g ω from neg_le_neg (not_le.1 hω).le) (abs_nonneg a)

theorem complete_reindexed_filtration (f : Lp ℝ 2 C.ν) :
    IsCompleteFiltration fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.complete_filtration_of_mem_lp (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)

def norm_kronecker_eq_mul (f : Lp ℝ 2 C.ν) : Mri_100 L :=
  Mri_100.reindex_bounded_family (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.complete_reindexed_filtration f)

theorem coordinate_relation_bound (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.norm_kronecker_eq_mul f).step a = C.cell {ω | a ≤ g ω} :=
  C.cell_eq_of_ae_eq (hom_congruence_of_trace_nondegenerate (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable a) (hom_congruence_of_trace_nondegenerate hg a)
    (((Lp.aestronglyMeasurable f).ae_eq_mk.symm.trans h).mono fun _ hω => congrArg (a ≤ ·) hω)

private theorem differential_cover_transform (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable,
    (Lp.aestronglyMeasurable f).ae_eq_mk⟩

theorem joint_measure_as_pushforward (f g : Lp ℝ 2 C.ν) : theta_add_two_smul (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf', lie_generators_eq_smul⟩ := C.differential_cover_transform f
  obtain ⟨g', hg', eg⟩ := C.differential_cover_transform g
  rw [Measure.map_congr (lie_generators_eq_smul.prodMk eg)]
  refine joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  rw [map_measureReal_apply (hf'.prodMk hg') (measurableSet_Ici.prod measurableSet_Ici),
    C.coordinate_relation_bound f hf' lie_generators_eq_smul, C.coordinate_relation_bound g hg' eg, ← C.cell_inter _ _ (hom_congruence_of_trace_nondegenerate hf' a) (hom_congruence_of_trace_nondegenerate hg' b),
    C.val_cell _ ((hom_congruence_of_trace_nondegenerate hf' a).inter (hom_congruence_of_trace_nondegenerate hg' b))]
  rfl

theorem kronecker_distribution_eq_map (f : Lp ℝ 2 C.ν) : (C.norm_kronecker_eq_mul f).exists_computable_theta_level = C.ν.map f := by
  obtain ⟨f', hf', lie_generators_eq_smul⟩ := C.differential_cover_transform f
  rw [Measure.map_congr lie_generators_eq_smul]
  refine mee_100 _ fun a => ?_
  rw [map_measureReal_apply hf' measurableSet_Ici, C.coordinate_relation_bound f hf' lie_generators_eq_smul, C.val_cell _ (hom_congruence_of_trace_nondegenerate hf' a)]
  rfl

theorem isometry_function_embedding : Isometry C.norm_kronecker_eq_mul := by
  refine Isometry.of_dist_eq fun f g => ?_
  obtain ⟨f', hf', lie_generators_eq_smul⟩ := C.differential_cover_transform f
  obtain ⟨g', hg', eg⟩ := C.differential_cover_transform g
  have h1 : dist (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul g) ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [frame_dist_sq_eq_integral, joint_measure_as_pushforward, Measure.map_congr (lie_generators_eq_smul.prodMk eg),
      integral_map (hf'.prodMk hg').aemeasurable
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) ^ 2).aestronglyMeasurable]
  have h2 : dist f g ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g, lie_generators_eq_smul, eg] with ω h hf hg
    rw [h, Pi.sub_apply, hf, hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)

theorem zero_backward_orbit : C.norm_kronecker_eq_mul 0 = 0 := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [C.coordinate_relation_bound 0 (measurable_zero) (Lp.coeFn_zero ℝ 2 C.ν) a, Mri_100.zero_step]
  split_ifs with h <;> simp [h, C.cell_univ, C.cell_empty]

private theorem inner_preserving_and_nonneg_homogeneous (f g : Lp ℝ 2 C.ν) : C.norm_kronecker_eq_mul (f + g) = C.norm_kronecker_eq_mul f ⊞₂ C.norm_kronecker_eq_mul g ∧
    matrix_family_bilinear_form (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.norm_kronecker_eq_mul ((a : ℝ) • f) = a • C.norm_kronecker_eq_mul f :=
  MetricCone.cone_extension (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isometry_function_embedding.dist_eq v w) C.zero_backward_orbit trivial trivial

theorem second_derivative_add (f g : Lp ℝ 2 C.ν) : C.norm_kronecker_eq_mul (f + g) = C.norm_kronecker_eq_mul f ⊞₂ C.norm_kronecker_eq_mul g := (C.inner_preserving_and_nonneg_homogeneous f g).1

theorem kronecker_norm_nonneg_smul (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.norm_kronecker_eq_mul ((c : ℝ) • f) = c • C.norm_kronecker_eq_mul f :=
  (C.inner_preserving_and_nonneg_homogeneous f f).2.2 c

theorem bilinear_form_eq_inner (f g : Lp ℝ 2 C.ν) : matrix_family_bilinear_form (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul g) = inner ℝ f g := (C.inner_preserving_and_nonneg_homogeneous f g).2.1

theorem compatible_pair_neg (f : Lp ℝ 2 C.ν) : compatible_ring_filtrations (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul (-f)) := by
  change C.norm_kronecker_eq_mul f ⊞₂ C.norm_kronecker_eq_mul (-f) = 0
  rw [← C.second_derivative_add, add_neg_cancel, C.zero_backward_orbit]

def filtration_pair_compatible_1 (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem cell_compatible_of_measurable {E : Set Ω} (hE : MeasurableSet E) : C.filtration_pair_compatible_1 (C.cell E) := fun F hF => by
  rw [← C.cell_inter _ _ hE hF, ← C.cell_inter _ _ hE hF.compl,
    ← C.cell_union _ _ (hE.inter hF) (hE.inter hF.compl), Set.inter_union_compl]

private theorem val_inf_cell_union {S : L} (h : C.filtration_pair_compatible_1 S) {E F : Set Ω} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hd : Disjoint E F) :
    val (S ⊓ C.cell (E ∪ F)) = val (S ⊓ C.cell E) + val (S ⊓ C.cell F) := by
  have hU := hE.union hF
  have upper_half_plane_twist : Eᶜ ∩ (E ∪ F) = F := by
    rw [Set.inter_union_distrib_left, Set.compl_inter_self, Set.empty_union,
      Set.inter_eq_right.2 hd.subset_compl_left]
  have e1 : S ⊓ C.cell (E ∪ F) = S ⊓ C.cell E ⊔ S ⊓ C.cell F := by
    conv_lhs => rw [h E hE]
    rw [sup_inf_assoc_of_le _ (inf_le_right.trans (C.cell_mono hE hU Set.subset_union_left)),
      inf_assoc,
      ← C.cell_inter _ _ hE.compl hU, upper_half_plane_twist]
  have m := Con_101.sym_101 (S ⊓ C.cell E) (S ⊓ C.cell F)
  have hb : S ⊓ C.cell E ⊓ (S ⊓ C.cell F) = ⊥ :=
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans
      (disjoint_iff.1 (C.cell_disjoint hE hF hd)).le)
  rw [hb, CompleteValuedLattice.val_bot] at m
  rw [e1]
  linarith

private theorem measure_le_of_comparison {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {μ' : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {E : Set α} {F : Set β}
    (h : μ.real E ≤ μ'.real F) : μ E ≤ μ' F :=
  (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h

private theorem exists_measure_of_compatible_cell {S : L} (h : C.filtration_pair_compatible_1 S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  obtain ⟨μ, hfin, hμ⟩ := exists_measure_of_dominated_additive_function C.ν (fun E => val (S ⊓ C.cell E))
    (fun I _ => padic_val_rat_nonneg_of_abs_le_one _)
    (fun I hI => by rw [← C.val_cell _ hI]; exact Con_101.strict.monotone inf_le_right)
    (fun E F hE hF hd => C.val_inf_cell_union h hE hF hd)
  refine ⟨μ, Measure.le_iff.2 fun E hE => measure_le_of_comparison ?_, hμ⟩
  rw [hμ E hE, ← C.val_cell _ hE]
  exact Con_101.strict.monotone inf_le_right

theorem com_101 (S : L) : C.filtration_pair_compatible_1 S ↔ ∀ f, Mri_100.filtration_pair_compatible_1 (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul (-f)) S := by
  constructor
  · intro h f
    obtain ⟨f', hf', lie_generators_eq_smul⟩ := C.differential_cover_transform f
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -f' ω :=
      (Lp.coeFn_neg f).trans (lie_generators_eq_smul.mono fun ω hω => by simp [hω])
    refine ((C.compatible_pair_neg f).com_101 S).2 fun a ha => ?_
    have hE := hom_congruence_of_trace_nondegenerate hf' a
    have h0 : C.ν (f' ⁻¹' {a}) = 0 := by
      rwa [C.kronecker_distribution_eq_map, Measure.map_congr lie_generators_eq_smul, Measure.map_apply hf' (measurableSet_singleton a)] at ha
    have e : C.cell {ω | -a ≤ -f' ω} = C.cell {ω | a ≤ f' ω}ᶜ :=
      C.cell_eq_of_ae_eq (hom_congruence_of_trace_nondegenerate hf'.neg _) hE.compl ((measure_eq_zero_iff_ae_notMem.1 h0).mono
        fun ω hω => propext (by simp at hω ⊢; grind))
    rw [C.coordinate_relation_bound f hf' lie_generators_eq_smul, C.coordinate_relation_bound (-f) (g := fun ω => -f' ω) hf'.neg en, e]
    exact h _ hE
  · intro h E hE
    let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top C.ν E) (1 : ℝ)
    have lie_generators_eq_smul : f =ᵐ[C.ν] E.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
    have hm : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -E.indicator (fun _ => (1 : ℝ)) ω :=
      (Lp.coeFn_neg f).trans (lie_generators_eq_smul.mono fun ω hω => by simp [hω])
    have k := ((C.compatible_pair_neg f).com_101 S).1 (h f) (1 / 2) (by
      rw [C.kronecker_distribution_eq_map, Measure.map_congr lie_generators_eq_smul, Measure.map_apply hm (measurableSet_singleton _)]
      convert measure_empty (μ := C.ν)
      ext ω
      by_cases hω : ω ∈ E <;> norm_num [hω])
    rw [C.coordinate_relation_bound f hm lie_generators_eq_smul,
      C.coordinate_relation_bound (-f) (g := fun ω => -E.indicator (fun _ => (1 : ℝ)) ω) hm.neg en] at k
    convert k using 4 <;> ext ω <;> by_cases hω : ω ∈ E <;> norm_num [hω]

theorem weighted_condition_neg_pair (f g : Lp ℝ 2 C.ν) : weighted_witt_matrix_condition (C.norm_kronecker_eq_mul f) (C.norm_kronecker_eq_mul (-f)) (C.norm_kronecker_eq_mul g) := fun a => by
  obtain ⟨g', hg', eg⟩ := C.differential_cover_transform g
  rw [C.coordinate_relation_bound g hg' eg]
  exact (C.com_101 _).1 (C.cell_compatible_of_measurable (hom_congruence_of_trace_nondegenerate hg' a)) f
private theorem compatible_step_of_filtration_sum {z : Mri_100 L} (h : ∀ a, C.filtration_pair_compatible_1 (z.step a)) (f : Lp ℝ 2 C.ν)
    (a : ℝ) : C.filtration_pair_compatible_1 ((z ⊞₂ C.norm_kronecker_eq_mul f).step a) :=
  (C.com_101 _).2 fun k =>
    (C.compatible_pair_neg k).weighted_matrix_condition_add_2 (fun b => (C.com_101 _).1 (h b) k) (C.weighted_condition_neg_pair k f) a

section PairedFrameCondition
variable {z : Mri_100 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h_measurable_19 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h_measurable_19 hg eg

private theorem theta_transform_eq_map : theta_add_two_smul z (C.norm_kronecker_eq_mul g) = μ.map fun p => (p.2, g' p.1) := by
  refine joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  have e : (fun p : Ω × ℝ => (p.2, g' p.1)) ⁻¹' (Set.Ici a ×ˢ Set.Ici b) =
      {ω | b ≤ g' ω} ×ˢ Set.Ici a := by
    ext; simp [and_comm]
  rw [e, h_measurable_19 _ _ (hom_congruence_of_trace_nondegenerate hg b), C.coordinate_relation_bound g hg eg, inf_comm]

private theorem distribution_smul_add_eq_map : (z ⊞₂ C.norm_kronecker_eq_mul g).exists_computable_theta_level = μ.map fun p => p.2 + g' p.1 := by
  rw [theta_level_eq_map_add (fun a b => inf_step_le_sum_step_1 z (C.norm_kronecker_eq_mul g) a b) (filtration_sum_projection _ _).le,
    C.theta_transform_eq_map h_measurable_19 g hg eg,
    Measure.map_map measurable_add (by fun_prop)]
  rfl

private theorem measure_shifted_tail_le_step (h : ∀ a, C.filtration_pair_compatible_1 (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.norm_kronecker_eq_mul g).step b) := by
  set w := z ⊞₂ C.norm_kronecker_eq_mul g
  have key : ∀ b' δ, 0 < δ →
      μ.real {p | p.1 ∈ E ∧ b' + δ ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ w.step b') := by
    intro b' δ hδ
    obtain ⟨m, h_le_4818, hm⟩ := C.exists_measure_of_compatible_cell (C.compatible_step_of_filtration_sum h g b')
    have : IsFiniteMeasure m := isFiniteMeasure_of_le C.ν h_le_4818
    have hs := ExtendedMeasureBounds.measure_shifted_tail_le (ν := m) (μ := μ) hg hδ (b := b')
      (fun s E' hle_121 hsg => by
        refine measure_le_of_comparison ?_
        rw [h_measurable_19 _ _ hle_121, hm _ hle_121]
        refine Con_101.strict.monotone (le_inf ((le_inf inf_le_right (inf_le_left.trans ?_)).trans
          (by simpa using inf_step_le_sum_step_1 z (C.norm_kronecker_eq_mul g) (b' - s) s)) inf_le_left)
        rw [C.coordinate_relation_bound g hg eg]; exact C.cell_mono hle_121 (hom_congruence_of_trace_nondegenerate hg s) hsg) hE
    have := ENNReal.toReal_mono (measure_ne_top m E) hs
    rwa [← measureReal_def, ← measureReal_def, hm _ hE, inf_comm] at this
  have hanti : Antitone fun n : ℕ => C.cell E ⊓ w.step (b - 2 * (1 / ((n : ℝ) + 1))) :=
    fun n k hnk => inf_le_inf_left _ (w.anti (by gcongr))
  obtain ⟨B, hB, hlim⟩ := Con_101.down _ hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact padic_val_rat_nonneg_of_abs_le_one _⟩
  have h_loc_22652 : B ≤ C.cell E ⊓ w.step b := by
    refine le_inf ((hB 0).trans inf_le_left) ?_
    rw [w.left b]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (b - c) / 2 by linarith [Set.mem_Iio.1 hc])
    exact (hB n).trans (inf_le_right.trans (w.anti (by linarith)))
  refine le_trans (ge_of_tendsto' hlim fun n => ?_) (Con_101.strict.monotone h_loc_22652)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (key (b - 2 * (1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)
  rintro p ⟨h1, h2⟩
  exact ⟨h1, le_trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]) h2⟩

private theorem measure_tail_eq_cell_inf (h : ∀ a, C.filtration_pair_compatible_1 (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.norm_kronecker_eq_mul g).step b) := by
  have l1 := C.measure_shifted_tail_le_step h_measurable_19 g hg eg h hE b
  have exists_square_decomposition_of_quartic := C.measure_shifted_tail_le_step h_measurable_19 g hg eg h hE.compl b
  have hm : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have tot : μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} + μ.real {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} =
      val ((z ⊞₂ C.norm_kronecker_eq_mul g).step b) := by
    have hd : Disjoint {p : Ω × ℝ | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      Set.disjoint_left.2 fun p h1 h2 => h2.1 h1.1
    have hB : MeasurableSet {p : Ω × ℝ | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      (measurable_fst hE.compl).inter (measurableSet_le measurable_const hm)
    rw [← measureReal_union hd hB, ← measure_ici_eq_step,
      C.distribution_smul_add_eq_map h_measurable_19 g hg eg, map_measureReal_apply hm measurableSet_Ici]
    congr 1
    ext p
    by_cases hp : p.1 ∈ E <;> simp [hp]
  have split := C.val_inf_cell_union (C.compatible_step_of_filtration_sum h g b) hE hE.compl disjoint_compl_right
  rw [Set.union_compl_self, C.cell_univ, inf_top_eq] at split
  rw [inf_comm] at l1 exists_square_decomposition_of_quartic ⊢
  linarith
end PairedFrameCondition

theorem exists_joint_measure_of_steps {z : Mri_100 L} (h : ∀ a, C.filtration_pair_compatible_1 (z.step a)) :
    ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.exists_computable_theta_level ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, theta_add_two_smul (C.norm_kronecker_eq_mul f) (z ⊞₂ C.norm_kronecker_eq_mul g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m h_le_4818 hm using fun a => C.exists_measure_of_compatible_cell (h a)
  have (a : ℝ) : IsFiniteMeasure (m a) := isFiniteMeasure_of_le C.ν (h_le_4818 a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE => measure_le_of_comparison (by
    rw [hm b E hE, hm a E hE]; exact Con_101.strict.monotone (inf_le_inf_right _ (z.anti hab)))
  have hρ : ∀ a, (m a).real Set.univ = z.exists_computable_theta_level.real (Set.Ici a) := fun a => by
    rw [hm a _ MeasurableSet.univ, C.cell_univ, inf_top_eq, measure_ici_eq_step]
  have hu : C.ν.real Set.univ = z.exists_computable_theta_level.real Set.univ := by rw [measure_real_univ, C.weight_integral_eq_double_sum]
  obtain ⟨μ, hfst, h_loc_24899⟩ := ExtendedMeasureBounds.exists_measure_with_marginals h_le_4818 anti hρ hu
  have hfin : IsFiniteMeasure μ := by
    rw [← Measure.isFiniteMeasure_map_iff measurable_fst.aemeasurable, hfst]; infer_instance
  have h_measurable_19 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) :=
    fun E a hE => by rw [measureReal_def, h_loc_24899 E a hE, ← measureReal_def, hm a E hE, inf_comm]
  have hsnd : μ.map Prod.snd = z.exists_computable_theta_level := by
    refine (mee_100 z fun a => ?_).symm
    rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod,
      h_measurable_19 _ _ MeasurableSet.univ, C.cell_univ, top_inf_eq]
  refine ⟨μ, hfin, hfst, hsnd, h_measurable_19, fun f g => ?_⟩
  obtain ⟨f', hf', lie_generators_eq_smul⟩ := C.differential_cover_transform f
  obtain ⟨g', hg', eg⟩ := C.differential_cover_transform g
  have lift : ∀ {u v : Ω → ℝ}, u =ᵐ[C.ν] v → ∀ᵐ p ∂μ, u p.1 = v p.1 := fun huv =>
    ae_of_ae_map measurable_fst.aemeasurable (by rwa [hfst])
  rw [Measure.map_congr (g := fun p => (f' p.1, p.2 + g' p.1)) (by
    filter_upwards [lift lie_generators_eq_smul, lift eg] with p h1 h2 using by rw [h1, h2])]
  refine joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.coordinate_relation_bound f hf' lie_generators_eq_smul, ← C.measure_tail_eq_cell_inf h_measurable_19 g hg' eg h (hom_congruence_of_trace_nondegenerate hf' a) b]
  rfl

theorem compatible_filtration_add {z : Mri_100 L} (h : ∀ a, C.filtration_pair_compatible_1 (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.norm_kronecker_eq_mul f ⊞₂ C.norm_kronecker_eq_mul g = z ⊞₂ C.norm_kronecker_eq_mul (f + g) ∧ ∀ a, C.filtration_pair_compatible_1 ((z ⊞₂ C.norm_kronecker_eq_mul f).step a) := by
  refine ⟨?_, C.compatible_step_of_filtration_sum h f⟩
  rw [C.second_derivative_add]
  exact (C.compatible_pair_neg g).independent_sum_assoc (fun b => (C.com_101 _).1 (h b) g) (C.weighted_condition_neg_pair g f)

def map_cell_measure {L' : Type*} [CompleteValuedLattice L'] (φ : BoundedLatticeHom L L') (wed_100 : ∀ a, val (φ a) = val a) :
    Fin_102 Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  cell_univ := by rw [C.cell_univ]; exact φ.map_top'
  cell_inter E F hE hF := by rw [C.cell_inter E F hE hF]; exact φ.map_inf' _ _
  cell_union E F hE hF := by rw [C.cell_union E F hE hF]; exact φ.map_sup' _ _
  val_cell E hE := by simp only [wed_100, C.val_cell E hE]
def exi_108 {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : Fin_102 Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  cell_univ := by simp only [Set.preimage_univ, C.cell_univ]
  cell_inter E F hE hF := by rw [Set.preimage_inter]; exact C.cell_inter _ _ (hπ hE) (hπ hF)
  cell_union E F hE hF := by rw [Set.preimage_union]; exact C.cell_union _ _ (hπ hE) (hπ hF)
  val_cell E hE := by rw [C.val_cell _ (hπ hE), map_measureReal_apply hπ hE]
end Fin_102

end Ari_102
