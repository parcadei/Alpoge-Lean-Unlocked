module
public import P.ValuativeRankOneBounds_M73108
public import P.InfStepLeSumStep_M77897

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Con_101 Mri_100

private theorem forall_le_inv_succ_iff {a : ℝ} : (∀ n : ℕ, a ≤ 1 / ((n : ℝ) + 1)) ↔ a ≤ 0 := by
  refine ⟨fun h => le_of_not_gt fun ha => ?_, fun h n => h.trans Nat.one_div_pos_of_nat.le⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha
  linarith [h N]

private theorem exists_rat_pair_sum_gt {u v c : ℝ} (h : c < u + v) :
    ∃ a b : ℚ, (a : ℝ) ≤ u ∧ (b : ℝ) ≤ v ∧ c < a + b := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show u - (u + v - c) / 2 < u by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show v - (u + v - c) / 2 < v by linarith)
  exact ⟨a, b, ha'.le, hb'.le, by linarith⟩

private theorem measure_upper_union_eq_val_sup {L : Type*} [CompleteValuedLattice L] (x y : Mri_100 L) (a b : ℝ) :
    (theta_add_two_smul x y).real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b) = val (x.step a ⊔ y.step b) := by
  have e := measureReal_union_add_inter (μ := theta_add_two_smul x y) (s := Ici a ×ˢ univ)
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, measure_upper_rectangle_eq_inf, real_ici_prod_univ, measure_univ_prod_ici] at e
  linarith [Con_101.sym_101 (x.step a) (y.step b)]

private theorem relative_value_chain {L : Type*} [CompleteValuedLattice L] (a b c : L) : rel (a ⊓ b) c + rel a (c ⊔ b) ≤ rel a c := by
  have m := Con_101.sym_101 (a ⊓ b) (a ⊓ c)
  have le : a ⊓ b ⊔ a ⊓ c ≤ a ⊓ (c ⊔ b) :=
    sup_le (inf_le_inf_left _ le_sup_right) (inf_le_inf_left _ le_sup_left)
  rw [← inf_inf_distrib_left] at m
  simp only [Con_101.rel, inf_assoc]
  linarith [Con_101.val_mono le]

theorem measure_le_of_sequence {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (mea_102 : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (mea_102 n).nullMeasurableSet) anti
        ⟨0, measure_ne_top μ _⟩)) h

theorem measure_iunion_le_of_finite {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop fun _ _ h => biUnion_subset_biUnion_left h)) h

theorem measure_comparison_of_rectangles {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  have m1 (a : ℝ) : μ.real (Ici a ×ˢ univ) = ν.real (Ici a ×ˢ univ) := by
    rw [prod_univ, ← map_measureReal_apply measurable_fst measurableSet_Ici, fst,
      map_measureReal_apply measurable_fst measurableSet_Ici]
  have dot_product_singleton_words (b : ℝ) : μ.real (univ ×ˢ Ici b) = ν.real (univ ×ˢ Ici b) := by
    rw [univ_prod, ← map_measureReal_apply measurable_snd measurableSet_Ici, snd,
      map_measureReal_apply measurable_snd measurableSet_Ici]
  have sh (a : ℝ) {m n : ℕ} (hmn : m ≤ n) : Ici (a - 1 / ((n : ℝ) + 1)) ⊆ Ici (a - 1 / ((m : ℝ) + 1)) :=
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have low (a : ℝ) (n : ℕ) : Ici a ⊆ Ioi (a - 1 / ((n : ℝ) + 1)) :=
    Ici_subset_Ioi.2 (sub_lt_self a Nat.one_div_pos_of_nat)
  refine Mri_100.measure_ext_upper_orthants fun c c' => le_antisymm ?_ ?_
  · have U : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
      convert measure_le_of_sequence (μ := μ)
        (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ univ ∪ univ ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
        (fun m n hmn => union_subset_union (prod_mono (sh c hmn) subset_rfl) (prod_mono subset_rfl (sh c' hmn)))
        (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
        fun n => (measureReal_mono (union_subset_union (prod_mono (low c n) subset_rfl)
          (prod_mono subset_rfl (low c' n)))).trans (hs _ _) using 2
      ext p
      simp_rw [mem_iInter, mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, sub_le_iff_le_add,
        ← sub_le_iff_le_add', ← min_le_iff, forall_le_inv_succ_iff, min_le_iff, sub_nonpos]
    have hB : MeasurableSet (univ ×ˢ Ici c' : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ici
    have h_loc_9415 := measureReal_union_add_inter (μ := μ) (s := Ici c ×ˢ univ) hB
    have h_loc_12029 := measureReal_union_add_inter (μ := ν) (s := Ici c ×ˢ univ) hB
    rw [prod_inter_prod, inter_univ, univ_inter] at h_loc_9415 h_loc_12029
    linarith [m1 c, dot_product_singleton_words c']
  · convert measure_le_of_sequence (μ := μ)
      (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
      (fun m n hmn => prod_mono (sh c hmn) (sh c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (low c n) (low c' n))).trans (hi _ _) using 2
    ext p
    simp_rw [mem_iInter, mem_prod, mem_Ici, forall_and, sub_le_iff_le_add, ← sub_le_iff_le_add',
      forall_le_inv_succ_iff, sub_nonpos]

structure BoundedSublatticePair {L : Type*} [CompleteValuedLattice L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace BoundedSublatticePair
variable {L : Type*} [CompleteValuedLattice L] {𝒜 ℬ : Sublattice L} (h : BoundedSublatticePair 𝒜 ℬ)
include h

theorem inf_sup_distributive_le {U U' V : L} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (Con_101.eq_of_le_of_val_ge (sup_le (inf_le_inf_right _ le_sup_left)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
  have m1 := Con_101.sym_101 (U ⊓ V) (U' ⊓ V)
  have dot_product_singleton_words := Con_101.sym_101 U U'
  rw [← inf_inf_distrib_right, h.mul _ (𝒜.inf_mem hU hU') _ hV, h.mul _ hU _ hV, h.mul _ hU' _
      hV] at m1
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV]
  linear_combination val V * dot_product_singleton_words - m1

variable {y y' z z' : Mri_100 L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem product_measure_identity : theta_add_two_smul y z = y.exists_computable_theta_level.prod z.exists_computable_theta_level :=
  joint_measure_eq_of_upper_rectangles y z (μ := y.exists_computable_theta_level.prod z.exists_computable_theta_level) fun a b => by
    rw [measureReal_prod_prod, measure_ici_eq_step, measure_ici_eq_step, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem finite_sup_inf_bound {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, ValuativeRankOneBounds y y' (U j) (A j))
    (hV : ∀ j, ValuativeRankOneBounds z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ theta_relation_polynomial ScaledAdjointWitness : L}
    {A₀ subgroup_coefficient_ring pair_indexed_matrix : Set (ℝ × ℝ)} (h₀ : ValuativeRankOneBounds y y' U₀ A₀) (hp : ValuativeRankOneBounds z z' theta_relation_polynomial subgroup_coefficient_ring) (hm : ValuativeRankOneBounds z z' ScaledAdjointWitness pair_indexed_matrix)
    (h_loc_19809 : U₀ ⊓ theta_relation_polynomial ≤ W) :
    ((theta_add_two_smul y y').prod (theta_add_two_smul z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (subgroup_coefficient_ring \ pair_indexed_matrix)) ≤
      rel (W ⊓ theta_relation_polynomial) ScaledAdjointWitness := by
  classical
  induction s using Finset.induction_on generalizing U₀ theta_relation_polynomial ScaledAdjointWitness A₀ subgroup_coefficient_ring pair_indexed_matrix with
  | empty =>
    have hU₀ := h₀.pow_mul_mem_of_span_mul_le h.bot h.top hy hy'
    have d : (theta_add_two_smul z z').real (subgroup_coefficient_ring \ pair_indexed_matrix) = val theta_relation_polynomial - val (theta_relation_polynomial ⊓ ScaledAdjointWitness) := by
      rw [hp.transfer_of_surjective_reindexing, (hp.log_quadratic_bound hm).transfer_of_surjective_reindexing]
      linarith [measureReal_inter_add_sdiff (μ := theta_add_two_smul z z') (s := subgroup_coefficient_ring) hm.measurable_set_of_valuative_bounds]
    have r := Con_101.rel_monotone_left (le_inf h_loc_19809 inf_le_right : U₀ ⊓ theta_relation_polynomial ≤ W ⊓ theta_relation_polynomial) ScaledAdjointWitness
    rw [Con_101.rel, inf_assoc, h.mul _ hU₀ _ (hp.pow_mul_mem_of_span_mul_le h.bot' h.top' hz hz'),
      h.mul _ hU₀ _ ((hp.log_quadratic_bound hm).pow_mul_mem_of_span_mul_le h.bot' h.top' hz hz')] at r
    rw [show (⋃ j ∈ (∅ : Finset J), A j ×ˢ B j) = ∅ by simp, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod, d, ← h₀.transfer_of_surjective_reindexing, mul_sub]
    exact r
  | insert k s hk ih =>
    have hs : ∀ j ∈ s, U j ⊓ V j ≤ W := fun j hj => hW j (Finset.mem_insert_of_mem hj)
    have ist_101 := ih (hW := hs) (h₀ := h₀.ana_100 (hU k)) (hp := hp.log_quadratic_bound (hV k)) (hm := hm)
      (h_loc_19809 := (h.inf_sup_distributive_le (h₀.pow_mul_mem_of_span_mul_le h.bot h.top hy hy') ((hU k).pow_mul_mem_of_span_mul_le h.bot h.top hy hy')
        ((hp.log_quadratic_bound (hV k)).pow_mul_mem_of_span_mul_le h.bot' h.top' hz hz')).trans (sup_le
            ((inf_le_inf_left _ inf_le_left).trans h_loc_19809)
        ((inf_le_inf_left _ inf_le_right).trans (hW k (Finset.mem_insert_self k s)))))
    have ite_101 := ih (hW := hs) (h₀ := h₀) (hp := hp) (hm := hm.ana_100 (hV k)) (h_loc_19809 := h_loc_19809)
    rw [← inf_assoc] at ist_101
    refine le_of_eq_of_le (measureReal_inter_add_sdiff (t := univ ×ˢ B k)
      (MeasurableSet.univ.prod (hV k).measurable_set_of_valuative_bounds) (measure_ne_top _ _)).symm
      ((add_le_add (le_of_eq_of_le ?_ ist_101) (le_of_eq_of_le ?_ ite_101)).trans (relative_value_chain _ _ _))
    all_goals
      congr 1
      ext ⟨u, v⟩
      simp
      tauto

theorem product_potential_le {J : Type*} [Countable J] (p q : J → residue_specialization_field_condition) {W : L}
    (hW : ∀ j, idempotent_glue_mul y y' (p j) ⊓ idempotent_glue_mul z z' (q j) ≤ W) :
    ((theta_add_two_smul y y').prod (theta_add_two_smul z z')).real (⋃ j, exists_hermitian_quadratic_potential (p j) ×ˢ exists_hermitian_quadratic_potential (q j)) ≤ val W := by
  refine measure_iunion_le_of_finite fun s => ?_
  have := h.finite_sup_inf_bound hy hz hy' hz' s (A := fun j => exists_hermitian_quadratic_potential (p j)) (B := fun j => exists_hermitian_quadratic_potential (q j))
    (hU := fun j => ValuativeRankOneBounds.valuative_bounds_glue (p j)) (hV := fun j => ValuativeRankOneBounds.valuative_bounds_glue (q j))
        (hW := fun j _ => hW j)
    (h₀ := ValuativeRankOneBounds.box_parametrization_bot) (hp := ValuativeRankOneBounds.top) (hm := ValuativeRankOneBounds.box_parametrization_bot) (h_loc_19809 := inf_le_left.trans bot_le)
  simpa [Con_101.rel, CompleteValuedLattice.val_bot] using this

theorem measure_intersection_le_step_inf (c c' : ℝ) :
    ((theta_add_two_smul y y').prod (theta_add_two_smul z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.product_potential_le hy hz hy' hz'
    (J := {r : ℚ × ℚ × ℚ × ℚ // c < r.1 + r.2.2.1 ∧ c' < r.2.1 + r.2.2.2})
    (fun j => (((j.1.1 : ℝ) : WithBot ℝ), ((j.1.2.1 : ℝ) : WithBot ℝ)))
    (fun j => (((j.1.2.2.1 : ℝ) : WithBot ℝ), ((j.1.2.2.2 : ℝ) : WithBot ℝ))) fun j => ?_)
  · intro r hr
    simp at hr
    obtain ⟨a, b, ha, hb, hab⟩ := exists_rat_pair_sum_gt hr.1
    obtain ⟨a', b', ha', hb', hab'⟩ := exists_rat_pair_sum_gt hr.2
    exact mem_iUnion.2 ⟨⟨(a, a', b, b'), by exact_mod_cast hab, by exact_mod_cast hab'⟩,
      by simp [exists_hermitian_quadratic_potential, Prod.le_def, ha, ha', hb, hb']⟩
  · obtain ⟨⟨a, a', b, b'⟩, hab, hab'⟩ := j
    simp only [idempotent_glue_mul, weighted_bounds_eq_step]
    exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans
        ((inf_step_le_sum_step_1 y z _ _).trans ((y ⊞₂ z).anti (by exact_mod_cast hab.le))))
      ((inf_le_inf inf_le_right inf_le_right).trans
        ((inf_step_le_sum_step_1 y' z' _ _).trans ((y' ⊞₂ z').anti (by exact_mod_cast hab'.le))))

theorem measure_union_le_step_sup (c c' : ℝ) :
    ((theta_add_two_smul y y').prod (theta_add_two_smul z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.product_potential_le hy hz hy' hz'
    (J := {r : ℚ × ℚ // c < r.1 + r.2} ⊕ {r : ℚ × ℚ // c' < r.1 + r.2})
    (Sum.elim (fun r => (((r.1.1 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.1 : ℝ) : WithBot ℝ)))
    (Sum.elim (fun r => (((r.1.2 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.2 : ℝ) : WithBot ℝ)))
    fun j => ?_)
  · intro r hr
    simp at hr
    rcases hr with hr | hr
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_rat_pair_sum_gt hr
      exact mem_iUnion.2 ⟨.inl ⟨(a, b), by exact_mod_cast hab⟩, by simp [exists_hermitian_quadratic_potential, ha, hb]⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_rat_pair_sum_gt hr
      exact mem_iUnion.2 ⟨.inr ⟨(a, b), by exact_mod_cast hab⟩, by simp [exists_hermitian_quadratic_potential, ha, hb]⟩
  · rcases j with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
    · simp [idempotent_glue_mul]
      exact le_sup_of_le_left ((inf_step_le_sum_step_1 y z _ _).trans
          ((y ⊞₂ z).anti (by exact_mod_cast hab.le)))
    · simp [idempotent_glue_mul]
      exact le_sup_of_le_right ((inf_step_le_sum_step_1 y' z' _ _).trans
          ((y' ⊞₂ z').anti (by exact_mod_cast hab.le)))

theorem sum_distribution_eq_map_add : theta_add_two_smul (y ⊞₂ z) (y' ⊞₂ z') = ((theta_add_two_smul y y').prod (theta_add_two_smul z z')).map fun r => r.1 + r.2 := by
  have hS : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1 + r.2 := by fun_prop
  have hA : Measurable fun r : ℝ × ℝ => r.1 + r.2 := by fun_prop
  refine measure_comparison_of_rectangles ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [Measure.map_map measurable_fst hS, map_fst_joint_measure, theta_level_add_eq_map, h.product_measure_identity hy hz,
        ← map_fst_joint_measure y y',
      ← map_fst_joint_measure z z', Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map hA (measurable_fst.prodMap measurable_fst)]
    rfl
  · rw [Measure.map_map measurable_snd hS, coupling_snd_marginal, theta_level_add_eq_map, h.product_measure_identity hy' hz',
        ← coupling_snd_marginal y y',
      ← coupling_snd_marginal z z', Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map hA (measurable_snd.prodMap measurable_snd)]
    rfl
  · rw [map_measureReal_apply hS (measurableSet_Ioi.prod measurableSet_Ioi), measure_upper_rectangle_eq_inf]
    exact h.measure_intersection_le_step_inf hy hz hy' hz' c c'
  · rw [map_measureReal_apply hS ((measurableSet_Ioi.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod measurableSet_Ioi)), measure_upper_union_eq_val_sup]
    exact h.measure_union_le_step_sup hy hz hy' hz' c c'

theorem dist_orthogonal_sum_sq (hm : paired_integrals_eq_diagonal L = 1) (h0 : y.mul_volume_ball_le_lintegral_of_circle_average = y'.mul_volume_ball_le_lintegral_of_circle_average) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have one (x x' : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (theta_add_two_smul x x') :=
    ((fst_mem_lp_two x x').sub (mem_lp_snd x x')).integrable one_le_two
  have sq (x x' : Mri_100 L) : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (theta_add_two_smul x x') :=
    ((fst_mem_lp_two x x').sub (mem_lp_snd x x')).integrable_sq
  have e (x : Mri_100 L) (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hx : (theta_add_two_smul y y').map g = x.exists_computable_theta_level) :
      ∫ p, g p ∂theta_add_two_smul y y' = x.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [Mri_100.mul_volume_ball_le_lintegral_of_circle_average, ← hx, integral_map (f := fun a : ℝ => a) hg.aemeasurable
      continuous_id.aestronglyMeasurable]
  have zero : ∫ p : ℝ × ℝ, p.1 - p.2 ∂theta_add_two_smul y y' = 0 := by
    rw [integral_sub ((fst_mem_lp_two y y').integrable one_le_two) ((mem_lp_snd y y').integrable one_le_two),
      e y _ measurable_fst (map_fst_joint_measure y y'), e y' _ measurable_snd (coupling_snd_marginal y y'), h0, sub_self]
  simp only [Mri_100.frame_dist_sq_eq_integral]
  rw [h.sum_distribution_eq_map_add hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm, add_sq', mul_assoc]
  rw [integral_add ?_ (((one y y').mul_prod (one z z')).const_mul 2),
    integral_add ((sq y y').comp_fst _) ((sq z z').comp_snd _),
    integral_const_mul, integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) (fun p : ℝ × ℝ => p.1 - p.2), zero,
    integral_fun_fst (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2), integral_fun_snd (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2),
    pair_measure_univ, pair_measure_univ, hm]
  · simp
  · exact ((sq y y').comp_fst _).add ((sq z z').comp_snd _)
end BoundedSublatticePair

end Ari_102
