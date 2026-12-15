module

public import P.ValuativeRankOneBounds_M73108
public import P.InfStepLeSumStep_M77897

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Con_101 Mri_100

theorem measure_le_of_sequence {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (mea_102 : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (mea_102 n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)) h

theorem measure_iunion_le_of_finite {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  have mono : Monotone fun s : Finset J => ⋃ j ∈ s, A j := fun s t hst => biUnion_subset_biUnion_left hst
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)) h

theorem measure_comparison_of_rectangles {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  refine measure_ext_upper_orthants fun c c' => ?_
  let ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have pos : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have anti : ∀ a, Antitone fun n => Ici (a - ε n) := fun a m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have sub : ∀ a n, Ici a ⊆ Ioi (a - ε n) := fun a n => Ici_subset_Ioi.2 (sub_lt_self a (pos n))
  have small : ∀ {a a' b b' : ℝ}, b < a → b' < a' → ∃ n, b < a - ε n ∧ b' < a' - ε n := fun h h' => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h) (sub_pos.2 h'))
    exact ⟨n, lt_sub_comm.1 (hn.trans_le (min_le_left _ _)), lt_sub_comm.1 (hn.trans_le (min_le_right _ _))⟩
  have lim : ∀ {a b : ℝ}, (∀ n, a - ε n ≤ b) → a ≤ b := fun h => not_lt.1 fun l =>
    (small l l).elim fun n hn => hn.1.not_ge (h n)
  have inter : ν.real (Ici c ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ Ici c') :=
    (measure_le_of_sequence (C := fun n => Ici (c - ε n) ×ˢ Ici (c' - ε n))
      (fun m n hmn => prod_mono (anti c hmn) (anti c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (sub c n) (sub c' n))).trans (hi _ _)).trans
    (measureReal_mono fun p hp => ⟨lim fun n => (mem_iInter.1 hp n).1, lim fun n => (mem_iInter.1 hp n).2⟩)
  have union : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
    refine (measure_le_of_sequence (C := fun n => Ici (c - ε n) ×ˢ univ ∪ univ ×ˢ Ici (c' - ε n))
      (fun m n hmn => union_subset_union (prod_mono (anti c hmn) le_rfl) (prod_mono le_rfl (anti c' hmn)))
      (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
      fun n => (measureReal_mono (union_subset_union (prod_mono (sub c n) le_rfl)
        (prod_mono le_rfl (sub c' n)))).trans (hs _ _)).trans (measureReal_mono fun p hp => ?_)
    by_contra hn
    simp only [mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, not_or, not_le, mem_iInter] at hn hp
    obtain ⟨n, h₁, h₂⟩ := small hn.1 hn.2
    exact (hp n).elim h₁.not_ge h₂.not_ge
  have sym_101 : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
      ρ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') + ρ.real (Ici c ×ˢ Ici c') =
        (ρ.map Prod.fst).real (Ici c) + (ρ.map Prod.snd).real (Ici c') := fun ρ _ => by
    rw [map_measureReal_apply measurable_fst measurableSet_Ici, map_measureReal_apply measurable_snd measurableSet_Ici,
      ← prod_univ, ← univ_prod, ← measureReal_union_add_inter (MeasurableSet.univ.prod measurableSet_Ici),
      prod_inter_prod, inter_univ, univ_inter]
  have h₁ := sym_101 μ
  have h₂ := sym_101 ν
  rw [fst, snd] at h₁
  linarith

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
  refine (eq_of_le_of_val_ge (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).ge
  have h₁ := sym_101 (U ⊓ V) (U' ⊓ V)
  rw [← inf_inf_distrib_right, h.mul _ hU _ hV, h.mul _ hU' _ hV, h.mul _ (𝒜.inf_mem hU hU') _ hV] at h₁
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (sym_101 U U')]
  exact le_of_eq (by ring)

variable {y y' z z' : Mri_100 L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem product_measure_identity : theta_add_two_smul y z = y.exists_computable_theta_level.prod z.exists_computable_theta_level :=
  joint_measure_eq_of_upper_rectangles y z fun a b => by rw [measureReal_prod_prod, measure_ici_eq_step, measure_ici_eq_step, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem finite_sup_inf_bound {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, ValuativeRankOneBounds y y' (U j) (A j))
    (hV : ∀ j, ValuativeRankOneBounds z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ theta_relation_polynomial ScaledAdjointWitness : L}
    {A₀ subgroup_coefficient_ring pair_indexed_matrix : Set (ℝ × ℝ)} (h₀ : ValuativeRankOneBounds y y' U₀ A₀) (hp : ValuativeRankOneBounds z z' theta_relation_polynomial subgroup_coefficient_ring) (hm : ValuativeRankOneBounds z z' ScaledAdjointWitness pair_indexed_matrix)
    (h_loc_19809 : U₀ ⊓ theta_relation_polynomial ≤ W) :
    ((theta_add_two_smul y y').prod (theta_add_two_smul z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (subgroup_coefficient_ring \ pair_indexed_matrix)) ≤
      rel (W ⊓ theta_relation_polynomial) ScaledAdjointWitness := by
  classical
  have mem_regular_away_iff : ∀ {U A}, ValuativeRankOneBounds y y' U A → U ∈ 𝒜 := fun k => k.pow_mul_mem_of_span_mul_le h.bot h.top hy hy'
  have h_mem_290 : ∀ {V B}, ValuativeRankOneBounds z z' V B → V ∈ ℬ := fun k => k.pow_mul_mem_of_span_mul_le h.bot' h.top' hz hz'
  induction s using Finset.induction_on generalizing U₀ theta_relation_polynomial ScaledAdjointWitness A₀ subgroup_coefficient_ring pair_indexed_matrix with
  | empty =>
    refine le_trans (le_of_eq ?_) (rel_monotone_left (le_inf h_loc_19809 inf_le_right) ScaledAdjointWitness)
    have split := measureReal_inter_add_sdiff (μ := theta_add_two_smul z z') (s := subgroup_coefficient_ring) hm.measurable_set_of_valuative_bounds (measure_ne_top _ _)
    rw [rel, inf_assoc, h.mul _ (mem_regular_away_iff h₀) _ (h_mem_290 hp), h.mul _ (mem_regular_away_iff h₀) _ (h_mem_290 (hp.log_quadratic_bound hm)), h₀.transfer_of_surjective_reindexing,
      hp.transfer_of_surjective_reindexing, (hp.log_quadratic_bound hm).transfer_of_surjective_reindexing, ← split]
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod]
    ring
  | insert j s _ ih =>
    have hW' : ∀ i ∈ s, U i ⊓ V i ≤ W := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    have inside := ih hW' (h₀.ana_100 (hU j)) (hp.log_quadratic_bound (hV j)) hm
      ((h.inf_sup_distributive_le (mem_regular_away_iff h₀) (mem_regular_away_iff (hU j)) (h_mem_290 (hp.log_quadratic_bound (hV j)))).trans (sup_le
        ((inf_le_inf_left _ inf_le_left).trans h_loc_19809)
        ((inf_le_inf_left _ inf_le_right).trans (hW j (Finset.mem_insert_self j s)))))
    have finite_exceptional_primes_1 := ih hW' h₀ hp (hm.ana_100 (hV j)) h_loc_19809
    have configuration_mem_of_cases := meet_value_supermodular (W ⊓ theta_relation_polynomial) ScaledAdjointWitness (V j)
    refine le_trans (le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) ((add_le_add inside finite_exceptional_primes_1).trans ?_)
    · rintro ⟨p, q⟩
      rw [Finset.set_biUnion_insert]
      simp only [mem_inter_iff, mem_union, mem_prod, mem_univ, Set.mem_sdiff, true_and, and_true]
      tauto
    · simp only [rel]
      rw [show W ⊓ (theta_relation_polynomial ⊓ V j) ⊓ ScaledAdjointWitness = W ⊓ theta_relation_polynomial ⊓ (ScaledAdjointWitness ⊓ V j) by ac_rfl, ← inf_assoc W theta_relation_polynomial (V j)]
      linarith

theorem product_potential_le {J : Type*} [Countable J] (p q : J → residue_specialization_field_condition) {W : L}
    (hW : ∀ j, idempotent_glue_mul y y' (p j) ⊓ idempotent_glue_mul z z' (q j) ≤ W) :
    ((theta_add_two_smul y y').prod (theta_add_two_smul z z')).real (⋃ j, exists_hermitian_quadratic_potential (p j) ×ˢ exists_hermitian_quadratic_potential (q j)) ≤ val W :=
  measure_iunion_le_of_finite fun s => by
    have := h.finite_sup_inf_bound hy hz hy' hz' s (fun j => .valuative_bounds_glue (p j)) (fun j => .valuative_bounds_glue (q j)) (fun j _ => hW j)
      .box_parametrization_bot .top .box_parametrization_bot (inf_le_left.trans bot_le)
    simpa [rel, CompleteValuedLattice.val_bot] using this

theorem measure_intersection_le_step_inf (c c' : ℝ) :
    ((theta_add_two_smul y y').prod (theta_add_two_smul z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.product_potential_le hy hz hy' hz' (J := ℚ × ℚ)
    (fun a => (((a.1 : ℝ) : WithBot ℝ), ((a.2 : ℝ) : WithBot ℝ)))
    (fun a => (((c - a.1 : ℝ) : WithBot ℝ), ((c' - a.2 : ℝ) : WithBot ℝ))) fun a => ?_)
  · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
    refine mem_iUnion.2 ⟨(a, b), ?_⟩
    simp only [exists_hermitian_quadratic_potential, pairing_set_eq_closed_ray, mem_prod, mem_Ici]
    exact ⟨⟨ha'.le, hb'.le⟩, by linarith, by linarith⟩
  · simp only [idempotent_glue_mul, weighted_bounds_eq_step]
    rw [inf_inf_inf_comm]
    exact inf_le_inf (by simpa using inf_step_le_sum_step_1 y z a.1 (c - a.1))
      (by simpa using inf_step_le_sum_step_1 y' z' a.2 (c' - a.2))

theorem measure_union_le_step_sup (c c' : ℝ) :
    ((theta_add_two_smul y y').prod (theta_add_two_smul z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.product_potential_le hy hz hy' hz' (J := ℚ ⊕ ℚ)
    (Sum.elim (fun a => (((a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((a : ℝ) : WithBot ℝ)))
    (Sum.elim (fun a => (((c - a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((c' - a : ℝ) : WithBot ℝ))) ?_)
  · rcases hr with hr | hr
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
      refine mem_iUnion.2 ⟨.inl a, ?_⟩
      simp only [Sum.elim_inl, exists_hermitian_quadratic_potential, pairing_set_eq_closed_ray, pairing_locus_bot, mem_prod, mem_Ici, mem_univ, and_true]
      exact ⟨ha'.le, by linarith⟩
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
      refine mem_iUnion.2 ⟨.inr a, ?_⟩
      simp only [Sum.elim_inr, exists_hermitian_quadratic_potential, pairing_set_eq_closed_ray, pairing_locus_bot, mem_prod, mem_Ici, mem_univ, true_and]
      exact ⟨ha'.le, by linarith⟩
  · rintro (a | a)
    · exact le_sup_of_le_left (by simpa [idempotent_glue_mul] using inf_step_le_sum_step_1 y z a (c - a))
    · exact le_sup_of_le_right (by simpa [idempotent_glue_mul] using inf_step_le_sum_step_1 y' z' a (c' - a))

theorem sum_distribution_eq_map_add : theta_add_two_smul (y ⊞₂ z) (y' ⊞₂ z') = ((theta_add_two_smul y y').prod (theta_add_two_smul z z')).map fun r => r.1 + r.2 := by
  have add : Measurable fun r : (ℝ × ℝ) × ℝ × ℝ => r.1 + r.2 := measurable_add
  refine measure_comparison_of_rectangles ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [map_fst_joint_measure, theta_level_add_eq_map, h.product_measure_identity hy hz, ← map_fst_joint_measure y y', ← map_fst_joint_measure z z',
      Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_add (measurable_fst.prodMap measurable_fst), Measure.map_map measurable_fst add]
    rfl
  · rw [coupling_snd_marginal, theta_level_add_eq_map, h.product_measure_identity hy' hz', ← coupling_snd_marginal y y', ← coupling_snd_marginal z z',
      Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map measurable_add (measurable_snd.prodMap measurable_snd), Measure.map_map measurable_snd add]
    rfl
  · rw [map_measureReal_apply add (measurableSet_Ioi.prod measurableSet_Ioi), measure_upper_rectangle_eq_inf]
    exact h.measure_intersection_le_step_inf hy hz hy' hz' c c'
  · have shape := ((ValuativeRankOneBounds.valuative_bounds_glue (x := y ⊞₂ z) (y := y' ⊞₂ z') (c, ⊥)).ana_100 (.valuative_bounds_glue (⊥, c'))).transfer_of_surjective_reindexing
    simp only [idempotent_glue_mul, exists_hermitian_quadratic_potential, weighted_bounds_eq_step, weight_bot, inf_top_eq, top_inf_eq, pairing_set_eq_closed_ray, pairing_locus_bot] at shape
    rw [map_measureReal_apply add ((measurableSet_Ioi.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← shape]
    exact h.measure_union_le_step_sup hy hz hy' hz' c c'

theorem dist_orthogonal_sum_sq (hm : paired_integrals_eq_diagonal L = 1) (h0 : y.mul_volume_ball_le_lintegral_of_circle_average = y'.mul_volume_ball_le_lintegral_of_circle_average) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have analytic_component_size : ∀ x x' : Mri_100 L, IsProbabilityMeasure (theta_add_two_smul x x') := fun x x' =>
    isProbabilityMeasure_iff_real.2 (by rw [pair_measure_univ, hm])
  have mem : ∀ x x' : Mri_100 L, MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (theta_add_two_smul x x') := fun x x' =>
    (fst_mem_lp_two x x').sub (mem_lp_snd x x')
  have zero : ∫ p, (p.1 - p.2) ∂theta_add_two_smul y y' = 0 := by
    rw [integral_sub (integrable_fst_joint_measure y y') (integrable_snd_1 y y'), ← eq_integral_fst, ← integral_snd_eq, h0, sub_self]
  have i₁ := (mem y y').integrable_sq.comp_fst (theta_add_two_smul z z')
  have i₂ := (mem z z').integrable_sq.comp_snd (theta_add_two_smul y y')
  have i₃ := (((mem y y').integrable one_le_two).mul_prod ((mem z z').integrable one_le_two)).const_mul 2
  rw [frame_dist_sq_eq_integral, frame_dist_sq_eq_integral, frame_dist_sq_eq_integral, h.sum_distribution_eq_map_add hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  calc _ = ∫ r, ((r.1.1 - r.1.2) ^ 2 + (r.2.1 - r.2.2) ^ 2 + 2 * ((r.1.1 - r.1.2) * (r.2.1 - r.2.2)))
        ∂(theta_add_two_smul y y').prod (theta_add_two_smul z z') :=
        integral_congr_ae (.of_forall fun r => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    _ = _ := by
      rw [integral_add (by exact i₁.add i₂) i₃, integral_add i₁ i₂, integral_const_mul,
        integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) fun p : ℝ × ℝ => p.1 - p.2, zero,
        integral_fun_fst fun p : ℝ × ℝ => (p.1 - p.2) ^ 2, integral_fun_snd fun p : ℝ × ℝ => (p.1 - p.2) ^ 2]
      simp
end BoundedSublatticePair

end Ari_102
