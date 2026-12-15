module

public import P.IndicatorPairDecomposition_M52896
public import P.FieldTowerDerivationPropertyOfUniformi_M07601

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace Ari_102.FiniteIntegration
open configuration_space complex_function_condition_2
set_option warn.classDefReducibility false

section projective_valuation_matrix_condition
variable {N N' : Type} [SizedAtLeastTwo N] [DecidableEq N] [SizedAtLeastTwo N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : configuration_space N} {A A' : local_residue_space N' → local_residue_space N}

def pullback_configuration (A : local_residue_space N' → local_residue_space N) (x : configuration_space N) : configuration_space N' := mat_100 fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem monotone_setoid_comap (A : local_residue_space N' → local_residue_space N) : Monotone (Setoid.comap A : RelationTerm N → RelationTerm N') :=
  fun _ _ h _ _ e => h e

omit [DecidableEq N] in
theorem pullback_configuration_filtration (h : x.FiniteLeftContinuousFiltration I) (hA : exists_integral_tuple_of_valuation_bound J ≤ Setoid.comap A (exists_integral_tuple_of_valuation_bound I)) :
    (pullback_configuration A x).ProjectiveKobayashiChain ∧ (pullback_configuration A x).FiniteLeftContinuousFiltration J := by
  refine kobayashi_chain_properties ((monotone_setoid_comap A).comp h.mono) ?_ (fun t => ?_) (h.high.imp fun t ht => ?_)
    fun t ht => hA.trans (monotone_setoid_comap A (h.pos t ht))
  · have := h.finite.image (Setoid.comap A)
    rwa [← Set.range_comp] at this
  · obtain ⟨ε, hε, e⟩ := h.left t
    exact ⟨ε, hε, fun s hs => by rw [e s hs]⟩
  · rw [ht]; rfl

theorem extension_restrict_eq (I : Finset N) (b : (n : I) → Fin (SizedAtLeastTwo.size (n : N))) :
    (fun n : I => exists_countable_compatible_extension I b n) = b := funext fun n => dite_eq_left n.2

theorem extension_condition_iff_restriction_eq {ω : local_residue_space N} {b : (n : I) → Fin (SizedAtLeastTwo.size (n : N))} :
    exists_integral_tuple_of_valuation_bound I ω (exists_countable_compatible_extension I b) ↔ (fun n : I => ω n) = b := by
  rw [exists_integral_tuple_of_valuation_bound, Setoid.ker_def, extension_restrict_eq]

theorem residue_extension_agrees (I : Finset N) (ω : local_residue_space N) : exists_integral_tuple_of_valuation_bound I ω (exists_countable_compatible_extension I fun n => ω n) :=
  extension_condition_iff_restriction_eq.2 rfl

omit [DecidableEq N] in
theorem quotient_comap_eq (J : Finset N') (A : local_residue_space N' → local_residue_space N) (Y : RelationTerm N) :
    exists_uniform_residue_bound J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (exists_countable_compatible_extension J a)) := by
  rw [quotient_entropy_eq]
  exact entropy_eq_of_same_fibers fun a b => Quotient.eq.trans (Quotient.eq (r := Setoid.comap A Y)).symm

omit [DecidableEq N] in
theorem comap_statistic_eq_joint_statistic (J : Finset N') (A A' : local_residue_space N' → local_residue_space N) (Y : RelationTerm N) :
    exists_uniform_residue_bound J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - exists_uniform_residue_bound J (Setoid.comap A' Y) =
      joint_statistic (fun a => Quotient.mk Y (A (exists_countable_compatible_extension J a))) fun a => Quotient.mk Y (A' (exists_countable_compatible_extension J a)) := by
  rw [joint_statistic, quotient_comap_eq J A', quotient_entropy_eq]
  congr 1
  refine entropy_eq_of_same_fibers fun a b => ?_
  rw [Prod.mk.injEq, Quotient.eq, Quotient.eq, Quotient.eq]
  rfl

theorem torsion_criterion_of_small_distance (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : local_residue_space N' → local_residue_space N) (Y : RelationTerm N), Y.power_series_evaluation_condition I → finite_event_weight J (fun ω => ¬ exists_integral_tuple_of_valuation_bound I (A ω) (A' ω)) ≤ δ →
      field_tower_derivation_property_of_uniformity J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, h⟩ := joint_statistic_small_of_rare_disagreement (Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : N))))
    (show 0 < (ε / 2) ^ 2 by positivity)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have mat_110 : ∀ A A' : local_residue_space N' → local_residue_space N, finite_event_weight J (fun ω => ¬ exists_integral_tuple_of_valuation_bound I (A ω) (A' ω)) ≤ δ →
      √(exists_uniform_residue_bound J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - exists_uniform_residue_bound J (Setoid.comap A' Y)) ≤ ε / 2 := by
    intro A A' hp
    rw [Real.sqrt_le_iff, comap_statistic_eq_joint_statistic]
    refine ⟨by positivity, h _ _ (Finset.univ.image fun b => Quotient.mk Y (exists_countable_compatible_extension I b)) Finset.card_image_le
      (fun a => Finset.mem_image.2 ⟨_, Finset.mem_univ _, (Quotient.sound (hY (residue_extension_agrees I _))).symm⟩)
      ((event_functional_mono fun a ne e => ne (Quotient.sound (hY e))).trans hp)⟩
  have h₁ := mat_110 A A' hp
  have h₂ := mat_110 A' A ((event_functional_mono fun a ne e => ne ((exists_integral_tuple_of_valuation_bound I).symm e)).trans hp)
  rw [inf_comm] at h₂
  rw [field_tower_derivation_property_of_uniformity]
  linarith

theorem finite_event_uniform_continuity (m : NormalizedMeasureModel N') (h : x.FiniteLeftContinuousFiltration I) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : local_residue_space N' → local_residue_space N), exists_integral_tuple_of_valuation_bound J ≤ Setoid.comap A (exists_integral_tuple_of_valuation_bound I) → exists_integral_tuple_of_valuation_bound J ≤ Setoid.comap A' (exists_integral_tuple_of_valuation_bound I) →
      finite_event_weight J (fun ω => ¬ exists_integral_tuple_of_valuation_bound I (A ω) (A' ω)) ≤ δ → dist (m.F (pullback_configuration A x)) (m.F (pullback_configuration A' x)) ≤ ε := by
  obtain ⟨T, hT⟩ := h.high
  have pos : 0 < max T 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, close⟩ := torsion_criterion_of_small_distance (N' := N') I (div_pos hε pos)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  rw [← mul_div_cancel₀ ε pos.ne']
  refine dist_map_le_of_uniform_bound m (pullback_configuration_filtration h hA).1 (pullback_configuration_filtration h hA').1 (pullback_configuration_filtration h hA).2 (pullback_configuration_filtration h hA').2
    pos.le (fun t ht => ?_) fun t ht => ?_
  · have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h.mono ((le_max_left _ _).trans ht.le)))
    rw [pullback_configuration, pullback_configuration, extension_eq_of_pos _ (pos.trans ht), extension_eq_of_pos _ (pos.trans ht), this]
    rfl
  · rw [pullback_configuration, pullback_configuration, extension_eq_of_pos _ ht, extension_eq_of_pos _ ht]
    exact close J A A' _ (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem pullback_configuration_move (A : local_residue_space N' → local_residue_space N) (g : Equiv.Perm (local_residue_space N')) (x : configuration_space N) :
    (pullback_configuration A x).move g = pullback_configuration (A ∘ g.symm) x := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp only [configuration_space.move, pullback_configuration, mat_100, ht, ite_true]
    exact (coefficient_order_condition.relation_term_order_iso g).map_bot
  · rw [configuration_space.move, pullback_configuration, pullback_configuration, extension_eq_of_pos _ ht, extension_eq_of_pos _ ht]; rfl

theorem relation_term_pullback_bound (J : Finset N') (A : local_residue_space N' → local_residue_space N) {Y : RelationTerm N} (hY : Y.power_series_evaluation_condition I) :
    exists_uniform_residue_bound J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : N)))) := by
  rw [quotient_comap_eq]
  refine (entropy_le_of_fiber_refinement (Z := fun a (n : I) => A (exists_countable_compatible_extension J a) n) fun a b e => Quotient.sound (hY e)).trans ?_
  exact entropy_le_log_card_of_loc _

theorem pairing_eq_integral_sup (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) {x' : configuration_space N} (hx' : x'.ProjectiveKobayashiChain) (h' : x'.FiniteLeftContinuousFiltration I) {L : ℝ}
    (hL : ∀ t, 0 < t → exists_uniform_residue_bound I (x t) ≤ L) :
    pairing_eq_weighted_sum I x x' = ∫ r in Set.Ioc 0 L, sSup (exists_field_extension_of_integral I x r) * sSup (exists_field_extension_of_integral I x' r) := by
  have off : ∀ L : ℝ, (∀ t, 0 < t → exists_uniform_residue_bound I (x t) ≤ L) →
      ∫ r in Set.Ioi 0, sSup (exists_field_extension_of_integral I x r) * sSup (exists_field_extension_of_integral I x' r) =
        ∫ r in Set.Ioc 0 L, sSup (exists_field_extension_of_integral I x r) * sSup (exists_field_extension_of_integral I x' r) := fun L hL => by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun r hr => ?_
    have lt : L < r := not_le.1 fun le => hr.2 ⟨hr.1, le⟩
    have : exists_field_extension_of_integral I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => ((hL t ht.1).trans_lt lt).not_ge ht.2
    simp [this]
  rw [← off L hL, off _ fun t ht => residue_bound_antitone I (h.pos t ht), pairing_eq_weighted_sum,
    intervalIntegral.integral_of_le (residue_bound_nonneg _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    simp only [rounded_index_bound_of_not_mem hx h hr.1, rounded_index_bound_of_not_mem hx' h' hr.1]

theorem filtration_sup_antitone (h : x.FiniteLeftContinuousFiltration I) : AntitoneOn (fun r => sSup (exists_field_extension_of_integral I x r)) (Set.Ioi 0) :=
  fun r hr _ _ le => Real.sSup_le
    (fun _ ht => le_csSup (local_extension_set_bdd_above h hr) ⟨ht.1, le.trans ht.2⟩) (sup_extension_nonneg r)

theorem filtration_sup_le_of_top (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (exists_field_extension_of_integral I x r) ≤ T := Real.sSup_le (fun _ ht => parameter_le_threshold h hT hr ht) h₀

theorem valuation_distance_le_sum_abs (A : local_residue_space N' → local_residue_space N) (hA' : exists_integral_tuple_of_valuation_bound J ≤ Setoid.comap A' (exists_integral_tuple_of_valuation_bound I)) :
    ∃ h, Renaming h J ∧ finite_event_weight J (fun ω => ¬ exists_integral_tuple_of_valuation_bound I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (SizedAtLeastTwo.size (n : N)), |thi_100 (fun a => (fun n : I => A (exists_countable_compatible_extension J a) n) = b) -
        thi_100 fun a => (fun n : I => A' (exists_countable_compatible_extension J a) n) = b| := by
  obtain ⟨e, he⟩ := probability_difference_le_disagreement (fun a (n : I) => A (exists_countable_compatible_extension J a) n) fun a (n : I) => A' (exists_countable_compatible_extension J a) n
  obtain ⟨h, exists_polynomial_lift_with_support, hh⟩ := exists_admissible_permutation J e
  have key : ∀ a, ¬ exists_integral_tuple_of_valuation_bound I (A (exists_countable_compatible_extension J a)) (A' (h (exists_countable_compatible_extension J a))) →
      (fun n : I => A' (exists_countable_compatible_extension J (e a)) n) ≠ fun n : I => A (exists_countable_compatible_extension J a) n := fun a ne eq => by
    have h₁ : exists_integral_tuple_of_valuation_bound J (h (exists_countable_compatible_extension J a)) (exists_countable_compatible_extension J (e a)) :=
      extension_condition_iff_restriction_eq.2 (funext fun n => by rw [hh, extension_restrict_eq])
    have h₂ : exists_integral_tuple_of_valuation_bound I (A' (exists_countable_compatible_extension J (e a))) (A (exists_countable_compatible_extension J a)) := eq
    exact ne ((exists_integral_tuple_of_valuation_bound I).symm ((exists_integral_tuple_of_valuation_bound I).trans (hA' h₁) h₂))
  exact ⟨h⁻¹, exists_polynomial_lift_with_support.exi_104, (event_functional_mono key).trans he⟩
end projective_valuation_matrix_condition

variable {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index}

theorem pull_eq_reindexed_family (k : ℕ) (x : configuration_space prime_measure_index) : x.pull k = pullback_configuration (prime_measure_index.approx k) x := rfl

theorem pull_chain_and_filtration (k : ℕ) (h : x.FiniteLeftContinuousFiltration I) : (x.pull k).ProjectiveKobayashiChain ∧ (x.pull k).FiniteLeftContinuousFiltration (prime_measure_index.lie_100 k I) :=
  pullback_configuration_filtration h (valuation_setoid_le_comap subset_rfl)

theorem tendsto_uniform_frequency (I : Finset prime_measure_index) (b : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))) :
    Tendsto (fun k => thi_100 fun a => (fun n : I => prime_measure_index.approx k (exists_countable_compatible_extension (prime_measure_index.lie_100 k I) a) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))))) :=
  (tendsto_inverse_card I (exists_countable_compatible_extension I b)).congr fun _ => frame_matrix_congr fun _ => extension_condition_iff_restriction_eq

theorem approximation_coordinate_eq {g : Equiv.Perm (local_residue_space prime_measure_index)} (hg : Renaming g I)
    (b : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))) :
    Tendsto (fun k => thi_100 fun a => (fun n : I => g.symm (prime_measure_index.approx k (exists_countable_compatible_extension (prime_measure_index.lie_100 k I) a)) n) = b) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))))) := by
  refine (tendsto_inverse_card I (g (exists_countable_compatible_extension I b))).congr fun k => frame_matrix_congr fun a => .trans ?_ extension_condition_iff_restriction_eq
  exact ⟨fun e => by simpa using hg.exi_104.2 _ _ e, fun e => by simpa using hg.2 _ _ e⟩

theorem tendsto_residue_bound {Y : RelationTerm prime_measure_index} (hY : Y.power_series_evaluation_condition I) :
    Tendsto (fun k => exists_uniform_residue_bound (prime_measure_index.lie_100 k I) (Setoid.comap (prime_measure_index.approx k) Y)) atTop (𝓝 (exists_uniform_residue_bound I Y)) := by
  rw [quotient_entropy_eq I Y]
  refine (tendsto_prime_local_height _ (tendsto_uniform_frequency I) fun b => Quotient.mk Y (exists_countable_compatible_extension I b)).congr fun k => ?_
  rw [quotient_comap_eq]
  congr 1
  exact funext fun a => (Quotient.sound (hY (residue_extension_agrees I _))).symm

theorem eventually_field_extension (h : x.FiniteLeftContinuousFiltration I) {r : ℝ} (hr : r ∉ exists_uniform_residue_bound I '' Set.range x) :
    ∀ᶠ k in atTop, exists_field_extension_of_integral (prime_measure_index.lie_100 k I) (x.pull k) r = exists_field_extension_of_integral I x r := by
  have : ∀ Y ∈ Set.range x, ∀ᶠ k in atTop, RelationTerm.power_series_evaluation_condition Y I →
      (r ≤ exists_uniform_residue_bound (prime_measure_index.lie_100 k I) (Setoid.comap (prime_measure_index.approx k) Y) ↔ r ≤ exists_uniform_residue_bound I Y) := fun Y hY => by
    by_cases on : RelationTerm.power_series_evaluation_condition Y I
    · rcases lt_or_gt_of_ne (show r ≠ exists_uniform_residue_bound I Y from fun e => hr ⟨Y, hY, e.symm⟩) with lt | gt
      · exact ((tendsto_residue_bound on).eventually_const_lt lt).mono fun k hk _ => iff_of_true hk.le lt.le
      · exact ((tendsto_residue_bound on).eventually_lt_const gt).mono fun k hk _ =>
          iff_of_false hk.not_ge gt.not_ge
    · exact .of_forall fun k finset_condition_4 => absurd finset_condition_4 on
  refine ((eventually_all_finite h.finite).2 this).mono fun k hk => Set.ext fun t => ?_
  refine and_congr_right fun ht => ?_
  rw [pull_eq_reindexed_family, pullback_configuration, extension_eq_of_pos _ ht]
  exact hk _ ⟨t, rfl⟩ (h.pos t ht)

theorem exists_nonzero_weighted_fiber (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨t, ht⟩ := h.high
  obtain ⟨t', ht'⟩ := h'.high
  refine ⟨max 1 (max t t'), lt_max_of_lt_left one_pos, top_le_iff.1 (ht.ge.trans (h.mono ?_)),
    top_le_iff.1 (ht'.ge.trans (h'.mono ?_))⟩ <;> simp

theorem tendsto_pull_pairing (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) :
    Tendsto (fun k => pairing_eq_weighted_sum (prime_measure_index.lie_100 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (pairing_eq_weighted_sum I x x')) := by
  set L := Real.log (Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))))
  obtain ⟨T, hT, top, top'⟩ := exists_nonzero_weighted_fiber h h'
  have bound : ∀ {y : configuration_space prime_measure_index}, y.FiniteLeftContinuousFiltration I → y T = ⊤ → ∀ k r, 0 < r →
      |sSup (exists_field_extension_of_integral (prime_measure_index.lie_100 k I) (y.pull k) r)| ≤ T := fun hy e k r hr => by
    rw [abs_of_nonneg (sup_extension_nonneg r)]
    exact filtration_sup_le_of_top (pull_chain_and_filtration k hy).2.mono hT.le (by rw [pull_eq_reindexed_family, pullback_configuration, extension_eq_of_pos _ hT, e]; rfl) hr
  have mea_102 : ∀ {y : configuration_space prime_measure_index}, y.FiniteLeftContinuousFiltration I → ∀ k, AEStronglyMeasurable
      (fun r => sSup (exists_field_extension_of_integral (prime_measure_index.lie_100 k I) (y.pull k) r)) (volume.restrict (Set.Ioc 0 L)) := fun hy k =>
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((filtration_sup_antitone (pull_chain_and_filtration k hy).2).mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
  rw [pairing_eq_integral_sup (L := L) hx h hx' h' fun t ht => relation_term_pullback_bound I id (h.pos t ht)]
  simp only [fun k => pairing_eq_integral_sup (L := L) (pull_chain_and_filtration k h).1 (pull_chain_and_filtration k h).2 (pull_chain_and_filtration k h').1
    (pull_chain_and_filtration k h').2 fun t ht => by rw [pull_eq_reindexed_family, pullback_configuration, extension_eq_of_pos _ ht]; exact relation_term_pullback_bound _ _ (h.pos t ht)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T) (fun k => (mea_102 h k).mul (mea_102 h' k))
    (integrableOn_const (by simp)) (fun k => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bound h top k r hr.1) (bound h' top' k r hr.1) (abs_nonneg _) hT.le
  · have null := ((h.finite.image (exists_uniform_residue_bound I)).union (h'.finite.image (exists_uniform_residue_bound I))).countable.ae_notMem
      (volume.restrict (Set.Ioc 0 L))
    refine null.mono fun r hr => tendsto_const_nhds.congr' ?_
    rw [Set.mem_union, not_or] at hr
    filter_upwards [eventually_field_extension h hr.1, eventually_field_extension h' hr.2] with k e e'
    rw [e, e']

theorem permutation_bad_event_measure {g : Equiv.Perm (local_residue_space prime_measure_index)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (local_residue_space indexed_three_by_three_matrix), (∀ k, Renaming (h k) (prime_measure_index.lie_100 k I)) ∧
      Tendsto (fun k => finite_event_weight (prime_measure_index.lie_100 k I) fun ω =>
        ¬ exists_integral_tuple_of_valuation_bound I (g.symm (prime_measure_index.approx k ω)) (prime_measure_index.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h exists_polynomial_lift_with_support le using fun k => valuation_distance_le_sum_abs (g.symm ∘ prime_measure_index.approx k)
    (valuation_setoid_le_comap (k := k) (I := I) subset_rfl)
  have lim := tendsto_finsetSum Finset.univ fun b _ =>
    ((approximation_coordinate_eq hg b).sub (tendsto_uniform_frequency I b)).abs
  rw [sub_self, abs_zero, Finset.sum_const_zero] at lim
  exact ⟨h, exists_polynomial_lift_with_support, squeeze_zero (fun k => frame_weight_nonneg _) le lim⟩

end Ari_102.FiniteIntegration
