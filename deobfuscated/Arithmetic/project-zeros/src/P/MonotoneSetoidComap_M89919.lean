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
  fun _ _ h _ _ hab => h hab

private theorem valuation_relation_iff_fun_eq {M : Type} [SizedAtLeastTwo M] {K : Finset M} {u v : local_residue_space M} :
    exists_integral_tuple_of_valuation_bound K u v ↔ (fun n : K => u n) = fun n : K => v n := Iff.rfl

omit [DecidableEq N] [DecidableEq N'] in
private theorem comap_top_relation (A : local_residue_space N' → local_residue_space N) : Setoid.comap A (⊤ : RelationTerm N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => trivial

omit [DecidableEq N] [DecidableEq N'] in
private theorem pullback_configuration_of_pos {t : ℝ} (ht : 0 < t) : pullback_configuration A x t = Setoid.comap A (x t) :=
  extension_eq_of_pos _ ht

omit [DecidableEq N] in
theorem pullback_configuration_filtration (h : x.FiniteLeftContinuousFiltration I) (hA : exists_integral_tuple_of_valuation_bound J ≤ Setoid.comap A (exists_integral_tuple_of_valuation_bound I)) :
    (pullback_configuration A x).ProjectiveKobayashiChain ∧ (pullback_configuration A x).FiniteLeftContinuousFiltration J :=
  kobayashi_chain_properties ((monotone_setoid_comap A).comp h.mono)
    ((h.finite.image _).subset (Set.range_comp (Setoid.comap A) x).le)
    (fun t => (h.left t).imp fun _ ⟨hε, hs⟩ =>
      ⟨hε, fun s hs' => congrArg (Setoid.comap A) (hs s hs')⟩)
    (h.high.imp fun _ ht => (congrArg _ ht).trans (comap_top_relation A))
    fun t ht => hA.trans (monotone_setoid_comap A (h.pos t ht))

theorem extension_restrict_eq (I : Finset N) (b : (n : I) → Fin (SizedAtLeastTwo.size (n : N))) :
    (fun n : I => exists_countable_compatible_extension I b n) = b := by
  funext n
  simp [exists_countable_compatible_extension]

theorem extension_condition_iff_restriction_eq {ω : local_residue_space N} {b : (n : I) → Fin (SizedAtLeastTwo.size (n : N))} :
    exists_integral_tuple_of_valuation_bound I ω (exists_countable_compatible_extension I b) ↔ (fun n : I => ω n) = b := by
  rw [valuation_relation_iff_fun_eq, extension_restrict_eq]

theorem residue_extension_agrees (I : Finset N) (ω : local_residue_space N) : exists_integral_tuple_of_valuation_bound I ω (exists_countable_compatible_extension I fun n => ω n) :=
  extension_condition_iff_restriction_eq.2 rfl

omit [DecidableEq N] in
theorem quotient_comap_eq (J : Finset N') (A : local_residue_space N' → local_residue_space N) (Y : RelationTerm N) :
    exists_uniform_residue_bound J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (exists_countable_compatible_extension J a)) :=
  (quotient_entropy_eq J _).trans (entropy_eq_of_same_fibers fun _ _ => by
    simp only [Quotient.eq]
    rfl)

omit [DecidableEq N] in
theorem comap_statistic_eq_joint_statistic (J : Finset N') (A A' : local_residue_space N' → local_residue_space N) (Y : RelationTerm N) :
    exists_uniform_residue_bound J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - exists_uniform_residue_bound J (Setoid.comap A' Y) =
      joint_statistic (fun a => Quotient.mk Y (A (exists_countable_compatible_extension J a))) fun a => Quotient.mk Y (A' (exists_countable_compatible_extension J a)) := by
  rw [quotient_comap_eq J A' Y, quotient_entropy_eq, joint_statistic]
  congr 1
  exact entropy_eq_of_same_fibers fun _ _ => by
    simp only [Prod.ext_iff, Quotient.eq]
    rfl

theorem torsion_criterion_of_small_distance (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : local_residue_space N' → local_residue_space N) (Y : RelationTerm N), Y.power_series_evaluation_condition I → finite_event_weight J (fun ω => ¬ exists_integral_tuple_of_valuation_bound I (A ω) (A' ω)) ≤ δ →
      field_tower_derivation_property_of_uniformity J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hF⟩ := joint_statistic_small_of_rare_disagreement (Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : N))))
    (pow_pos (half_pos hε) 2)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have key : ∀ B B' : local_residue_space N' → local_residue_space N, finite_event_weight J (fun ω => ¬ exists_integral_tuple_of_valuation_bound I (B ω) (B' ω)) ≤ δ →
      √(exists_uniform_residue_bound J (Setoid.comap B Y ⊓ Setoid.comap B' Y) - exists_uniform_residue_bound J (Setoid.comap B' Y)) ≤ ε / 2 := by
    intro B B' hB
    rw [comap_statistic_eq_joint_statistic, Real.sqrt_le_left (half_pos hε).le]
    exact (hF _ _ (Finset.univ.image fun b => Quotient.mk Y (exists_countable_compatible_extension I b))
      (Finset.card_image_le.trans_eq Finset.card_univ)
      (fun a => Finset.mem_image.2 ⟨fun n : I => B (exists_countable_compatible_extension J a) n, Finset.mem_univ _,
        (Quotient.sound (hY (residue_extension_agrees I _))).symm⟩)
      ((event_functional_mono fun _ h hf => h (Quotient.sound (hY hf))).trans hB))
  have h2 := key A' A ((frame_matrix_congr fun _ => not_congr ⟨(exists_integral_tuple_of_valuation_bound I).symm, (exists_integral_tuple_of_valuation_bound I).symm⟩).trans_le hp)
  rw [inf_comm] at h2
  unfold field_tower_derivation_property_of_uniformity
  linarith [key A A' hp]

theorem finite_event_uniform_continuity (m : NormalizedMeasureModel N') (h : x.FiniteLeftContinuousFiltration I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Finset N') (A A' : local_residue_space N' → local_residue_space N),
      exists_integral_tuple_of_valuation_bound J ≤ Setoid.comap A (exists_integral_tuple_of_valuation_bound I) → exists_integral_tuple_of_valuation_bound J ≤ Setoid.comap A' (exists_integral_tuple_of_valuation_bound I) →
      finite_event_weight J (fun ω => ¬ exists_integral_tuple_of_valuation_bound I (A ω) (A' ω)) ≤ δ →
      dist (m.F (pullback_configuration A x)) (m.F (pullback_configuration A' x)) ≤ ε := by
  obtain ⟨t₀, ht₀⟩ := h.high
  have hT : (0 : ℝ) < max t₀ 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, hg⟩ := torsion_criterion_of_small_distance (N' := N') I (div_pos hε hT)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  obtain ⟨c, o⟩ := pullback_configuration_filtration h hA
  obtain ⟨c', o'⟩ := pullback_configuration_filtration h hA'
  refine (dist_map_le_of_uniform_bound m (T := max t₀ 1) (ε := ε / max t₀ 1) c c' o o' hT.le (fun t ht => ?_)
    fun t ht => ?_).trans_eq (by field_simp)
  · simp only [pullback_configuration_of_pos (hT.trans ht), comap_top_relation,
      top_unique (ht₀.symm.trans_le (h.mono ((le_max_left _ _).trans ht.le)))]
  · simp only [pullback_configuration_of_pos ht]
    exact hg J A A' (x t) (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem pullback_configuration_move (A : local_residue_space N' → local_residue_space N) (g : Equiv.Perm (local_residue_space N')) (x : configuration_space N) :
    (pullback_configuration A x).move g = pullback_configuration (A ∘ g.symm) x := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [configuration_space.move, pullback_configuration, mat_100, ite_eq_left ht]
    exact eq_bot_iff.2 fun a b h => g.symm.injective h
  · simp only [configuration_space.move, pullback_configuration, mat_100, ite_eq_right ht]
    rfl

theorem relation_term_pullback_bound (J : Finset N') (A : local_residue_space N' → local_residue_space N) {Y : RelationTerm N} (hY : Y.power_series_evaluation_condition I) :
    exists_uniform_residue_bound J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : N)))) := by
  rw [quotient_comap_eq]
  exact (entropy_le_of_fiber_refinement (Z := fun a => fun n : I => A (exists_countable_compatible_extension J a) n)
    fun a a' h => Quotient.sound (hY h)).trans (entropy_le_log_card_of_loc _)

theorem pairing_eq_integral_sup (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) {x' : configuration_space N} (hx' : x'.ProjectiveKobayashiChain) (h' : x'.FiniteLeftContinuousFiltration I)
    {L : ℝ} (hL : ∀ t, 0 < t → exists_uniform_residue_bound I (x t) ≤ L) :
    pairing_eq_weighted_sum I x x' = ∫ r in Set.Ioc 0 L, sSup (exists_field_extension_of_integral I x r) * sSup (exists_field_extension_of_integral I x' r) := by
  have off : ∀ M, ∀ r ∈ Set.Ioc 0 M \ Set.Ioc 0 (min L (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I))),
      sSup (exists_field_extension_of_integral I x r) * sSup (exists_field_extension_of_integral I x' r) = 0 := fun M r hr => by
    rw [Set.eq_empty_of_forall_notMem (s := exists_field_extension_of_integral I x r) fun t ⟨ht, exists_log_height_bound_of_monic⟩ => hr.2 ⟨hr.1.1,
      le_min (exists_log_height_bound_of_monic.trans (hL t ht)) (exists_log_height_bound_of_monic.trans (residue_bound_antitone I (h.pos t ht)))⟩, Real.sSup_empty, zero_mul]
  rw [pairing_eq_weighted_sum, intervalIntegral.integral_of_le (residue_bound_nonneg _ _)]
  calc _ = ∫ r in Set.Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I)), sSup (exists_field_extension_of_integral I x r) * sSup (exists_field_extension_of_integral I x' r) :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr => by
          simp only [rounded_index_bound_of_not_mem hx h hr.1, rounded_index_bound_of_not_mem hx' h' hr.1]
    _ = _ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_right _ _)) (off _),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_left _ _)) (off _)]

theorem filtration_sup_antitone (h : x.FiniteLeftContinuousFiltration I) :
    AntitoneOn (fun r => sSup (exists_field_extension_of_integral I x r)) (Set.Ioi 0) := by
  intro r hr r' _ hrr'
  dsimp only
  rcases (exists_field_extension_of_integral I x r').eq_empty_or_nonempty with e | e
  · rw [e, Real.sSup_empty]
    exact sup_extension_nonneg r
  · exact csSup_le_csSup (local_extension_set_bdd_above h hr) e fun t ht => ⟨ht.1, hrr'.trans ht.2⟩

theorem filtration_sup_le_of_top (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (exists_field_extension_of_integral I x r) ≤ T :=
  Real.sSup_le (fun _ ht => parameter_le_threshold h hT hr ht) h₀

private def residue_permutation (J : Finset N') (e : Equiv.Perm ((n : J) → Fin (SizedAtLeastTwo.size (n : N')))) :
    Equiv.Perm (local_residue_space N') where
  toFun ω n := if hn : n ∈ J then e (fun m : J => ω m) ⟨n, hn⟩ else ω n
  invFun ω n := if hn : n ∈ J then e.symm (fun m : J => ω m) ⟨n, hn⟩ else ω n
  left_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]
  right_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]

private theorem coordinate_transform_restrict (e : Equiv.Perm ((n : J) → Fin (SizedAtLeastTwo.size (n : N'))))
    (ω : local_residue_space N') :
    (fun m : J => residue_permutation J e ω m) = e fun m : J => ω m := funext fun m => dite_eq_left m.2

theorem valuation_distance_le_sum_abs (A : local_residue_space N' → local_residue_space N) (hA' : exists_integral_tuple_of_valuation_bound J ≤ Setoid.comap A' (exists_integral_tuple_of_valuation_bound I)) :
    ∃ h, Renaming h J ∧ finite_event_weight J (fun ω => ¬ exists_integral_tuple_of_valuation_bound I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (SizedAtLeastTwo.size (n : N)),
        |thi_100 (fun a => (fun n : I => A (exists_countable_compatible_extension J a) n) = b) -
          thi_100 fun a => (fun n : I => A' (exists_countable_compatible_extension J a) n) = b| := by
  obtain ⟨e, he⟩ := probability_difference_le_disagreement (fun a => fun n : I => A (exists_countable_compatible_extension J a) n)
    fun a => fun n : I => A' (exists_countable_compatible_extension J a) n
  refine ⟨residue_permutation J e.symm, ⟨fun ω => coefficient_order_condition.uniform_criterion_iff_congruent.2 fun n hn => dite_eq_right hn, fun ω ω' hω =>
    valuation_relation_iff_fun_eq.2 (by rw [coordinate_transform_restrict, coordinate_transform_restrict, valuation_relation_iff_fun_eq.1 hω])⟩,
    (frame_matrix_congr fun a => ?_).trans_le he⟩
  have h1 : exists_integral_tuple_of_valuation_bound I (A' ((residue_permutation J e.symm).symm (exists_countable_compatible_extension J a))) (A' (exists_countable_compatible_extension J (e a))) :=
    hA' (extension_condition_iff_restriction_eq.2 ((coordinate_transform_restrict e _).trans (congrArg e (extension_restrict_eq J a))))
  dsimp only
  rw [valuation_relation_iff_fun_eq, valuation_relation_iff_fun_eq.1 h1, eq_comm]

private theorem restriction_eq_iff_1 {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) (u : local_residue_space N)
    (b : (n : I) → Fin (SizedAtLeastTwo.size (n : N))) :
    (fun n : I => g.symm u n) = b ↔ (fun n : I => u n) = fun n : I => g (exists_countable_compatible_extension I b) n := by
  have key : ∀ v : local_residue_space N, (fun n : I => v n) = fun n : I => g (exists_countable_compatible_extension I fun n : I => g.symm v n) n :=
    fun v => by
      have := hg.2 _ _ (residue_extension_agrees I (g.symm v))
      rwa [Equiv.apply_symm_apply] at this
  have inj : Function.Injective fun c => fun n : I => g (exists_countable_compatible_extension I c) n :=
    Finite.injective_iff_surjective.2 fun d => ⟨_, (key _).symm.trans (extension_restrict_eq I d)⟩
  exact ⟨fun hb => hb ▸ key u, fun hu => inj ((key u).symm.trans hu)⟩
end projective_valuation_matrix_condition

variable {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index}

theorem pull_eq_reindexed_family (k : ℕ) (x : configuration_space prime_measure_index) : x.pull k = pullback_configuration (prime_measure_index.approx k) x := rfl

theorem pull_chain_and_filtration (k : ℕ) (h : x.FiniteLeftContinuousFiltration I) : (x.pull k).ProjectiveKobayashiChain ∧ (x.pull k).FiniteLeftContinuousFiltration (prime_measure_index.lie_100 k I) :=
  pullback_configuration_filtration h (valuation_setoid_le_comap subset_rfl)

theorem tendsto_uniform_frequency (I : Finset prime_measure_index) (b : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))) :
    Tendsto (fun k => thi_100 fun a => (fun n : I => prime_measure_index.approx k (exists_countable_compatible_extension (prime_measure_index.lie_100 k I) a) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))))) := by
  simpa only [finite_event_weight, extension_condition_iff_restriction_eq] using tendsto_inverse_card I (exists_countable_compatible_extension I b)

theorem approximation_coordinate_eq {g : Equiv.Perm (local_residue_space prime_measure_index)} (hg : Renaming g I)
    (b : (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))) :
    Tendsto (fun k => thi_100 fun a =>
        (fun n : I => g.symm (prime_measure_index.approx k (exists_countable_compatible_extension (prime_measure_index.lie_100 k I) a)) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))))) :=
  (tendsto_uniform_frequency I fun n : I => g (exists_countable_compatible_extension I b) n).congr fun _ =>
    frame_matrix_congr fun _ => (restriction_eq_iff_1 hg _ b).symm

theorem tendsto_residue_bound {Y : RelationTerm prime_measure_index} (hY : Y.power_series_evaluation_condition I) :
    Tendsto (fun k => exists_uniform_residue_bound (prime_measure_index.lie_100 k I) (Setoid.comap (prime_measure_index.approx k) Y)) atTop
      (𝓝 (exists_uniform_residue_bound I Y)) := by
  rw [quotient_entropy_eq]
  refine (tendsto_prime_local_height (fun k (a : (n : prime_measure_index.lie_100 k I) → Fin (SizedAtLeastTwo.size (n : indexed_three_by_three_matrix))) =>
    fun n : I => prime_measure_index.approx k (exists_countable_compatible_extension (prime_measure_index.lie_100 k I) a) n) (tendsto_uniform_frequency I)
    fun b => Quotient.mk Y (exists_countable_compatible_extension I b)).congr fun k => ?_
  rw [quotient_comap_eq]
  exact congrArg H <| funext fun _ => (Quotient.sound (hY (residue_extension_agrees I _))).symm

theorem eventually_field_extension (h : x.FiniteLeftContinuousFiltration I) {r : ℝ} (hr : r ∉ exists_uniform_residue_bound I '' Set.range x) :
    ∀ᶠ k in atTop, exists_field_extension_of_integral (prime_measure_index.lie_100 k I) (x.pull k) r = exists_field_extension_of_integral I x r := by
  have exi_115 : ∀ Y ∈ Set.range x ∩ {Y | RelationTerm.power_series_evaluation_condition Y I}, ∀ᶠ k in atTop,
      (r ≤ exists_uniform_residue_bound (prime_measure_index.lie_100 k I) (Setoid.comap (prime_measure_index.approx k) Y) ↔ r ≤ exists_uniform_residue_bound I Y) := by
    rintro Y ⟨⟨t, rfl⟩, hY⟩
    rcases lt_or_gt_of_ne (fun e => hr ⟨x t, ⟨t, rfl⟩, e.symm⟩ : r ≠ exists_uniform_residue_bound I (x t)) with hl | hl
    · exact ((tendsto_residue_bound hY).eventually (lt_mem_nhds hl)).mono fun k hk =>
        iff_of_true hk.le hl.le
    · exact ((tendsto_residue_bound hY).eventually (gt_mem_nhds hl)).mono fun k hk =>
        iff_of_false hk.not_ge hl.not_ge
  refine ((Filter.eventually_all_finite (h.finite.inter_of_left _)).2 exi_115).mono fun k hk =>
    Set.ext fun t => ?_
  simp only [exists_field_extension_of_integral, Set.mem_ofPred_eq]
  refine and_congr_right fun ht => ?_
  rw [pull_eq_reindexed_family, pullback_configuration_of_pos ht]
  exact hk _ ⟨⟨t, rfl⟩, h.pos t ht⟩

theorem exists_nonzero_weighted_fiber (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := And.intro h.high h'.high
  exact ⟨max (max t t') 1, lt_max_of_lt_right one_pos,
    top_unique (ht.symm.trans_le (h.mono (by simp))),
    top_unique (ht'.symm.trans_le (h'.mono (by simp)))⟩

theorem tendsto_pull_pairing (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) :
    Tendsto (fun k => pairing_eq_weighted_sum (prime_measure_index.lie_100 k I) (x.pull k) (x'.pull k)) atTop
      (𝓝 (pairing_eq_weighted_sum I x x')) := by
  obtain ⟨T, hT, h_loc_6446, h_arg_6637⟩ := exists_nonzero_weighted_fiber h h'
  set L := Real.log (Fintype.card ((n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))))
  have top : ∀ {y : configuration_space prime_measure_index}, y.FiniteLeftContinuousFiltration I → y T = ⊤ → ∀ k r, 0 < r →
      ‖sSup (exists_field_extension_of_integral (prime_measure_index.lie_100 k I) (y.pull k) r)‖ ≤ T := fun hy hyT k r hr => by
    rw [Real.norm_of_nonneg (sup_extension_nonneg r)]
    exact filtration_sup_le_of_top (pull_chain_and_filtration k hy).2.mono hT.le
      (by rw [pull_eq_reindexed_family, pullback_configuration_of_pos hT, hyT, comap_top_relation]) hr
  have mea_102 : ∀ {y : configuration_space indexed_three_by_three_matrix} {J : Finset indexed_three_by_three_matrix}, y.FiniteLeftContinuousFiltration J →
      AEMeasurable (fun r => sSup (exists_field_extension_of_integral J y r)) (volume.restrict (Set.Ioc 0 L)) := fun hy =>
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((filtration_sup_antitone hy).mono Set.Ioc_subset_Ioi_self)
  rw [pairing_eq_integral_sup hx h hx' h' (L := L) fun t ht => relation_term_pullback_bound I id (h.pos t ht)]
  refine Tendsto.congr (fun k => (pairing_eq_integral_sup (pull_chain_and_filtration k h).1 (pull_chain_and_filtration k h).2
    (pull_chain_and_filtration k h').1 (pull_chain_and_filtration k h').2 (L := L) fun t ht => ?_).symm) ?_
  · rw [pull_eq_reindexed_family, pullback_configuration_of_pos ht]
    exact relation_term_pullback_bound _ _ (h.pos t ht)
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T)
    (fun k => ((mea_102 (pull_chain_and_filtration k h).2).mul (mea_102 (pull_chain_and_filtration k h').2)).aestronglyMeasurable)
    (integrable_const _) (fun k => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul]
    exact mul_le_mul (top h h_loc_6446 k r hr.1) (top h' h_arg_6637 k r hr.1) (norm_nonneg _) hT.le
  · filter_upwards [ae_restrict_of_ae (((h.finite.image (exists_uniform_residue_bound I)).union
      (h'.finite.image (exists_uniform_residue_bound I))).countable.ae_notMem volume)] with r hr
    exact tendsto_const_nhds.congr' (((eventually_field_extension h fun e => hr (Or.inl e)).and
      (eventually_field_extension h' fun e => hr (Or.inr e))).mono fun k hk => by
        simp only [hk.1, hk.2])

theorem permutation_bad_event_measure {g : Equiv.Perm (local_residue_space prime_measure_index)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (local_residue_space indexed_three_by_three_matrix), (∀ k, Renaming (h k) (prime_measure_index.lie_100 k I)) ∧
      Tendsto (fun k => finite_event_weight (prime_measure_index.lie_100 k I) fun ω =>
        ¬ exists_integral_tuple_of_valuation_bound I (g.symm (prime_measure_index.approx k ω)) (prime_measure_index.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h hh hb using fun k => valuation_distance_le_sum_abs (J := prime_measure_index.lie_100 k I) (I := I)
    (fun ω => g.symm (prime_measure_index.approx k ω)) (valuation_setoid_le_comap (k := k) subset_rfl)
  refine ⟨h, hh, squeeze_zero (fun k => frame_weight_nonneg _) hb ?_⟩
  simpa only [sub_self, abs_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun b _ =>
    ((approximation_coordinate_eq hg b).sub (tendsto_uniform_frequency I b)).abs

end Ari_102.FiniteIntegration
