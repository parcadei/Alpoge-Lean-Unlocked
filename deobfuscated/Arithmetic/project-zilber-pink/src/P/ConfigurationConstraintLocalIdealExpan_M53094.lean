module

public import P.ConfigurationConditionTransform_M24852
public import P.UniformCriterionIffCongruent_M12953

@[expose] public section

noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMeasureMatrices
variable {I I' : Finset indexed_three_by_three_matrix} {x x' : configuration_space indexed_three_by_three_matrix}

theorem renaming_symm {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) : Renaming g.symm I := by
  classical
  have hoff (ω : local_residue_space indexed_three_by_three_matrix) n (hn : n ∉ I) : g.symm ω n = ω n := by
    simpa using (coefficient_order_condition.uniform_criterion_iff_congruent.1 (hg.1 (g.symm ω)) n hn).symm
  refine ⟨fun ω => coefficient_order_condition.uniform_criterion_iff_congruent.2 fun n hn => hoff ω n hn,
    fun ω ω' h => coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => ?_⟩
  let η : local_residue_space indexed_three_by_three_matrix := fun m => if m ∈ I then g.symm ω' m else g.symm ω m
  have hη : g η = ω := funext fun m => by
    by_cases hm : m ∈ I
    · have h1 := coefficient_order_condition.invariant_pair_approximation_iff.1 (hg.2 η (g.symm ω')
        (coefficient_order_condition.invariant_pair_approximation_iff.2 fun k hk => by simp [η, hk])) m hm
      rw [h1, Equiv.apply_symm_apply, coefficient_order_condition.invariant_pair_approximation_iff.1 h m hm]
    · rw [coefficient_order_condition.uniform_criterion_iff_congruent.1 (hg.1 η) m hm]
      simp [η, hm, hoff ω m hm]
  rw [← show η = g.symm ω by simp [← hη]]
  simp [η, hn]

theorem configuration_of_negative_bot (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → RelationTerm.power_series_evaluation_condition (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : configuration_constraint I x := by
  have hon : x.FiniteLeftContinuousFiltration I := by
    refine ⟨mono, finite, fun t => ?_, ⟨0, neg 0 le_rfl⟩, high, pos, fun t ht => ?_⟩
    · rcases lt_or_ge 0 t with ht | ht
      · exact left t ht
      · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · classical
      refine (neg t ht).trans (le_antisymm bot_le fun a b hab => ?_)
      rw [configuration_space.relative_differential_annulus_bound, neg t ht, bot_sup_eq, Setoid.inf_iff_and, coefficient_order_condition.invariant_pair_approximation_iff, coefficient_order_condition.uniform_criterion_iff_congruent] at hab
      rw [Setoid.bot_def]
      exact funext fun n => if hn : n ∈ I then hab.1 n hn else hab.2 n hn
  exact ⟨⟨⟨I, hon⟩, neg⟩, hon⟩

theorem configuration_constraint_mono (h : configuration_constraint I x) (hI : I ⊆ I') : configuration_constraint I' x := ⟨h.1, coefficient_order_condition.finite_left_continuous_filtration_mono_1 h.2 hI⟩

theorem configuration_constraint_local_ideal_expansion (I : Finset indexed_three_by_three_matrix) : configuration_constraint I configuration_space.exists_bounded_local_ideal_expansion :=
  ⟨⟨⟨∅, coefficient_order_condition.empty_configuration_filtration⟩, fun t ht => by simp [coefficient_order_condition.configuration_step_apply, ht]⟩,
    coefficient_order_condition.finite_left_continuous_filtration_mono_1 coefficient_order_condition.empty_configuration_filtration (Finset.empty_subset I)⟩

theorem configuration_constraint_scale (h : configuration_constraint I x) {y : ℝ} (hy : 0 < y) : configuration_constraint I (x.eval_weighted_homogeneous_scale y) := by
  refine configuration_of_negative_bot (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (Set.range_comp_subset_range (· / y) x)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy))
    (fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le))
  · obtain ⟨ε, hε, hc⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => hc _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [sub_lt_comm, ← sub_div, div_lt_iff₀ hy]
    linarith [hs.1]
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by simp [configuration_space.eval_weighted_homogeneous_scale, hy.ne', ht]⟩

theorem configuration_initial_value (x : configuration_space indexed_three_by_three_matrix) : configuration_condition_transform x 0 = configuration_space.exists_bounded_local_ideal_expansion := by simp [configuration_condition_transform]

theorem configuration_transform (h : configuration_constraint I x) (y : ℝ) : configuration_constraint I (configuration_condition_transform x y) := by
  unfold configuration_condition_transform; split_ifs with hy
  exacts [configuration_constraint_local_ideal_expansion I, configuration_constraint_scale h (not_le.1 hy)]

theorem transformed_kobayashi_chain (h : x.ProjectiveKobayashiChain) (y : ℝ) : (configuration_condition_transform x y).ProjectiveKobayashiChain :=
  let ⟨_, hI⟩ := h.1; (configuration_transform ⟨h, hI⟩ y).1

private theorem configuration_constraint_add_1 (h : configuration_constraint I x) (h' : configuration_constraint I x') : configuration_constraint I (x.add x') := by
  have e : x.add x' = fun t => x t ⊓ x' t := funext fun t => by
    unfold configuration_space.add; split_ifs with ht
    exacts [by simp [h.1.2 t ht, h'.1.2 t ht], rfl]
  rw [e]
  refine configuration_of_negative_bot (fun s t hst => inf_le_inf (h.2.mono hst) (h'.2.mono hst))
    ((h.2.finite.image2 (· ⊓ ·) h'.2.finite).subset ?_) (fun t _ => ?_) ?_
    (fun t ht => le_inf (h.2.pos t ht) (h'.2.pos t ht))
    (fun t ht => by simp [h.1.2 t ht, h'.1.2 t ht])
  · rintro _ ⟨t, rfl⟩; exact Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩
  · obtain ⟨a, ha, hc⟩ := h.2.left t
    obtain ⟨b, hb, hc'⟩ := h'.2.left t
    refine ⟨min a b, lt_min ha hb, fun s hs => ?_⟩
    simp only [hc s ⟨by linarith [hs.1, min_le_left a b], hs.2⟩,
      hc' s ⟨by linarith [hs.1, min_le_right a b], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    exact ⟨max a b, eq_top_iff.2 (le_inf (ha.symm.trans_le (h.2.mono (le_max_left a b)))
      (hb.symm.trans_le (h'.2.mono (le_max_right a b))))⟩

theorem configuration_constraint_add (h : configuration_constraint I x) (h' : configuration_constraint I' x') : configuration_constraint (I ∪ I') (x.add x') :=
  configuration_constraint_add_1 (configuration_constraint_mono h Finset.subset_union_left) (configuration_constraint_mono h' Finset.subset_union_right)

theorem configuration_constraint_move (h : configuration_constraint I x) {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) :
    configuration_constraint I (x.move g) := by
  have hon := coefficient_order_condition.filtration_move h.2 hg (renaming_symm hg)
  refine ⟨⟨⟨I, hon⟩, fun t ht => ?_⟩, hon⟩
  show coefficient_order_condition.relation_term_order_iso g (x t) = ⊥
  rw [h.1.2 t ht, map_bot]

theorem configuration_add_identity (x : configuration_space indexed_three_by_three_matrix) : x.add configuration_space.exists_bounded_local_ideal_expansion = x ∧ configuration_space.exists_bounded_local_ideal_expansion.add x = x := by
  constructor <;> funext t <;> unfold configuration_space.add <;> split_ifs <;> simp [coefficient_order_condition.configuration_step_apply, *]

theorem move_base_configuration (g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)) : (configuration_space.exists_bounded_local_ideal_expansion : configuration_space indexed_three_by_three_matrix).move g = configuration_space.exists_bounded_local_ideal_expansion := by
  funext t
  show coefficient_order_condition.relation_term_order_iso g _ = _
  rw [coefficient_order_condition.configuration_step_apply]
  split_ifs <;> simp

theorem transform_move (x : configuration_space indexed_three_by_three_matrix) (g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)) (y : ℝ) :
    configuration_condition_transform (x.move g) y = (configuration_condition_transform x y).move g := by
  unfold configuration_condition_transform; split_ifs
  exacts [(move_base_configuration g).symm, rfl]

theorem configuration_transform_add_left (x x' : configuration_space indexed_three_by_three_matrix) (y : ℝ) : configuration_condition_transform (x.add x') y = (configuration_condition_transform x y).add (configuration_condition_transform x' y) := by
  unfold configuration_condition_transform; split_ifs with hy
  · exact (configuration_add_identity _).1.symm
  · funext t
    simp [configuration_space.add, configuration_space.eval_weighted_homogeneous_scale, div_le_iff₀ (not_le.1 hy)]

theorem agree_on_finset_refl (h : x.FiniteLeftContinuousFiltration I) : configuration_space.agree_on_finset I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun hst => sup_le_sup_right (h.mono hst) _)
    (fun polynomial_criterion_of_level_bounds => sup_le_sup_right (h.mono polynomial_criterion_of_level_bounds) _)⟩

theorem configuration_pairing_nonnegative (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : 0 ≤ configuration_space.pairing_eq_weighted_sum I x x := by
  refine intervalIntegral.integral_nonneg (Finset.expect_nonneg fun a _ => ?_)
    fun _ _ => mul_self_nonneg _
  exact neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

end Ari_102.FiniteConfigurations.FiniteMeasureMatrices
