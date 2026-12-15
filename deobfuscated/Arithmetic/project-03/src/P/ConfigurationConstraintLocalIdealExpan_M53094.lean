module

public import P.ConfigurationConditionTransform_M24852
public import P.UniformCriterionIffCongruent_M12953

@[expose] public section

noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMeasureMatrices
variable {I I' : Finset indexed_three_by_three_matrix} {x x' : configuration_space indexed_three_by_three_matrix}

theorem renaming_symm {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) : Renaming g.symm I := by
  have h1 : ∀ ω, exists_common_exceptional_integer I (g.symm ω) ω := fun ω => (exists_common_exceptional_integer I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η : local_residue_space indexed_three_by_three_matrix := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη : exists_integral_tuple_of_valuation_bound I η (g.symm ω') := coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => ite_eq_left hn
  have hg' : g η = ω := funext fun n => by
    by_cases hn : n ∈ I
    · rw [coefficient_order_condition.invariant_pair_approximation_iff.1 (hg.2 _ _ hη) n hn, g.apply_symm_apply]
      exact (coefficient_order_condition.invariant_pair_approximation_iff.1 e n hn).symm
    · rw [coefficient_order_condition.uniform_criterion_iff_congruent.1 (hg.1 η) n hn, ← coefficient_order_condition.uniform_criterion_iff_congruent.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]

theorem exceptional_inf_eq_bot (I : Finset indexed_three_by_three_matrix) : exists_integral_tuple_of_valuation_bound I ⊓ exists_common_exceptional_integer I = ⊥ := by
  refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [coefficient_order_condition.invariant_pair_approximation_iff.1 e.1 n hn, coefficient_order_condition.uniform_criterion_iff_congruent.1 e.2 n hn]

theorem configuration_of_negative_bot (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → RelationTerm.power_series_evaluation_condition (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : configuration_constraint I x := by
  have on : x.FiniteLeftContinuousFiltration I :=
    { mono, finite, high, pos
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        · exact left t ht
      low := ⟨0, neg 0 le_rfl⟩
      neg := fun t ht => by rw [configuration_space.relative_differential_annulus_bound, neg t ht, bot_sup_eq, exceptional_inf_eq_bot] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

theorem configuration_constraint_mono (h : configuration_constraint I x) (hI : I ⊆ I') : configuration_constraint I' x := ⟨h.1, coefficient_order_condition.finite_left_continuous_filtration_mono_1 h.2 hI⟩

theorem configuration_constraint_local_ideal_expansion (I : Finset indexed_three_by_three_matrix) : configuration_constraint I configuration_space.exists_bounded_local_ideal_expansion :=
  configuration_constraint_mono ⟨⟨⟨∅, coefficient_order_condition.empty_configuration_filtration⟩, fun t ht => by rw [coefficient_order_condition.configuration_step_apply, ite_eq_left ht]⟩, coefficient_order_condition.empty_configuration_filtration⟩
    (Finset.empty_subset I)

theorem configuration_constraint_scale (h : configuration_constraint I x) {y : ℝ} (hy : 0 < y) : configuration_constraint I (x.eval_weighted_homogeneous_scale y) := by
  refine configuration_of_negative_bot (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy)) fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le)
  · obtain ⟨ε, hε, eq⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => eq _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [lt_div_iff₀ hy, sub_mul, div_mul_cancel₀ t hy.ne']
    exact hs.1
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by rw [configuration_space.eval_weighted_homogeneous_scale, mul_div_cancel_right₀ t hy.ne', ht]⟩

theorem configuration_initial_value (x : configuration_space indexed_three_by_three_matrix) : configuration_condition_transform x 0 = configuration_space.exists_bounded_local_ideal_expansion := ite_eq_left le_rfl

theorem configuration_transform (h : configuration_constraint I x) (y : ℝ) : configuration_constraint I (configuration_condition_transform x y) := by
  unfold configuration_condition_transform
  split_ifs with hy
  exacts [configuration_constraint_local_ideal_expansion I, configuration_constraint_scale h (not_le.1 hy)]

theorem transformed_kobayashi_chain (h : x.ProjectiveKobayashiChain) (y : ℝ) : (configuration_condition_transform x y).ProjectiveKobayashiChain :=
  let ⟨_, on⟩ := h.1
  (configuration_transform ⟨h, on⟩ y).1

private theorem configuration_constraint_add_1 (h : configuration_constraint I x) (h' : configuration_constraint I x') : configuration_constraint I (x.add x') := by
  have neg : ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [configuration_space.add, ht, h.1.2 t ht, h'.1.2 t ht]
  have pos : ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  refine configuration_of_negative_bot (fun s t hst => ?_) (((h.2.finite.image2 (· ⊓ ·) h'.2.finite).insert ⊥).subset ?_) (fun t ht => ?_)
    ?_ (fun t ht => (le_inf (h.2.pos t ht) (h'.2.pos t ht)).trans (pos t ht).ge) neg
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]
      exact bot_le
    · rw [pos s hs, pos t (hs.trans_le hst)]
      exact inf_le_inf (h.2.mono hst) (h'.2.mono hst)
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact .inl (neg t ht)
    · exact .inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩
  · obtain ⟨a, ha, eq⟩ := h.2.left t
    obtain ⟨b, hb, eq'⟩ := h'.2.left t
    refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
    have mab_100 := hs.1
    simp only [sub_lt_comm, lt_min_iff] at mab_100
    rw [pos s (by linarith [mab_100.1]), pos t ht, eq s ⟨by linarith [mab_100.2.1], hs.2⟩,
      eq' s ⟨by linarith [mab_100.2.2], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    refine ⟨max 1 (max a b), ?_⟩
    rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
    exact ⟨top_le_iff.1 (ha ▸ h.2.mono ((le_max_left a b).trans (le_max_right ..))),
      top_le_iff.1 (hb ▸ h'.2.mono ((le_max_right a b).trans (le_max_right ..)))⟩

theorem configuration_constraint_add (h : configuration_constraint I x) (h' : configuration_constraint I' x') : configuration_constraint (I ∪ I') (x.add x') :=
  configuration_constraint_add_1 (configuration_constraint_mono h Finset.subset_union_left) (configuration_constraint_mono h' Finset.subset_union_right)

theorem configuration_constraint_move (h : configuration_constraint I x) {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) : configuration_constraint I (x.move g) := by
  have on := coefficient_order_condition.filtration_move h.2 hg (renaming_symm hg)
  refine ⟨⟨⟨I, on⟩, fun t ht => ?_⟩, on⟩
  rw [configuration_space.move, h.1.2 t ht]
  exact (coefficient_order_condition.relation_term_order_iso g).map_bot

theorem configuration_add_identity (x : configuration_space indexed_three_by_three_matrix) : x.add configuration_space.exists_bounded_local_ideal_expansion = x ∧ configuration_space.exists_bounded_local_ideal_expansion.add x = x := by
  constructor <;> funext t <;> rw [configuration_space.add, coefficient_order_condition.configuration_step_apply] <;> split_ifs <;> simp

theorem move_base_configuration (g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)) : (configuration_space.exists_bounded_local_ideal_expansion : configuration_space indexed_three_by_three_matrix).move g = configuration_space.exists_bounded_local_ideal_expansion := by
  funext t
  rw [configuration_space.move, coefficient_order_condition.configuration_step_apply]
  split_ifs
  exacts [(coefficient_order_condition.relation_term_order_iso g).map_bot, (coefficient_order_condition.relation_term_order_iso g).map_top]

theorem transform_move (x : configuration_space indexed_three_by_three_matrix) (g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)) (y : ℝ) : configuration_condition_transform (x.move g) y = (configuration_condition_transform x y).move g := by
  unfold configuration_condition_transform
  split_ifs
  exacts [(move_base_configuration g).symm, rfl]

theorem configuration_transform_add_left (x x' : configuration_space indexed_three_by_three_matrix) (y : ℝ) : configuration_condition_transform (x.add x') y = (configuration_condition_transform x y).add (configuration_condition_transform x' y) := by
  unfold configuration_condition_transform
  split_ifs with hy
  · exact (configuration_add_identity _).1.symm
  · funext t
    simp only [configuration_space.add, configuration_space.eval_weighted_homogeneous_scale, div_le_iff₀ (not_le.1 hy), zero_mul]

theorem agree_on_finset_refl (h : x.FiniteLeftContinuousFiltration I) : configuration_space.agree_on_finset I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun l => sup_le_sup_right (h.mono l) _) fun l => sup_le_sup_right (h.mono l) _⟩

theorem residue_bound_nonneg (I : Finset indexed_three_by_three_matrix) (Y : RelationTerm indexed_three_by_three_matrix) : 0 ≤ exists_uniform_residue_bound I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (mod_cast Finset.dens_le_one))

theorem configuration_pairing_nonnegative (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) : 0 ≤ configuration_space.pairing_eq_weighted_sum I x x :=
  intervalIntegral.integral_nonneg (residue_bound_nonneg I _) fun _ _ => mul_self_nonneg _

end Ari_102.FiniteConfigurations.FiniteMeasureMatrices
