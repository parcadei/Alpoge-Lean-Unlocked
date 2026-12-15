module

public import P.PairingSupInfRelation_M81167
public import P.DistTranslateScaledSum_M19375

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.IntegrableFunctions_2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

variable {x x' : Mri_100 L}

theorem compatible_iff_sum_ae_zero : compatible_ring_filtrations x x' ↔ ∀ᵐ p ∂theta_add_two_smul x x', p.1 + p.2 = 0 := by
  constructor
  · intro h
    have zero : ∀ᵐ a ∂(0 : Mri_100 L).exists_computable_theta_level, a ∈ Icc (-0 : ℝ) 0 :=
      ae_mem_interval_of_step_bounds (const_step_eq_top (by simp)) fun a ha => const_step_eq_bot_of_lt ha
    rw [← h, theta_level_add_eq_map] at zero
    filter_upwards [ae_of_ae_map (by fun_prop) zero] with p hp using by simpa using hp
  · intro h
    refine gauge_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [norm_sq_eq_integral_sq, theta_level_add_eq_map, integral_map (by fun_prop) (by fun_prop)]
    exact integral_eq_zero_of_ae (h.mono fun p hp => by simp [hp])

theorem theta_add_eq_antidiagonal (h : compatible_ring_filtrations x x') : theta_add_two_smul x x' = x.exists_computable_theta_level.map fun a => (a, -a) := by
  rw [← map_fst_joint_measure x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [compatible_iff_sum_ae_zero.1 h] with p hp using Prod.ext rfl (eq_neg_of_add_eq_zero_right hp)

theorem measure_neg_eq_map_neg (h : compatible_ring_filtrations x x') : x'.exists_computable_theta_level = x.exists_computable_theta_level.map Neg.neg := by
  rw [← coupling_snd_marginal x x', theta_add_eq_antidiagonal h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem action_neg (h : compatible_ring_filtrations x x') : x'.mul_volume_ball_le_lintegral_of_circle_average = -x.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, measure_neg_eq_map_neg h, integral_map (by fun_prop) (by fun_prop), integral_neg, mul_volume_ball_le_lintegral_of_circle_average]

theorem value_inf_opposite_steps_eq_interval_measure (h : compatible_ring_filtrations x x') (a b : ℝ) : val (x.step a ⊓ x'.step (-b)) = x.exists_computable_theta_level.real (Icc a b) := by
  rw [← measure_upper_rectangle_eq_inf, theta_add_eq_antidiagonal h, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext s
  simp [Prod.le_def]

theorem diagonal_le_sum_opposite_values (h : compatible_ring_filtrations x x') (a : ℝ) : paired_integrals_eq_diagonal L ≤ val (x.step a) + val (x'.step (-a)) := by
  have e : val (x'.step (-a)) = x.exists_computable_theta_level.real (Iic a) := by
    rw [← measure_ici_eq_step, measure_neg_eq_map_neg h, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext s
    simp
  have := measureReal_mono (μ := x.exists_computable_theta_level) (Iio_subset_Iic_self (a := a))
  rw [measure_below_eq_total_sub_step] at this
  linarith

theorem meet_eq_bot_of_interval_measure_zero (h : compatible_ring_filtrations x x') {a b : ℝ} (hab : x.exists_computable_theta_level (Icc a b) = 0) : x.step a ⊓ x'.step (-b) = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos_1 (by rw [value_inf_opposite_steps_eq_interval_measure h, Measure.real, hab, ENNReal.toReal_zero])

private theorem val_sup_of_disjoint {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  rw [← Con_101.sym_101, h, CompleteValuedLattice.val_bot, add_zero]

theorem step_compl_neg_of_no_atom (h : compatible_ring_filtrations x x') {a : ℝ} (ha : x.exists_computable_theta_level {a} = 0) : IsCompl (x.step a) (x'.step (-a)) := by
  have geometric_reduction_of_scalar_tower := meet_eq_bot_of_interval_measure_zero h (a := a) (b := a) (by rwa [Icc_self])
  exact .of_eq geometric_reduction_of_scalar_tower (CompleteValuedLattice.eq_top_of_le_val (by rw [val_sup_of_disjoint geometric_reduction_of_scalar_tower]; exact diagonal_le_sum_opposite_values h a))

theorem opposite_filtration_steps_complementary (h : compatible_ring_filtrations x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have geometric_reduction_of_scalar_tower : ∀ c < a, x.step a ⊓ x'.step (-c) = ⊥ := fun c hc =>
    meet_eq_bot_of_interval_measure_zero h (by rw [Icc_eq_empty hc.not_ge, measure_empty])
  refine .of_eq ?_ (CompleteValuedLattice.eq_top_of_le_val ?_)
  · have : Nonempty (Ioi (-a)) := ⟨⟨-a + 1, by simp⟩⟩
    have dir : Directed (· ≤ ·) fun b : Ioi (-a) => x'.step b :=
      (x'.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [iSup_subtype', CompleteValuedLattice.inf_sup_of_directed dir]
    exact iSup_eq_bot.2 fun b => by simpa using geometric_reduction_of_scalar_tower (-b) (neg_lt.1 b.2)
  · rw [← add_le_add_iff_right (val (x.step a))]
    refine le_of_ae_le_left_limits (f := fun _ => paired_integrals_eq_diagonal L + val (x.step a)) (.of_forall fun c hc => ?_) tendsto_const_nhds
      ((tendsto_step_val_left x a).const_add _)
    have h₁ := val_sup_of_disjoint (geometric_reduction_of_scalar_tower c hc)
    have h₂ := val_mono (sup_le_sup_left
      (le_iSup₂ (f := fun b (_ : b ∈ Ioi (-a)) => x'.step b) (-c) (neg_lt_neg hc)) (x.step a))
    linarith [diagonal_le_sum_opposite_values h c]

private theorem ae_exactly_one_threshold_of_complement {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂theta_add_two_smul x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have meet : (theta_add_two_smul x x').real (Ici a ×ˢ Ici b) = 0 := by rw [measure_upper_rectangle_eq_inf, h.inf_eq_bot, CompleteValuedLattice.val_bot]
  have m₁ : MeasurableSet (Ici a ×ˢ (univ : Set ℝ)) := measurableSet_Ici.prod .univ
  have m₂ : MeasurableSet ((univ : Set ℝ) ×ˢ Ici b) := .prod .univ measurableSet_Ici
  have join : (theta_add_two_smul x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    have e := measureReal_union_add_inter (μ := theta_add_two_smul x x') (s := Ici a ×ˢ univ) m₂
    rw [prod_inter_prod, inter_univ, univ_inter, meet, real_ici_prod_univ, measure_univ_prod_ici,
      ← val_sup_of_disjoint h.inf_eq_bot, h.sup_eq_top, add_zero] at e
    rw [measureReal_compl (m₁.union m₂), e, pair_measure_univ, paired_integrals_eq_diagonal, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 meet),
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 join)] with p h₁ h₂
  exact ⟨h₁, (not_not.1 h₂).imp And.left And.right⟩

theorem compatible_of_dense_complements {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : compatible_ring_filtrations x x' := by
  obtain ⟨E, sub, count, hE⟩ := hD.exists_countable_dense_subset
  refine compatible_iff_sum_ae_zero.2 ?_
  filter_upwards [(ae_ball_iff count).2 fun a ha => ae_exactly_one_threshold_of_complement (h a (sub ha))] with p hp
  rcases lt_trichotomy (-p.2) p.1 with hlt | heq | hlt
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    exact absurd ⟨h₂.le, by linarith⟩ (hp a ha).1
  · linarith
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    rcases (hp a ha).2 with h₃ | h₃ <;> linarith

theorem compatible_pair_comp (h : compatible_ring_filtrations x x') (φ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hφ' : ThresholdIndexedPath fun a => -φ (-a)) :
    compatible_ring_filtrations (comp φ hφ x) (comp _ hφ' x') := by
  have mea_102 : Measurable fun p : ℝ × ℝ => (φ p.1, -φ (-p.2)) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hφ'.mono.measurable.comp measurable_snd)
  rw [compatible_iff_sum_ae_zero, joint_measure_comp, ae_map_iff mea_102.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [compatible_iff_sum_ae_zero.1 h] with p hp
  rw [neg_eq_of_add_eq_zero_left hp, add_neg_cancel]

theorem ae_singleton_measure_zero (x : Mri_100 L) : ∀ᵐ a, x.exists_computable_theta_level {a} = 0 := by
  have count : {a | 0 < x.exists_computable_theta_level {a}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun a => measurableSet_singleton a)
      fun _ _ h => disjoint_singleton.2 h
  filter_upwards [count.ae_notMem volume] with a ha using nonpos_iff_eq_zero.1 (not_lt.1 ha)

end Ari_102.Mri_100.IntegrableFunctions_2
