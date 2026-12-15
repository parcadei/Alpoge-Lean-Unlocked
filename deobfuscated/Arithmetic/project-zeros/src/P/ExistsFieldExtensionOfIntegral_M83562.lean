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
  have hi : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (theta_add_two_smul x x') :=
    ((fst_mem_lp_two x x').add (mem_lp_snd x x')).integrable_sq
  rw [compatible_ring_filtrations, ← gauge_eq_zero_iff, ← pow_eq_zero_iff two_ne_zero, norm_sq_eq_integral_sq, theta_level_add_eq_map,
    integral_map (by fun_prop) (by fun_prop),
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi]
  simp [EventuallyEq]

theorem theta_add_eq_antidiagonal (h : compatible_ring_filtrations x x') : theta_add_two_smul x x' = x.exists_computable_theta_level.map fun a => (a, -a) := by
  rw [← map_fst_joint_measure x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [compatible_iff_sum_ae_zero.1 h] with p hp
  exact Prod.ext rfl (by simp; linarith)

theorem measure_neg_eq_map_neg (h : compatible_ring_filtrations x x') : x'.exists_computable_theta_level = x.exists_computable_theta_level.map Neg.neg := by
  rw [← coupling_snd_marginal x x', theta_add_eq_antidiagonal h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem action_neg (h : compatible_ring_filtrations x x') : x'.mul_volume_ball_le_lintegral_of_circle_average = -x.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [integral_snd_eq x x', eq_integral_fst x x', ← integral_neg]
  exact integral_congr_ae (by filter_upwards [compatible_iff_sum_ae_zero.1 h] with p hp; linarith)

theorem value_inf_opposite_steps_eq_interval_measure (h : compatible_ring_filtrations x x') (a b : ℝ) :
    val (x.step a ⊓ x'.step (-b)) = x.exists_computable_theta_level.real (Icc a b) := by
  rw [← measure_upper_rectangle_eq_inf, theta_add_eq_antidiagonal h,
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext
  simp

theorem diagonal_le_sum_opposite_values (h : compatible_ring_filtrations x x') (a : ℝ) : paired_integrals_eq_diagonal L ≤ val (x.step a) + val (x'.step (-a)) := by
  have h2 : val (x'.step (-a)) = x.exists_computable_theta_level.real (Iic a) := by
    rw [← measure_ici_eq_step, measure_neg_eq_map_neg h, map_measureReal_apply measurable_neg measurableSet_Ici]
    simp
  linarith [measure_below_eq_total_sub_step x a, measureReal_mono (μ := x.exists_computable_theta_level) (Iio_subset_Iic_self (a := a))]

theorem meet_eq_bot_of_interval_measure_zero (h : compatible_ring_filtrations x x') {a b : ℝ} (hab : x.exists_computable_theta_level (Icc a b) = 0) :
    x.step a ⊓ x'.step (-b) = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos_1 (by rw [value_inf_opposite_steps_eq_interval_measure h, measureReal_def, hab]; simp)

private theorem val_sup_of_disjoint {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  simpa [h, CompleteValuedLattice.val_bot] using Con_101.sym_101 S T

theorem step_compl_neg_of_no_atom (h : compatible_ring_filtrations x x') {a : ℝ} (ha : x.exists_computable_theta_level {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  have hd : x.step a ⊓ x'.step (-a) = ⊥ := meet_eq_bot_of_interval_measure_zero h (by rwa [Icc_self])
  exact IsCompl.of_eq hd
    (CompleteValuedLattice.eq_top_of_le_val ((diagonal_le_sum_opposite_values h a).trans (val_sup_of_disjoint hd).ge))

private def exists_field_extension_of_integral (c : ℝ) : ℝ → ℝ := fun b => if c < b then 1 else 0

private theorem polynomial_backward_orbit_const (c : ℝ) : ThresholdIndexedPath (exists_field_extension_of_integral c) where
  mono b d _ := by
    unfold exists_field_extension_of_integral
    split_ifs <;> linarith
  finrank_span_aeval_le := ⟨1, fun b => by
    unfold exists_field_extension_of_integral
    split_ifs <;> simp
    positivity⟩

private theorem one_le_extension_iff {c b : ℝ} : 1 ≤ exists_field_extension_of_integral c b ↔ c < b := by
  unfold exists_field_extension_of_integral
  split_ifs <;> simp [*]

private theorem polynomial_backward_orbit_id : ThresholdIndexedPath (id : ℝ → ℝ) :=
  ⟨monotone_id, 1, fun a => by simp only [id, one_mul]; linarith⟩

theorem opposite_filtration_steps_complementary (h : compatible_ring_filtrations x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have hl := polynomial_backward_orbit_const (-a)
  have hlm := hl.mono.measurable
  have hT : (comp _ hl x').step 1 = ⨆ b ∈ Ioi (-a), x'.step b := by
    simp [comp_step, one_le_extension_iff]
  have key := joint_measure_comp id _ polynomial_backward_orbit_id hl x x'
  rw [comp_id_1, theta_add_eq_antidiagonal h, Measure.map_map (by fun_prop) (by fun_prop)] at key
  have hT' : val (⨆ b ∈ Ioi (-a), x'.step b) = x.exists_computable_theta_level.real (Iio a) := by
    rw [← hT, ← measure_univ_prod_ici x, key,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1
    ext
    simp [one_le_extension_iff]
  have hinf : val (x.step a ⊓ ⨆ b ∈ Ioi (-a), x'.step b) = 0 := by
    rw [← hT, ← measure_upper_rectangle_eq_inf x, key,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
    convert measureReal_empty (μ := x.exists_computable_theta_level)
    ext
    simp [one_le_extension_iff]
  have hd := CompleteValuedLattice.eq_bot_of_val_nonpos_1 hinf.le
  refine IsCompl.of_eq hd (CompleteValuedLattice.eq_top_of_le_val ?_)
  rw [val_sup_of_disjoint hd, hT']
  linarith [measure_below_eq_total_sub_step x a]

private theorem ae_exactly_one_threshold_of_complement {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂theta_add_two_smul x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have hinf : (theta_add_two_smul x x').real (Ici a ×ˢ Ici b) = 0 := by
    rw [measure_upper_rectangle_eq_inf, h.inf_eq_bot, CompleteValuedLattice.val_bot]
  have hu := measureReal_union_add_inter (μ := theta_add_two_smul x x') (s := Ici a ×ˢ (univ : Set ℝ))
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, hinf, real_ici_prod_univ, measure_univ_prod_ici] at hu
  have hc : (theta_add_two_smul x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    rw [measureReal_compl
      ((measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici)), pair_measure_univ]
    linarith [h.sup_eq_top ▸ val_sup_of_disjoint h.inf_eq_bot, show val (⊤ : L) = paired_integrals_eq_diagonal L from rfl]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 hinf),
    mem_ae_iff.2 ((measureReal_eq_zero_iff).1 hc)] with p h1 h2
  exact ⟨h1, by simpa using h2⟩

theorem compatible_of_dense_complements {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : compatible_ring_filtrations x x' := by
  obtain ⟨t, h_loc_6324, htc, htd⟩ := hD.exists_countable_dense_subset
  have := htc.to_subtype
  rw [compatible_iff_sum_ae_zero]
  filter_upwards [ae_all_iff.2 fun a : t => ae_exactly_one_threshold_of_complement (h a (h_loc_6324 a.2))] with p hp
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with hlt | hgt
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show p.1 < -p.2 by linarith)
    rcases (hp ⟨a, ha⟩).2 with h3 | h3 <;> simp only at h3 <;> linarith
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show -p.2 < p.1 by linarith)
    exact (hp ⟨a, ha⟩).1 ⟨h2.le, by simp only; linarith⟩

theorem compatible_pair_comp (h : compatible_ring_filtrations x x') (φ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hφ' : ThresholdIndexedPath fun a => -φ (-a)) :
    compatible_ring_filtrations (comp φ hφ x) (comp _ hφ' x') := by
  have h_measurable_34 := hφ.mono.measurable
  have h_loc_4126 := hφ'.mono.measurable
  rw [compatible_iff_sum_ae_zero, joint_measure_comp,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [compatible_iff_sum_ae_zero.1 h] with p hp
  simp [show -p.2 = p.1 by linarith]

theorem ae_singleton_measure_zero (x : Mri_100 L) : ∀ᵐ a, x.exists_computable_theta_level {a} = 0 := by
  have hc : Set.Countable {a : ℝ | 0 < x.exists_computable_theta_level {a}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _)
      (fun a b hab => disjoint_singleton.2 hab)
  rw [ae_iff]
  simpa [pos_iff_ne_zero] using hc.measure_zero volume

end Ari_102.Mri_100.IntegrableFunctions_2
