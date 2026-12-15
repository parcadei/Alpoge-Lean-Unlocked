module

public import P.ExistsMaximalIdealOfValuation_M49636

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]

theorem val_mono {a b : L} (h : a ≤ b) : val a ≤ val b := Con_101.val_mono h
theorem padic_val_rat_nonneg_of_abs_le_one (a : L) : 0 ≤ val a := CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one a
theorem val_le_total (a : L) : val a ≤ paired_integrals_eq_diagonal L := CompleteValuedLattice.val_le_total a

instance (x y : Mri_100 L) : IsFiniteMeasure (theta_add_two_smul x y) := (torsion_lattice_criterion x y).choose_spec.1
instance (x : Mri_100 L) : IsFiniteMeasure x.exists_computable_theta_level := by unfold exists_computable_theta_level; infer_instance

theorem measure_upper_rectangle_eq_inf (x y : Mri_100 L) (a b : ℝ) :
    (theta_add_two_smul x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (torsion_lattice_criterion x y).choose_spec.2 a b

private theorem union_neg_nat_rays : ⋃ n : ℕ, Ici (-n : ℝ) = univ :=
  iUnion_eq_univ_iff.2 fun a => (exists_nat_ge (-a)).imp fun _ _ => by simp; linarith

private theorem monotone_neg_nat_rays : Monotone fun n : ℕ => Ici (-n : ℝ) := fun _ _ h =>
  Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem tendsto_step_neg_nat (y : Mri_100 L) :
    Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (paired_integrals_eq_diagonal L)) := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h =>
    y.anti (neg_le_neg (Nat.cast_le.2 h))
  have hs : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun a =>
    (exists_nat_ge (-a)).elim fun n hn => le_iSup_of_le n (y.anti (by linarith))
  have h := hs ▸ CompleteValuedLattice.is_lub_val_directed_range hm.directed_le
  exact tendsto_atTop_isLUB (fun _ _ k => val_mono (hm k)) h

theorem tendsto_val_inf_step (S : L) (y : Mri_100 L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have h := tendsto_step_neg_nat y
  have hsup : Tendsto (fun n : ℕ => val (S ⊔ y.step (-n))) atTop (𝓝 (paired_integrals_eq_diagonal L)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun _ => val_mono le_sup_right) (fun _ => val_le_total _)
  have hl := ((tendsto_const_nhds (x := val S)).add h).sub hsup
  rw [add_sub_cancel_right] at hl
  exact hl.congr fun n => by linarith [Con_101.sym_101 S (y.step (-n))]

theorem measure_ext_upper_orthants {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have hlo_136 : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) :=
    ⟨fun n => Ici (-n : ℝ), fun _ => ⟨_, rfl⟩, union_neg_nat_rays⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) ?_
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun _ => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (fun _ => measure_ne_top _ _) ?_
  · rw [← generateFrom_prod_eq hlo_136 hlo_136, ← borel_eq_generateFrom_Ici]
  · rw [iUnion_prod_of_monotone monotone_neg_nat_rays monotone_neg_nat_rays, union_neg_nat_rays, univ_prod_univ]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    rw [← ofReal_measureReal, ← ofReal_measureReal, h]

theorem joint_measure_eq_of_upper_rectangles (x y : Mri_100 L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : theta_add_two_smul x y = μ :=
  measure_ext_upper_orthants fun a b => (measure_upper_rectangle_eq_inf x y a b).trans (h a b).symm

theorem joint_measure_swap (x y : Mri_100 L) : theta_add_two_smul y x = (theta_add_two_smul x y).map Prod.swap :=
  joint_measure_eq_of_upper_rectangles y x fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici),
      preimage_swap_prod, measure_upper_rectangle_eq_inf, inf_comm]

private theorem measure_real_union_tendsto {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {s : ℕ → Set α} (hs : Monotone s) :
    Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hs)

theorem real_ici_prod_univ (x y : Mri_100 L) (a : ℝ) :
    (theta_add_two_smul x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have h := measure_real_union_tendsto (theta_add_two_smul x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ k => prod_mono le_rfl (monotone_neg_nat_rays k)
  rw [← prod_iUnion, union_neg_nat_rays] at h
  exact tendsto_nhds_unique h
    ((tendsto_val_inf_step (x.step a) y).congr fun _ => (measure_upper_rectangle_eq_inf x y a _).symm)

theorem measure_univ_prod_ici (x y : Mri_100 L) (b : ℝ) :
    (theta_add_two_smul x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [joint_measure_swap y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod
    measurableSet_Ici), preimage_swap_prod, real_ici_prod_univ]

private theorem first_marginal_tail_eq_step (x y : Mri_100 L) (a : ℝ) :
    ((theta_add_two_smul x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, real_ici_prod_univ]

private theorem second_marginal_real_ici (x y : Mri_100 L) (b : ℝ) :
    ((theta_add_two_smul x y).map Prod.snd).real (Ici b) = val (y.step b) := by
  rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← univ_prod, measure_univ_prod_ici]

theorem measure_ici_eq_step (x : Mri_100 L) (a : ℝ) : x.exists_computable_theta_level.real (Ici a) = val (x.step a) := first_marginal_tail_eq_step x x a

theorem measure_real_univ (x : Mri_100 L) : x.exists_computable_theta_level.real univ = paired_integrals_eq_diagonal L := by
  have h := measure_real_union_tendsto x.exists_computable_theta_level monotone_neg_nat_rays
  rw [union_neg_nat_rays] at h
  exact tendsto_nhds_unique h ((tendsto_step_neg_nat x).congr fun _ => (measure_ici_eq_step x _).symm)

theorem mee_100 (x : Mri_100 L) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ a, μ.real (Ici a) = val (x.step a)) : x.exists_computable_theta_level = μ :=
  Measure.ext_of_Ici _ _ fun a => by rw [← ofReal_measureReal, ← ofReal_measureReal, measure_ici_eq_step, h]

theorem map_fst_joint_measure (x y : Mri_100 L) : (theta_add_two_smul x y).map Prod.fst = x.exists_computable_theta_level :=
  (mee_100 x (first_marginal_tail_eq_step x y)).symm

theorem coupling_snd_marginal (x y : Mri_100 L) : (theta_add_two_smul x y).map Prod.snd = y.exists_computable_theta_level :=
  (mee_100 y (second_marginal_real_ici x y)).symm

theorem pair_measure_univ (x y : Mri_100 L) : (theta_add_two_smul x y).real univ = paired_integrals_eq_diagonal L := by
  rw [← measure_real_univ x, ← map_fst_joint_measure x y, map_measureReal_apply measurable_fst MeasurableSet.univ,
    preimage_univ]

theorem measure_below_eq_total_sub_step (x : Mri_100 L) (a : ℝ) : x.exists_computable_theta_level.real (Iio a) = paired_integrals_eq_diagonal L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, measure_real_univ, measure_ici_eq_step]

private theorem weighted_tail_lintegral_lt_top {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    hg.lintegral_lt_top
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem mem_lp_of_square_lintegrable {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg (f a))]
  simpa only [Real.rpow_two] using h

theorem mem_lp_two_id (x : Mri_100 L) : MemLp (fun a : ℝ => a) 2 x.exists_computable_theta_level := by
  have hp : MemLp (fun a : ℝ => max a 0) 2 x.exists_computable_theta_level := by
    have hm : Measurable fun a : ℝ => max a 0 := by fun_prop
    refine mem_lp_of_square_lintegrable hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (ae_of_all _ fun a => le_max_right a 0)
      hm.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (weighted_tail_lintegral_lt_top x.integrable_of_antitone fun t ht => ?_)
    have e : {a : ℝ | t ≤ max a 0} = Ici t := by
      ext a; simp [le_max_iff, not_le.2 ht]
    rw [e, measure_ici_eq_step]
  have hn : MemLp (fun a : ℝ => max (-a) 0) 2 x.exists_computable_theta_level := by
    have hm : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
    refine mem_lp_of_square_lintegrable hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (ae_of_all _ fun a => le_max_right (-a) 0)
      hm.aemeasurable two_pos]
    have hg : IntegrableOn (fun t : ℝ => -t * (paired_integrals_eq_diagonal L - val (x.step (-t)))) (Ioi 0) := by
      simpa [Function.comp_def] using
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).2 x.integral_difference_integrable
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (weighted_tail_lintegral_lt_top hg.neg fun t ht => ?_)
    have e : {a : ℝ | t < max (-a) 0} = Iio (-t) := by
      ext a; simp [lt_max_iff, not_lt.2 ht.le, lt_neg]
    rw [e, measure_below_eq_total_sub_step]; simp
  simpa only [Pi.sub_def, max_zero_sub_max_neg_zero_eq_self] using hp.sub hn

theorem fst_mem_lp_two (x y : Mri_100 L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (theta_add_two_smul x y) :=
  (map_fst_joint_measure x y ▸ mem_lp_two_id x).comp_of_map measurable_fst.aemeasurable

theorem mem_lp_snd (x y : Mri_100 L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (theta_add_two_smul x y) :=
  (coupling_snd_marginal x y ▸ mem_lp_two_id y).comp_of_map measurable_snd.aemeasurable

end Mri_100

end Ari_102
