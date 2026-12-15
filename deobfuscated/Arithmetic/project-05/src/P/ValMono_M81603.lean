module

public import P.ExistsMaximalIdealOfValuation_M49636

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]

theorem val_mono {a b : L} (h : a ≤ b) : val a ≤ val b := Con_101.strict.monotone h
theorem padic_val_rat_nonneg_of_abs_le_one (a : L) : 0 ≤ val a := CompleteValuedLattice.val_bot (L := L) ▸ val_mono bot_le
theorem val_le_total (a : L) : val a ≤ paired_integrals_eq_diagonal L := val_mono le_top

instance (x y : Mri_100 L) : IsFiniteMeasure (theta_add_two_smul x y) := (torsion_lattice_criterion x y).choose_spec.1
instance (x : Mri_100 L) : IsFiniteMeasure x.exists_computable_theta_level := by unfold exists_computable_theta_level; infer_instance
theorem measure_upper_rectangle_eq_inf (x y : Mri_100 L) (a b : ℝ) : (theta_add_two_smul x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (torsion_lattice_criterion x y).choose_spec.2 a b

theorem tendsto_step_neg_nat (y : Mri_100 L) : Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (paired_integrals_eq_diagonal L)) := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  obtain ⟨b, hb, lim⟩ := Con_101.up _ mono ⟨paired_integrals_eq_diagonal L, by rintro _ ⟨n, rfl⟩; exact val_le_total _⟩
  have top : b = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact (y.anti (by linarith)).trans (hb n)
  rwa [top] at lim

theorem tendsto_val_inf_step (S : L) (y : Mri_100 L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have low : Tendsto (fun n : ℕ => val S + val (y.step (-n)) - paired_integrals_eq_diagonal L) atTop (𝓝 (val S)) := by
    simpa using ((tendsto_step_neg_nat y).const_add (val S)).sub_const (paired_integrals_eq_diagonal L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => val_mono inf_le_left
  have := Con_101.sym_101 S (y.step (-n))
  have := val_le_total (S ⊔ y.step (-n))
  dsimp only
  linarith

theorem measure_ext_upper_orthants {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have gen : MeasurableSpace.generateFrom (range (Ici : ℝ → Set ℝ)) = Real.measurableSpace :=
    ((borel_eq_generateFrom_Ici ℝ).symm.trans BorelSpace.measurable_eq.symm)
  have cover : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  have span : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := ⟨fun n => Ici (-n), fun n => ⟨_, rfl⟩, cover⟩
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) (range Ici) (range Ici))
    (fun n => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) (generateFrom_eq_prod gen gen span span).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
    (fun n => measure_ne_top _ _) ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-p.1) (-p.2))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩ <;> simp only [mem_Ici] <;>
      linarith [le_max_left (-p.1) (-p.2), le_max_right (-p.1) (-p.2)]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)

theorem joint_measure_eq_of_upper_rectangles (x y : Mri_100 L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : theta_add_two_smul x y = μ :=
  measure_ext_upper_orthants fun a b => by rw [measure_upper_rectangle_eq_inf, h]

theorem joint_measure_swap (x y : Mri_100 L) : theta_add_two_smul y x = (theta_add_two_smul x y).map Prod.swap :=
  joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici), preimage_swap_prod,
      measure_upper_rectangle_eq_inf, inf_comm]

private theorem measure_real_union_tendsto {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : ℕ → Set α} (hs : Monotone s) : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)

private theorem union_neg_nat_rays : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩

private theorem monotone_neg_nat_rays : Monotone fun n : ℕ => Ici (-n : ℝ) :=
  fun _ _ h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem real_ici_prod_univ (x y : Mri_100 L) (a : ℝ) : (theta_add_two_smul x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have lim := measure_real_union_tendsto (theta_add_two_smul x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ h => prod_mono le_rfl (monotone_neg_nat_rays h)
  rw [← prod_iUnion, union_neg_nat_rays] at lim
  simp only [measure_upper_rectangle_eq_inf] at lim
  exact tendsto_nhds_unique lim (tendsto_val_inf_step _ y)

theorem measure_univ_prod_ici (x y : Mri_100 L) (b : ℝ) : (theta_add_two_smul x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [joint_measure_swap y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Ici),
    preimage_swap_prod, real_ici_prod_univ]

private theorem first_marginal_tail_eq_step (x y : Mri_100 L) (a : ℝ) : ((theta_add_two_smul x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, real_ici_prod_univ]

theorem measure_ici_eq_step (x : Mri_100 L) (a : ℝ) : x.exists_computable_theta_level.real (Ici a) = val (x.step a) := first_marginal_tail_eq_step x x a

theorem measure_real_univ (x : Mri_100 L) : x.exists_computable_theta_level.real univ = paired_integrals_eq_diagonal L := by
  have lim := measure_real_union_tendsto x.exists_computable_theta_level monotone_neg_nat_rays
  rw [union_neg_nat_rays] at lim
  simp only [measure_ici_eq_step] at lim
  exact tendsto_nhds_unique lim (tendsto_step_neg_nat x)

theorem mee_100 (x : Mri_100 L) {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (x.step a)) :
    x.exists_computable_theta_level = μ :=
  Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 (by rw [measure_ici_eq_step, h])

theorem map_fst_joint_measure (x y : Mri_100 L) : (theta_add_two_smul x y).map Prod.fst = x.exists_computable_theta_level := (mee_100 x (first_marginal_tail_eq_step x y)).symm

theorem coupling_snd_marginal (x y : Mri_100 L) : (theta_add_two_smul x y).map Prod.snd = y.exists_computable_theta_level := by
  rw [joint_measure_swap y x, Measure.map_map measurable_snd measurable_swap]
  exact map_fst_joint_measure y x

theorem pair_measure_univ (x y : Mri_100 L) : (theta_add_two_smul x y).real univ = paired_integrals_eq_diagonal L := by
  rw [← measure_real_univ x, ← map_fst_joint_measure x y, map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem measure_below_eq_total_sub_step (x : Mri_100 L) (a : ℝ) : x.exists_computable_theta_level.real (Iio a) = paired_integrals_eq_diagonal L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, measure_real_univ, measure_ici_eq_step]

private theorem weighted_tail_lintegral_lt_top {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt ?_ hg.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem mem_lp_of_square_lintegrable {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
  simpa using h

theorem mem_lp_two_id (x : Mri_100 L) : MemLp (fun a : ℝ => a) 2 x.exists_computable_theta_level := by
  have m₁ : Measurable fun a : ℝ => max a 0 := by fun_prop
  have m₂ : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
  have pos : MemLp (fun a : ℝ => max a 0) 2 x.exists_computable_theta_level := by
    refine mem_lp_of_square_lintegrable m₁ ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      m₁.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (weighted_tail_lintegral_lt_top x.integrable_of_antitone fun t ht => ?_)
    rw [← measure_ici_eq_step]
    congr 2
    ext a
    simp [ht.not_ge]
  have neg : MemLp (fun a : ℝ => max (-a) 0) 2 x.exists_computable_theta_level := by
    refine mem_lp_of_square_lintegrable m₂ ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) m₂.aemeasurable two_pos]
    have int : IntegrableOn (fun t => -t * (paired_integrals_eq_diagonal L - val (x.step (-t)))) (Ioi 0) := by
      have h := x.integral_difference_integrable
      rw [← neg_zero] at h
      exact h.comp_neg_Ioi
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (weighted_tail_lintegral_lt_top int.neg fun t ht => ?_)
    rw [Pi.neg_apply, ← measure_below_eq_total_sub_step, neg_mul, neg_neg]
    congr 2
    ext a
    simp [ht.le.not_gt, lt_neg]
  convert pos.sub neg using 1
  ext a
  simp only [Pi.sub_apply]
  rcases le_total a 0 with h | h <;> simp [h]

theorem fst_mem_lp_two (x y : Mri_100 L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (theta_add_two_smul x y) := by
  have := mem_lp_two_id x
  rw [← map_fst_joint_measure x y] at this
  exact this.comp_of_map measurable_fst.aemeasurable

theorem mem_lp_snd (x y : Mri_100 L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (theta_add_two_smul x y) := by
  have := mem_lp_two_id y
  rw [← coupling_snd_marginal x y] at this
  exact this.comp_of_map measurable_snd.aemeasurable

end Mri_100

end Ari_102
