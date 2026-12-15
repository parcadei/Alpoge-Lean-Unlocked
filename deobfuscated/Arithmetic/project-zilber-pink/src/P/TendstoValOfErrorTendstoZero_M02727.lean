module

public import P.FiltrationPairingNonneg_M95757

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Ari_102.ContinuousMeasures
open Con_101 Mri_100
variable {L : Type*} [CompleteValuedLattice L]

theorem lintegral_le_of_eventually_le {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (norm_sq_mul_pow_le_sum_of_squares : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha =>
          ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop :=
        lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' norm_sq_mul_pow_le_sum_of_squares.frequently

theorem lintegral_step_product_le (x y : Mri_100 L) :
    ∫⁻ a, ENNReal.ofReal (is_term_conditional_prod (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(paired_integrals_eq_diagonal L) * filtration_pairing_1 x y) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_step_product x y)
    (ae_of_all _ fun _ => controlled_product_nonneg_1 _ _)).ge.trans (ENNReal.ofReal_le_ofReal (integrable_step_distance_bound x y))

theorem ae_summable_step_product {x y : ℕ → Mri_100 L} (h : Summable fun n => filtration_pairing_1 (x n) (y n)) :
    ∀ᵐ a, Summable fun n => is_term_conditional_prod ((x n).step a) ((y n).step a) := by
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (is_term_conditional_prod ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (measurable_controlled_step_product _ _).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => lintegral_step_product_le _ _)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Real.sqrt_nonneg _) (filtration_pairing_nonneg _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n =>
    (measurable_controlled_step_product (x n) (y n)).ennreal_ofReal) fin] with a ha
  simpa [ENNReal.toReal_ofReal (controlled_product_nonneg_1 _ _)] using ENNReal.summable_toReal ha.ne

theorem exists_subsequence_step_tendsto_zero {x : ℕ → Mri_100 L} {y : Mri_100 L}
    (h : Tendsto (fun n => filtration_pairing_1 (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ a, Tendsto (fun n => is_term_conditional_prod ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, hk, hlt⟩ := extraction_forall_of_eventually
    (P := fun n m => filtration_pairing_1 (x m) y < (1 / 2 : ℝ) ^ n) fun n =>
      h.eventually (gt_mem_nhds (pow_pos (by norm_num) n))
  exact ⟨k, hk, (ae_summable_step_product (x := fun n => x (k n)) (y := fun _ => y)
    (.of_nonneg_of_le (fun n => filtration_pairing_nonneg _ _) (fun n => (hlt n).le)
      summable_geometric_two)).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem controlled_product_tendsto_zero {s : ℕ → L} (h : Summable fun n => is_term_conditional_prod (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => is_term_conditional_prod (s n) b) atTop (𝓝 0) := by
  let _ : MetricSpace L := Con_101.measure_metric
  have _ := Con_101.exists_field_model_of_saturation (L := L)
  have h' : Summable fun n => dist (s n) (s (n + 1)) := h
  exact ⟨_, tendsto_iff_dist_tendsto_zero.1
    (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h')).choose_spec⟩

theorem step_error_tendsto_zero {u : ℕ → Mri_100 L}
    (h : ∀ᵐ a, ∃ s, Tendsto (fun n => is_term_conditional_prod ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => is_term_conditional_prod ((u n).step a) (y a)) atTop (𝓝 0) := by
  classical
  set A := {a : ℝ | ∃ s, Tendsto (fun n => is_term_conditional_prod ((u n).step a) s) atTop (𝓝 0)}
  let w : ℝ → L := fun a => if ha : a ∈ A then ha.choose else ⊤
  have hw : ∀ a ∈ A, Tendsto (fun n => is_term_conditional_prod ((u n).step a) (w a)) atTop (𝓝 0) := fun a ha => by
    simpa [w, ha] using ha.choose_spec
  have h_loc_72 : ∀ a ∈ A, ∀ c ∈ A, c ≤ a → w a ≤ w c := fun a ha c hc hca =>
    le_of_eventually_le_of_limits (hw a ha) (hw c hc) (Eventually.of_forall fun n => (u n).anti hca)
  let y : ℝ → L := fun a => ⨅ c ∈ A ∩ Iio a, w c
  have anti : Antitone y := fun a a' h => le_iInf₂ fun c hc => iInf₂_le c ⟨hc.1, hc.2.trans_le h⟩
  have constraint_indicator_product : ∀ a ∈ A, w a ≤ y a := fun a ha => le_iInf₂ fun c hc => h_loc_72 a ha c hc.1 hc.2.le
  have joint_observable_filtration : ∀ a ∈ A, ∀ a', a < a' → y a' ≤ w a := fun a ha a' h => iInf₂_le a ⟨ha, h⟩
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb))
    (le_iInf₂ fun c hc => ?_), ?_⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    exact (iInf₂_le b hba).trans (iInf₂_le c ⟨hc.1, hcb⟩)
  · have hψ : Antitone fun a => val (y a) := fun a a' h => Con_101.val_mono (anti h)
    filter_upwards [h, hψ.countable_not_continuousAt.ae_notMem volume] with a ha hca
    have hc : ContinuousAt (fun a => val (y a)) a := not_not.1 hca
    have hle : val (y a) ≤ val (w a) :=
      le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
        (eventually_nhdsWithin_of_forall fun a' h' => Con_101.val_mono (joint_observable_filtration a ha a' h'))
    rw [← Con_101.eq_of_le_of_val_ge (constraint_indicator_product a ha) hle]
    exact hw a ha

theorem tail_mul_le_second_moment (x : Mri_100 L) : ∫⁻ t in Ioi (0:ℝ), x.exists_computable_theta_level {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.exists_computable_theta_level) := by
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul (μ := x.exists_computable_theta_level) (f := fun s => |s|)
    (ae_of_all _ fun s => abs_nonneg s) (by fun_prop) two_pos
  norm_num [Real.rpow_two, sq_abs] at lc
  rw [ofReal_integral_eq_lintegral_ofReal (mem_lp_two_id x).integrable_sq
    (ae_of_all _ fun s => sq_nonneg s), lc]
  exact le_mul_of_one_le_left zero_le (by norm_num)

theorem step_value_le_second_moment (x : Mri_100 L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.exists_computable_theta_level) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (tail_mul_le_second_moment x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← measure_ici_eq_step, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s hs => le_trans hs (le_abs_self s)) le_rfl

theorem negative_step_value_le_second_moment (x : Mri_100 L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (paired_integrals_eq_diagonal L - val (x.step (-t)))) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.exists_computable_theta_level) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (tail_mul_le_second_moment x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← measure_below_eq_total_sub_step, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s (hs : s < -t) =>
    show t ≤ |s| by linarith [neg_le_abs s]) le_rfl

theorem tendsto_val_of_error_tendsto_zero {s : ℕ → L} {b : L} (h : Tendsto (fun n => is_term_conditional_prod (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact abs_val_sub_le_controlled_product _ _) h

theorem lower_bound_eq_zero_of_integrable_mul {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0))
    (hc : 0 ≤ c) (h : ∀ t, c ≤ g t) : c = 0 := by
  by_contra eva_108
  have hi : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    Integrable.mono' (int.mono_set (Ioi_subset_Ioi zero_le_one)) aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 1 < t) => by
        rw [Real.norm_of_nonneg hc]
        exact (h t).trans (le_mul_of_one_le_left (hc.trans (h t)) ht.le)))
  exact eva_108 (by simpa using (integrableOn_const_iff (C := c)).1 hi)

private theorem integral_limit_of_pointwise_convergence {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (symmetric_shear_conjugation : ∀ t ∈ Ioi (0:ℝ), 0 ≤ g t)
    (lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (norm_sq_mul_pow_le_sum_of_squares : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (f n t) ≤ ENNReal.ofReal B) :
    IntegrableOn g (Ioi 0) :=
  ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ symmetric_shear_conjugation))).2 ((lintegral_le_of_eventually_le hf lim (.of_forall norm_sq_mul_pow_le_sum_of_squares)).trans_lt
      ENNReal.ofReal_lt_top)⟩

theorem filtration_limit_moment_bound {u : ℕ → Mri_100 L} {y : ℝ → L} {B : ℝ} (anti : Antitone y)
    (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => is_term_conditional_prod ((u n).step a) (y a)) atTop (𝓝 0))
    (norm_sq_mul_pow_le_sum_of_squares : ∀ n, ∫ s, s ^ 2 ∂(u n).exists_computable_theta_level ≤ B) :
    IsCompleteFiltration y := by
  have mv : ∀ z : ℝ → L, Antitone z → Measurable fun a => val (z a) := fun z hz =>
    Antitone.measurable fun _ _ h => Con_101.val_mono (hz h)
  have hPos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    integral_limit_of_pointwise_convergence (f := fun n t => t * val ((u n).step t))
      (fun n => measurable_id.mul (mv _ (u n).anti)) (measurable_id.mul (mv y anti))
      (fun t ht => mul_nonneg (le_of_lt ht) (Mri_100.padic_val_rat_nonneg_of_abs_le_one _))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_val_of_error_tendsto_zero ht).const_mul t))
      fun n => (step_value_le_second_moment (u n)).trans (ENNReal.ofReal_le_ofReal (norm_sq_mul_pow_le_sum_of_squares n))
  have h_loc_15850 : ∀ z : ℝ → L, Antitone z → Measurable fun t : ℝ => t * (paired_integrals_eq_diagonal L - val (z (-t))) :=
    fun z hz => measurable_id.mul (measurable_const.sub ((mv z hz).comp measurable_neg))
  have h_loc_11817 : IntegrableOn (fun t => t * (paired_integrals_eq_diagonal L - val (y (-t)))) (Ioi 0) :=
    integral_limit_of_pointwise_convergence (f := fun n t => t * (paired_integrals_eq_diagonal L - val ((u n).step (-t))))
      (fun n => h_loc_15850 _ (u n).anti) (h_loc_15850 y anti)
      (fun t ht => mul_nonneg (le_of_lt ht) (sub_nonneg.2 (Mri_100.val_le_total _)))
      (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        lim).mono fun t ht => ((tendsto_val_of_error_tendsto_zero ht).const_sub _).const_mul t))
      fun n => (negative_step_value_le_second_moment (u n)).trans (ENNReal.ofReal_le_ofReal (norm_sq_mul_pow_le_sum_of_squares n))
  have bot : ⨅ a, y a = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos_1 (le_of_eq
    (lower_bound_eq_zero_of_integrable_mul (g := fun t => val (y t)) hPos (Mri_100.padic_val_rat_nonneg_of_abs_le_one _)
      fun t => Con_101.val_mono (iInf_le y t)))
  have top : ⨆ a, y a = ⊤ := CompleteValuedLattice.eq_top_of_le_val (by
    linarith [lower_bound_eq_zero_of_integrable_mul (g := fun t => paired_integrals_eq_diagonal L - val (y (-t))) h_loc_11817
      (sub_nonneg.2 (Mri_100.val_le_total (⨆ a, y a)))
      fun t => sub_le_sub_left (Con_101.val_mono (le_iSup y (-t))) _])
  refine ⟨anti, left, top, bot, hPos, ?_⟩
  rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, neg_preimage, neg_Iio] using h_loc_11817.neg

theorem second_moment_le_pairing_sq (x y : Mri_100 L) :
    ∫ s, s ^ 2 ∂x.exists_computable_theta_level ≤ 2 * filtration_pairing_1 x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.exists_computable_theta_level := by
  have h1 := ((mem_lp_sub x y).integrable_sq).const_mul 2
  have h2 := ((mem_lp_snd x y).integrable_sq).const_mul 2
  rw [← map_fst_joint_measure x y, ← coupling_snd_marginal x y,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_map measurable_snd.aemeasurable (by fun_prop), pairing_sq_eq_integral, ← integral_const_mul,
    ← integral_const_mul, ← integral_add h1 h2]
  exact integral_mono (fst_mem_lp_two x y).integrable_sq (h1.add h2) fun p => by
    nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem integral_step_decomposition (x y v : Mri_100 L) (r : ℝ) :
    exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r ≤ exists_monic_annihilator_of_commute x v r + exists_monic_annihilator_of_commute v x r + ∫ a, is_term_conditional_prod (v.step a) (y.step a) := by
  have h1 := annihilator_triangle x v y r 0
  have h2 := annihilator_triangle y v x 0 r
  simp only [add_zero, zero_add] at h1 h2
  have h3 : exists_monic_annihilator_of_commute v y 0 + exists_monic_annihilator_of_commute y v 0 = ∫ a, is_term_conditional_prod (v.step a) (y.step a) := by
    simpa [Mri_100.exists_monic_annihilator_of_commute, derivation_correction_formula] using (integral_add (integrable_shifted_step_pairing v y 0) (integrable_shifted_step_pairing y v 0)).symm
  linarith

theorem symmetric_defect_integral (x y : Mri_100 L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r) =
      ENNReal.ofReal (filtration_pairing_1 x y ^ 2 / 2) := by
  rw [integral_split_positive_negative, ← integral_add (integrable_on_positive_ray x y) (integrable_on_positive_ray y x),
    mul_div_cancel_left₀ _ two_ne_zero,
    ofReal_integral_eq_lintegral_ofReal (f := fun r => exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r)
      ((integrable_on_positive_ray x y).add (integrable_on_positive_ray y x))
      (ae_of_all _ fun r => add_nonneg (filtration_comparison_nonneg _ _ _) (filtration_comparison_nonneg _ _ _))]

theorem pairing_le_of_limit {x y : Mri_100 L} {v : ℕ → Mri_100 L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, is_term_conditional_prod ((v n).step a) (y.step a)) atTop (𝓝 0))
    (norm_sq_mul_pow_le_sum_of_squares : ∀ᶠ n in atTop, filtration_pairing_1 x (v n) ≤ C) : filtration_pairing_1 x y ≤ C := by
  have hε : ∀ n, 0 ≤ ∫ a, is_term_conditional_prod ((v n).step a) (y.step a) := fun n =>
    integral_nonneg fun a => controlled_product_nonneg_1 _ _
  have hm : ∀ a b : Mri_100 L, Measurable (exists_monic_annihilator_of_commute a b) := fun a b => (comparison_antitone a b).measurable
  have key : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r) ≤
      ENNReal.ofReal (C ^ 2 / 2) := by
    refine lintegral_le_of_eventually_le
      (f := fun n r => min (exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r) (exists_monic_annihilator_of_commute x (v n) r + exists_monic_annihilator_of_commute (v n) x r))
      (fun n => ((hm x y).add (hm y x)).min ((hm _ _).add (hm _ _)))
      (ae_of_all _ fun r => ?_) (norm_sq_mul_pow_le_sum_of_squares.mono fun n hn => ?_)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using lim.const_sub (exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r)) tendsto_const_nhds
        (fun n => le_min (by linarith [hε n]) (by linarith [integral_step_decomposition x y (v n) r]))
        fun n => min_le_left _ _
    · refine (lintegral_mono fun r => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
      rw [symmetric_defect_integral]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [filtration_pairing_nonneg x (v n)])
  rw [symmetric_defect_integral, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  nlinarith [filtration_pairing_nonneg x y]

theorem tendsto_controlled_product_1 (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => is_term_conditional_prod (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => is_term_conditional_prod p (s n)) atTop (𝓝 (is_term_conditional_prod p b)) := by
  let _ : MetricSpace L := Con_101.measure_metric
  have h' : Tendsto (fun n => dist (s n) b) atTop (𝓝 0) := h
  exact tendsto_const_nhds.dist (tendsto_iff_dist_tendsto_zero.2 h')

theorem pairing_tendsto_zero (u : ℕ → Mri_100 L)
    (h : ∀ N n m, N ≤ n → N ≤ m → filtration_pairing_1 (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => filtration_pairing_1 (u n) y) atTop (𝓝 0) := by
  obtain ⟨y, anti, left, lim⟩ := step_error_tendsto_zero (u := u)
    ((ae_summable_step_product (x := u) (y := fun n => u (n + 1)) (.of_nonneg_of_le
      (fun n => filtration_pairing_nonneg _ _) (fun n => (h n n (n + 1) le_rfl n.le_succ).le)
      summable_geometric_two)).mono fun a ha =>
      controlled_product_tendsto_zero (s := fun n => (u n).step a) ha)
  have hy : IsCompleteFiltration y := filtration_limit_moment_bound (B := 2 + 2 * ∫ s, s ^ 2 ∂(u 0).exists_computable_theta_level) anti left lim
    fun n => by
      nlinarith [second_moment_le_pairing_sq (u n) (u 0), h 0 n 0 (Nat.zero_le n) le_rfl, filtration_pairing_nonneg (u n) (u 0)]
  have exists_iterate_stable_prime_subset := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hl : ∀ m, ∫ a, is_term_conditional_prod ((u m).step a) ((Mri_100.reindex_bounded_family y hy).step a) ≤ √(paired_integrals_eq_diagonal L) * (1 / 2) ^ m :=
    fun m => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
      (integrable_step_product (u m) (Mri_100.reindex_bounded_family y hy)) (ae_of_all _ fun a => controlled_product_nonneg_1 _ _)]
    exact lintegral_le_of_eventually_le (fun j => measurable_controlled_step_product (u m) (u j))
      (lim.mono fun a ha => tendsto_controlled_product_1 _ ha)
      ((eventually_ge_atTop m).mono fun j hj => (lintegral_step_product_le _ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h m m j le_rfl hj).le
          (Real.sqrt_nonneg _))))
  have hlo_200 : Tendsto (fun m => ∫ a, is_term_conditional_prod ((u m).step a) ((Mri_100.reindex_bounded_family y hy).step a)) atTop (𝓝 0) :=
    squeeze_zero (fun m => integral_nonneg fun a => controlled_product_nonneg_1 _ _) hl
      (by simpa using exists_iterate_stable_prime_subset.const_mul (√(paired_integrals_eq_diagonal L)))
  exact ⟨Mri_100.reindex_bounded_family y hy, squeeze_zero (fun n => filtration_pairing_nonneg _ _) (fun n => pairing_le_of_limit
    (v := u) (by positivity) hlo_200 ((eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le))
    exists_iterate_stable_prime_subset⟩

end Ari_102.ContinuousMeasures
