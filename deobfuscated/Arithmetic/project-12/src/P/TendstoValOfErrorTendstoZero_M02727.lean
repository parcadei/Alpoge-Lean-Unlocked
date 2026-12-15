module

public import P.FiltrationPairingNonneg_M95757

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Ari_102.ContinuousMeasures
open Con_101 Mri_100
variable {L : Type*} [CompleteValuedLattice L]

theorem lintegral_le_of_eventually_le {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (norm_sq_mul_pow_le_sum_of_squares : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha => (ENNReal.tendsto_ofReal ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop := lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' norm_sq_mul_pow_le_sum_of_squares.frequently

theorem lintegral_step_product_le (x y : Mri_100 L) :
    ∫⁻ a, ENNReal.ofReal (is_term_conditional_prod (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(paired_integrals_eq_diagonal L) * filtration_pairing_1 x y) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_step_product x y) (.of_forall fun a => controlled_product_nonneg_1 _ _)]
  exact ENNReal.ofReal_le_ofReal (integrable_step_distance_bound x y)

theorem ae_summable_step_product {x y : ℕ → Mri_100 L} (h : Summable fun n => filtration_pairing_1 (x n) (y n)) :
    ∀ᵐ a, Summable fun n => is_term_conditional_prod ((x n).step a) ((y n).step a) := by
  have mea_102 : ∀ n, Measurable fun a => ENNReal.ofReal (is_term_conditional_prod ((x n).step a) ((y n).step a)) := fun n =>
    (measurable_controlled_step_product _ _).ennreal_ofReal
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (is_term_conditional_prod ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (mea_102 n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => lintegral_step_product_le (x n) (y n))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Real.sqrt_nonneg _) (filtration_pairing_nonneg _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum mea_102) fin] with a ha
  simpa only [ENNReal.toReal_ofReal (controlled_product_nonneg_1 _ _)] using ENNReal.summable_toReal ha.ne

theorem exists_subsequence_step_tendsto_zero {x : ℕ → Mri_100 L} {y : Mri_100 L} (h : Tendsto (fun n => filtration_pairing_1 (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ a, Tendsto (fun n => is_term_conditional_prod ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, mono, hk⟩ := extraction_forall_of_eventually
    fun n : ℕ => h.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have sum : Summable fun n => filtration_pairing_1 (x (k n)) y :=
    .of_nonneg_of_le (fun n => filtration_pairing_nonneg _ _) (fun n => (hk n).le) summable_geometric_two
  exact ⟨k, mono, (ae_summable_step_product (y := fun _ => y) sum).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem controlled_product_tendsto_zero {s : ℕ → L} (h : Summable fun n => is_term_conditional_prod (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => is_term_conditional_prod (s n) b) atTop (𝓝 0) := by
  let := Con_101.measure_metric (L := L)
  have analytic_bound_half_ball : CauchySeq s := cauchySeq_of_summable_dist h
  exact exists_ultralimit_functional s (Metric.cauchySeq_iff.1 analytic_bound_half_ball)

theorem step_error_tendsto_zero {u : ℕ → Mri_100 L} (h : ∀ᵐ a, ∃ s, Tendsto (fun n => is_term_conditional_prod ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => is_term_conditional_prod ((u n).step a) (y a)) atTop (𝓝 0) := by
  let D := {a | ∃ s, Tendsto (fun n => is_term_conditional_prod ((u n).step a) s) atTop (𝓝 0)}
  choose! s hs using fun a (ha : a ∈ D) => ha
  let y : ℝ → L := fun a => ⨅ b ∈ D ∩ Iio a, s b
  have anti : Antitone y := fun a a' h => biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  have below : ∀ b ∈ D, ∀ a > b, y a ≤ s b := fun b hb a ha => iInf₂_le b ⟨hb, ha⟩
  have above : ∀ a ∈ D, s a ≤ y a := fun a ha => le_iInf₂ fun b hb =>
    le_of_eventually_le_of_limits (hs a ha) (hs b hb.1) (.of_forall fun n => (u n).anti (le_of_lt hb.2))
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun b hb => ?_), ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (show b < a from hb.2)
    exact (iInf₂_le c hc').trans (below b hb.1 c hc)
  · have h_loc_7653 : Antitone fun a => val (y a) := fun a b h => Con_101.val_mono (anti h)
    filter_upwards [h, h_loc_7653.countable_not_continuousAt.ae_notMem volume] with a ha cont
    have lim : Tendsto (fun b => val (y b)) (𝓝[>] a) (𝓝 (val (y a))) :=
      (not_not.1 cont : ContinuousAt _ a).continuousWithinAt.tendsto
    have le : val (y a) ≤ val (s a) := le_of_tendsto lim <| by
      filter_upwards [self_mem_nhdsWithin] with b hb using Con_101.val_mono (below a ha b hb)
    exact eq_of_le_of_val_ge (above a ha) le ▸ hs a ha

theorem tail_mul_le_second_moment (x : Mri_100 L) : ∫⁻ t in Ioi (0:ℝ), x.exists_computable_theta_level {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.exists_computable_theta_level) := by
  rw [← lintegral_comp_eq_lintegral_meas_le_mul x.exists_computable_theta_level (f := fun s => |s|) (g := fun t => t)
    (.of_forall fun s => abs_nonneg s) (by fun_prop) (fun t _ => by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_lt ht),
    ofReal_integral_eq_lintegral_ofReal (mem_lp_two_id x).integrable_sq (.of_forall fun s => sq_nonneg s)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
  rw [integral_id, sq_abs]
  nlinarith [sq_nonneg s]

theorem step_value_le_second_moment (x : Mri_100 L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.exists_computable_theta_level) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (tail_mul_le_second_moment x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← measure_ici_eq_step, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans hs (le_abs_self s)) _

theorem negative_step_value_le_second_moment (x : Mri_100 L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (paired_integrals_eq_diagonal L - val (x.step (-t)))) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.exists_computable_theta_level) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (tail_mul_le_second_moment x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← measure_below_eq_total_sub_step, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans (lt_neg.1 hs).le (neg_le_abs s)) _

theorem tendsto_val_of_error_tendsto_zero {s : ℕ → L} {b : L} (h : Tendsto (fun n => is_term_conditional_prod (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_val_sub_le_controlled_product _ _) h)

theorem lower_bound_eq_zero_of_integrable_mul {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0)) (hc : 0 ≤ c)
    (h : ∀ t, c ≤ g t) : c = 0 := by
  have : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    (int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith [h t, mem_Ioi.1 ht])
  simpa using (integrableOn_const_iff).1 this

theorem filtration_limit_moment_bound {u : ℕ → Mri_100 L} {y : ℝ → L} {B : ℝ} (anti : Antitone y) (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => is_term_conditional_prod ((u n).step a) (y a)) atTop (𝓝 0)) (norm_sq_mul_pow_le_sum_of_squares : ∀ n, ∫ s, s ^ 2 ∂(u n).exists_computable_theta_level ≤ B) :
    IsCompleteFiltration y := by
  have mea_102 : ∀ {y : ℝ → L}, Antitone y → Measurable fun a => val (y a) := fun anti =>
    Antitone.measurable fun a b h => Con_101.val_mono (anti h)
  have finite : ∀ {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * g t) ≤ ENNReal.ofReal B → IntegrableOn (fun t => t * g t) (Ioi 0) :=
    fun scaled_observable_preserves_invariant_tensors g₀ le => ⟨(measurable_id'.mul scaled_observable_preserves_invariant_tensors).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (le_of_lt ht) (g₀ t))).2
        (le.trans_lt ENNReal.ofReal_lt_top)⟩
  have pos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    finite (mea_102 anti) (fun _ => CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _) <| lintegral_le_of_eventually_le
      (fun n => measurable_id'.mul (mea_102 (u n).anti))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_val_of_error_tendsto_zero ht).const_mul t))
      (.of_forall fun n => (step_value_le_second_moment (u n)).trans (ENNReal.ofReal_le_ofReal (norm_sq_mul_pow_le_sum_of_squares n)))
  have neg : IntegrableOn (fun t => t * (paired_integrals_eq_diagonal L - val (y (-t)))) (Ioi 0) :=
    finite (((mea_102 anti).comp measurable_neg).const_sub _) (fun _ => sub_nonneg.2 (CompleteValuedLattice.val_le_total _)) <|
      lintegral_le_of_eventually_le (fun n => measurable_id'.mul (((mea_102 (u n).anti).comp measurable_neg).const_sub _))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae lim).mono
          fun t ht => ((tendsto_val_of_error_tendsto_zero ht).const_sub _).const_mul t))
        (.of_forall fun n => (negative_step_value_le_second_moment (u n)).trans (ENNReal.ofReal_le_ofReal (norm_sq_mul_pow_le_sum_of_squares n)))
  refine ⟨anti, left, CompleteValuedLattice.eq_top_of_le_val (sub_nonpos.1 (le_of_eq ?_)), CompleteValuedLattice.eq_bot_of_val_nonpos_1 (le_of_eq ?_), pos, ?_⟩
  · exact lower_bound_eq_zero_of_integrable_mul neg (sub_nonneg.2 (CompleteValuedLattice.val_le_total _))
      fun t => sub_le_sub_left (Con_101.val_mono (le_iSup y _)) _
  · exact lower_bound_eq_zero_of_integrable_mul pos (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _) fun t => Con_101.val_mono (iInf_le y t)
  · rw [← neg_zero] at neg
    simpa using neg.comp_neg_Iio.neg

theorem second_moment_le_pairing_sq (x y : Mri_100 L) : ∫ s, s ^ 2 ∂x.exists_computable_theta_level ≤ 2 * filtration_pairing_1 x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.exists_computable_theta_level := by
  have i₁ := (mem_lp_sub x y).integrable_sq.const_mul 2
  have i₂ := (mem_lp_snd x y).integrable_sq.const_mul 2
  rw [← map_fst_joint_measure x y, ← coupling_snd_marginal x y, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), pairing_sq_eq_integral, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i₁ i₂]
  refine integral_mono (fst_mem_lp_two x y).integrable_sq (i₁.add i₂) fun p => ?_
  dsimp only
  nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem integral_step_decomposition (x y v : Mri_100 L) (r : ℝ) :
    exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r ≤ exists_monic_annihilator_of_commute x v r + exists_monic_annihilator_of_commute v x r + ∫ a, is_term_conditional_prod (v.step a) (y.step a) := by
  have h₁ := annihilator_triangle x v y r 0
  have h₂ := annihilator_triangle y v x 0 r
  have h₃ := integral_add (integrable_shifted_step_pairing v y 0) (integrable_shifted_step_pairing y v 0)
  simp only [add_zero, zero_add, sub_zero, ← derivation_correction_formula, exists_monic_annihilator_of_commute] at *
  linarith

theorem symmetric_defect_integral (x y : Mri_100 L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r) = ENNReal.ofReal (filtration_pairing_1 x y ^ 2 / 2) := by
  have int : IntegrableOn (fun r => exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r) (Ioi 0) := (integrable_on_positive_ray x y).add (integrable_on_positive_ray y x)
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun r => add_nonneg (filtration_comparison_nonneg _ _ _) (filtration_comparison_nonneg _ _ _)),
    integral_split_positive_negative, integral_add (integrable_on_positive_ray x y) (integrable_on_positive_ray y x), mul_div_cancel_left₀ _ two_ne_zero]

theorem pairing_le_of_limit {x y : Mri_100 L} {v : ℕ → Mri_100 L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, is_term_conditional_prod ((v n).step a) (y.step a)) atTop (𝓝 0))
    (norm_sq_mul_pow_le_sum_of_squares : ∀ᶠ n in atTop, filtration_pairing_1 x (v n) ≤ C) : filtration_pairing_1 x y ≤ C := by
  have conv : ∀ r, Tendsto (fun n => exists_monic_annihilator_of_commute x (v n) r + exists_monic_annihilator_of_commute (v n) x r) atTop (𝓝 (exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r)) := fun r => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    have h₁ := integral_step_decomposition x y (v n) r
    have h₂ := integral_step_decomposition x (v n) y r
    simp only [controlled_product_with_indicator_comm (y.step _)] at h₂
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have integral_bound_of_pointwise_limit := lintegral_le_of_eventually_le (μ := volume.restrict (Ioi 0)) (C := ENNReal.ofReal (C ^ 2 / 2))
    (fun n => (comparison_antitone x (v n)).measurable.fun_add (comparison_antitone (v n) x).measurable) (.of_forall conv)
    (norm_sq_mul_pow_le_sum_of_squares.mono fun n hn => by
      rw [symmetric_defect_integral]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact filtration_pairing_nonneg _ _))
  rw [symmetric_defect_integral, ENNReal.ofReal_le_ofReal_iff (by positivity)] at integral_bound_of_pointwise_limit
  exact (abs_le_of_sq_le_sq' (by linarith) hC).2

theorem tendsto_controlled_product_1 (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => is_term_conditional_prod (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => is_term_conditional_prod p (s n)) atTop (𝓝 (is_term_conditional_prod p b)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  have h₁ := symm_rel_triangle p (s n) b
  have h₂ := symm_rel_triangle p b (s n)
  rw [controlled_product_with_indicator_comm b] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem pairing_tendsto_zero (u : ℕ → Mri_100 L) (h : ∀ N n m, N ≤ n → N ≤ m → filtration_pairing_1 (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => filtration_pairing_1 (u n) y) atTop (𝓝 0) := by
  have sum : Summable fun n => filtration_pairing_1 (u n) (u (n + 1)) :=
    .of_nonneg_of_le (fun n => filtration_pairing_nonneg _ _) (fun n => (h n _ _ le_rfl n.le_succ).le) summable_geometric_two
  obtain ⟨s, anti, left, lim⟩ := step_error_tendsto_zero ((ae_summable_step_product sum).mono fun a => controlled_product_tendsto_zero)
  have norm_sq_mul_pow_le_sum_of_squares : ∀ n, ∫ s, s ^ 2 ∂(u n).exists_computable_theta_level ≤ 2 * 1 ^ 2 + 2 * ∫ s, s ^ 2 ∂(u 0).exists_computable_theta_level := fun n => by
    refine (second_moment_le_pairing_sq (u n) (u 0)).trans ?_
    gcongr
    exacts [filtration_pairing_nonneg _ _, by simpa using (h 0 n 0 n.zero_le le_rfl).le]
  let y : Mri_100 L := .reindex_bounded_family s (filtration_limit_moment_bound anti left lim norm_sq_mul_pow_le_sum_of_squares)
  have mab_100 : ∀ n, ∀ᶠ m in atTop, filtration_pairing_1 (u n) (u m) ≤ (1 / 2) ^ n := fun n =>
    (eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le
  have exists_iterate_stable_prime_subset : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have one : ∀ n, ∫ a, is_term_conditional_prod ((u n).step a) (y.step a) ≤ √(paired_integrals_eq_diagonal L) * (1 / 2) ^ n := fun n => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_step_product _ y) (.of_forall fun a => controlled_product_nonneg_1 _ _)]
    refine lintegral_le_of_eventually_le (fun m => measurable_controlled_step_product (u n) (u m)) (lim.mono fun a => tendsto_controlled_product_1 _)
      ((mab_100 n).mono fun m hm => (lintegral_step_product_le _ _).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have l1 : Tendsto (fun n => ∫ a, is_term_conditional_prod ((u n).step a) (y.step a)) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun a => controlled_product_nonneg_1 _ _) one (by simpa using exists_iterate_stable_prime_subset.const_mul √(paired_integrals_eq_diagonal L))
  exact ⟨y, squeeze_zero (fun n => filtration_pairing_nonneg _ _) (fun n => pairing_le_of_limit (by positivity) l1 (mab_100 n)) exists_iterate_stable_prime_subset⟩

end Ari_102.ContinuousMeasures
