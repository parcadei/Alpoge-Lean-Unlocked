module

public import P.EvalAppendRenameRight_M62159
public import P.IntegralZeroSetBounds_M47483
public import P.AdjointRelationOfTraceSqEq_M88747
import P.InfStepLeSumStep_M77897
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188
import P.GaussianEvenMoment_M11322

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

section Exact
variable {L : Type*} [CompleteValuedLattice L]

private theorem filtration_level_iff_bounded {z : Mri_100 L} {R : ℝ} : filtration_level_condition z R ↔ z.BoundedFiltration R :=
  ⟨fun h => ⟨fun _ ha => top_unique (h.1.symm.le.trans (z.anti ha)), h.2⟩,
    fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem filtration_level_condition.mono {z : Mri_100 L} {R R' : ℝ} (h : filtration_level_condition z R) (hR : R ≤ R') : filtration_level_condition z R' :=
  filtration_level_iff_bounded.2 ((filtration_level_iff_bounded.1 h).mono hR)
theorem filtration_level_condition.nonneg_of_filtration_level {z : Mri_100 L} {R : ℝ} (h : filtration_level_condition z R) (hL : paired_integrals_eq_diagonal L = 1) : 0 ≤ R := by
  by_contra hR
  have e := h.2 (-R) (by linarith)
  rw [h.1] at e
  exact one_ne_zero (hL.symm.trans (show paired_integrals_eq_diagonal L = 0 by rw [paired_integrals_eq_diagonal, e, CompleteValuedLattice.val_bot]))
theorem filtration_level_condition.exists_uniform_weight_power_bound {z : Mri_100 L} {R : ℝ} (h : filtration_level_condition z R) (hL : paired_integrals_eq_diagonal L = 1) :
    isi_100 z ≤ R ∧ |z.mul_volume_ball_le_lintegral_of_circle_average| ≤ R := by
  have hn := (filtration_level_iff_bounded.1 h).exists_uniform_weight_power_bound (h.nonneg_of_filtration_level hL) hL.le
  exact ⟨hn, (Mri_100.abs_coordinate_le_norm hL z).trans hn⟩
theorem filtration_level_condition.smul {z : Mri_100 L} {R : ℝ} (h : filtration_level_condition z R) (c : ℝ≥0) : filtration_level_condition (c • z) (c * R) :=
  filtration_level_iff_bounded.2 ((filtration_level_iff_bounded.1 h).smul c)
theorem filtration_level_condition.represents_ultralimit_scalar_action {z : Mri_100 L} {R : ℝ} (h : filtration_level_condition z R) (c : ℝ) :
    filtration_level_condition (z.represents_ultralimit_scalar_action c) (R + |c|) := by
  refine ⟨?_, fun a ha => ?_⟩ <;> rw [Mri_100.shift_step]
  exacts [top_unique (h.1.symm.le.trans (z.anti (by linarith [neg_abs_le c]))),
    h.2 _ (by linarith [le_abs_self c])]
theorem filtration_level_condition.box {y z : Mri_100 L} {R R' : ℝ} (h : filtration_level_condition y R) (h' : filtration_level_condition z R') :
    filtration_level_condition (y ⊞₂ z) (R + R') := by
  refine ⟨top_unique ?_, fun a ha => bot_unique ?_⟩
  · simpa [h.1, h'.1, neg_add_rev, add_comm] using Mri_100.inf_step_le_sum_step_1 y z (-R) (-R')
  refine (Mri_100.convolution_step_le (z := Mri_100.const (R + R')) (fun b c => ?_) a).trans
    (Mri_100.const_step_eq_bot_of_lt ha).le
  rcases lt_or_ge R b with hb | hb
  · simp [h.2 b hb]
  rcases lt_or_ge R' c with hc | hc
  · simp [h'.2 c hc]
  simp [Mri_100.const_step_eq_top (by linarith : b + c ≤ R + R')]
theorem filtration_level_of_weight_bound (a : ℝ≥0) (z : Mri_100 L) : filtration_level_condition (z.prime_weight_bound_of_uniform_estimate a) a :=
  filtration_level_iff_bounded.2 (Mri_100.bounded_filtration_truncate z a)
theorem filtration_level_condition.truncate_normalized_eq {z : Mri_100 L} {a : ℝ≥0} (h : filtration_level_condition z a) : z.prime_weight_bound_of_uniform_estimate a = z :=
  (filtration_level_iff_bounded.1 h).truncate_normalized_eq
theorem dist_normalize_le_of_zero (hL : paired_integrals_eq_diagonal L = 1) (y : Mri_100 L) {x : Mri_100 L} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    dist y.exists_maximal_ideal_of_valuation x ≤ dist y x ∧ |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ dist y x := by
  have hc : x.exists_maximal_ideal_of_valuation = x := by rw [Mri_100.exists_maximal_ideal_of_valuation, hx, neg_zero, Mri_100.scalar_action_zero]
  have d := Mri_100.dist_normalize_le_of_zero hL y x
  have e := Mri_100.dist_sq_eq_base_add_coord_sq hL y x
  rw [hc] at d e; rw [hx, sub_zero] at e
  exact ⟨d, abs_le_of_sq_le_sq (by linarith [sq_nonneg (dist y.exists_maximal_ideal_of_valuation x)]) dist_nonneg⟩
private theorem sq_pos_part_le_even_pow {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (by linarith), zero_pow two_ne_zero, pow_mul t]; positivity
  have h1 : 1 ≤ t ^ 2 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  calc _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) := by
        rw [max_eq_left (by linarith), mul_div_cancel₀ _ (by positivity)]
        nlinarith [abs_nonneg t, sq_abs t]
    _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) ^ k := by gcongr; exact le_self_pow₀ h1 (by omega)
    _ = _ := by rw [div_pow, ← pow_mul, ← pow_mul]; ring
theorem filtration_integrability_condition.dist_sq_approx_le_pow {L : Type} [CompleteValuedLattice L] {x : Mri_100 L} (h : filtration_integrability_condition x) {σ : ℝ} (hσ : isi_100 x ≤ σ)
    {a : ℝ≥0} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    dist x (x.prime_weight_bound_of_uniform_estimate a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  obtain ⟨hint, h_loc_24109⟩ := h k
  rw [Mri_100.dist_truncate_sq]
  calc _ ≤ ∫ t, (a : ℝ) ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.exists_computable_theta_level :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hint.const_mul _)
          (.of_forall (sq_pos_part_le_even_pow ha hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * (((2 * k) ^ k : ℕ) * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        refine h_loc_24109.trans (mul_le_mul ?_ (pow_le_pow_left₀ (matrix_norm_nonneg x) hσ _)
          (pow_nonneg (matrix_norm_nonneg x) _) (by positivity))
        exact_mod_cast odd_double_factorial_le_pow k
    _ = _ := by push_cast; simp only [div_pow, mul_pow, ← pow_mul]; ring
private theorem moment_bound_le_exp_neg {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ)
    (h : 10 * √t * σ ≤ a) : (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hn : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at hs
  have hr : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg σ), mul_nonneg (by linarith : 0 ≤ t - 2)
      (sq_nonneg σ), mul_le_mul_of_nonneg_right Real.exp_neg_one_gt_d9.le (sq_nonneg a)]
  refine (pow_le_pow_left₀ (by positivity) hr _).trans ?_
  rw [← Real.exp_nat_mul, mul_neg_one, Real.exp_le_exp, neg_le_neg_iff]
  exact Nat.le_ceil t
theorem eventually_dist_bound_of_integrable (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {L : Type} [CompleteValuedLattice L] (x : Mri_100 L) (a : ℝ≥0),
    filtration_integrability_condition x → (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * isi_100 x ≤ a → dist x (x.prime_weight_bound_of_uniform_estimate a) ≤ s.inu_100 c := by
  filter_upwards [eventually_scale_bounds, eventually_mul_pow_le_scale 1 (4 * c)] with s hs blo_104
  obtain ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ := hs
  intro L _ x a hx hac hxa
  have hp : 0 < s.lam ^ c := pow_pos (by linarith) c
  have hti : 0 ≤ s.inu_100 c := by rw [Sc.inu_100, inv_pow]; positivity
  rcases eq_or_ne a 0 with rfl | ha
  · rw [NNReal.coe_zero] at hxa
    obtain rfl : x = 0 := dist_eq_zero.1
      (by nlinarith [matrix_norm_nonneg x, Real.sqrt_pos.2 (by linarith : 0 < s.t)] : isi_100 x = 0)
    have hz : filtration_level_condition (0 : Mri_100 L) ((0 : ℝ≥0) : ℝ) := ⟨by simp [Mri_100.zero_step],
      fun b hb => by simp [Mri_100.zero_step, not_le.2 (by simpa using hb : (0 : ℝ) < b)]⟩
    rwa [hz.truncate_normalized_eq, dist_self]
  have ha' : 0 < a := pos_iff_ne_zero.2 ha
  have hd := (filtration_integrability_condition.dist_sq_approx_le_pow hx le_rfl ha' (Nat.lt_ceil.2 (by simp; linarith))).trans
    (mul_le_mul_of_nonneg_left (moment_bound_le_exp_neg ht ha' (matrix_norm_nonneg x) hxa) (sq_nonneg _))
  have h_loc_7132 : 0 < s.J := by linarith
  rw [Sc.t, Real.exp_neg, Real.exp_log h_loc_7132] at hd
  refine (sq_le_sq₀ dist_nonneg hti).1 (hd.trans ?_)
  rw [show s.lam ^ (4 * c) = (s.lam ^ c) ^ 2 * (s.lam ^ c) ^ 2 by ring] at blo_104
  calc _ ≤ (s.lam ^ c) ^ 2 * ((s.lam ^ c) ^ 2 * (s.lam ^ c) ^ 2)⁻¹ :=
        mul_le_mul (pow_le_pow_left₀ a.2 hac 2) (inv_anti₀ (by positivity) (by linarith))
          (inv_nonneg.2 h_loc_7132.le) (sq_nonneg _)
    _ = s.inu_100 c ^ 2 := by
        rw [Sc.inu_100, inv_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'), one_mul,
          inv_pow]

end Exact

section Model
variable {K : Type} [Field K] {W : NormalizedMeasureAction K}

theorem integrable_of_eventual_residue_model {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : filtration_integrability_condition (W.F x) := by
  have hn := (W.eventual_residue_invariants h).2
  have hm : AEMeasurable (fun z : ℝ => x.norm * z) (ProbabilityTheory.gaussianReal 0 1) :=
    (measurable_const_mul _).aemeasurable
  have h_loc_11455 : (W.F x).exists_computable_theta_level = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z :=
    Mri_100.mee_100 _ fun b => by
      rw [map_measureReal_apply (measurable_const_mul _) measurableSet_Ici]
      exact (W.eventually_bounded_matrix_ratio h b).symm
  intro k
  rw [h_loc_11455, hn]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure (continuous_pow _).aestronglyMeasurable hm]
    simpa [Function.comp_def, mul_pow] using
      (integrable_standard_gaussian_pow (2 * k)).const_mul (x.norm ^ (2 * k))
  · rw [integral_map hm (continuous_pow _).aestronglyMeasurable]
    simp_rw [mul_pow]; rw [integral_const_mul, gaussian_even_moment, mul_comm]
theorem eventual_residue_model_top (I : Finset prime_measure_index) : (configuration_space.finite_family_element ⊤ I).EventualResidueModel := ⟨I, configuration_space.finite_filtration_of_relation le_top⟩
theorem integrable_of_local_condition {Γ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) : filtration_integrability_condition (witt_lift_matrix_condition W Z) := integrable_of_eventual_residue_model (eventual_residue_model_of_local h)
theorem finite_coordinate_integrable_and_norm_sq (I : Finset prime_measure_index) : filtration_integrability_condition (finite_coordinate_element W I) ∧ isi_100 (finite_coordinate_element W I) ^ 2 = H (fin_110 I) := by
  refine ⟨integrable_of_eventual_residue_model (eventual_residue_model_top I), ?_⟩
  have hl : Loc (fin_110 I) := ⟨I, by intro ω ω' hω; exact funext fun n => hω n n.2⟩
  rw [← local_value_sq_eq (W := W) hl, witt_lift_matrix_condition, ker_finite_coordinate_projection]
  exact congrArg (· ^ 2) (norm_pairing_dist_of_sum_eq_zero (W.configuration_filtration_compatible I)).1
theorem prime_weight_smul_1 (g : residue_coordinate_space) (a : ℝ≥0) (u : W.M.F) : g • u.prime_weight_bound_of_uniform_estimate a = (g • u).prime_weight_bound_of_uniform_estimate a :=
  Fin_101.map_prime_weight (W.act.hom g) (W.ratio_multiplier_eq g Unit) a u
theorem filtration_level_condition.filtration_level_condition_bounded_filtration_map {Γ : Type} (Z : characteristic_locus → Γ) {u : W.M.F} {R : ℝ} (h : filtration_level_condition u R) :
    filtration_level_condition (filtration_level_condition_bounded_filtration_map Z u) R := by
  have hc : Had_100.NonemptyClosedConvexSet {y : W.M.F | bou_100 Z y} := (box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2
  lift R to ℝ≥0 using h.nonneg_of_filtration_level W.mass
  have hp : bou_100 Z (PrimeLocalAnalysis.filtration_level_condition_bounded_filtration_map Z u) := Had_100.proj_mem hc u
  have hmem : (PrimeLocalAnalysis.filtration_level_condition_bounded_filtration_map Z u).prime_weight_bound_of_uniform_estimate R ∈ {y : W.M.F | bou_100 Z y} := fun g hg => by
    rw [prime_weight_smul_1, hp g hg]
  have hd : dist u ((PrimeLocalAnalysis.filtration_level_condition_bounded_filtration_map Z u).prime_weight_bound_of_uniform_estimate R) ≤ dist u (PrimeLocalAnalysis.filtration_level_condition_bounded_filtration_map Z u) := by
    have := (Mri_100.lipschitz_scaled_projection R).dist_le_mul u (PrimeLocalAnalysis.filtration_level_condition_bounded_filtration_map Z u)
    rwa [h.truncate_normalized_eq, NNReal.coe_one, one_mul] at this
  have heq : (PrimeLocalAnalysis.filtration_level_condition_bounded_filtration_map Z u).prime_weight_bound_of_uniform_estimate R = PrimeLocalAnalysis.filtration_level_condition_bounded_filtration_map Z u := Had_100.eq_proj_of_dist_le hc hmem hd
  rw [← heq]; exact filtration_level_of_weight_bound R _
theorem scale_radius_pullback {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : L →o L')
    (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) {u : Mri_100 L} {δ R : ℝ} :
    (filtration_level_condition u R → filtration_level_condition (Mri_100.ultraproduct_order_hom_transfer f wed_100 ht u) R) ∧
      (scale_radius_condition u δ R → scale_radius_condition (Mri_100.ultraproduct_order_hom_transfer f wed_100 ht u) δ R) := by
  have r : filtration_level_condition u R → filtration_level_condition (Mri_100.ultraproduct_order_hom_transfer f wed_100 ht u) R := fun h =>
    ⟨by rw [Mri_100.map_filtration_step, h.1, ht], fun a ha => by
      rw [Mri_100.map_filtration_step, h.2 a ha]
      exact CompleteValuedLattice.eq_bot_of_val_nonpos_1 (by rw [wed_100, CompleteValuedLattice.val_bot])⟩
  exact ⟨r, fun h => ⟨fun a => congrArg f (h.1 a), r h.2⟩⟩
theorem filtration_conditions_smul (g : residue_coordinate_space) {u : W.M.F} {δ R : ℝ} :
    (filtration_level_condition u R → filtration_level_condition (g • u) R) ∧ (scale_radius_condition u δ R → scale_radius_condition (g • u) δ R) :=
  scale_radius_pullback _ (W.ratio_multiplier_eq g Unit) ((W.act.hom g).app Unit).map_top'

end Model

end Ari_102.PrimeLocalAnalysis
