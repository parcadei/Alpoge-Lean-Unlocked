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
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem filtration_level_condition.mono {z : Mri_100 L} {R R' : ℝ} (h : filtration_level_condition z R) (hR : R ≤ R') : filtration_level_condition z R' :=
  filtration_level_iff_bounded.2 ((filtration_level_iff_bounded.1 h).mono hR)
theorem filtration_level_condition.nonneg_of_filtration_level {z : Mri_100 L} {R : ℝ} (h : filtration_level_condition z R) (hL : paired_integrals_eq_diagonal L = 1) : 0 ≤ R := not_lt.1 fun hR => by
  have e := congrArg val (h.1.symm.trans (h.2 (-R) (by linarith)))
  rw [CompleteValuedLattice.val_bot, ← paired_integrals_eq_diagonal, hL] at e
  exact one_ne_zero e
theorem filtration_level_condition.exists_uniform_weight_power_bound {z : Mri_100 L} {R : ℝ} (h : filtration_level_condition z R) (hL : paired_integrals_eq_diagonal L = 1) : isi_100 z ≤ R ∧ |z.mul_volume_ball_le_lintegral_of_circle_average| ≤ R :=
  have le := (filtration_level_iff_bounded.1 h).exists_uniform_weight_power_bound (h.nonneg_of_filtration_level hL) hL.le
  ⟨le, (Mri_100.abs_coordinate_le_norm hL z).trans le⟩
theorem filtration_level_condition.smul {z : Mri_100 L} {R : ℝ} (h : filtration_level_condition z R) (c : ℝ≥0) : filtration_level_condition (c • z) (c * R) :=
  filtration_level_iff_bounded.2 ((filtration_level_iff_bounded.1 h).smul c)
theorem filtration_level_condition.represents_ultralimit_scalar_action {z : Mri_100 L} {R : ℝ} (h : filtration_level_condition z R) (c : ℝ) : filtration_level_condition (z.represents_ultralimit_scalar_action c) (R + |c|) :=
  ⟨(filtration_level_iff_bounded.1 h).low _ (by linarith [neg_abs_le c]), fun a ha => h.2 _ (by linarith [le_abs_self c])⟩
theorem filtration_level_condition.box {y z : Mri_100 L} {R R' : ℝ} (h : filtration_level_condition y R) (h' : filtration_level_condition z R') :
    filtration_level_condition (y ⊞₂ z) (R + R') := by
  refine ⟨top_le_iff.1 ?_, fun a ha => ?_⟩
  · have := Mri_100.inf_step_le_sum_step_1 y z (-R) (-R')
    rwa [h.1, h'.1, inf_idem, ← neg_add] at this
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [Mri_100.sum_step_eq_finset_sup]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with hb | hb
    · exact inf_le_of_left_le (h.2 b hb).le
    · exact inf_le_of_right_le (h'.2 _ (by linarith)).le
theorem filtration_level_of_weight_bound (a : ℝ≥0) (z : Mri_100 L) : filtration_level_condition (z.prime_weight_bound_of_uniform_estimate a) a := filtration_level_iff_bounded.2 (z.bounded_filtration_truncate a)
theorem filtration_level_condition.truncate_normalized_eq {z : Mri_100 L} {a : ℝ≥0} (h : filtration_level_condition z a) : z.prime_weight_bound_of_uniform_estimate a = z := (filtration_level_iff_bounded.1 h).truncate_normalized_eq
theorem dist_normalize_le_of_zero (hL : paired_integrals_eq_diagonal L = 1) (y : Mri_100 L) {x : Mri_100 L} (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    dist y.exists_maximal_ideal_of_valuation x ≤ dist y x ∧ |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ dist y x := by
  have e : x.exists_maximal_ideal_of_valuation = x := by rw [Mri_100.exists_maximal_ideal_of_valuation, hx, neg_zero, Mri_100.scalar_action_zero]
  exact ⟨by simpa only [e] using Mri_100.dist_normalize_le_of_zero hL y x, by simpa only [hx, sub_zero] using Mri_100.abs_sub_le_dist_of_normalized hL y x⟩

private theorem sq_pos_part_le_even_pow {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
theorem filtration_integrability_condition.dist_sq_approx_le_pow {L : Type} [CompleteValuedLattice L] {x : Mri_100 L} (h : filtration_integrability_condition x) {σ : ℝ} (hσ : isi_100 x ≤ σ) {a : ℝ≥0} (ha : 0 < a)
    {k : ℕ} (hk : 1 ≤ k) : dist x (x.prime_weight_bound_of_uniform_estimate a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  have ha' : (0 : ℝ) < a := ha
  have fact : (Nat.doubleFactorial (2 * k - 1) : ℝ) ≤ (2 * k) ^ k := by exact_mod_cast odd_double_factorial_le_pow k
  have := matrix_norm_nonneg x
  calc dist x (x.prime_weight_bound_of_uniform_estimate a) ^ 2 = ∫ t, max (|t| - a) 0 ^ 2 ∂x.exists_computable_theta_level := Mri_100.dist_truncate_sq a x
    _ ≤ ∫ t, a ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.exists_computable_theta_level :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((h k).1.const_mul _)
          (.of_forall (sq_pos_part_le_even_pow ha' hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * ((2 * k) ^ k * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        exact (h k).2.trans (by gcongr)
    _ = _ := by rw [div_pow, mul_pow (2 * k : ℝ), ← pow_mul, ← pow_mul]; ring
private theorem moment_bound_le_exp_neg {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem eventually_dist_bound_of_integrable (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {L : Type} [CompleteValuedLattice L] (x : Mri_100 L) (a : ℝ≥0), filtration_integrability_condition x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * isi_100 x ≤ a → dist x (x.prime_weight_bound_of_uniform_estimate a) ≤ s.inu_100 c := by
  filter_upwards [eventually_scale_bounds, eventually_mul_pow_le_scale 1 (4 * c), eventually_pos_and_antitone] with s ⟨ht, hl, blo_104⟩ h_mem_999 ⟨_, _, inu_100, _⟩ L _ x a hx ha hσ
  have hlo_200 : 0 < s.lam := by linarith
  have h_loc_16021 : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := gauge_eq_zero_iff.1   (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (matrix_norm_nonneg x))
    have range : filtration_level_condition x (0 : ℝ≥0) := zero ▸ ⟨Mri_100.const_step_eq_top (by simp), fun _ => Mri_100.const_step_eq_bot_of_lt⟩
    rw [range.truncate_normalized_eq, dist_self]
    exact (inu_100 c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (inu_100 c).le two_ne_zero).1 ?_
  calc dist x (x.prime_weight_bound_of_uniform_estimate a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * isi_100 x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ :=
        hx.dist_sq_approx_le_pow le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact moment_bound_le_exp_neg ht pos (matrix_norm_nonneg x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log h_loc_16021]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using h_mem_999
    _ = s.inu_100 c ^ 2 := by rw [Sc.inu_100, inv_pow]; field
end Exact

section Model
variable {K : Type} [Field K] {W : NormalizedMeasureAction K}
theorem integrable_of_eventual_residue_model {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : filtration_integrability_condition (W.F x) := fun k => by
  have law : (W.F x).exists_computable_theta_level = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
    refine Mri_100.mee_100 _ fun a => ?_
    rw [Fin_101.val_eq_ratio_multiplier, W.eventually_bounded_matrix_ratio h, matrix_scale_bound, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rfl
  rw [law, integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    (W.eventual_residue_invariants h).2]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gaussian_even_moment]
  exact ⟨(integrable_standard_gaussian_pow _).const_mul _, (mul_comm _ _).le⟩
theorem eventual_residue_model_top (I : Finset prime_measure_index) : (configuration_space.finite_family_element ⊤ I).EventualResidueModel := ⟨I, configuration_space.finite_filtration_of_relation le_top⟩
end Model
theorem integrable_of_local_condition {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) : filtration_integrability_condition (witt_lift_matrix_condition W Z) :=
  integrable_of_eventual_residue_model (eventual_residue_model_of_local h)
theorem finite_coordinate_integrable_and_norm_sq {K : Type} [Field K] {W : NormalizedMeasureAction K} (I : Finset prime_measure_index) :
    filtration_integrability_condition (finite_coordinate_element W I) ∧ isi_100 (finite_coordinate_element W I) ^ 2 = H (fin_110 I) :=
  ⟨integrable_of_eventual_residue_model (eventual_residue_model_top I), by rw [(norm_pairing_dist_of_sum_eq_zero (finite_coordinate_compatible_pair (W := W) I)).1, local_value_sq_eq (finite_projection_uniformization I).1]⟩
theorem prime_weight_smul_1 {K : Type} [Field K] {W : NormalizedMeasureAction K} (g : residue_coordinate_space) (a : ℝ≥0) (u : W.M.F) :
    g • u.prime_weight_bound_of_uniform_estimate a = (g • u).prime_weight_bound_of_uniform_estimate a := Mri_100.transfer_smul_1 _ (W.ratio_multiplier_eq g Unit) (W.act.hom g).app_top a u
theorem filtration_level_condition.filtration_level_condition_bounded_filtration_map {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type} (Z : characteristic_locus → Γ) {u : W.M.F} {R : ℝ}
    (h : filtration_level_condition u R) : filtration_level_condition (filtration_level_condition_bounded_filtration_map Z u) R := by
  lift R to ℝ≥0 using h.nonneg_of_filtration_level W.mass
  have cc := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2
  have fix : bou_100 Z ((PrimeLocalAnalysis.filtration_level_condition_bounded_filtration_map Z u).prime_weight_bound_of_uniform_estimate R) := fun g hg =>
    (prime_weight_smul_1 g R _).trans (congrArg _ (Had_100.proj_mem cc u g hg))
  have mab_100 := (Mri_100.lipschitz_scaled_projection R).dist_le_mul u (PrimeLocalAnalysis.filtration_level_condition_bounded_filtration_map Z u)
  rw [h.truncate_normalized_eq, NNReal.coe_one, one_mul] at mab_100
  rw [PrimeLocalAnalysis.filtration_level_condition_bounded_filtration_map, ← Had_100.eq_proj_of_dist_le cc fix mab_100]
  exact filtration_level_of_weight_bound R _
theorem scale_radius_pullback {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    {u : Mri_100 L} {δ R : ℝ} : (filtration_level_condition u R → filtration_level_condition (Mri_100.ultraproduct_order_hom_transfer f wed_100 ht u) R) ∧
      (scale_radius_condition u δ R → scale_radius_condition (Mri_100.ultraproduct_order_hom_transfer f wed_100 ht u) δ R) :=
  have range : filtration_level_condition u R → filtration_level_condition (Mri_100.ultraproduct_order_hom_transfer f wed_100 ht u) R := fun h =>
    ⟨(congrArg f h.1).trans ht, fun a ha => (congrArg f (h.2 a ha)).trans (Mri_100.map_bot_eq_bot f wed_100)⟩
  ⟨range, fun h => ⟨fun a => congrArg f (h.1 a), range h.2⟩⟩
theorem filtration_conditions_smul {K : Type} [Field K] {W : NormalizedMeasureAction K} (g : residue_coordinate_space) {u : W.M.F} {δ R : ℝ} :
    (filtration_level_condition u R → filtration_level_condition (g • u) R) ∧ (scale_radius_condition u δ R → scale_radius_condition (g • u) δ R) :=
  scale_radius_pullback _ (W.ratio_multiplier_eq g Unit) (W.act.hom g).app_top

end Ari_102.PrimeLocalAnalysis
