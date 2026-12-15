module

public import P.IntegralPolynomialExtensionLemma_M70840
public import P.LintegralWeightedMeasureLe_M36691
public import P.ExistsUniformWeightPowerBound_M00188
public import P.IntegrableStepSubIndicator_M80717
public import P.NonposOfMidpointConvexZeroEndpoints_M82397

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace MeasureDifferentiation
open MetricCone Mri_100
variable {L : Type*} [CompleteValuedLattice L] {P : Sublattice L} {d : L → ℝ}

private theorem antitone_val {s : ℝ → L} (h : Antitone s) : Antitone fun t => val (s t) :=
  fun _ _ e => Con_101.val_le_val_1 (h e)

theorem sub_le_integral_of_antitone_slope {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have key : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t →
      V (a + n * t) - V a ≤ (∫ b in a..(a + n * t), r b) + t * (r a - r (a + n * t)) := by
    intro n t ht
    induction n with
    | zero => simp
    | succ n ih =>
      have e : a + ((n + 1 : ℕ) : ℝ) * t = a + n * t + t := by push_cast; ring
      rw [e, ← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable
        anti.intervalIntegrable]
      have h1 := h (a + n * t) (a + n * t + t) (by linarith)
      have h2 := (interval_integral_bounds_of_antitone anti (show a + n * t ≤ a + n * t + t by linarith)).1
      rw [add_sub_cancel_left] at h1 h2
      linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - a) * (r a - r c) / ε)
  have padic_norm_nat_cast_pos : (0 : ℝ) < n + 1 := by positivity
  have k := key (n + 1) (div_nonneg (sub_nonneg.2 hac) padic_norm_nat_cast_pos.le)
  rw [Nat.cast_succ, mul_div_cancel₀ _ padic_norm_nat_cast_pos.ne', add_sub_cancel] at k
  rw [div_lt_iff₀ hε] at hn
  have small : (c - a) / (n + 1) * (r a - r c) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ padic_norm_nat_cast_pos]
    nlinarith
  linarith

theorem antitone_value_difference_eq_integral {s : ℝ → L} (anti : Antitone s) (max : ∀ a, sublattice_threshold_condition P d a (s a)) {a c : ℝ}
    (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have k := sub_eq_integral_of_increment_bounds (V := fun b => -(d (s b) - b * val (s b)))
    (antitone_val anti) h
    (fun x y _ hxy => by
      have m1 := (max x).2 (s y) (max y).1
      have dot_product_singleton_words := (max y).2 (s x) (max x).1
      constructor <;> linarith)
  linarith

theorem step_satisfies_threshold (x : Mri_100 L) (a : ℝ) : sublattice_threshold_condition ⊤ (fun S => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x) a (x.step a) :=
  ⟨by simp, fun T _ => (le_of_pairing_bound x a T).1⟩

theorem bilinear_bot_left (x : Mri_100 L) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ⊥) x = 0 := by
  rw [residual_bot, bilinear_form_zero_left]

private theorem norm_projection_eq_sqrt_val (S : L) : isi_100 (algebraic_independent_of_adjoin_eq_top S) = √(val S) := by
  rw [← sq_eq_val S, Real.sqrt_sq (matrix_norm_nonneg _)]

private theorem interval_integral_congr_left_open {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t, a < t → t ≤ b → f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by
    rw [uIoc_of_le hab] at ht; exact h t ht.1 ht.2)

private theorem antitone_val_inf_step (x : Mri_100 L) (S : L) : Antitone fun t => val (S ⊓ x.step t) :=
  antitone_val fun _ _ h => inf_le_inf_left _ (x.anti h)

private theorem antitone_nonpos_indicator {v : ℝ} (wed_100 : 0 ≤ v) : Antitone fun t : ℝ => if t ≤ 0 then v else 0 := by
  intro a b hab
  dsimp only
  split_ifs <;> linarith

private theorem integral_negative_half {v : ℝ} (wed_100 : 0 ≤ v) {n : ℝ} (hn : 0 ≤ n) :
    ∫ t in (-n)..n, (if t ≤ 0 then v else 0) = n * v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (antitone_nonpos_indicator wed_100).intervalIntegrable (antitone_nonpos_indicator wed_100).intervalIntegrable,
    interval_integral_congr_left_open (g := fun _ => v) (by linarith) fun t _ h => by simp [h],
    interval_integral_congr_left_open (g := fun _ => 0) hn fun t h _ => by simp [h]]
  simp

theorem bilinear_form_le_transfer (S : L) (x : Mri_100 L) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x ≤ isi_100 x * √(val S) :=
  (le_abs_self _).trans ((abs_bilinear_form_le_1 _ _).trans (by rw [norm_projection_eq_sqrt_val, mul_comm]))

theorem truncated_filtration {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ}
    (hR : 0 ≤ R) :
    IsCompleteFiltration fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  have lo : ∀ a ≤ -R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊤ : L) :=
    fun a ha => ite_eq_left ha
  have hi : ∀ a > R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊥ : L) := fun a ha =>
    (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))
  have mid : ∀ a, -R < a → a ≤ R → (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = s a :=
    fun a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have ana_103 : Antitone fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else (⊥ : L) := by
    intro a b hab
    dsimp only
    split_ifs <;> first | exact le_top | exact bot_le | exact anti hab | (exfalso; linarith)
  refine ⟨ana_103, fun a => ?_, ?_, ?_, (integrable_antitone_step ana_103 lo hi).1,
    (integrable_antitone_step ana_103 lo hi).2⟩
  · refine le_antisymm (le_iInf₂ fun b hb => ana_103 (le_of_lt hb)) ?_
    rcases le_or_gt a (-R) with ha | ha
    · rw [lo a ha]; exact le_top
    rcases le_or_gt a R with ha' | ha'
    · rw [mid a ha ha', left a]
      refine le_iInf₂ fun b hb => ?_
      have hc : b ⊔ (a - R) / 2 < a := sup_lt_iff.2 ⟨hb, by linarith⟩
      refine iInf₂_le_of_le _ hc ?_
      rw [mid _ (lt_of_lt_of_le (by linarith) le_sup_right) (by linarith)]
      exact anti le_sup_left
    · exact iInf₂_le_of_le ((R + a) / 2) (by simp only [mem_Iio]; linarith)
        (by rw [hi _ (by linarith), hi a ha'])
  · exact eq_top_iff.2 (le_iSup_of_le (-R) (by rw [lo _ le_rfl]))
  · exact eq_bot_iff.2 (iInf_le_of_le (R + 1) (by rw [hi _ (by linarith)]))

section Cut
variable {s : ℝ → L} (hd : IsNormalizedSupermodularOn P d) (anti : Antitone s) (max : ∀ a, sublattice_threshold_condition P d a (s a)) {R : ℝ}
  {x : Mri_100 L} (hx : BoundedFiltration x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

theorem bilinear_form_sub_le_dimension_sub {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (s a)) x ≤ d (s a) ∧ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (s a)) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ⊤) x ≤ d (s a) - d ⊤ := by
  have hR : 0 ≤ R := by linarith
  have F : ∀ S, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x = -R * val S + ∫ b in (-R)..R, val (x.step b ⊓ S) := fun S => by
    rw [matrix_family_pairing_comm, pairing_eq_integral_add_boundary hR (hx.low _ le_rfl) hx.high, residual_total_eq_val]
    simp only [bilinear_residual_eq_val_inf]
  have ii : ∀ (S : L) (u v : ℝ), IntervalIntegrable (fun b => val (x.step b ⊓ S)) volume u v :=
    fun S u v => (antitone_val fun b c hbc => inf_le_inf_right _ (x.anti hbc)).intervalIntegrable
  have S1 := antitone_value_difference_eq_integral anti max h₂
  have paired_coordinate_locus_1 := antitone_value_difference_eq_integral anti max (show -R ≤ R by linarith)
  have com_109 := (max R).2 ⊥ hd.bot_mem
  rw [hd.bot, CompleteValuedLattice.val_bot] at com_109
  have shifted_commutator_sandwich_eq_zero := (max (-R)).2 ⊤ hd.top_mem
  have IsQuasiperiodicLift := F (s a)
  have rep_top_eq_smul := F ⊤
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ a) (ii _ a _),
    interval_integral_congr_left_open h₁.le (g := fun _ => val (s a)) fun b h1 h2 => by
      rw [mid b h1 (h2.trans h₂), inf_eq_right.2 (anti h2)],
    interval_integral_congr_left_open h₂ (g := fun b => val (s b)) fun b h1 h2 => by
      rw [mid b (h₁.trans h1) h2, inf_eq_left.2 (anti h1.le)],
    intervalIntegral.integral_const, smul_eq_mul] at IsQuasiperiodicLift
  rw [interval_integral_congr_left_open (by linarith) (g := fun b => val (s b)) fun b h1 h2 => by
    rw [inf_top_eq, mid b h1 h2]] at rep_top_eq_smul
  constructor <;> linarith

theorem integral_test_le_abs_bound (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : Mri_100 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → filtration_degree d y ≤ B * isi_100 y) :
    isi_100 x ≤ |B| := by
  have counting_parameters_1 : ∀ c, x.step c ∈ P := fun c => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; exact hd.top_mem
    rcases le_or_gt c R with h2 | h2
    · rw [mid c h1 h2]; exact (max c).1
    · rw [hx.high c h2]; exact hd.bot_mem
  have scaled_corrections_mem_valuation_subring : ∀ c, -R < c → matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step c)) x ≤ d (x.step c) := fun c hc => by
    rcases le_or_gt c R with h2 | h2
    · rw [mid c hc h2]; exact (bilinear_form_sub_le_dimension_sub hd anti max hx mid hc h2).1
    · rw [hx.high c h2, bilinear_bot_left, hd.bot]
  have BinaryPolynomial_1 : ∀ c ≤ R, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step c)) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ⊤) x ≤ d (x.step c) - d ⊤ := fun c hc => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; simp
    · rw [mid c h1 hc]; exact (bilinear_form_sub_le_dimension_sub hd anti max hx mid h1 hc).2
  have bound : ∀ δ : ℝ, 0 < δ → δ ≤ R →
      isi_100 x ^ 2 ≤ |B| * isi_100 x + (|B| + isi_100 x) * √(2 * (R + δ) * (δ * paired_integrals_eq_diagonal L)) := by
    intro δ hδ h_le_8008
    have fin := hx.finite_range_modular_transition hδ
    have h_loc_21895 : ∀ a, (x.modular_transition δ 0 hδ).step a = x.step (δ * ⌈a / δ⌉) := fun a => by simp
    have continuous_local_contribution : ∀ a, a ≤ δ * ⌈a / δ⌉ := fun a => (div_le_iff₀' hδ).1 (Int.le_ceil _)
    have h_loc_3636 : ∀ a, δ * ⌈a / δ⌉ < a + δ := fun a => by
      nlinarith [Int.ceil_lt_add_one (a / δ), mul_div_cancel₀ a hδ.ne']
    have exists_root_action_scalar : matrix_family_bilinear_form x (x.modular_transition δ 0 hδ) ≤ B * isi_100 (x.modular_transition δ 0 hδ) := by
      rw [matrix_family_pairing_comm, bilinear_filtration_degree]
      refine (filtration_degree_mono_1 (bilinear_bot_left x) hd.bot fin (fun a ha => ?_) (fun a ha => ?_)).trans
        (hB _ fin fun a => by rw [h_loc_21895]; exact counting_parameters_1 _)
      · simp only [h_loc_21895]; exact scaled_corrections_mem_valuation_subring _ (by linarith [continuous_local_contribution a])
      · simp only [h_loc_21895]; exact BinaryPolynomial_1 _ (by linarith [h_loc_3636 a])
    have h_loc_20222 : ∀ a, (x.represents_ultralimit_scalar_action (-δ)).step a ≤ (x.modular_transition δ 0 hδ).step a := fun a => by
      rw [shift_step, h_loc_21895]; exact x.anti (by linarith [h_loc_3636 a])
    have mdifferentiable_apply : x.mul_volume_ball_le_lintegral_of_circle_average - (x.modular_transition δ 0 hδ).mul_volume_ball_le_lintegral_of_circle_average ≤ δ * paired_integrals_eq_diagonal L := by
      have k := value_mono_of_step_le h_loc_20222
      rw [first_moment_translate] at k
      linarith
    have h_loc_9648 : ∫ p, |p.1 - p.2| ∂theta_add_two_smul (x.modular_transition δ 0 hδ) x = x.mul_volume_ball_le_lintegral_of_circle_average - (x.modular_transition δ 0 hδ).mul_volume_ball_le_lintegral_of_circle_average := by
      rw [integral_snd_eq (x.modular_transition δ 0 hδ) x, eq_integral_fst (x.modular_transition δ 0 hδ) x,
        ← integral_sub (integrable_snd_1 _ _) (integrable_fst_joint_measure _ _)]
      exact integral_congr_ae ((joint_measure_ae_le (transition_step_zero_le x hδ)).mono fun p hp =>
        (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _))
    have subspace_comparison : dist (x.modular_transition δ 0 hδ) x ^ 2 ≤ 2 * (R + δ) * (δ * paired_integrals_eq_diagonal L) := by
      have k := (second_moment_sub_le_integral_dist (hx.modular_transition hδ) (hx.mono (by linarith : R ≤ R + δ))).1
      rw [h_loc_9648] at k
      exact k.trans (mul_le_mul_of_nonneg_left mdifferentiable_apply (by linarith))
    have norm_map_det_le_factorial_mul_pow : dist x (x.modular_transition δ 0 hδ) ≤ √(2 * (R + δ) * (δ * paired_integrals_eq_diagonal L)) := by
      rw [dist_comm]; exact (le_abs_self _).trans (Real.abs_le_sqrt subspace_comparison)
    have ist_101 := pairing_sub_le_dist_mul_norm x x (x.modular_transition δ 0 hδ)
    rw [pairing_self_eq_norm_sq] at ist_101
    have ny : isi_100 (x.modular_transition δ 0 hδ) ≤ isi_100 x + dist x (x.modular_transition δ 0 hδ) :=
      (dist_triangle_left _ 0 x).trans_eq (add_comm _ _)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) (matrix_norm_nonneg (x.modular_transition δ 0 hδ)),
      mul_le_mul_of_nonneg_left ny (abs_nonneg B), mul_le_mul_of_nonneg_left norm_map_det_le_factorial_mul_pow (matrix_norm_nonneg x),
      mul_le_mul_of_nonneg_left norm_map_det_le_factorial_mul_pow (abs_nonneg B)]
  have main : isi_100 x ^ 2 ≤ |B| * isi_100 x := by
    have cont : Continuous fun δ : ℝ =>
        |B| * isi_100 x + (|B| + isi_100 x) * √(2 * (R + δ) * (δ * paired_integrals_eq_diagonal L)) := by fun_prop
    have T := (cont.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat R)
    simp only [add_zero, zero_mul, mul_zero, Real.sqrt_zero] at T
    refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun k hk => bound _ ?_ ?_⟩)
    · exact div_pos hR (by exact_mod_cast hk)
    · exact div_le_self hR.le (by exact_mod_cast hk)
  nlinarith [matrix_norm_nonneg x, abs_nonneg B]
end Cut

private theorem integral_bound_of_pointwise_limit {C : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (mF : ∀ n, Measurable (F n))
    (mG : Measurable G) (period_function_space : ∀ t > 0, 0 ≤ G t) (ev : ∀ t, ∀ᶠ n in atTop, F n t = G t)
    (hF : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (F n t) ≤ ENNReal.ofReal C) :
    IntegrableOn G (Ioi 0) := by
  refine And.intro mG.aestronglyMeasurable ((hasFiniteIntegral_iff_ofReal
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ period_function_space))).2 (lt_of_le_of_lt ?_
    (ENNReal.ofReal_lt_top (r := C))))
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (G t)
      = ∫⁻ t in Ioi 0, liminf (fun n => ENNReal.ofReal (F n t)) atTop := lintegral_congr fun t => by
        rw [liminf_congr ((ev t).mono fun n h => congrArg ENNReal.ofReal h), liminf_const]
    _ ≤ _ := lintegral_liminf_le fun n => (mF n).ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hF)

theorem integrable_weighted_step_limit {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → Mri_100 L}
    (hx : ∀ n, isi_100 (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (paired_integrals_eq_diagonal L - val (s a))) (Iio 0) := by
  have ev : ∀ t, ∀ᶠ n : ℕ in atTop, (x n).step t = s t := fun t =>
    (eventually_ge_atTop ⌈|t|⌉₊).mono fun n hn => by
      have := (Nat.le_ceil |t|).trans (Nat.cast_le.2 hn)
      exact mid n t (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
  have sq : ∀ n, ENNReal.ofReal (isi_100 (x n) ^ 2) ≤ ENNReal.ofReal (C ^ 2) := fun n =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (matrix_norm_nonneg _) (hx n) 2)
  have wed_100 := antitone_val anti
  refine ⟨integral_bound_of_pointwise_limit (fun n => measurable_id.mul (antitone_val (x n).anti).measurable)
    (measurable_id.mul wed_100.measurable)
    (fun t ht => mul_nonneg ht.le (padic_val_rat_nonneg_of_abs_le_one _)) (fun t => (ev t).mono fun n h => by simp [h])
    fun n => (step_value_le_second_moment _).trans (sq n), ?_⟩
  have hn := integral_bound_of_pointwise_limit (G := fun t => t * (paired_integrals_eq_diagonal L - val (s (-t)))) (fun n => measurable_id.mul
    (measurable_const.sub ((antitone_val (x n).anti).measurable.comp measurable_neg)))
    (measurable_id.mul (measurable_const.sub (wed_100.measurable.comp measurable_neg)))
    (fun t ht => mul_nonneg ht.le (sub_nonneg.2 (Con_101.val_le_val_1 le_top)))
    (fun t => (ev (-t)).mono fun n h => by simp [h]) fun n => (negative_step_value_le_second_moment _).trans (sq n)
  rw [← integrable_indicator_iff measurableSet_Iio]
  convert ((integrable_indicator_iff measurableSet_Ioi).2 hn).comp_neg.neg using 1
  ext a
  by_cases ha : a < 0 <;> simp [indicator_apply, ha]

private theorem tendsto_bilinear_form_1 (S : L) (h : Mri_100 L) : Tendsto (fun n : ℕ => ∫ t in (-(n : ℝ))..n,
    (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) atTop (𝓝 (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) h)) := by
  rw [step_pairing_eq_integral]
  exact intervalIntegral_tendsto_integral (integrable_meet_step_sub S h)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop

section Max
variable (hd : IsNormalizedSupermodularOn P d) {h : Mri_100 L} (max : ∀ a, sublattice_threshold_condition P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

theorem degree_le_bilinear_form {S : L} (hS : S ∈ P) : d S ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) h := by
  have hu := antitone_val_inf_step h S
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.infClosed hS (max b).1
  have vS := padic_val_rat_nonneg_of_abs_le_one S
  have comb : ∀ n : ℕ, d S ≤ (∫ t in (-(n : ℝ))..n,
      (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) + |B| * √(val (h.step n)) := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have w := sub_le_integral_of_antitone_slope
      (V := fun t => -(d (S ⊓ h.step t) - t * val (S ⊓ h.step t))) hu (by linarith : -(n : ℝ) ≤ n)
      fun b c hbc => by
        have cont_diff_at_smul_fderiv_apply := hd.sup _ (mem b) _ (max c).1
        have homogeneous_relation_matrix := (max c).2 _ (P.supClosed (mem b) (max c).1)
        have e1 : S ⊓ h.step b ⊓ h.step c = S ⊓ h.step c := by
          rw [inf_assoc, inf_eq_right.2 (h.anti hbc)]
        have local_congruence_of_intertwining := Con_101.sym_101 (S ⊓ h.step b) (h.step c)
        rw [e1] at cont_diff_at_smul_fderiv_apply local_congruence_of_intertwining
        linear_combination cont_diff_at_smul_fderiv_apply + homogeneous_relation_matrix + c * local_congruence_of_intertwining
    have cont_diff_at_smul_fderiv_apply := hd.sup _ hS _ (max (-n)).1
    have homogeneous_relation_matrix := (max (-n)).2 _ (P.supClosed hS (max (-n)).1)
    have local_congruence_of_intertwining := congrArg ((-(n : ℝ)) * ·) (Con_101.sym_101 S (h.step (-n)))
    have h1 := hB _ (mem n)
    have h2 : B * √(val (S ⊓ h.step n)) ≤ |B| * √(val (h.step n)) := by
      gcongr <;> first | exact le_abs_self B | exact Con_101.val_le_val_1 inf_le_right
    have h3 : 0 ≤ n * val (S ⊓ h.step n) := mul_nonneg hn (padic_val_rat_nonneg_of_abs_le_one _)
    rw [intervalIntegral.integral_sub hu.intervalIntegrable (antitone_nonpos_indicator vS).intervalIntegrable,
      integral_negative_half vS hn]
    linarith
  have T := (tendsto_bilinear_form_1 S h).add
    (((Real.continuous_sqrt.tendsto 0).comp (step_value_tendsto_zero h)).const_mul |B|)
  rw [Real.sqrt_zero, mul_zero, add_zero] at T
  exact ge_of_tendsto T (Eventually.of_forall comb)

omit hB in
theorem bilinear_form_step_le (a : ℝ) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (h.step a)) h ≤ d (h.step a) := by
  have vS := padic_val_rat_nonneg_of_abs_le_one (h.step a)
  refine le_of_tendsto (tendsto_bilinear_form_1 _ h) (eventually_atTop.2 ⟨⌈|a|⌉₊, fun n hn => ?_⟩)
  have hn' : |a| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 : -(n : ℝ) ≤ a := by linarith [neg_abs_le a]
  have h2 : a ≤ n := by linarith [le_abs_self a]
  have ii := fun u v => (antitone_val_inf_step h (h.step a)).intervalIntegrable (μ := volume) (a := u) (b := v)
  rw [intervalIntegral.integral_sub (ii _ _) (antitone_nonpos_indicator vS).intervalIntegrable,
    integral_negative_half vS (by linarith), ← intervalIntegral.integral_add_adjacent_intervals (ii _ a)
    (ii a _)]
  have S1 := antitone_value_difference_eq_integral h.anti max h2
  have com_109 := (max n).2 ⊥ hd.bot_mem
  rw [hd.bot, CompleteValuedLattice.val_bot] at com_109
  rw [interval_integral_congr_left_open h1 (g := fun _ => val (h.step a)) fun t _ ht => by rw [inf_eq_left.2 (h.anti ht)],
    interval_integral_congr_left_open h2 (g := fun t => val (h.step t)) fun t ht _ => by rw [inf_eq_right.2 (h.anti ht.le)],
    intervalIntegral.integral_const, smul_eq_mul]
  linarith
end Max

theorem dimension_le_mul_sqrt_val (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : Mri_100 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → filtration_degree d y ≤ B * isi_100 y)
    {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have k := hB (algebraic_independent_of_adjoin_eq_top S) (MeasureDifferentiation.finite_range_residual_steps S) (fun a => by
    rw [single_step_apply]
    split_ifs <;> assumption)
  rwa [MeasureDifferentiation.filtration_degree_residual h0, norm_projection_eq_sqrt_val] at k

theorem IsNormalizedSupermodularOn.exists_computable_monotone_filtration_bound (hd : IsNormalizedSupermodularOn P d) {B : ℝ}
    (hB : ∀ y : Mri_100 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → filtration_degree d y ≤ B * isi_100 y) :
    ∃ h : Mri_100 L, (∀ S ∈ P, d S ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) h) ∧
      (∀ a, h.step a ∈ P ∧ d (h.step a) = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (h.step a)) h) ∧ isi_100 h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.exists_bounded_matrix_chain
  have hB' : ∀ S ∈ P, d S ≤ B * √(val S) := fun S hS =>
    dimension_le_mul_sqrt_val hd.bot hd.bot_mem hd.top_mem hB hS
  let definable_exists_of_reindexing : ℕ → Mri_100 L := fun n => Mri_100.reindex_bounded_family _ (truncated_filtration anti left (R := (n : ℝ) + 1) (by positivity))
  have bounded_weighted_family_estimate : ∀ n : ℕ, BoundedFiltration (definable_exists_of_reindexing n) ((n : ℝ) + 1) := fun n =>
    ⟨fun a ha => ite_eq_left ha,
      fun a ha => (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))⟩
  have cm : ∀ (n : ℕ) a, -((n : ℝ) + 1) < a → a ≤ (n : ℝ) + 1 → (definable_exists_of_reindexing n).step a = s a :=
    fun n a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have cn : ∀ n, isi_100 (definable_exists_of_reindexing n) ≤ |B| := fun n =>
    integral_test_le_abs_bound hd anti max (bounded_weighted_family_estimate n) (cm n) (by positivity) hB
  have sq := integrable_weighted_step_limit anti cn cm
  let h : Mri_100 L := ⟨s, anti, left, top, bot, sq.1, sq.2⟩
  refine ⟨h, fun S hS => degree_le_bilinear_form hd max hB' hS, fun a => ⟨(max a).1,
    le_antisymm (degree_le_bilinear_form hd max hB' (max a).1) (bilinear_form_step_le hd max a)⟩, ?_⟩
  have h_loc_23625 : ∀ (n : ℕ) a, -((n : ℝ≥0) : ℝ) < a → a ≤ ((n : ℝ≥0) : ℝ) →
      (h.prime_weight_bound_of_uniform_estimate n).step a = s a := fun n a h1 h2 => by
    rw [truncated_filtration_step]
    simp only [not_le.2 h1, h2, ↓reduceIte]
    try rfl
  have T := (tendsto_dist_approx_zero h).const_add |B|
  rw [add_zero] at T
  refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have valuation_det_le_of_span : dist (h.prime_weight_bound_of_uniform_estimate n) 0 ≤ |B| := integral_test_le_abs_bound hd anti max (bounded_filtration_truncate h n) (h_loc_23625 n)
    (by exact_mod_cast (show 0 < n by omega)) hB
  have t := dist_triangle h (h.prime_weight_bound_of_uniform_estimate n) 0
  show dist h 0 ≤ _
  linarith

end MeasureDifferentiation
end Ari_102
