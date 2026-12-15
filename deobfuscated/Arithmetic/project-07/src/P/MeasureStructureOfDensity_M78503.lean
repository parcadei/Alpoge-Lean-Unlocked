module

public import P.IntegrableStepSubIndicator_M57165
public import P.PairingBoundOfFiltrationLevel_M15594

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Mri_100 Con_101

variable {K : Type}

theorem IntegralZeroSetBounds.mean_le_frequency_mul_sum_bound {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ} (hν : IntegralZeroSetBounds ν π) {f : K → ℝ}
    (hf : ∀ s, 0 ≤ f s) {B : ℝ} (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hπ : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hν (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hcard, Finset.sum_comp f ν, mul_right_comm]
  refine le_trans (Finset.sum_le_sum fun s _ => ?_)
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (hB (Finset.univ.image ν)) hπ))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by convert hν s) (hf s)

namespace RankPreservingEvaluation
variable [Field K] [Infinite K] {M : Fin_101.{0} K} {hM : M.paired_integrals_eq_diagonal = 1} (L : RankPreservingEvaluation M hM)

theorem measure_structure_of_density : IsLowerSemicontinuousSubmodular L.dg where
  bot := by rw [← map_bot L.algebraic_relation_of_cofinite_specializations, L.coefficient_bound_eq_zero]
  top := by rw [← TopHomClass.map_top L.algebraic_relation_of_cofinite_specializations, L.coefficient_bound_eq_zero]
  sub x y := by simpa using L.drop x y ∅
  eventually_rank_ge := L.bound_of_tendsto

theorem eval_bot (s : K) : L.ev s ⊥ = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [L.eval_aeval_eq, CompleteValuedLattice.val_bot])

def local_log_height (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem weighted_log_sum_nonneg (s : K) (x y : L.S) : 0 ≤ L.local_log_height s x y := by
  rw [local_log_height, ← L.eval_aeval_eq s, sub_nonneg]
  exact Con_101.val_mono ((L.ev s).mono.map_inf_le x y)

variable {L} in
theorem sup_inf_coefficient_bounds_finite {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) : L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.measure_structure_of_density.sub x y))

variable {L} in
theorem degree_submodularity_gap_bound {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, L.local_log_height s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := sup_inf_coefficient_bounds_finite hx hy
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.drop x y T)
  simp only [← local_log_height.eq_1] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => L.weighted_log_sum_nonneg s x y, ENNReal.toReal_add hx hy,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => L.weighted_log_sum_nonneg s x y)] at h
  linarith

section ArithmeticHypotheses
variable {L} {ξ : Mri_100 L.S} {R : ℝ}

theorem degree_finite_ae_of_finite_mass (h : L.filtration_mass ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top (L.measure_structure_of_density.measurable_step_comp ξ) h).mono fun _ h => h.ne

theorem integrable_step_degree (h : L.filtration_mass ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top (L.measure_structure_of_density.measurable_step_comp ξ).aemeasurable h

private theorem degree_support_subset_interval (hξ : filtration_level_condition ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hξ.siegel_generator_step_of_le h, L.measure_structure_of_density.top, ENNReal.toReal_zero]
  · simp only [hξ.2 a h, L.measure_structure_of_density.bot, ENNReal.toReal_zero]

theorem integral_degree_eq_filtration_mass (hξ : filtration_level_condition ξ R) (h : L.filtration_mass ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.filtration_mass ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (degree_support_subset_interval hξ),
    integral_toReal (L.measure_structure_of_density.measurable_step_comp ξ).aemeasurable ((degree_finite_ae_of_finite_mass h).mono fun _ h => h.lt_top), filtration_mass]

theorem filtration_mass_ne_top (hξ : filtration_level_condition ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) : L.filtration_mass ξ ≠ ∞ := by
  have h := (integrableOn_iff_integrable_of_support_subset (degree_support_subset_interval hξ)).1 int.1
  have e := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  simp only [ENNReal.ofReal_toReal (fin _)] at e
  rw [filtration_mass, ← e]
  exact ENNReal.ofReal_ne_top

theorem filtration_mass_restriction_le (A : ℝ≥0) (ξ : Mri_100 L.S) : L.filtration_mass (ξ.prime_weight_bound_of_uniform_estimate A) ≤ L.filtration_mass ξ := by
  refine lintegral_mono fun a => ?_
  rw [truncated_filtration_step]
  split_ifs
  exacts [L.measure_structure_of_density.top.le.trans zero_le, le_rfl, L.measure_structure_of_density.bot.le.trans zero_le]

end ArithmeticHypotheses

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def scaled_pair_sum (x : L.S) : ℝ := 𝔼 i, matrix_family_bilinear_form (z i) (algebraic_independent_of_adjoin_eq_top (L.ev (ν i) x))

def extended_weight_1 (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.scaled_pair_sum ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem scaled_pair_sum_lipschitz (hR : 0 ≤ R) (hz : ∀ i, filtration_level_condition (z i) R) : IsValuationLipschitz R (L.scaled_pair_sum ν z) where
  bot := by simp only [scaled_pair_sum, L.eval_bot, ((hz _).pairing_bound_of_filtration_level hR).bot, Finset.expect_const_zero]
  abs_le {V W} h := by
    rw [scaled_pair_sum, scaled_pair_sum, ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
    simpa only [L.eval_aeval_eq] using ((hz i).pairing_bound_of_filtration_level hR).abs_le ((L.ev (ν i)).mono h)

private theorem matrix_form_meet_error_bound {y : M.F} (hR : 0 ≤ R) (hy : filtration_level_condition y R) (s : K) (x x' : L.S) :
    matrix_family_bilinear_form y (algebraic_independent_of_adjoin_eq_top (L.ev s x)) + matrix_family_bilinear_form y (algebraic_independent_of_adjoin_eq_top (L.ev s x')) ≤
      matrix_family_bilinear_form y (algebraic_independent_of_adjoin_eq_top (L.ev s (x ⊔ x'))) + matrix_family_bilinear_form y (algebraic_independent_of_adjoin_eq_top (L.ev s (x ⊓ x'))) + 2 * R * L.local_log_height s x x' := by
  have h₁ := pairing_sup_inf_relation y (L.ev s x) (L.ev s x')
  simp only [matrix_family_pairing_comm _ y] at h₁
  have h₂ := (abs_le.1 ((hy.pairing_bound_of_filtration_level hR).abs_le ((L.ev s).mono.le_map_sup x x'))).1
  have h₃ := (abs_le.1 ((hy.pairing_bound_of_filtration_level hR).abs_le ((L.ev s).mono.map_inf_le x x'))).2
  have e : val (L.ev s (x ⊔ x')) - val (L.ev s x ⊔ L.ev s x') = L.local_log_height s x x' := by
    have m₁ := Con_101.sym_101 x x'
    have m₂ := Con_101.sym_101 (L.ev s x) (L.ev s x')
    rw [L.eval_aeval_eq, L.eval_aeval_eq] at m₂
    rw [local_log_height, L.eval_aeval_eq]
    linarith
  rw [e] at h₂
  rw [L.eval_aeval_eq, ← local_log_height] at h₃
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem scaled_pair_error_formula {x : L.S} (h : L.dg x ≠ ∞) :
    L.extended_weight_1 ν ϑ z x = (L.scaled_pair_sum ν z x - ϑ * (L.dg x).toReal : ℝ) := ite_eq_right h

omit [Nonempty ι] in
theorem extended_weight_top : L.extended_weight_1 ν ϑ z ⊤ = L.scaled_pair_sum ν z ⊤ := by
  rw [L.scaled_pair_error_formula (by simp [L.measure_structure_of_density.top]), L.measure_structure_of_density.top, ENNReal.toReal_zero, mul_zero, sub_zero]

omit [Nonempty ι] in
private theorem extended_weight_le_scaled_sum_sub_density (theta_pos_1 : 0 ≤ ϑ) (N : ℕ) (x : L.S) :
    L.extended_weight_1 ν ϑ z x ≤ (L.scaled_pair_sum ν z x - ϑ * (truncated_density L.dg N x).toReal : ℝ) := by
  rcases eq_or_ne (L.dg x) ∞ with h | h
  · rw [extended_weight_1, ite_eq_left h]; exact bot_le
  · rw [L.scaled_pair_error_formula h, EReal.coe_le_coe_iff]
    gcongr
    exact truncated_density_le _ N x

omit [Nonempty ι] in
theorem extended_weight_le_scaled_pair_sum (theta_pos_1 : 0 ≤ ϑ) (x : L.S) : L.extended_weight_1 ν ϑ z x ≤ L.scaled_pair_sum ν z x :=
  (L.extended_weight_le_scaled_sum_sub_density theta_pos_1 0 x).trans (EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg theta_pos_1 ENNReal.toReal_nonneg)))

private theorem extended_weight_supermodular (hν : IntegralZeroSetBounds ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, filtration_level_condition (z i) R)
    (x y : L.S) : L.extended_weight_1 ν ϑ z x + L.extended_weight_1 ν ϑ z y ≤ L.extended_weight_1 ν ϑ z (x ⊔ y) + L.extended_weight_1 ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · rw [extended_weight_1, ite_eq_left hx, EReal.bot_add]; exact bot_le
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · rw [add_comm, extended_weight_1, ite_eq_left hy, EReal.bot_add]; exact bot_le
  obtain ⟨h₁, h₂⟩ := sup_inf_coefficient_bounds_finite hx hy
  rw [L.scaled_pair_error_formula hx, L.scaled_pair_error_formula hy, L.scaled_pair_error_formula h₁, L.scaled_pair_error_formula h₂, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have h_le_2776 : L.scaled_pair_sum ν z x + L.scaled_pair_sum ν z y ≤
      L.scaled_pair_sum ν z (x ⊔ y) + L.scaled_pair_sum ν z (x ⊓ y) + 2 * R * 𝔼 i, L.local_log_height (ν i) x y := by
    simp only [scaled_pair_sum, Finset.mul_expect, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => L.matrix_form_meet_error_bound hR (hz i) (ν i) x y
  have mean := hν.mean_le_frequency_mul_sum_bound (fun s => L.weighted_log_sum_nonneg s x y) (degree_submodularity_gap_bound hx hy)
  have h₃ := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2 * R)
  have h₄ := mul_le_mul_of_nonneg_right hπ (by simpa only [Finset.sum_empty] using degree_submodularity_gap_bound hx hy ∅)
  linarith

private theorem extended_weight_upper_semicontinuous (theta_pos_1 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, filtration_level_condition (z i) R) :
    @UpperSemicontinuous L.S _ (Con_101.measure_metric (L := L.S)).toUniformSpace.toTopologicalSpace _ (L.extended_weight_1 ν ϑ z) := by
  let := Con_101.measure_metric (L := L.S)
  intro x
  refine upperSemicontinuousAt_iff.2 fun c hc => ?_
  obtain ⟨r, hr, hrc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨N, hN⟩ : ∃ N, L.scaled_pair_sum ν z x - ϑ * (truncated_density L.dg N x).toReal < r := by
    by_contra! hN
    have norm_sq_mul_pow_le_sum_of_squares : L.dg x ≤ ENNReal.ofReal ((L.scaled_pair_sum ν z x - r) / ϑ) := by
      rw [← L.measure_structure_of_density.sup_truncated_density_eq_density]
      refine iSup_le fun N => ?_
      rw [← ENNReal.ofReal_toReal (L.measure_structure_of_density.truncated_density_ne_top N x)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ theta_pos_1).2 (by linarith [hN N]))
    have pos : 0 ≤ (L.scaled_pair_sum ν z x - r) / ϑ := div_nonneg (by
      linarith [hN 0, mul_nonneg theta_pos_1.le (ENNReal.toReal_nonneg (a := truncated_density L.dg 0 x))]) theta_pos_1.le
    rw [L.scaled_pair_error_formula (ne_top_of_le_ne_top ENNReal.ofReal_ne_top norm_sq_mul_pow_le_sum_of_squares), EReal.coe_lt_coe_iff] at hr
    have := (le_div_iff₀ theta_pos_1).1 (ENNReal.toReal_le_of_le_ofReal pos norm_sq_mul_pow_le_sum_of_squares)
    linarith
  have c₁ : Continuous (L.scaled_pair_sum ν z) :=
    (LipschitzWith.of_dist_le' (K := R) fun x y => (L.scaled_pair_sum_lipschitz ν hR hz).abs_sub_le_of_valuation_lipschitz x y).continuous
  have c₂ : Continuous fun x => (truncated_density L.dg N x).toReal :=
    (LipschitzWith.of_le_add_mul' N fun x y => sub_le_iff_le_add'.1 ((L.measure_structure_of_density.truncated_density_controlled_submodular N).exists_eval_growth_lipschitz x y)).continuous
  filter_upwards [(c₁.sub (c₂.const_mul ϑ)).continuousAt.eventually_lt_const hN] with y hy
  exact ((L.extended_weight_le_scaled_sum_sub_density theta_pos_1.le N y).trans_lt (EReal.coe_lt_coe_iff.2 hy)).trans hrc

private theorem ereal_weighted_sum_le_real_sum {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal} {g : κ → ℝ}
    (h : ∀ i, d i ≤ g i) : ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem exists_supporting_pairing (hν : IntegralZeroSetBounds ν π) (theta_pos_1 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, filtration_level_condition (z i) R) :
    ∃ h : Mri_100 L.S, filtration_level_condition h R ∧
      (∀ x, L.dg x ≠ ∞ → L.scaled_pair_sum ν z x - ϑ * (L.dg x).toReal ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top x) h) ∧ ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.scaled_pair_sum ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (h.step a)) h := by
  have pairing_bound_of_filtration_level := L.scaled_pair_sum_lipschitz ν hR hz
  obtain ⟨h, hle, heq⟩ := exists_extremal_filtration (L.extended_weight_1 ν ϑ z)
    (by rw [L.scaled_pair_error_formula (by simp [L.measure_structure_of_density.bot])]; simp [pairing_bound_of_filtration_level.bot, L.measure_structure_of_density.bot])
    (by rw [L.extended_weight_top]; exact EReal.coe_ne_bot _)
    (fun x => ((L.extended_weight_le_scaled_pair_sum theta_pos_1.le x).trans_lt (EReal.coe_lt_top _)).ne)
    (L.extended_weight_supermodular hν hR hπ hz) (L.extended_weight_upper_semicontinuous theta_pos_1 hR hz) (3 * R) fun n S w c x hS hx => by
      refine le_trans ?_ (EReal.coe_le_coe_iff.2 (pairing_bound_of_filtration_level.bound hR L.iterate_growth_le hS w c x hx))
      rw [L.extended_weight_top, EReal.coe_sub, EReal.coe_mul]
      refine EReal.sub_le_sub ?_ le_rfl
      exact ereal_weighted_sum_le_real_sum _ w fun i => L.extended_weight_le_scaled_pair_sum theta_pos_1.le (S i)
  have fin : ∀ a, L.dg (h.step a) ≠ ∞ := fun a hd => by
    have := heq a
    rw [extended_weight_1, ite_eq_left hd] at this
    exact EReal.bot_ne_coe _ this
  refine ⟨h, pairing_bound_of_filtration_level.filtration_level_of_step_bound ?_ fun a => ?_, fun x hx => ?_, fun a => ⟨fin a, ?_⟩⟩
  · simpa only [L.extended_weight_top, EReal.coe_le_coe_iff] using hle ⊤
  · simpa only [heq, EReal.coe_le_coe_iff] using L.extended_weight_le_scaled_pair_sum (ν := ν) (z := z) theta_pos_1.le (h.step a)
  · simpa only [L.scaled_pair_error_formula hx, EReal.coe_le_coe_iff] using hle x
  · simpa only [L.scaled_pair_error_formula (fin a), EReal.coe_eq_coe_iff] using heq a

end RankPreservingEvaluation

end Ari_102.PrimeLocalAnalysis
