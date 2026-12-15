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

theorem IntegralZeroSetBounds.mean_le_frequency_mul_sum_bound {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ}
    (hν : IntegralZeroSetBounds ν π) {f : K → ℝ} (hf : ∀ s, 0 ≤ f s) {B : ℝ}
    (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hc : ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι :=
    fun c => by convert hν c
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hc (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hn, Finset.sum_comp]
  calc _ ≤ ∑ c ∈ Finset.univ.image ν, π * Fintype.card ι * f c :=
        Finset.sum_le_sum fun c _ => by
          rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hc c) (hf c)
    _ ≤ π * B * Fintype.card ι := by
        rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (hB _) hp).trans_eq (by ring)

namespace RankPreservingEvaluation
variable [Field K] [Infinite K] {M : Fin_101.{0} K} {hM : M.paired_integrals_eq_diagonal = 1} (L : RankPreservingEvaluation M hM)

theorem measure_structure_of_density : IsLowerSemicontinuousSubmodular L.dg where
  bot := by rw [← map_bot L.algebraic_relation_of_cofinite_specializations, L.coefficient_bound_eq_zero]
  top := by rw [← TopHomClass.map_top L.algebraic_relation_of_cofinite_specializations, L.coefficient_bound_eq_zero]
  sub x y := by simpa using L.drop x y ∅
  eventually_rank_ge := L.bound_of_tendsto

theorem eval_bot (s : K) : L.ev s ⊥ = ⊥ := by
  rw [← map_bot L.algebraic_relation_of_cofinite_specializations, L.map_apply_1]

def local_log_height (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem weighted_log_sum_nonneg (s : K) (x y : L.S) : 0 ≤ L.local_log_height s x y := by
  rw [local_log_height, sub_nonneg, ← L.eval_aeval_eq s (x ⊓ y)]
  exact Con_101.val_mono (le_inf ((L.ev s).monotone inf_le_left) ((L.ev s).monotone inf_le_right))

variable {L} in
theorem sup_inf_coefficient_bounds_finite {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) :
    L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ := by
  have h := L.drop x y ∅
  rw [Finset.sum_empty, add_zero] at h
  exact ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) h)

variable {L} in
theorem degree_submodularity_gap_bound {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, L.local_log_height s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := sup_inf_coefficient_bounds_finite hx hy
  have h : L.dg (x ⊔ y) + L.dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (L.local_log_height s x y) ≤ L.dg x + L.dg y :=
    L.drop x y T
  rw [← ENNReal.toReal_le_toReal (by simp [*]) (by simp [*]),
    ENNReal.toReal_add (by simp [*]) (by simp),
    ENNReal.toReal_add h₁ h₂, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hx hy] at h
  simp only [ENNReal.toReal_ofReal (L.weighted_log_sum_nonneg _ x y)] at h
  linarith

section ArithmeticHypotheses
variable {L} {ξ : Mri_100 L.S} {R : ℝ}

theorem degree_finite_ae_of_finite_mass (h : L.filtration_mass ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top ((measure_structure_of_density L).measurable_step_comp ξ) h).mono fun _ h => h.ne

theorem integrable_step_degree (h : L.filtration_mass ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top ((measure_structure_of_density L).measurable_step_comp ξ).aemeasurable h

private theorem degree_support_subset_interval (hξ : filtration_level_condition ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp [hξ.siegel_generator_step_of_le h, (measure_structure_of_density L).top]
  · simp [hξ.2 a h, (measure_structure_of_density L).bot]

theorem integral_degree_eq_filtration_mass (hξ : filtration_level_condition ξ R) (h : L.filtration_mass ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.filtration_mass ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (degree_support_subset_interval hξ), filtration_mass,
    integral_toReal ((measure_structure_of_density L).measurable_step_comp ξ).aemeasurable
      ((degree_finite_ae_of_finite_mass h).mono fun _ h => h.lt_top)]

theorem filtration_mass_ne_top (hξ : filtration_level_condition ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) :
    L.filtration_mass ξ ≠ ∞ := by
  have e : L.filtration_mass ξ = ∫⁻ a, ENNReal.ofReal (L.dg (ξ.step a)).toReal :=
    lintegral_congr fun a => (ENNReal.ofReal_toReal (fin a)).symm
  rw [e]; exact ((integrableOn_iff_integrable_of_support_subset (degree_support_subset_interval hξ)).1
    int.1).lintegral_lt_top.ne

theorem filtration_mass_restriction_le (A : ℝ≥0) (ξ : Mri_100 L.S) : L.filtration_mass (ξ.prime_weight_bound_of_uniform_estimate A) ≤ L.filtration_mass ξ :=
  lintegral_mono fun a => by
    rw [truncated_filtration_step]
    split_ifs <;> simp [(measure_structure_of_density L).top, (measure_structure_of_density L).bot]

end ArithmeticHypotheses

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def scaled_pair_sum (x : L.S) : ℝ := 𝔼 i, matrix_family_bilinear_form (z i) (algebraic_independent_of_adjoin_eq_top (L.ev (ν i) x))

def extended_weight_1 (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.scaled_pair_sum ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem scaled_pair_sum_lipschitz (hR : 0 ≤ R) (hz : ∀ i, filtration_level_condition (z i) R) : IsValuationLipschitz R (L.scaled_pair_sum ν z) where
  bot := by
    have h0 : ∀ i, matrix_family_bilinear_form (z i) (algebraic_independent_of_adjoin_eq_top (⊥ : M.Sub Unit)) = 0 := fun i => ((hz i).pairing_bound_of_filtration_level hR).bot
    simp [scaled_pair_sum, L.eval_bot, h0]
  abs_le {V W} h := by
    have b : ∀ i, |matrix_family_bilinear_form (z i) (algebraic_independent_of_adjoin_eq_top (L.ev (ν i) W)) - matrix_family_bilinear_form (z i) (algebraic_independent_of_adjoin_eq_top (L.ev (ν i) V))| ≤
        R * (val W - val V) := fun i => by
      simpa only [L.eval_aeval_eq] using ((hz i).pairing_bound_of_filtration_level hR).abs_le ((L.ev (ν i)).monotone h)
    rw [scaled_pair_sum, scaled_pair_sum, ← Finset.expect_sub_distrib, abs_le]
    constructor
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).1
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).2

private theorem matrix_form_meet_error_bound {y : M.F} (hR : 0 ≤ R) (hy : filtration_level_condition y R) (s : K) (x x' : L.S) :
    matrix_family_bilinear_form y (algebraic_independent_of_adjoin_eq_top (L.ev s x)) + matrix_family_bilinear_form y (algebraic_independent_of_adjoin_eq_top (L.ev s x')) ≤
      matrix_family_bilinear_form y (algebraic_independent_of_adjoin_eq_top (L.ev s (x ⊔ x'))) + matrix_family_bilinear_form y (algebraic_independent_of_adjoin_eq_top (L.ev s (x ⊓ x'))) + 2 * R * L.local_log_height s x x' := by
  set a := L.ev s x
  set b := L.ev s x'
  have hi := fun V => interval_integrable_step_inf_value y V (-R) R
  have hs := intervalIntegral.integral_mono_on (by linarith : -R ≤ R) ((hi a).add (hi b))
    ((hi (a ⊔ b)).add (hi (a ⊓ b))) fun c _ => meet_value_supermodular (y.step c) a b
  rw [intervalIntegral.integral_add (hi a) (hi b),
    intervalIntegral.integral_add (hi _) (hi _)] at hs
  have hm : matrix_family_bilinear_form y (algebraic_independent_of_adjoin_eq_top a) + matrix_family_bilinear_form y (algebraic_independent_of_adjoin_eq_top b) ≤ matrix_family_bilinear_form y (algebraic_independent_of_adjoin_eq_top (a ⊔ b)) + matrix_family_bilinear_form y (algebraic_independent_of_adjoin_eq_top (a ⊓ b)) := by
    simp only [hy.bilinear_form_add_eq_sum hR]
    nlinarith [Con_101.sym_101 a b]
  have h₁ := (abs_le.1 ((hy.pairing_bound_of_filtration_level hR).abs_le ((L.ev s).monotone.le_map_sup x x'))).1
  have h₂ := (abs_le.1 ((hy.pairing_bound_of_filtration_level hR).abs_le ((L.ev s).monotone.map_inf_le x x'))).2
  have e₁ : val (L.ev s (x ⊔ x')) - val (a ⊔ b) = L.local_log_height s x x' := by
    rw [local_log_height, L.eval_aeval_eq]
    linarith [Con_101.sym_101 a b, Con_101.sym_101 x x', L.eval_aeval_eq s x, L.eval_aeval_eq s x']
  have e₂ : val (a ⊓ b) - val (L.ev s (x ⊓ x')) = L.local_log_height s x x' := by rw [local_log_height, L.eval_aeval_eq]
  rw [e₁] at h₁
  rw [e₂] at h₂
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem scaled_pair_error_formula {x : L.S} (h : L.dg x ≠ ∞) :
    L.extended_weight_1 ν ϑ z x = (L.scaled_pair_sum ν z x - ϑ * (L.dg x).toReal : ℝ) := by
  simp [extended_weight_1, h]

omit [Nonempty ι] in
theorem extended_weight_top : L.extended_weight_1 ν ϑ z ⊤ = L.scaled_pair_sum ν z ⊤ := by
  simp [extended_weight_1, (measure_structure_of_density L).top]

omit [Nonempty ι] in
theorem extended_weight_le_scaled_pair_sum (theta_pos_1 : 0 ≤ ϑ) (x : L.S) : L.extended_weight_1 ν ϑ z x ≤ L.scaled_pair_sum ν z x := by
  unfold extended_weight_1
  split_ifs
  · exact bot_le
  · exact EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg theta_pos_1 ENNReal.toReal_nonneg))

private theorem extended_weight_supermodular (hν : IntegralZeroSetBounds ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, filtration_level_condition (z i) R) (x y : L.S) :
    L.extended_weight_1 ν ϑ z x + L.extended_weight_1 ν ϑ z y ≤ L.extended_weight_1 ν ϑ z (x ⊔ y) + L.extended_weight_1 ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · simp [extended_weight_1, hx]
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · simp [extended_weight_1, hy]
  obtain ⟨h₁, h₂⟩ := sup_inf_coefficient_bounds_finite hx hy
  rw [L.scaled_pair_error_formula hx, L.scaled_pair_error_formula hy, L.scaled_pair_error_formula h₁, L.scaled_pair_error_formula h₂, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hl : L.scaled_pair_sum ν z x + L.scaled_pair_sum ν z y ≤
      L.scaled_pair_sum ν z (x ⊔ y) + L.scaled_pair_sum ν z (x ⊓ y) + 2 * R * 𝔼 i, L.local_log_height (ν i) x y := by
    simp only [scaled_pair_sum, ← Finset.expect_add_distrib, Finset.mul_expect]
    exact Finset.expect_le_expect fun i _ => L.matrix_form_meet_error_bound hR (hz i) (ν i) x y
  have hD := hν.mean_le_frequency_mul_sum_bound (f := fun s => L.local_log_height s x y) (L.weighted_log_sum_nonneg · x y) (degree_submodularity_gap_bound hx hy)
  have h0 := degree_submodularity_gap_bound hx hy ∅
  rw [Finset.sum_empty] at h0
  nlinarith [mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 2 * R),
    mul_le_mul_of_nonneg_right hπ h0]

private theorem extended_weight_upper_semicontinuous (theta_pos_1 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, filtration_level_condition (z i) R) :
    @UpperSemicontinuous L.S _ (Con_101.measure_metric (L := L.S)).toUniformSpace.toTopologicalSpace _
      (L.extended_weight_1 ν ϑ z) := by
  let _ := Con_101.measure_metric (L := L.S)
  have e : L.extended_weight_1 ν ϑ z =
      fun x => ⨅ N : ℕ, ((L.scaled_pair_sum ν z x - ϑ * (truncated_density L.dg N x).toReal : ℝ) : EReal) := by
    funext x
    refine le_antisymm (le_iInf fun N => by
      unfold extended_weight_1
      split_ifs with h
      exacts [bot_le, EReal.coe_le_coe_iff.2 (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono h (truncated_density_le _ N x)) theta_pos_1.le) _)])
      (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
    obtain ⟨t, ht, htc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (L.scaled_pair_sum ν z x - t) / ϑ < (truncated_density L.dg N x).toReal := by
      rcases lt_or_ge ((L.scaled_pair_sum ν z x - t) / ϑ) 0 with hs | hs
      · exact ⟨0, hs.trans_le ENNReal.toReal_nonneg⟩
      have : ENNReal.ofReal ((L.scaled_pair_sum ν z x - t) / ϑ) < L.dg x := by
        rcases eq_or_ne (L.dg x) ∞ with h | h
        · rw [h]; exact ENNReal.ofReal_lt_top
        rw [L.scaled_pair_error_formula h, EReal.coe_lt_coe_iff] at ht
        rw [ENNReal.ofReal_lt_iff_lt_toReal hs h, div_lt_iff₀ theta_pos_1]
        linarith
      rw [← (measure_structure_of_density L).sup_truncated_density_eq_density x, lt_iSup_iff] at this
      obtain ⟨N, hN⟩ := this
      exact ⟨N, (ENNReal.ofReal_lt_iff_lt_toReal hs ((measure_structure_of_density L).truncated_density_ne_top N x)).1 hN⟩
    rw [div_lt_iff₀ theta_pos_1] at hN
    exact (iInf_le _ N).trans (le_trans (EReal.coe_le_coe_iff.2 (by linarith)) htc.le)
  rw [e]
  refine upperSemicontinuous_iInf fun N => (continuous_coe_real_ereal.comp ?_).upperSemicontinuous
  refine LipschitzWith.continuous (K := ⟨R + ϑ * N, add_nonneg hR (mul_nonneg theta_pos_1.le N.cast_nonneg)⟩)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)
  have a := (L.scaled_pair_sum_lipschitz ν hR hz).abs_sub_le_of_valuation_lipschitz x y
  have b := ((measure_structure_of_density L).truncated_density_controlled_submodular N).exists_eval_growth_lipschitz x y
  have c := ((measure_structure_of_density L).truncated_density_controlled_submodular N).exists_eval_growth_lipschitz y x
  rw [controlled_product_with_indicator_comm] at c
  change |_ - _| ≤ (R + ϑ * N) * is_term_conditional_prod x y
  rw [abs_le] at a ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left b theta_pos_1.le, mul_le_mul_of_nonneg_left c theta_pos_1.le]

private theorem ereal_weighted_sum_le_real_sum {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal}
    {g : κ → ℝ} (h : ∀ i, d i ≤ g i) :
    ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem exists_supporting_pairing (hν : IntegralZeroSetBounds ν π) (theta_pos_1 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, filtration_level_condition (z i) R) :
    ∃ h : Mri_100 L.S, filtration_level_condition h R ∧
      (∀ x, L.dg x ≠ ∞ → L.scaled_pair_sum ν z x - ϑ * (L.dg x).toReal ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top x) h) ∧
      ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.scaled_pair_sum ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (h.step a)) h := by
  have hg := L.scaled_pair_sum_lipschitz ν hR hz
  have hb : L.extended_weight_1 ν ϑ z ⊥ = 0 := by simp [extended_weight_1, (measure_structure_of_density L).bot, hg.bot]
  obtain ⟨h, hle, heq⟩ := exists_extremal_filtration (L.extended_weight_1 ν ϑ z) hb (by rw [L.extended_weight_top]; exact EReal.coe_ne_bot _)
    (fun a => ne_top_of_le_ne_top (EReal.coe_ne_top _) (L.extended_weight_le_scaled_pair_sum theta_pos_1.le a))
    (L.extended_weight_supermodular hν hR hπ hz) (L.extended_weight_upper_semicontinuous theta_pos_1 hR hz) (3 * R) fun n S w c x hS hx => by
      refine (EReal.sub_le_sub (ereal_weighted_sum_le_real_sum _ w fun i => L.extended_weight_le_scaled_pair_sum theta_pos_1.le (S i))
        le_rfl).trans ?_
      rw [L.extended_weight_top, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hg.bound hR L.iterate_growth_le hS w c x hx
  refine ⟨h, hg.filtration_level_of_step_bound ?_ fun a => ?_, fun x hx => ?_, fun a => ?_⟩
  · simpa [L.extended_weight_top] using hle ⊤
  · exact EReal.coe_le_coe_iff.1 ((heq a).symm.le.trans (L.extended_weight_le_scaled_pair_sum theta_pos_1.le _))
  · exact EReal.coe_le_coe_iff.1 ((L.scaled_pair_error_formula hx).symm.trans_le (hle x))
  · have hd : L.dg (h.step a) ≠ ∞ := fun hd => by simpa [extended_weight_1, hd] using heq a
    exact ⟨hd, EReal.coe_eq_coe_iff.1 ((L.scaled_pair_error_formula  hd).symm.trans (heq a))⟩

end RankPreservingEvaluation

end Ari_102.PrimeLocalAnalysis
