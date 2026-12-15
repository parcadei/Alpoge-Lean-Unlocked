module

public import P.AdjointRelationOfTraceSqEq_M13756
import P.ExistsBoundedEliminantOfInvariantFamil_M98009

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)
def specialize_at_vanishing_parameter (η l : ℝ) : ℝ := l * (1 + η / 2)
def det_scaled_evaluations_eq_smul (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))
def exists_group_factorization (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (specialize_at_vanishing_parameter η l)
def exists_aeval_compatible_specialization (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def RationalSymplecticTransport (η l : ℝ) : ℝ≥0 := (specialize_at_vanishing_parameter η l).toNNReal
def exists_bounded_degree_map (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (specialize_at_vanishing_parameter η l - μ) (2 * μ - 2 * lo η l)).toNNReal
def window_indicator (η l : ℝ) : ℝ → ℝ≥0 := (exists_group_factorization η l).indicator 1
structure HomogeneousEliminationData (p : ℕ) (η l : ℝ) : Prop where
  meromorphic_data : 7 ≤ p
  eta_pos : 0 < η
  eta_lt_quarter : η < 1 / 4
  exists_square_decomposition_of_quartic : 2 ≤ l
  lp : 2 * l ≤ p

variable {p : ℕ} [Fact p.Prime]
private theorem HomogeneousEliminationData.lower_scale_ge {η l : ℝ} (h : HomogeneousEliminationData p η l) : 15 / 16 * l ≤ lo η l := by
  rw [lo]; nlinarith [h.eta_lt_quarter, h.exists_square_decomposition_of_quartic]
private theorem HomogeneousEliminationData.lo_lt_specialization {η l : ℝ} (h : HomogeneousEliminationData p η l) : lo η l < specialize_at_vanishing_parameter η l := by
  rw [lo, specialize_at_vanishing_parameter]; nlinarith [h.eta_pos, h.exists_square_decomposition_of_quartic]
private theorem HomogeneousEliminationData.exp_factor_le_scale_sq {η l : ℝ} (h : HomogeneousEliminationData p η l) : specialize_at_vanishing_parameter η l ≤ 9 / 8 * l := by
  rw [specialize_at_vanishing_parameter]; nlinarith [h.eta_lt_quarter, h.exists_square_decomposition_of_quartic]
theorem HomogeneousEliminationData.factorization_set_subset_fundamental_interval {η l : ℝ} (h : HomogeneousEliminationData p η l) : exists_group_factorization η l ⊆ Set.Ico 1 (p : ℝ) := fun _ hμ =>
  ⟨by linarith [hμ.1, h.lower_scale_ge, h.exists_square_decomposition_of_quartic], by linarith [hμ.2, h.exp_factor_le_scale_sq, h.exists_square_decomposition_of_quartic, h.lp]⟩
theorem window_indicator_measurable_bounded_1 (η l : ℝ) : measurable_bounded_on_fundamental_interval p (window_indicator η l) := (measurable_bounded_on_fundamental_interval.const 1).ind_100 measurableSet_Ioo
theorem measurable_bounded_interval_profile (η l : ℝ) : measurable_bounded_on_fundamental_interval p (exists_bounded_degree_map η l) := by
  refine ⟨by unfold exists_bounded_degree_map; fun_prop, (specialize_at_vanishing_parameter η l).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_mono ((min_le_left _ _).trans (by linarith [hμ.1]))
private theorem HomogeneousEliminationData.integral_eq_inverse_weighted_integral {η l : ℝ} (h : HomogeneousEliminationData p η l) (f : ℝ → ℝ) :
    ∫ μ in exists_group_factorization η l, f μ ∂rea_101 p = ∫ μ in lo η l..specialize_at_vanishing_parameter η l, μ⁻¹ * f μ := by
  have mea_102 : MeasurableSet (exists_group_factorization η l) := measurableSet_Ioo
  rw [rea_101, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _ mea_102,
    Measure.restrict_restrict mea_102, Set.inter_eq_left.2 h.factorization_set_subset_fundamental_interval, intervalIntegral.integral_of_le h.lo_lt_specialization.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun mea_102 fun μ hμ => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (zero_le_one.trans (h.factorization_set_subset_fundamental_interval hμ).1)), smul_eq_mul]
private theorem HomogeneousEliminationData.integral_pow_eq_endpoint_difference {η l : ℝ} (h : HomogeneousEliminationData p η l) (n : ℕ) :
    ∫ μ, μ ^ (n + 1) * (window_indicator η l μ : ℝ) ∂rea_101 p = (specialize_at_vanishing_parameter η l ^ (n + 1) - lo η l ^ (n + 1)) / (n + 1) := by
  have ind : (fun μ => μ ^ (n + 1) * (window_indicator η l μ : ℝ)) = (exists_group_factorization η l).indicator fun μ => μ ^ (n + 1) := by
    funext μ
    by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]
  rw [ind, integral_indicator (s := exists_group_factorization η l) measurableSet_Ioo, h.integral_eq_inverse_weighted_integral, ← integral_pow]
  refine intervalIntegral.integral_congr fun μ hμ => ?_
  rw [Set.uIcc_of_le h.lo_lt_specialization.le] at hμ
  have : μ ≠ 0 := by linarith [hμ.1, h.lower_scale_ge, h.exists_square_decomposition_of_quartic]
  rw [pow_succ', inv_mul_cancel_left₀ this]
theorem HomogeneousEliminationData.window_indicator_moments {η l : ℝ} (h : HomogeneousEliminationData p η l) : ∫ μ, (window_indicator η l μ : ℝ) ∂rea_101 p = det_scaled_evaluations_eq_smul η ∧
    ∫ μ, μ * (window_indicator η l μ : ℝ) ∂rea_101 p = specialize_at_vanishing_parameter η l - lo η l ∧
    ∫ μ, μ ^ 2 * (window_indicator η l μ : ℝ) ∂rea_101 p = (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) / 2 := by
  refine ⟨?_, by simpa using h.integral_pow_eq_endpoint_difference 0, by simpa [one_add_one_eq_two] using h.integral_pow_eq_endpoint_difference 1⟩
  have ind : (fun μ => (window_indicator η l μ : ℝ)) = (exists_group_factorization η l).indicator fun _ => 1 := by
    funext μ
    by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]
  have pos : 0 < lo η l := by linarith [h.lower_scale_ge, h.exists_square_decomposition_of_quartic]
  rw [ind, integral_indicator (s := exists_group_factorization η l) measurableSet_Ioo, h.integral_eq_inverse_weighted_integral]
  simp only [mul_one]
  rw [integral_inv_of_pos pos (pos.trans h.lo_lt_specialization), specialize_at_vanishing_parameter, lo, mul_div_mul_left _ _ (by linarith [h.exists_square_decomposition_of_quartic]), det_scaled_evaluations_eq_smul]
theorem HomogeneousEliminationData.degree_bound_le_smul_window {η l : ℝ} (h : HomogeneousEliminationData p η l) (μ : ℝ) :
    (exists_bounded_degree_map η l μ : ℝ) ≤ η * l / 2 ∧ (0 < exists_bounded_degree_map η l μ ↔ μ ∈ exists_group_factorization η l) := by
  constructor
  · have h₁ := min_le_left (specialize_at_vanishing_parameter η l - μ) (2 * μ - 2 * lo η l)
    have h₂ := min_le_right (specialize_at_vanishing_parameter η l - μ) (2 * μ - 2 * lo η l)
    rw [exists_bounded_degree_map, Real.coe_toNNReal']
    refine max_le ?_ (by nlinarith [h.eta_pos, h.exists_square_decomposition_of_quartic])
    simp only [specialize_at_vanishing_parameter, lo] at h₁ h₂ ⊢
    linarith
  · rw [exists_bounded_degree_map, Real.toNNReal_pos, lt_min_iff]
    exact ⟨fun e => ⟨by linarith [e.2], by linarith [e.1]⟩, fun e => ⟨by linarith [e.2], by linarith [e.1]⟩⟩
theorem HomogeneousEliminationData.abs_entry_list_prod_le {η l : ℝ} (h : HomogeneousEliminationData p η l) : η / 2 ≤ det_scaled_evaluations_eq_smul η ∧ det_scaled_evaluations_eq_smul η ≤ η ∧ Real.exp (det_scaled_evaluations_eq_smul η) ≤ 1 + η := by
  have h₀ := h.eta_pos
  have h₁ : 0 < 1 - η / 4 := by linarith [h.eta_lt_quarter]
  have pos : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have le : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ h₁]; nlinarith [h.eta_lt_quarter]
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos), (Real.log_le_sub_one_of_pos pos).trans (by linarith),
    by rwa [det_scaled_evaluations_eq_smul, Real.exp_log pos]⟩
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [h.eta_lt_quarter]
private theorem positive_part_sq_le_exp {l x : ℝ} (hl : 0 < l) : (max (l - x) 0) ^ 2 ≤ l ^ 2 * Real.exp (-2 * x / l) := by
  have h₁ : l - x ≤ l * Real.exp (-x / l) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x / l)) hl.le
    rwa [mul_add, mul_div_cancel₀ _ hl.ne', mul_one, neg_add_eq_sub] at this
  rw [show -2 * x / l = (2 : ℕ) * (-x / l) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le h₁ (by positivity)) 2
theorem HomogeneousEliminationData.integral_sq_positive_part_le {η l : ℝ} (h : HomogeneousEliminationData p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in exists_group_factorization η l, (max (l - ρ * exists_bounded_degree_map η l μ) 0) ^ 2 ∂rea_101 p ≤ l ^ 2 / ρ := by
  have hl : 0 < l := by linarith [h.exists_square_decomposition_of_quartic]
  have hlo : 0 < lo η l := by linarith [h.lower_scale_ge]
  have h_loc_17569 : 0 < ρ := zero_lt_one.trans_le hρ
  let E₁ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (specialize_at_vanishing_parameter η l - μ)) / l)
  let E₂ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (2 * μ - 2 * lo η l)) / l)
  have deriv : ∀ μ, HasDerivAt (fun μ => l / (2 * ρ) * E₁ μ - l / (4 * ρ) * E₂ μ) (E₁ μ + E₂ μ) μ := fun μ => by
    have d₁ := (((((hasDerivAt_id μ).const_sub (specialize_at_vanishing_parameter η l)).const_mul ρ).const_mul (-2)).div_const l).exp
    have d₂ := ((((((hasDerivAt_id μ).const_mul 2).sub_const (2 * lo η l)).const_mul ρ).const_mul (-2)).div_const
      l).exp
    refine ((d₁.const_mul (l / (2 * ρ))).sub (d₂.const_mul (l / (4 * ρ)))).congr_deriv ?_
    simp only [E₁, E₂, id]
    field_simp
    ring
  have cont : Continuous fun μ => E₁ μ + E₂ μ := by fun_prop
  have bound : ∀ μ ∈ Set.Icc (lo η l) (specialize_at_vanishing_parameter η l),
      μ⁻¹ * (max (l - ρ * exists_bounded_degree_map η l μ) 0) ^ 2 ≤ (lo η l)⁻¹ * l ^ 2 * (E₁ μ + E₂ μ) := fun μ hμ => by
    rw [mul_assoc]
    refine mul_le_mul (inv_anti₀ hlo hμ.1) ((positive_part_sq_le_exp hl).trans ?_) (sq_nonneg _) (by positivity)
    rw [exists_bounded_degree_map, Real.coe_toNNReal _ (le_min (by linarith [hμ.2]) (by linarith [hμ.1]))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    rcases min_choice (specialize_at_vanishing_parameter η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
    exacts [le_add_of_nonneg_right (Real.exp_pos _).le, le_add_of_nonneg_left (Real.exp_pos _).le]
  have int : IntervalIntegrable (fun μ => μ⁻¹ * (max (l - ρ * exists_bounded_degree_map η l μ) 0) ^ 2) volume (lo η l) (specialize_at_vanishing_parameter η l) := by
    refine (ContinuousOn.mul (continuousOn_inv₀.mono fun μ hμ => ?_) (by unfold exists_bounded_degree_map; fun_prop)).intervalIntegrable
    rw [Set.uIcc_of_le h.lo_lt_specialization.le] at hμ
    exact (hlo.trans_le hμ.1).ne'
  rw [h.integral_eq_inverse_weighted_integral]
  refine (intervalIntegral.integral_mono_on h.lo_lt_specialization.le int
    ((cont.const_mul _).intervalIntegrable _ _) bound).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun μ _ => deriv μ)
    (cont.intervalIntegrable _ _)]
  have e₁ : E₁ (specialize_at_vanishing_parameter η l) = 1 := by simp [E₁]
  have e₂ : E₂ (lo η l) = 1 := by simp [E₂]
  have p₁ : 0 ≤ l / (2 * ρ) * E₁ (lo η l) := by positivity
  have p₂ : 0 ≤ l / (4 * ρ) * E₂ (specialize_at_vanishing_parameter η l) := by positivity
  calc _ ≤ (lo η l)⁻¹ * l ^ 2 * (l / (2 * ρ) + l / (4 * ρ)) := by
        rw [e₁, e₂]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = l ^ 2 / ρ * (3 / 4 * l / lo η l) := by field_simp; ring
    _ ≤ l ^ 2 / ρ := mul_le_of_le_one_right (by positivity) ((div_le_one hlo).2 (by linarith [h.lower_scale_ge]))

namespace NormalizedActionData
variable {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {d d' : finite_coordinate_space p} (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
include hd hγ
theorem bounded_parameter_restriction (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F) (hy : ∀ v ∈ N, B.independence_condition (y v)) (s) :
    real_place_factor p N (fun v => B.F γ (projective_linear_combination_1 p d d' v) ⊞₂ y v) s = real_place_factor p N (fun v => B.F γ (projective_linear_combination_1 p d d' v)) s ⊞₂ real_place_factor p N y s ∧
    matrix_family_bilinear_form (real_place_factor p N (fun v => B.F γ (projective_linear_combination_1 p d d' v)) s) (real_place_factor p N y s) = 0 := by
  obtain ⟨B', -, local_derivation_defect_le, e⟩ := ContinuousMeasureTheory_1.exists_common_pairing_cone B hd
  have hy' := fun v wed_100 => local_derivation_defect_le _ (hy v wed_100)
  simp only [e γ hγ]
  rw [ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N s hγ, matrix_family_pairing_comm]
  exact ⟨ContinuousMeasureTheory_1.projective_bound_of_measurable B' N s hy' hγ, (ContinuousMeasureTheory_1.val_111 N s hγ).bilinear_field_eq_zero B' (B'.admissible_locus_structure.fib N y s hy')⟩
theorem real_place_factor_decomposition {γ' : ℝ → ℝ≥0} (hγ' : measurable_bounded_on_fundamental_interval p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) (N : Finset (OnePoint (ZMod p))) (s) :
    real_place_factor p N (fun v => B.F (γ + γ') (projective_linear_combination_1 p d d' v)) s =
      real_place_factor p N (fun v => B.F γ (projective_linear_combination_1 p d d' v)) s ⊞₂ real_place_factor p N (fun v => B.F γ' (projective_linear_combination_1 p d d' v)) s := by
  obtain ⟨B', -, -, e⟩ := ContinuousMeasureTheory_1.exists_common_pairing_cone B hd
  simp only [e γ hγ, e γ' hγ', e _ (hγ.add hγ')]
  rw [ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N s hγ, ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N s hγ', ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N s (hγ.add hγ'), ContinuousMeasureTheory_1.bounded_eliminant_add B' N s hγ hγ' h0]
theorem finite_modification_weight_formula (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t} (hst : s ≠ t) :
    real_place_factor p N (fun v => B.F γ (projective_linear_combination_1 p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (projective_linear_combination_1 p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (projective_linear_combination_1 p d d' t) := by
  obtain ⟨B', -, -, e⟩ := ContinuousMeasureTheory_1.exists_common_pairing_cone B hd
  have val_111 := ContinuousMeasureTheory_1.val_111 N s hγ
  have r := fun μ (hμ : μ ∈ Set.Ico (1 : ℝ) p) => ContinuousMeasureTheory_1.hom_torsion_relation N s hμ.1 (h μ hμ)
  have h₁ : measurable_bounded_on_fundamental_interval p fun μ => N.card * γ μ - μ.toNNReal := (hγ.smul N.card).fg_adjoin_and_is_transcendence_basis measurable_real_toNNReal
  have h₂ : measurable_bounded_on_fundamental_interval p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    measurable_bounded_on_fundamental_interval.analytic_at_matrix_of.ind_100 (hγ.1 (measurableSet_singleton 0).compl)
  simp only [e γ hγ]
  rw [e _ h₁, e _ h₂, ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N s hγ, ContinuousMeasureTheory_1.exists_bounded_eliminant_of_invariant_family, val_111.linear_fraction_sum_eq B' hst fun u hu _ μ hμ => (r μ hμ).2.1 u hu]
  congr 1
  · exact ContinuousMeasureTheory_1.functional_congr B' (val_111.base.add (val_111.field_tower_derivation_property_of_uniformity s)) h₁ (basis_add_smul_ne_zero s) fun μ hμ => (r μ hμ).2.2
  · exact ContinuousMeasureTheory_1.functional_congr B' (val_111.base.add (val_111.field_tower_derivation_property_of_uniformity t)) h₂ (basis_add_smul_ne_zero t) fun μ hμ => by
      rw [Pi.add_apply, (r μ hμ).1, (r μ hμ).2.1 t hst.symm, add_zero]
end NormalizedActionData
theorem exists_integrable_majorant (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : Fin_101.{0} (padic_matrix_set_transform p)) (B : NormalizedActionData p M) (d d' : finite_coordinate_space p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ s, isi_100 (real_place_factor p N (fun v => B.F γ (projective_linear_combination_1 p d d' v)) s) ^ 2 = ∫ μ, Q μ (γ μ) ∂B.m := by
  refine ⟨fun μ τ => ContinuousMeasureTheory_1.projective_weight_sum (ContinuousMeasureTheory_1.hom (ContinuousMeasureTheory_1.exists_valuation_adapted_coordinates N) (fun _ => τ) μ)
    fun t => ContinuousMeasureTheory_1.hom (ContinuousMeasureTheory_1.field_tower_derivation_property_of_uniformity N OnePoint.infty t) (fun _ => τ) μ, fun μ => ?_,
    fun γ hγ m _ hm => (ContinuousMeasureTheory_1.val_111 N _ hγ).integrable_projective_weight_sum hm, fun M B d d' hd γ hγ s => ?_⟩
  · simp [ContinuousMeasureTheory_1.projective_weight_sum, (ContinuousMeasureTheory_1.adapted_coordinates_spec N).eq_zero_of_eventually_val_zero, (ContinuousMeasureTheory_1.two_torsion_cardinality_spec N _ _).eq_zero_of_eventually_val_zero]
  · obtain ⟨B', hm, -, e⟩ := ContinuousMeasureTheory_1.exists_common_pairing_cone B hd
    simp only [e γ hγ]
    rw [ContinuousMeasureTheory_1.real_place_factor_congr N s OnePoint.infty, ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N _ hγ, ContinuousMeasureTheory_1.exists_bounded_eliminant_of_invariant_family, (ContinuousMeasureTheory_1.val_111 N _ hγ).field_norm_sq_eq_integral, hm]
    rfl
private theorem HomogeneousEliminationData.homogeneous_elimination_estimate {η l : ℝ} (h : HomogeneousEliminationData p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {x h_arg_9140 g₂ : ℝ≥0}
    (hx : x = ContinuousMeasureTheory_1.hom (ContinuousMeasureTheory_1.exists_valuation_adapted_coordinates (projective_residues p)) (fun _ => l.toNNReal) μ)
    (h₆ : h_arg_9140 = ContinuousMeasureTheory_1.hom (ContinuousMeasureTheory_1.field_tower_derivation_property_of_uniformity (projective_residues p) (6 : ZMod p) (6 : ZMod p)) (fun _ => l.toNNReal) μ)
    (h₂ : g₂ = ContinuousMeasureTheory_1.hom (ContinuousMeasureTheory_1.field_tower_derivation_property_of_uniformity (projective_residues p) (6 : ZMod p) (2 : ZMod p)) (fun _ => l.toNNReal) μ) :
    x + g₂ ≤ exists_aeval_compatible_specialization η l ∧ x + h_arg_9140 - exists_aeval_compatible_specialization η l = exists_bounded_degree_map η l μ ∧ (x + h_arg_9140 + (x + g₂) : ℝ) = 3 * l := by
  have hl : 0 < l := by linarith [h.exists_square_decomposition_of_quartic]
  have pos : 0 < μ := zero_lt_one.trans_le hμ.1
  set ω : ℝ≥0 := l.toNNReal / μ.toNNReal
  have hω : μ * ω = l := by rw [ContinuousMeasureTheory_1.nonnegative_division_coercion pos.le, Real.coe_toNNReal l hl.le]; field_simp
  have hθ : (exists_aeval_compatible_specialization η l : ℝ) = 3 * l - specialize_at_vanishing_parameter η l := by
    rw [exists_aeval_compatible_specialization, Real.coe_toNNReal _ (by nlinarith [h.eta_lt_quarter]), specialize_at_vanishing_parameter]; ring
  have h_loc_10794 : (exists_aeval_compatible_specialization η l : ℝ) = 2 * lo η l := by rw [hθ, specialize_at_vanishing_parameter, lo]; ring
  have ex : (x : ℝ) = (3 * l - μ * projective_set_weight (projective_residues p) ω) / 2 := by
    rw [hx, ContinuousMeasureTheory_1.coe_hom_of_nonneg pos.le, ContinuousMeasureTheory_1.adapted_coordinate_formula, ContinuousMeasureTheory_1.card_residue_set_eq_three h.meromorphic_data]
    change μ * (((3 : ℕ) * ω - projective_set_weight (projective_residues p) ω) / 2) = _
    push_cast
    linarith
  have eg : (h_arg_9140 + g₂ : ℝ) = μ * projective_set_weight (projective_residues p) ω := by
    rw [h₆, h₂, ContinuousMeasureTheory_1.coe_hom_of_nonneg pos.le, ContinuousMeasureTheory_1.coe_hom_of_nonneg pos.le, ← mul_add, ← NNReal.coe_add, (ContinuousMeasureTheory_1.projective_two_torsion_criterion h.meromorphic_data ω).1]
  have hlo := h.lower_scale_ge
  have hhi := h.exp_factor_le_scale_sq
  have nn : 0 ≤ μ * projective_set_weight (projective_residues p) ω := by positivity
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, exists_bounded_degree_map, Real.coe_toNNReal', NNReal.coe_sub_def, NNReal.coe_add,
    NNReal.coe_add]
  refine and_assoc.1 ⟨?_, by linarith⟩
  by_cases exists_group_factorization : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · have w := ContinuousMeasureTheory_1.weight_sequence_bounds h.meromorphic_data exists_group_factorization.1 exists_group_factorization.2 (6 : ZMod p)
    have e₂ : (g₂ : ℝ) = 0 := by
      simp [h₂, ContinuousMeasureTheory_1.hom, ω, (ContinuousMeasureTheory_1.torsion_indicator_vanishes_elsewhere _ _ _ fun _ => w.2).2 _ (ContinuousMeasureTheory_1.six_ne_two h.meromorphic_data).symm]
    have gp : μ * projective_set_weight (projective_residues p) ω = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [w.1, mul_min_of_nonneg _ _ pos.le, ← hω]
      congr 1 <;> ring
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total (3 * l - 2 * μ) (4 * μ - 3 * l) with c | c
    · rw [min_eq_left c] at gp
      rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right c] at gp
      rw [min_eq_right (by linarith)]
      linarith
  · have w := ContinuousMeasureTheory_1.projective_weight_le_three_fifths h.meromorphic_data (ω := ω) (by nlinarith [hμ.2, h.exists_square_decomposition_of_quartic, ω.coe_nonneg])
      (by nlinarith [hμ.1, h.lp, ω.coe_nonneg]) exists_group_factorization
    have gp : 5 * (μ * projective_set_weight (projective_residues p) ω) ≤ 3 * l := by nlinarith
    refine ⟨by linarith [h_arg_9140.coe_nonneg], ?_⟩
    rw [max_eq_right (by linarith [g₂.coe_nonneg]), max_eq_right]
    rcases not_and_or.1 exists_group_factorization with c | c
    · exact (min_le_left _ _).trans (by nlinarith [not_lt.1 c])
    · exact (min_le_right _ _).trans (by nlinarith [not_lt.1 c])
theorem bounded_degree_map_decomposition {η l : ℝ} (h : HomogeneousEliminationData p η l) : ∃ h_arg_3299 h_arg_7021 : ℝ → ℝ≥0, measurable_bounded_on_fundamental_interval p h_arg_3299 ∧ measurable_bounded_on_fundamental_interval p h_arg_7021 ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, h_arg_7021 μ ≤ exists_aeval_compatible_specialization η l ∧ h_arg_3299 μ - exists_aeval_compatible_specialization η l = exists_bounded_degree_map η l μ ∧ (h_arg_3299 μ + h_arg_7021 μ : ℝ) = 3 * l) ∧
    ∀ (M : Fin_101.{0} (padic_matrix_set_transform p)) (B : NormalizedActionData p M) (d d' : finite_coordinate_space p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        real_place_factor p (projective_residues p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (projective_linear_combination_1 p d d' v)) (6 : ZMod p) =
          B.F (S.indicator h_arg_3299) (projective_linear_combination_1 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h_arg_7021) (projective_linear_combination_1 p d d' (2 : ZMod p)) := by
  have hc : measurable_bounded_on_fundamental_interval p fun _ => l.toNNReal := .const _
  have val_111 := ContinuousMeasureTheory_1.val_111 (projective_residues p) (6 : ZMod p) hc
  have hp := val_111.base.add (val_111.field_tower_derivation_property_of_uniformity (6 : ZMod p))
  have hm := val_111.base.add (val_111.field_tower_derivation_property_of_uniformity (2 : ZMod p))
  refine ⟨_, _, hp, hm, fun μ hμ => h.homogeneous_elimination_estimate hμ rfl rfl rfl, fun M B d d' hd S hS => ?_⟩
  obtain ⟨B', -, -, e⟩ := ContinuousMeasureTheory_1.exists_common_pairing_cone B hd
  simp only [e _ (hc.ind_100 hS)]
  rw [e _ (hp.ind_100 hS), e _ (hm.ind_100 hS), ContinuousMeasureTheory_1.real_place_factor_eq_1 B' _ _ (hc.ind_100 hS), ContinuousMeasureTheory_1.exists_bounded_eliminant_of_invariant_family,
    (ContinuousMeasureTheory_1.val_111 _ _ (hc.ind_100 hS)).linear_fraction_sum_eq B' (ContinuousMeasureTheory_1.six_ne_two h.meromorphic_data)
      fun u h₆ h₂ μ _ => by simp [ContinuousMeasureTheory_1.hom, (ContinuousMeasureTheory_1.projective_two_torsion_criterion h.meromorphic_data _).2 u h₆ h₂]]
  simp only [(ContinuousMeasureTheory_1.adapted_coordinates_spec _).hom_indicator, (ContinuousMeasureTheory_1.two_torsion_cardinality_spec _ _ _).hom_indicator, ← Set.indicator_add']

end Ari_102.PrimeLocalAnalysis
