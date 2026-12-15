module

public import P.AdjointRelationOfTraceSqEq_M13756

import P.ExistsBoundedEliminantOfInvariantFamil_M98009

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (NormalizedActionData measurable_bounded_on_fundamental_interval padic_matrix_set_transform projective_residues finite_coordinate_space projective_set_weight)
export _root_.Ari_102.PrimeLocalAnalysis (weighted_point_scale_invariant projective_weight_estimate e real_place_factor projective_linear_combination_1 rea_101)
export _root_.Ari_102.PrimeLocalAnalysis (exists_scaled_comparison_maps)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
export _root_.Ari_102.PrimeLocalAnalysis.NormalizedActionData (B a admissible_locus_structure m)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.measurable_bounded_on_fundamental_interval
export _root_.Ari_102.PrimeLocalAnalysis.measurable_bounded_on_fundamental_interval (const analytic_at_matrix_of)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.measurable_bounded_on_fundamental_interval
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1
export _root_.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1 (functional_congr AuxiliarySizeBounds ZeroPreservingLipschitz exists_valuation_adapted_coordinates card_residue_set_eq_three exists_bounded_eliminant_of_invariant_family)
export _root_.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1 (bounded_eliminant_add adapted_coordinate_formula coe_hom_of_nonneg projective_weight_sum exists_common_pairing_cone val_111)
export _root_.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1 (projective_bound_of_measurable field_tower_derivation_property_of_uniformity torsion_indicator_vanishes_elsewhere projective_two_torsion_criterion real_place_factor_eq_1 hom)
export _root_.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1 (linear_independent_projective_vectors polynomial_expression_bound_map_of_monomials adapted_coordinates_spec two_torsion_cardinality_spec projective_weight_le_three_fifths six_ne_two)
export _root_.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1 (weight_sequence_bounds)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.AuxiliarySizeBounds
export _root_.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.AuxiliarySizeBounds (linear_fraction_sum_eq integrable_projective_weight_sum bilinear_field_eq_zero field_norm_sq_eq_integral)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.AuxiliarySizeBounds
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.ZeroPreservingLipschitz
export _root_.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.ZeroPreservingLipschitz (hom_indicator eq_zero_of_eventually_val_zero measurable_bounded_hom)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.ZeroPreservingLipschitz
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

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
  measure_condition_eq : 1 ≤ lo η l
  hip : specialize_at_vanishing_parameter η l ≤ p

theorem HomogeneousEliminationData.exists_quartic_decomposition {p : ℕ} {η l : ℝ} (h : HomogeneousEliminationData p η l) : 1 ≤ l := by
  have h1 := h.measure_condition_eq
  have := h.eta_pos
  have := h.eta_lt_quarter
  unfold lo at h1
  by_contra hl
  push_neg at hl
  nlinarith [mul_pos (show (0 : ℝ) < 1 - η / 4 by linarith) (show (0 : ℝ) < 1 - l by linarith)]

theorem HomogeneousEliminationData.homogeneous_elimination_data {p : ℕ} {η l : ℝ} (meromorphic_data : 7 ≤ p) (eta_pos : 0 < η) (eta_lt_quarter : η < 1 / 4) (exists_square_decomposition_of_quartic : 2 ≤ l)
    (lp : 2 * l ≤ p) : HomogeneousEliminationData p η l where
  meromorphic_data := meromorphic_data
  eta_pos := eta_pos
  eta_lt_quarter := eta_lt_quarter
  measure_condition_eq := by unfold lo; nlinarith
  hip := by unfold specialize_at_vanishing_parameter; nlinarith

variable {p : ℕ} [Fact p.Prime]

theorem HomogeneousEliminationData.factorization_set_subset_fundamental_interval {η l : ℝ} (h : HomogeneousEliminationData p η l) : exists_group_factorization η l ⊆ Set.Ico 1 (p : ℝ) := by
  intro μ hμ
  exact ⟨h.measure_condition_eq.trans hμ.1.le, hμ.2.trans_le h.hip⟩

private theorem HomogeneousEliminationData.lo_pos_and_le {η l : ℝ} (h : HomogeneousEliminationData p η l) : 0 < lo η l ∧ lo η l ≤ specialize_at_vanishing_parameter η l := by
  have := h.eta_pos; have := h.eta_lt_quarter; have := h.exists_quartic_decomposition; simp only [lo, specialize_at_vanishing_parameter]; constructor <;> nlinarith

theorem window_indicator_measurable_bounded_1 (η l : ℝ) : measurable_bounded_on_fundamental_interval p (window_indicator η l) := by
  refine ⟨measurable_const.indicator measurableSet_Ioo, ⟨1, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]

theorem measurable_bounded_interval_profile (η l : ℝ) : measurable_bounded_on_fundamental_interval p (exists_bounded_degree_map η l) := by
  have hc : Continuous (exists_bounded_degree_map η l) := by unfold exists_bounded_degree_map; fun_prop
  refine ⟨hc.measurable, ?_⟩
  exact (isCompact_Icc.bddAbove_image hc.continuousOn).mono
    (Set.image_mono Set.Ico_subset_Icc_self)

private theorem coe_window_indicator {η l : ℝ} (μ : ℝ) :
    ((window_indicator η l μ : NNReal) : ℝ) = (exists_group_factorization η l).indicator (fun _ => (1 : ℝ)) μ := by
  by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]

private theorem integral_indicator_eq_interval_integral {η l : ℝ} (h : HomogeneousEliminationData p η l) (f : ℝ → ℝ) :
    ∫ μ, (exists_group_factorization η l).indicator f μ ∂rea_101 p = ∫ μ in lo η l..specialize_at_vanishing_parameter η l, μ⁻¹ * f μ := by
  obtain ⟨hlo, hle⟩ := h.lo_pos_and_le
  rw [exists_group_factorization, integral_indicator measurableSet_Ioo, rea_101,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr
      (show Set.Ioo (lo η l) (specialize_at_vanishing_parameter η l) ⊆ Set.Ico 1 (p : ℝ) from h.factorization_set_subset_fundamental_interval),
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
  have : 0 ≤ μ⁻¹ := inv_nonneg.mpr (hlo.trans hμ.1).le
  simp [ENNReal.toReal_ofReal this, smul_eq_mul]

theorem HomogeneousEliminationData.window_indicator_moments {η l : ℝ} (h : HomogeneousEliminationData p η l) : ∫ μ, (window_indicator η l μ : ℝ) ∂rea_101 p = det_scaled_evaluations_eq_smul η ∧
    ∫ μ, μ * (window_indicator η l μ : ℝ) ∂rea_101 p = specialize_at_vanishing_parameter η l - lo η l ∧
    ∫ μ, μ ^ 2 * (window_indicator η l μ : ℝ) ∂rea_101 p = (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) / 2 := by
  obtain ⟨hlo, hle⟩ := h.lo_pos_and_le
  have h_loc_24109 : ∀ n : ℕ, (fun μ => μ ^ n * (window_indicator η l μ : ℝ)) = (exists_group_factorization η l).indicator (· ^ n) := by
    intro n; funext μ; rw [coe_window_indicator]; by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [hμ]
  have hpos : ∀ μ ∈ Set.uIcc (lo η l) (specialize_at_vanishing_parameter η l), μ ≠ 0 := fun μ hμ => by
    rw [Set.uIcc_of_le hle] at hμ
    exact (hlo.trans_le hμ.1).ne'
  refine ⟨?_, ?_, ?_⟩
  · have h0 := h_loc_24109 0; simp only [pow_zero, one_mul] at h0
    rw [h0, integral_indicator_eq_interval_integral h]
    simp only [mul_one]
    rw [integral_inv_of_pos hlo (hlo.trans_le hle), det_scaled_evaluations_eq_smul, lo, specialize_at_vanishing_parameter,
      mul_div_mul_left _ _ (by linarith [h.exists_quartic_decomposition] : l ≠ 0)]
  · have h1 := h_loc_24109 1; simp only [pow_one] at h1
    rw [h1, integral_indicator_eq_interval_integral h,
      intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun μ hμ =>
          inv_mul_cancel₀ (hpos μ hμ)]
    simp
  · rw [h_loc_24109 2, integral_indicator_eq_interval_integral h,
      intervalIntegral.integral_congr (g := fun μ => μ) fun μ hμ => by
        simp only; field_simp [hpos μ hμ]]
    simp [integral_id]

theorem HomogeneousEliminationData.degree_bound_le_smul_window {η l : ℝ} (h : HomogeneousEliminationData p η l) (μ : ℝ) :
    (exists_bounded_degree_map η l μ : ℝ) ≤ η * l / 2 ∧ (0 < exists_bounded_degree_map η l μ ↔ μ ∈ exists_group_factorization η l) := by
  have := h.eta_pos; have := h.exists_quartic_decomposition
  refine ⟨?_, ?_⟩
  · rw [exists_bounded_degree_map, Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    have h1 := min_le_left (specialize_at_vanishing_parameter η l - μ) (2 * μ - 2 * lo η l)
    have h2 := min_le_right (specialize_at_vanishing_parameter η l - μ) (2 * μ - 2 * lo η l)
    simp only [lo, specialize_at_vanishing_parameter] at h1 h2 ⊢
    linarith
  · simp only [exists_bounded_degree_map, Real.toNNReal_pos, lt_min_iff, exists_group_factorization, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem HomogeneousEliminationData.abs_entry_list_prod_le {η l : ℝ} (h : HomogeneousEliminationData p η l) : η / 2 ≤ det_scaled_evaluations_eq_smul η ∧ det_scaled_evaluations_eq_smul η ≤ η ∧ Real.exp
    (det_scaled_evaluations_eq_smul η) ≤ 1 + η := by
  have := h.eta_pos; have := h.eta_lt_quarter
  have hd : 0 < 1 - η / 4 := by linarith
  set x := (1 + η / 2) / (1 - η / 4) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x - 1 ≤ η := by
    rw [hx, div_sub_one hd.ne', div_le_iff₀ hd]; nlinarith
  have hx2 : η / 2 ≤ 1 - x⁻¹ := by
    rw [hx, inv_div, one_sub_div (by positivity), le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨hx2.trans (Real.one_sub_inv_le_log_of_pos hx0),
    (Real.log_le_sub_one_of_pos hx0).trans hx1, ?_⟩
  rw [det_scaled_evaluations_eq_smul, Real.exp_log hx0]; linarith

private theorem exponential_moment_le {a b c : ℝ} (hc : 0 < c) :
    ∫ x in a..b, Real.exp (-(c * (x - a))) ≤ 1 / c ∧
      ∫ x in a..b, Real.exp (-(c * (b - x))) ≤ 1 / c := by
  have h1 := intervalIntegral.integral_comp_mul_sub (fun x => Real.exp (-x)) (a := a) (b := b)
    hc.ne' (c * a)
  have h2 := intervalIntegral.integral_comp_mul_sub Real.exp (a := a) (b := b) hc.ne' (c * b)
  have := mul_pos (inv_pos.2 hc) (Real.exp_pos (c * a - c * b))
  simp only [mul_sub, neg_sub] at h1 h2 ⊢
  rw [h1, h2, intervalIntegral.integral_comp_neg, integral_exp, integral_exp]
  simp only [neg_sub, sub_self, neg_zero, Real.exp_zero, smul_eq_mul, one_div]
  constructor <;> nlinarith

theorem HomogeneousEliminationData.integral_sq_positive_part_le {η l : ℝ} (h : HomogeneousEliminationData p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in exists_group_factorization η l, (max (l - ρ * exists_bounded_degree_map η l μ) 0) ^ 2 ∂rea_101 p ≤ l ^ 2 / ρ := by
  have := h.eta_pos; have := h.eta_lt_quarter; have := h.exists_quartic_decomposition
  obtain ⟨hlo, hle⟩ := h.lo_pos_and_le
  have h_lt_505 : 0 < ρ := by linarith
  have hlo_200 : 0 < l := by linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ a : ℝ, 0 ≤ a → (max (l - ρ * a) 0) ^ 2 ≤ l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
    intro a ha
    have h1 : max (l - ρ * a) 0 ≤ l * Real.exp (-(ρ / l * a)) := by
      refine max_le ?_ (by positivity)
      have := Real.add_one_le_exp (-(ρ / l * a))
      have e : l * (-(ρ / l * a) + 1) = l - ρ * a := by field_simp; ring
      nlinarith
    calc (max (l - ρ * a) 0) ^ 2 ≤ (l * Real.exp (-(ρ / l * a))) ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) h1 2
      _ = l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  set c := 2 * ρ / l with hc
  have hc0 : 0 < c := by positivity
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ ∈ Set.Icc (lo η l) (specialize_at_vanishing_parameter η l), μ⁻¹ * (max (l - ρ * exists_bounded_degree_map η l μ) 0) ^ 2 ≤
      (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) + l ^ 2 * Real.exp
          (-(c * (specialize_at_vanishing_parameter η l - μ)))) := by
    rintro μ ⟨h1, h2⟩
    have hψ : (exists_bounded_degree_map η l μ : ℝ) = min (specialize_at_vanishing_parameter η l - μ) (2 * μ - 2 * lo η l) := by
      rw [exists_bounded_degree_map, Real.coe_toNNReal _ (le_min (by linarith) (by linarith))]
    have hq : (max (l - ρ * exists_bounded_degree_map η l μ) 0) ^ 2 ≤
        (max (l - ρ * (2 * (μ - lo η l))) 0) ^ 2 + (max (l - ρ * (specialize_at_vanishing_parameter η l - μ)) 0) ^ 2 := by
      rw [hψ]
      rcases min_choice (specialize_at_vanishing_parameter η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
      · nlinarith [sq_nonneg (max (l - ρ * (2 * (μ - lo η l))) 0)]
      · rw [show 2 * μ - 2 * lo η l = 2 * (μ - lo η l) by ring]
        nlinarith [sq_nonneg (max (l - ρ * (specialize_at_vanishing_parameter η l - μ)) 0)]
    have e1 := parabolic_lie_automorphism_exp_of_nilpotent_ad (2 * (μ - lo η l)) (by linarith)
    have e2 := parabolic_lie_automorphism_exp_of_nilpotent_ad (specialize_at_vanishing_parameter η l - μ) (by linarith)
    rw [show 2 * c * (μ - lo η l) = c * (2 * (μ - lo η l)) by ring]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hlo h1) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hlo.le))
  have hcont : Continuous fun μ => (max (l - ρ * (exists_bounded_degree_map η l μ : ℝ)) 0) ^ 2 := by
    have : Continuous (exists_bounded_degree_map η l) := by unfold exists_bounded_degree_map; fun_prop
    fun_prop
  rw [← integral_indicator (show MeasurableSet (exists_group_factorization η l) from measurableSet_Ioo),
    integral_indicator_eq_interval_integral h]
  calc ∫ μ in lo η l..specialize_at_vanishing_parameter η l, μ⁻¹ * (max (l - ρ * exists_bounded_degree_map η l μ) 0) ^ 2
      ≤ ∫ μ in lo η l..specialize_at_vanishing_parameter η l, (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) +
          l ^ 2 * Real.exp (-(c * (specialize_at_vanishing_parameter η l - μ)))) := by
        apply intervalIntegral.integral_mono_on hle
        · apply ContinuousOn.intervalIntegrable
          exact ((continuousOn_inv₀.mono fun x hx => by
            rw [Set.uIcc_of_le hle] at hx; exact (hlo.trans_le hx.1).ne').mul hcont.continuousOn)
        · apply Continuous.intervalIntegrable; fun_prop
        · exact exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = (lo η l)⁻¹ * l ^ 2 * ((∫ μ in lo η l..specialize_at_vanishing_parameter η l, Real.exp (-(2 * c * (μ - lo η l)))) +
          ∫ μ in lo η l..specialize_at_vanishing_parameter η l, Real.exp (-(c * (specialize_at_vanishing_parameter η l - μ)))) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    _ ≤ (lo η l)⁻¹ * l ^ 2 * (1 / (2 * c) + 1 / c) := by
        gcongr
        · exact (exponential_moment_le (by positivity)).1
        · exact (exponential_moment_le hc0).2
    _ ≤ l ^ 2 / ρ := by
        rw [hc]; simp only [lo]
        rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
        have hd : 0 < 1 - η / 4 := by linarith
        have e : l ^ 2 / (l * (1 - η / 4)) * (1 / (2 * (2 * ρ / l)) + 1 / (2 * ρ / l)) =
            l ^ 2 / ρ * (3 / (4 * (1 - η / 4))) := by field_simp; ring
        rw [e]
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_one (by linarith)]; linarith

open ContinuousMeasureTheory_1

private theorem sum_fiber_weights_eq_projective_weight (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    (ω : NNReal) (g : NNReal → ℝ) (hg : g 0 = 0) : ∑ t, g (field_tower_derivation_property_of_uniformity N s t ω) = g (projective_set_weight N ω) := by
  obtain ⟨h1, h2⟩ := ContinuousMeasureTheory_1.torsion_indicator_vanishes_elsewhere N s (exists_scaled_comparison_maps N ω s) (ω := ω) fun _ => rfl
  rw [Finset.sum_eq_single (exists_scaled_comparison_maps N ω s) (fun u _ hu => by rw [h2 u hu, hg]) (by simp), h1]

private theorem fiber_weight_pairing_comparison (N : Finset (OnePoint (ZMod p))) (s s' : OnePoint (ZMod p))
    (γ : ℝ → NNReal) (μ : ℝ) :
    projective_weight_sum (hom (exists_valuation_adapted_coordinates N) γ μ) (fun t => hom (field_tower_derivation_property_of_uniformity N s t) γ μ) =
      projective_weight_sum (hom (exists_valuation_adapted_coordinates N) γ μ) (fun t => hom (field_tower_derivation_property_of_uniformity N s' t) γ μ) := by
  simp only [projective_weight_sum]
  congr 1
  have key := fun s₀ => sum_fiber_weights_eq_projective_weight N s₀ (γ μ / μ.toNNReal)
    (fun x => 2 * (((μ.toNNReal * x : NNReal) : ℝ) * hom (exists_valuation_adapted_coordinates N) γ μ) +
      ((μ.toNNReal * x : NNReal) : ℝ) * (μ.toNNReal * x : NNReal)) (by simp)
  exact (key s).trans (key s').symm

private theorem HomogeneousEliminationData.scaled_projective_residue_weight_le {η l : ℝ} (h : HomogeneousEliminationData p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {ω : ℝ≥0}
    (hω : μ * ω = l) (exists_group_factorization : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    μ * projective_set_weight (projective_residues p) ω ≤ 4 * lo η l - 3 * l := by
  have meromorphic_data := h.meromorphic_data
  have eta_pos := h.eta_pos
  have eta_lt_quarter := h.eta_lt_quarter
  have measure_condition_eq := h.measure_condition_eq
  have hip := h.hip
  have log_scale_interval_bound : lo η l = l * (1 - η / 4) := rfl
  have specialization_eq_lo_mul_exp : specialize_at_vanishing_parameter η l = l * (1 + η / 2) := rfl
  have h_loc_11519 : (7 : ℝ) ≤ p := by exact_mod_cast meromorphic_data
  have μ1 := hμ.1
  have h_loc_10264 := hμ.2
  have l1 : 1 ≤ l := by
    rw [log_scale_interval_bound] at measure_condition_eq
    by_contra c
    push_neg at c
    nlinarith
  have nonzero_separator_spec : (0 : ℝ) < ω := by
    by_contra c
    push_neg at c
    nlinarith [ω.coe_nonneg]
  have lp : l ≤ p := by rw [specialization_eq_lo_mul_exp] at hip; nlinarith
  have d0 := (projective_set_weight (projective_residues p) ω).coe_nonneg
  have h_loc_3140 : 5 * (projective_set_weight (projective_residues p) ω : ℝ) ≤ 3 * ω → μ * projective_set_weight (projective_residues p) ω ≤ 4 * lo η l - 3 * l := by
    intro h5
    have : 5 * (μ * projective_set_weight (projective_residues p) ω) ≤ 3 * l := by nlinarith
    rw [log_scale_interval_bound]
    nlinarith
  have mul : ∀ ν : ℝ≥0, (projective_set_weight (projective_residues p) ((p : ℝ≥0) * ν) : ℝ) = p * projective_set_weight (projective_residues p) ν := by
    intro ν
    have e : projective_set_weight (projective_residues p) ((p : ℝ≥0) * ν) = (p : ℝ≥0) * projective_set_weight (projective_residues p) ν := (weighted_point_scale_invariant (projective_residues p) fun _ => ν).1
    rw [e, NNReal.coe_mul, NNReal.coe_natCast]
  by_cases a : 2 < p * (ω : ℝ) ∧ 2 * (ω : ℝ) ≤ p
  · exact h_loc_3140 (ContinuousMeasureTheory_1.projective_weight_le_three_fifths meromorphic_data a.1 a.2 exists_group_factorization)
  rcases not_and_or.1 a with b | c
  ·
    push_neg at b
    have e := mul ω
    have hν : (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) = p * ω := by rw [NNReal.coe_mul, NNReal.coe_natCast]
    by_cases h_arg_7632 : 2 < 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) ∧ 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) < 4
    · have w := (ContinuousMeasureTheory_1.weight_sequence_bounds meromorphic_data h_arg_7632.1 h_arg_7632.2 (6 : ZMod p)).1
      have h_loc_8228 : (p : ℝ) * projective_set_weight (projective_residues p) ω ≤ 4 - 3 * (p * ω) := by
        rw [← e, w, hν]
        exact min_le_right _ _
      have h1 : (p : ℝ) * (μ * projective_set_weight (projective_residues p) ω) ≤ 4 * μ - 3 * p * l := by
        have := mul_le_mul_of_nonneg_left h_loc_8228 (by linarith : (0 : ℝ) ≤ μ)
        have e2 : μ * (4 - 3 * (p * ω)) = 4 * μ - 3 * p * (μ * ω) := by ring
        rw [e2, hω] at this
        linarith
      have h2 : (p : ℝ) * (μ * projective_set_weight (projective_residues p) ω) < p * (4 - 3 * l) := by nlinarith
      have h3 : μ * projective_set_weight (projective_residues p) ω < 4 - 3 * l := lt_of_mul_lt_mul_left h2 (by linarith)
      linarith
    · have h5 := ContinuousMeasureTheory_1.projective_weight_le_three_fifths meromorphic_data (ω := (p : ℝ≥0) * ω) (by rw [hν]; nlinarith)
        (by rw [hν]; nlinarith) h_arg_7632
      rw [e, hν] at h5
      apply h_loc_3140
      nlinarith
  ·
    push_neg at c
    have hp0 : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast (by omega : 0 < p)
    set ν : ℝ≥0 := ω / (p : ℝ≥0) with h_loc_3343
    have h_loc_2378 : (p : ℝ≥0) * ν = ω := by rw [h_loc_3343]; exact mul_div_cancel₀ ω hp0.ne'
    have h_loc_23605 : (p : ℝ) * ν = ω := by rw [← h_loc_2378, NNReal.coe_mul, NNReal.coe_natCast]
    have e := mul ν
    rw [h_loc_2378] at e
    by_cases h_arg_7632 : 2 < 3 * (ν : ℝ) ∧ 3 * (ν : ℝ) < 4
    · have w := (ContinuousMeasureTheory_1.weight_sequence_bounds meromorphic_data h_arg_7632.1 h_arg_7632.2 (6 : ZMod p)).1
      have term_le_of_neg_translate : (projective_set_weight (projective_residues p) ν : ℝ) ≤ 3 * ν - 2 := by rw [w]; exact min_le_left _ _
      have : μ * projective_set_weight (projective_residues p) ω ≤ 3 * l - 2 * μ * p := by
        rw [e]
        calc μ * (p * (projective_set_weight (projective_residues p) ν : ℝ)) = (μ * p) * projective_set_weight (projective_residues p) ν := by ring
          _ ≤ (μ * p) * (3 * ν - 2) := mul_le_mul_of_nonneg_left term_le_of_neg_translate (by nlinarith)
          _ = 3 * (μ * (p * ν)) - 2 * μ * p := by ring
          _ = 3 * l - 2 * μ * p := by rw [h_loc_23605, hω]
      rw [log_scale_interval_bound]
      rw [specialization_eq_lo_mul_exp] at hip
      nlinarith
    · have h5 := ContinuousMeasureTheory_1.projective_weight_le_three_fifths meromorphic_data (ω := ν) (by nlinarith) (by nlinarith) h_arg_7632
      apply h_loc_3140
      rw [e]
      have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ p)
      nlinarith

private theorem homogeneous_elimination_estimate {η l : ℝ} (hP : HomogeneousEliminationData p η l) {μ : ℝ}
    (hμ : μ ∈ Set.Ico 1 (p : ℝ)) :
    hom (exists_valuation_adapted_coordinates (projective_residues p)) (fun _ => l.toNNReal) μ +
        hom (field_tower_derivation_property_of_uniformity (projective_residues p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ ≤ exists_aeval_compatible_specialization η l ∧
      hom (exists_valuation_adapted_coordinates (projective_residues p)) (fun _ => l.toNNReal) μ +
          hom (field_tower_derivation_property_of_uniformity (projective_residues p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal)
              μ - exists_aeval_compatible_specialization η l =
        exists_bounded_degree_map η l μ ∧
      ((hom (exists_valuation_adapted_coordinates (projective_residues p)) (fun _ => l.toNNReal) μ +
          hom (field_tower_derivation_property_of_uniformity (projective_residues p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) +
        ((hom (exists_valuation_adapted_coordinates (projective_residues p)) (fun _ => l.toNNReal) μ +
          hom (field_tower_derivation_property_of_uniformity (projective_residues p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) =
        3 * l := by
  have h_le_1056 := hP.meromorphic_data
  have hlt_103 := hP.eta_pos
  have h_loc_23530 := hP.eta_lt_quarter
  have level_ne_one := hP.exists_quartic_decomposition
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  set ω : NNReal := l.toNNReal / μ.toNNReal with h_arg_2217
  have hw : μ * (ω : ℝ) = l := by
    rw [h_arg_2217, NNReal.coe_div, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hμ0.le]
    field_simp
  have hx : (hom (exists_valuation_adapted_coordinates (projective_residues p)) (fun _ => l.toNNReal) μ : ℝ) =
      μ * ((3 * ω - projective_set_weight (projective_residues p) ω) / 2) := by
    rw [ContinuousMeasureTheory_1.coe_hom_of_nonneg hμ0.le, ContinuousMeasureTheory_1.adapted_coordinate_formula, ContinuousMeasureTheory_1.card_residue_set_eq_three h_le_1056]
    push_cast
    rfl
  have hg : ∀ u, (hom (field_tower_derivation_property_of_uniformity (projective_residues p) (OnePoint.some 6) u) (fun _ => l.toNNReal) μ : ℝ) =
      μ * field_tower_derivation_property_of_uniformity (projective_residues p) (OnePoint.some 6) u ω := fun _ => ContinuousMeasureTheory_1.coe_hom_of_nonneg hμ0.le
  have hab : (field_tower_derivation_property_of_uniformity (projective_residues p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) +
      field_tower_derivation_property_of_uniformity (projective_residues p) (OnePoint.some 6) (OnePoint.some 2) ω = projective_set_weight (projective_residues p) ω := by
    exact_mod_cast (ContinuousMeasureTheory_1.projective_two_torsion_criterion h_le_1056 ω).1
  have hθ : ((exists_aeval_compatible_specialization η l : NNReal) : ℝ) = l * (2 - η / 2) :=
    Real.coe_toNNReal _ (by nlinarith)
  have h_le_7062 : l * η ≤ l / 4 := by nlinarith
  have hD0 := (projective_set_weight (projective_residues p) ω).2
  have ha0 := (field_tower_derivation_property_of_uniformity (projective_residues p) (OnePoint.some 6) (OnePoint.some 6) ω).2
  have analytic_polynomial_condition_of_special_linear := (field_tower_derivation_property_of_uniformity (projective_residues p) (OnePoint.some 6) (OnePoint.some 2) ω).2
  have h_loc_8975 : 0 ≤ μ * (projective_set_weight (projective_residues p) ω : ℝ) := mul_nonneg hμ0.le hD0
  have h_loc_15469 : μ * (field_tower_derivation_property_of_uniformity (projective_residues p) (OnePoint.some 6) (OnePoint.some 2) ω : ℝ) ≤ μ * projective_set_weight (projective_residues p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  have h_loc_9494 : μ * (field_tower_derivation_property_of_uniformity (projective_residues p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) ≤ μ * projective_set_weight (projective_residues p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, NNReal.coe_sub_def, exists_bounded_degree_map, Real.coe_toNNReal']
  simp only [NNReal.coe_add, hx, hg, hθ, specialize_at_vanishing_parameter, lo]
  refine (and_assoc.mp ⟨?_, by linear_combination 3 * hw + μ * hab⟩)
  by_cases h_mem_156 : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · obtain ⟨hD, h_loc_10227⟩ := ContinuousMeasureTheory_1.weight_sequence_bounds h_le_1056 h_mem_156.1 h_mem_156.2 (OnePoint.some 6)
    obtain ⟨h_loc_5725, h_le_5537⟩ := ContinuousMeasureTheory_1.torsion_indicator_vanishes_elsewhere (projective_residues p) (OnePoint.some 6) (OnePoint.some 6)
      (ω := ω) fun _ => h_loc_10227
    have hE : μ * (projective_set_weight (projective_residues p) ω : ℝ) = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [hD, mul_min_of_nonneg _ _ hμ0.le, show μ * (3 * (ω : ℝ) - 2) = 3 * l - 2 * μ by
        linear_combination 3 * hw, show μ * (4 - 3 * (ω : ℝ)) = 4 * μ - 3 * l by
        linear_combination -3 * hw]
    rw [h_loc_5725, h_le_5537 _ (ContinuousMeasureTheory_1.six_ne_two h_le_1056).symm, NNReal.coe_zero, mul_zero, add_zero]
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total l μ with h | h
    · rw [min_eq_left (by linarith)] at hE
      rw [min_eq_left (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
    · rw [min_eq_right (by linarith)] at hE
      rw [min_eq_right (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
  · have h5 : μ * (projective_set_weight (projective_residues p) ω : ℝ) ≤ 4 * (l * (1 - η / 4)) - 3 * l := by
      simpa only [lo] using HomogeneousEliminationData.scaled_projective_residue_weight_le hP hμ hw h_mem_156
    refine ⟨by linarith, ?_⟩
    rw [max_eq_right (by linarith), max_eq_right]
    rcases not_and_or.mp h_mem_156 with h | h
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_left _ _).trans (by linarith)
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_right _ _).trans (by linarith)

private theorem hom_torsion_relation {γ : ℝ → NNReal}
    {μ : ℝ} (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) (hμ : 1 ≤ μ)
    (h_loc_18716 : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (exists_valuation_adapted_coordinates N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (field_tower_derivation_property_of_uniformity N s u) γ μ = 0) ∧
      hom (exists_valuation_adapted_coordinates N) γ μ + hom (field_tower_derivation_property_of_uniformity N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  by_cases h0 : γ μ = 0
  · have hb := ContinuousMeasureTheory_1.ZeroPreservingLipschitz.eq_zero_of_eventually_val_zero (ContinuousMeasureTheory_1.adapted_coordinates_spec N) h0
    refine ⟨by simp [hb, h0], fun u _ =>
      ContinuousMeasureTheory_1.ZeroPreservingLipschitz.eq_zero_of_eventually_val_zero (ContinuousMeasureTheory_1.two_torsion_cardinality_spec N s u) h0, ?_⟩
    simp [hb, h0, ContinuousMeasureTheory_1.ZeroPreservingLipschitz.eq_zero_of_eventually_val_zero (ContinuousMeasureTheory_1.two_torsion_cardinality_spec N s s) h0]
  obtain ⟨hei_109, h_loc_13721⟩ := h_loc_18716.resolve_left h0
  have hm : (μ.toNNReal : ℝ) = μ := Real.coe_toNNReal _ (by linarith)
  have hω : ((γ μ / μ.toNNReal : NNReal) : ℝ) * μ = γ μ := by
    rw [NNReal.coe_div, hm, div_mul_cancel₀ _ (by linarith)]
  have h1 : 2 ≤ (N.card : ℝ) * ((γ μ / μ.toNNReal : NNReal) : ℝ) := by
    rw [NNReal.coe_div, hm, mul_div_assoc', le_div_iff₀ (by linarith)]
    exact hei_109
  have h2 : γ μ / μ.toNNReal ≤ 1 :=
    div_le_one_of_le₀ (by rw [← NNReal.coe_le_coe, hm]; exact h_loc_13721) (by positivity)
  obtain ⟨hd, h_loc_10227⟩ := projective_weight_estimate N _ h1 h2
  obtain ⟨hgs, hgu⟩ := ContinuousMeasureTheory_1.torsion_indicator_vanishes_elsewhere N s s fun h => by rw [h_loc_10227 h]; rfl
  have hle : projective_set_weight N (γ μ / μ.toNNReal) ≤ N.card * (γ μ / μ.toNNReal) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]; linarith
  have hbase : exists_valuation_adapted_coordinates N (γ μ / μ.toNNReal) = 1 := by
    apply NNReal.eq
    rw [exists_valuation_adapted_coordinates, NNReal.coe_div, NNReal.coe_sub hle, NNReal.coe_mul, NNReal.coe_natCast, hd,
      NNReal.coe_one, NNReal.coe_two]
    ring
  refine ⟨by simp [hom, hbase, h0], fun u hu => by simp [hom, hgu u hu], ?_⟩
  have h_le_7841 : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [hm]; linarith
  apply NNReal.eq
  rw [hom, hom, hbase, hgs, NNReal.coe_sub h_le_7841, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, hd, hm]
  linear_combination (N.card : ℝ) * hω



namespace NormalizedActionData
open _root_.Ari_102.PrimeLocalAnalysis.NormalizedActionData

variable {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {d d' : finite_coordinate_space p}
    (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)

include hd hγ

theorem bounded_parameter_restriction (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F)
    (hy : ∀ v ∈ N, B.independence_condition (y v)) (s) :
    real_place_factor p N (fun v => B.F γ (projective_linear_combination_1 p d d' v) ⊞₂ y v) s = real_place_factor p N (fun v => B.F γ (projective_linear_combination_1 p d d' v)) s
        ⊞₂ real_place_factor p N y s ∧
    matrix_family_bilinear_form (real_place_factor p N (fun v => B.F γ (projective_linear_combination_1 p d d' v)) s) (real_place_factor p N y s) = 0 := by
  obtain ⟨B', -, h_ne_zero_1097, coefficient_linear_map_3⟩ := ContinuousMeasureTheory_1.exists_common_pairing_cone B hd
  have hy' : ∀ v ∈ N, B'.independence_condition (y v) := fun v wed_100 => h_ne_zero_1097 _ (hy v wed_100)
  simp only [coefficient_linear_map_3 γ hγ]
  refine ⟨ContinuousMeasureTheory_1.projective_bound_of_measurable B' N s hy' hγ |>.trans ?_, ?_⟩
  · rw [ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N s hγ]
  · rw [ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N s hγ, MetricCone.matrix_family_pairing_comm]
    exact ContinuousMeasureTheory_1.AuxiliarySizeBounds.bilinear_field_eq_zero B' (ContinuousMeasureTheory_1.val_111 N s hγ)
      ((NormalizedActionData.admissible_locus_structure B').fib N y s hy')

theorem real_place_factor_decomposition {γ' : ℝ → ℝ≥0} (hγ' : measurable_bounded_on_fundamental_interval p γ') (h0 : ∀ μ, γ μ * γ' μ = 0)
    (N : Finset (OnePoint (ZMod p))) (s) :
    real_place_factor p N (fun v => B.F (γ + γ') (projective_linear_combination_1 p d d' v)) s =
      real_place_factor p N (fun v => B.F γ (projective_linear_combination_1 p d d' v)) s ⊞₂ real_place_factor p N
          (fun v => B.F γ' (projective_linear_combination_1 p d d' v)) s := by
  obtain ⟨B', -, -, coefficient_linear_map_3⟩ := ContinuousMeasureTheory_1.exists_common_pairing_cone B hd
  simp only [coefficient_linear_map_3 _ hγ, coefficient_linear_map_3 _ hγ', coefficient_linear_map_3 _ (hγ.add hγ')]
  rw [ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N s hγ, ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N s hγ',
    ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N s (hγ.add hγ')]
  exact ContinuousMeasureTheory_1.bounded_eliminant_add B' N s hγ hγ' h0

theorem finite_modification_weight_formula (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t}
        (hst : s ≠ t) :
    real_place_factor p N (fun v => B.F γ (projective_linear_combination_1 p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (projective_linear_combination_1 p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (projective_linear_combination_1 p d d' t) := by
  obtain ⟨B', -, -, hB'⟩ := ContinuousMeasureTheory_1.exists_common_pairing_cone B hd
  have hw := fun μ (hμ : μ ∈ Set.Ico 1 (p : ℝ)) =>
    hom_torsion_relation N s hμ.1 (h μ hμ)
  have weierstrass_root_parameters := ContinuousMeasureTheory_1.linear_independent_projective_vectors (p := p) hst
  have hbase := ContinuousMeasureTheory_1.ZeroPreservingLipschitz.measurable_bounded_hom (ContinuousMeasureTheory_1.adapted_coordinates_spec N) hγ
  have weight_difference_bound := fun u =>
    ContinuousMeasureTheory_1.ZeroPreservingLipschitz.measurable_bounded_hom (ContinuousMeasureTheory_1.two_torsion_cardinality_spec N s u) hγ
  have hk : measurable_bounded_on_fundamental_interval p fun μ => (N.card : ℝ≥0) * γ μ - μ.toNNReal :=
    (hγ.smul _).fg_adjoin_and_is_transcendence_basis measurable_real_toNNReal
  have hi1 : measurable_bounded_on_fundamental_interval p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    measurable_bounded_on_fundamental_interval.analytic_at_matrix_of.ind_100 ((measurableSet_singleton 0).preimage hγ.1).compl
  rw [show (fun v => B.F γ (projective_linear_combination_1 p d d' v)) = ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B' γ from funext (hB' γ hγ),
    ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N s hγ, ContinuousMeasureTheory_1.exists_bounded_eliminant_of_invariant_family,
    ContinuousMeasureTheory_1.AuxiliarySizeBounds.linear_fraction_sum_eq B' (ContinuousMeasureTheory_1.val_111 N s hγ) hst
      fun u hus _ μ hμ => (hw μ hμ).2.1 u hus,
    hB' _ (hk) s, hB' _ (hi1) t]
  congr 1
  · refine ContinuousMeasureTheory_1.functional_congr B' (hbase.add (weight_difference_bound s)) (hk)
      (weierstrass_root_parameters.ne_zero 0) ?_
    exact fun μ hμ => (hw μ hμ).2.2
  · refine ContinuousMeasureTheory_1.functional_congr B' (hbase.add (weight_difference_bound t)) (hi1)
      (weierstrass_root_parameters.ne_zero 1) ?_
    intro μ hμ
    simp [(hw μ hμ).1, (hw μ hμ).2.1 t hst.symm]

end NormalizedActionData

theorem exists_integrable_majorant (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : Fin_101.{0} (padic_matrix_set_transform p)) (B : NormalizedActionData p M) (d d' : finite_coordinate_space p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ s, isi_100 (real_place_factor p N (fun v => B.F γ (projective_linear_combination_1 p d d' v)) s) ^ 2 = ∫ μ, Q μ
          (γ μ) ∂B.m := by
  refine ⟨fun μ τ => ContinuousMeasureTheory_1.projective_weight_sum (ContinuousMeasureTheory_1.hom (ContinuousMeasureTheory_1.exists_valuation_adapted_coordinates N) (fun _ => τ) μ)
    (fun t => ContinuousMeasureTheory_1.hom (ContinuousMeasureTheory_1.field_tower_derivation_property_of_uniformity N OnePoint.infty t) (fun _ => τ) μ), fun
        μ => ?_, ?_, ?_⟩
  · simp [projective_weight_sum, (adapted_coordinates_spec N).eq_zero_of_eventually_val_zero (γ := fun _ => 0) (μ := μ) rfl,
      fun t => (two_torsion_cardinality_spec N OnePoint.infty t).eq_zero_of_eventually_val_zero (γ := fun _ => 0) (μ := μ) rfl]
  · intro γ hγ m hm hm0
    exact ContinuousMeasureTheory_1.AuxiliarySizeBounds.integrable_projective_weight_sum (ContinuousMeasureTheory_1.val_111 N OnePoint.infty hγ) hm0
  · intro M B d d' hd γ hγ s
    obtain ⟨B', hm, -, coefficient_linear_map_3⟩ := ContinuousMeasureTheory_1.exists_common_pairing_cone B hd
    simp only [coefficient_linear_map_3 γ hγ]
    rw [ContinuousMeasureTheory_1.real_place_factor_eq_1 B' N s hγ, ContinuousMeasureTheory_1.exists_bounded_eliminant_of_invariant_family,
      ContinuousMeasureTheory_1.AuxiliarySizeBounds.field_norm_sq_eq_integral B' (ContinuousMeasureTheory_1.val_111 N s hγ), hm]
    exact integral_congr_ae (ae_of_all _ fun μ => fiber_weight_pairing_comparison N s OnePoint.infty γ μ)

theorem bounded_degree_map_decomposition {η l : ℝ} (h : HomogeneousEliminationData p η l) : ∃ h_arg_3299 h_arg_7021 : ℝ → ℝ≥0, measurable_bounded_on_fundamental_interval p h_arg_3299
    ∧ measurable_bounded_on_fundamental_interval p h_arg_7021 ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, h_arg_7021 μ ≤ exists_aeval_compatible_specialization η l ∧ h_arg_3299 μ - exists_aeval_compatible_specialization η l = exists_bounded_degree_map η l μ ∧
        (h_arg_3299 μ + h_arg_7021 μ : ℝ) = 3 * l) ∧
    ∀ (M : Fin_101.{0} (padic_matrix_set_transform p)) (B : NormalizedActionData p M) (d d' : finite_coordinate_space p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        real_place_factor p (projective_residues p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (projective_linear_combination_1 p d d' v))
            (6 : ZMod p) =
          B.F (S.indicator h_arg_3299) (projective_linear_combination_1 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h_arg_7021)
              (projective_linear_combination_1 p d d' (2 : ZMod p)) := by
  have h_le_1056 := h.meromorphic_data
  have hb := ContinuousMeasureTheory_1.adapted_coordinates_spec (projective_residues p)
  have hg := ContinuousMeasureTheory_1.two_torsion_cardinality_spec (projective_residues p) (OnePoint.some 6)
  have hc := measurable_bounded_on_fundamental_interval.const (p := p) l.toNNReal
  have h_le_2351 := (ContinuousMeasureTheory_1.ZeroPreservingLipschitz.measurable_bounded_hom hb hc).add
    (ContinuousMeasureTheory_1.ZeroPreservingLipschitz.measurable_bounded_hom (hg (OnePoint.some 6)) hc)
  have hp2 := (ContinuousMeasureTheory_1.ZeroPreservingLipschitz.measurable_bounded_hom hb hc).add
    (ContinuousMeasureTheory_1.ZeroPreservingLipschitz.measurable_bounded_hom (hg (OnePoint.some 2)) hc)
  refine ⟨_, _, h_le_2351, hp2, fun μ hμ => homogeneous_elimination_estimate h hμ, ?_⟩
  intro M B d d' hd S hS
  obtain ⟨B', -, -, coefficient_linear_map_3⟩ := ContinuousMeasureTheory_1.exists_common_pairing_cone B hd
  have h_mem_621 := hc.ind_100 hS
  simp only [coefficient_linear_map_3 _ h_mem_621, coefficient_linear_map_3 _ (h_le_2351.ind_100 hS), coefficient_linear_map_3 _ (hp2.ind_100 hS)]
  rw [ContinuousMeasureTheory_1.real_place_factor_eq_1 B' _ _ h_mem_621, ContinuousMeasureTheory_1.exists_bounded_eliminant_of_invariant_family, ContinuousMeasureTheory_1.AuxiliarySizeBounds.linear_fraction_sum_eq B'
    (ContinuousMeasureTheory_1.val_111 _ _ h_mem_621) (ContinuousMeasureTheory_1.six_ne_two h_le_1056) fun u abv_100 h2 μ _ => by
      simp only [ContinuousMeasureTheory_1.hom, ((ContinuousMeasureTheory_1.projective_two_torsion_criterion h_le_1056 _).2 u abv_100 h2), mul_zero]]
  simp only [ContinuousMeasureTheory_1.ZeroPreservingLipschitz.hom_indicator hb, ContinuousMeasureTheory_1.ZeroPreservingLipschitz.hom_indicator (hg _),
    Set.indicator_add']

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
