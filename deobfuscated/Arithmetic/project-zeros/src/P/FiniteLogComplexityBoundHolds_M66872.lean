module

public import P.FiniteMeasureScaleBounds_M03453
public import P.FiniteLogScaleEstimate_M87692
public import P.CardCarryPairsLe_M63429
public import P.LatticePointZeroOne_M61340
public import P.FiniteMeasureEstimate_M10273
public import P.ScaleRootCertificateLeOne_M55310
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasureSum_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def finite_log_complexity_bound : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q Q₂ q₂ : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero Q₂] [NeZero q₂] {R₀ : ℕ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → h * sc.T ^ 2 * Q₂ ≤ Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer →
    Real.log RationalGradedStabilizer ≤ US → 2 * Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_arg_10194 ≤ Real.log Q₂ →
    Real.log Q₂ ≤ US → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ → zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ →
    scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∀ ζ₂ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₂ ((root_enumeration_of_admissible_scale (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ₂ x)) →
        Le combine_residue_families_1 (change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)) (Inv_100.wei_100 fun x => (ζ₂ x).toInv_100)
          ((C * prime_power_residue_family_condition.neg_mul_error_bound sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))

set_option maxHeartbeats 800000 in
theorem finite_log_complexity_bound_holds : finite_log_complexity_bound := by
  obtain ⟨cH, analytic_matrix_condition_17, hH⟩ := finite_log_scale_estimate
  obtain ⟨eq_zero_of_forall_lie_eq_zero, differential_continuity_condition_35, h_loc_3358⟩ := finite_log_bound_holds
  obtain ⟨cS, coordinate_sublattice_2, hCS, h_loc_7240⟩ := FiniteIndexMeasure.finite_measure_estimate_4
  refine ⟨max cH (max eq_zero_of_forall_lie_eq_zero cS), 2 * |analytic_matrix_condition_17| + |differential_continuity_condition_35| * coordinate_sublattice_2 + |differential_continuity_condition_35|, by positivity, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q Q₂ q₂ _ _ _ _ R₀ hN hR h_le_4957 hQ hA1 hA2 complex_derivative_eq hB1 submodule_independence finite_module_eq hY
    tangent_size_one_of_height_axioms rat_norm_inv_two_le_one hR₀ h_loc_13880 J ζ₂ hζ₂
  have h_loc_1282 := FiniteMeasureScaleBounds.mono (le_max_left _ _) hR
  have hRT := FiniteMeasureScaleBounds.mono (le_max_of_le_right (le_max_left _ _)) hR
  have hRS := FiniteMeasureScaleBounds.mono (le_max_of_le_right (le_max_right _ _)) hR
  obtain ⟨h1, -, h3⟩ := hH hN h_loc_1282 h_le_4957 hQ hA1 hA2 complex_derivative_eq hB1 submodule_independence finite_module_eq hY hR₀ h_loc_13880 J
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hMod := analytic_bounds_change_modulus (q' := Q) hN.h_pos hN.one_le_rank R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100) le_rfl
  have ha : 0 ≤ 2 / (scale_by_seven_fifths h * scale_threshold β r) := by
    have hh := hN.h_pos
    unfold scale_by_seven_fifths
    positivity
  have h_lt_1099 := h_loc_3358 (σ := AdmissibleScale Φ β r) (g := root_enumeration_of_admissible_scale (β := β) h η k₀) hRT.env hRT.exists_uniform_prime_thresholds
    (fun x => relation_action_and_interpolation_estimate.admissible_measure_initial_bound hN.h_pos hN.inv_sq_pos hN.beta_condition hN.beta_le_one_twentieth hN.one_le_rank hN.initial_index_nonpos x)
    tangent_size_one_of_height_axioms rat_norm_inv_two_le_one submodule_independence finite_module_eq hRT.small_scale_le ha (by norm_num) h1 h3 hMod ζ₂ hζ₂
  by_cases first_period_eq : Fintype.card (AdmissibleScale Φ β r) = 0
  · haveI : IsEmpty (AdmissibleScale Φ β r) := Fintype.card_eq_zero_iff.mp first_period_eq
    refine ⟨h_lt_1099.1, fun A X _ => ?_⟩
    have hA : (fun o => combine_residue_families_1 (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) = 0 := by rw [first_period_eq]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr first_period_eq
  have h_le_4631 : 0 ≤ Real.log (RationalGradedStabilizer : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne RationalGradedStabilizer))
  have h_loc_12097 : Real.log (∏ _x : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ)) = Fintype.card (AdmissibleScale Φ β r) * Real.log RationalGradedStabilizer := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have h_loc_12930 : (0 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ)) := by rw [h_loc_12097]; positivity
  have hS1 : Real.log (∏ _x : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ)) ≤ Fintype.card (AdmissibleScale Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_loc_12097]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h_loc_12930
  have special_linear := h_loc_7240 hN hRS hM1 hS0 hS1
  have hlo_101 : ∀ {k k' : ℕ}, k ≤ k' → prime_power_residue_family_condition.neg_mul_error_bound sc k ≤ prime_power_residue_family_condition.neg_mul_error_bound sc k' := fun hk => by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110
      (neg_le_neg (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))
  have h_loc_6051 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_le_2389 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_le_4208 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 8 := hlo_101 (by norm_num)
  have h_le_7576 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 8 := hlo_101 (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) := Real.sqrt_nonneg _
  have hp : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.inv_sq_pos.le (Real.sqrt_nonneg _)
  have hκ : 0 ≤ com_125.int_to_lex_product (Fintype.card (AdmissibleScale Φ β r) * sc.T ^ (-10 : ℝ)) (Real.log (∏ _x : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ))) :=
    Real.sqrt_nonneg _
  have a1 : analytic_matrix_condition_17 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤
      |analytic_matrix_condition_17| * prime_power_residue_family_condition.neg_mul_error_bound sc 8 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self analytic_matrix_condition_17) h_le_4208 h_le_2389 (abs_nonneg _)) hs
  have a2 : analytic_matrix_condition_17 * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤
      |analytic_matrix_condition_17| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hp) hs
  have a3 : differential_continuity_condition_35 * (2 / (scale_by_seven_fifths h * scale_threshold β r) + 2 * com_125.int_to_lex_product (Fintype.card (AdmissibleScale Φ β r) * sc.T ^ (-10 : ℝ))
        (Real.log (∏ _x : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ)))) ≤
      |differential_continuity_condition_35| * (coordinate_sublattice_2 * prime_power_residue_family_condition.neg_mul_error_bound sc 8 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left special_linear (abs_nonneg _))
  have le_one_sub_inv_mul : differential_continuity_condition_35 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤
      |differential_continuity_condition_35| * prime_power_residue_family_condition.neg_mul_error_bound sc 8 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self differential_continuity_condition_35) h_le_7576 h_loc_6051 (abs_nonneg _)) hs
  have h_loc_12429 : |analytic_matrix_condition_17| ≤ 2 * |analytic_matrix_condition_17| + |differential_continuity_condition_35| * coordinate_sublattice_2 + |differential_continuity_condition_35| := by
    have := abs_nonneg differential_continuity_condition_35
    have := mul_nonneg (abs_nonneg differential_continuity_condition_35) hCS
    linarith [abs_nonneg analytic_matrix_condition_17]
  have iterate_two_pow_le_ack : |analytic_matrix_condition_17| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤
      (2 * |analytic_matrix_condition_17| + |differential_continuity_condition_35| * coordinate_sublattice_2 + |differential_continuity_condition_35|) * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_12429 hp) hs
  refine FiniteIndexData.family_le_mono h_lt_1099 ?_
  linarith [a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasureSum_2
