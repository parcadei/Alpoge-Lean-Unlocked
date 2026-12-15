module
public import P.InvMemAndExistsLift_M98280
public import P.LatticePointHeightEstimate_M82320
import P.ThreePointFiberBound_M75066
import P.ExistsFiberCoordinate_M65481
import P.PowerSeriesLiftZero_M15640
import P.ExistsMeasureScaleConstant_M67933
import P.ConcatenateIntervalsZeroBelow_M16185
import P.NormalizedResidueWeight_M32488
import P.ScaleRootCertificateLeOne_M52274
import P.UniformizationDistanceBound_M53889
import P.NonnegativeFamilyBoundMono_M54723

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.BoundedDegreeZeros

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

open Classical in
theorem exists_nearby_value_with_bounded_finset : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    (∀ α j k, (h_loc_23096 α j k : ℝ) ≤ r * ((h_loc_23096 α j k : ℝ) - h_loc_23096 α (j + 1) k)) →
    (∀ α j k, h_loc_23096 α j k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ α.2 j k) → (∀ α j k, ¬ matrix_family_prime_weight_condition.admissible_scale_index η k → h_loc_23096 α j k = 0) →
    sc.ω.hol_101 (1 / 8) fun P => ∀ E : characteristic_locus → AdmissibleScale Φ β r → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
      dist (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r))⁻¹ •
        real_place_factor (P : ℕ) (Finset.univ.image fun i : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset i)))
          (complex_period_condition.extended_residue_parameter P sc.n projective_residue_finset (fun i => some (projective_residue_finset i)) (Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r))
            (fun _ => (scale_threshold β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => ResidueMeasure_9.inv_mem_and_exists_lift h η β r h_loc_23096) E)
          (complex_period_condition.projective_reduction_1 (P : ℕ) (0, 1)) : (w.core P).W'.M.F))
        ((1 : ℝ≥0) • complex_period_condition.marked_fiber_observable P sc.n (fun φ l => (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 (φ, l)).concatenate_intervals h η) E (some 0)) ≤
      (C * prime_power_residue_family_condition.neg_mul_error_bound sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
  obtain ⟨c₄, h₄⟩ := PrimeMeasure_4.exists_measure_scale_constant
  obtain ⟨c₁, h₁⟩ := PrimeMeasure_4.prime_scale_measure_estimate
  obtain ⟨c₆, h₆⟩ := PrimeMeasure_4.finite_family_scale_estimate_1
  refine ⟨max c₄ (max c₁ c₆), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc h_loc_23096 hN h_le_8075 hst hle hoff
  have h_loc_3093 := h_le_8075.mono (le_max_left c₄ (max c₁ c₆))
  have hR₁ := h_le_8075.mono ((le_max_left c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  have h_loc_15006 := h_le_8075.mono ((le_max_right c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  obtain ⟨h_mem_530, h_loc_10353, h_le_6180⟩ := h₆ hN h_loc_15006 hst hle hoff
  refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall (ω := sc.ω) fun P hP => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have h_le_1176 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  obtain ⟨h_loc_13194, -, -, -, -, h_loc_25213, hlo_101⟩ := h₄ hN h_loc_3093 P hP
  obtain ⟨hcard, exists_ad_nilpotent_eigenvector_of_row_pairings, ℓ, h_arg_3908, hℓ⟩ := PrimeMeasure_4.projective_residue_zero_and_exists P h_le_1176
  choose L h_le_3234 h_ne_zero_1086 hLc h_arg_1927 using h₁ hN hR₁ hst hle hoff P hP
  have hr : 1 ≤ r := hN.one_le_rank
  have hη : 0 < η := hN.inv_sq_pos
  have hh : 0 < h := hN.h_pos
  have h_loc_11090 : 0 ≤ scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
  have h_loc_24557 : ∀ α, (L α).a = Real.toNNReal (scale_by_seven_fifths h) := fun α => by rw [← h_le_3234 α, Real.toNNReal_coe]
  have hX : real_place_factor (P : ℕ) (Finset.univ.image fun i : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset i)))
        (complex_period_condition.extended_residue_parameter P sc.n projective_residue_finset (fun i => some (projective_residue_finset i)) (Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r))
          (fun _ => (scale_threshold β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => ResidueMeasure_9.inv_mem_and_exists_lift h η β r h_loc_23096) E)
        (complex_period_condition.projective_reduction_1 (P : ℕ) (0, 1)) =
      real_place_factor (P : ℕ) (Finset.univ.image fun i : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset i)))
        (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun b => optional_residue_weight (w.sys P h_le_1176) sc.n ((L b).a • DiscreteScaleBounds.sign_order_of_bounds (coordinates_of_weight_operator β r) (L b).b (L b).c)
          (fun o l => E o (b, l)) (ℓ v)) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some 0)) := by
    rw [PrimeMeasure_4.nonnegative_family_event_bound P h_le_1176 _ _ _ _ h_mem_530 hE ℓ hℓ, exists_ad_nilpotent_eigenvector_of_row_pairings]
    simp only [PrimeMeasure_4.normalized_residue_weight hr, h_loc_24557, h_ne_zero_1086, hLc]
  have dimension_eq := PrimeMeasure_4.three_point_fiber_bound (w.sys P h_le_1176) w.exists_int_of_linear_tests sc.one_le_parameter h_le_1176 h_loc_13194 L hcard ℓ h_arg_3908
    (fun b j μ hμ => h_arg_1927 b j μ hμ) hE (some 0)
  rw [← hX] at dimension_eq
  simp only [h_loc_24557, h_ne_zero_1086, hLc, Real.coe_toNNReal _ h_loc_11090] at dimension_eq
  have hK : (prime_power_fiber_scaling_finset_sum Finset.univ fun b => optional_residue_weight (w.sys P h_le_1176) sc.n
        (PrimePolynomialMeasure.sign_order_data_of_two_families (coordinates_of_weight_operator β r) (scale_by_seven_fifths h) ((h_loc_23096 b).concatenate_intervals h η) (RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * h_loc_23096 b j k) h η))
        (fun o l => E o (b, l)) (some 0)) =
      complex_period_condition.marked_fiber_observable (w := w) P sc.n (fun b => PrimePolynomialMeasure.sign_order_data_of_two_families (coordinates_of_weight_operator β r) (scale_by_seven_fifths h) ((h_loc_23096 b).concatenate_intervals h η)
        (RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * h_loc_23096 b j k) h η)) E (some 0) := by
    unfold complex_period_condition.marked_fiber_observable
    rw [dif_pos h_le_1176]
  rw [hK] at dimension_eq
  have polynomial_data_16 := PrimeMeasure_4.sign_order_perturbation_bound (w := w) P _ (fun φ l => (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 (φ, l)).concatenate_intervals h η)
    h_loc_10353 h_le_6180 ((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r))⁻¹) (by positivity : (0 : ℝ) ≤ 10 * η)
    (fun φ l j μ => PrimeMeasure_4.scale_certificate_comparison hN hle hoff φ l j μ) hE
  rw [one_smul]
  refine (dist_triangle _ (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r))⁻¹) •
    complex_period_condition.marked_fiber_observable (w := w) P sc.n (fun b => PrimePolynomialMeasure.sign_order_data_of_two_families (coordinates_of_weight_operator β r) (scale_by_seven_fifths h) ((h_loc_23096 b).concatenate_intervals h η)
      (RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * h_loc_23096 b j k) h η)) E (some 0)) _).trans ?_
  refine (add_le_add ((PrimeMeasure_4.uniformization_distance_bound P _ _ _).trans
    (mul_le_mul_of_nonneg_left dimension_eq (by positivity))) polynomial_data_16).trans ?_
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by
    have : 1 ≤ scale_threshold β r := by unfold scale_threshold; omega
    exact_mod_cast this
  have hA : (0 : ℝ) < 3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) := by unfold scale_by_seven_fifths; positivity
  have height_affine_pair_le : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  rw [height_affine_pair_le]
  have h_loc_2935 : Fintype.card (AdmissibleScale Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (coordinates_of_weight_operator β r + 1) := by
    simp [AdmissibleScale, Fintype.card_prod]
  have h_le_2943 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by
    rw [h_loc_2935]
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have first_period_eq : (0 : ℝ) ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) := Nat.cast_nonneg _
  have h_loc_10984 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ ((Fintype.card (AdmissibleScale Φ β r) : ℝ) + 1) *
      Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (AdmissibleScale Φ β r)) with h0 | hpos
    · rw [h0]; simp
    · have h1 : (1 : ℝ) ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by exact_mod_cast hpos
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_one] at h2
      nlinarith
  have hs0 : 0 ≤ Real.sqrt (PrimePolynomialMeasure.prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) := Real.sqrt_nonneg _
  have h_mem_1607 : 0 ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) := Real.sqrt_nonneg _
  have shifted_commutator_sandwich_eq_zero : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (PrimePolynomialMeasure.prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) ≤
      ((Fintype.card (AdmissibleScale Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) *
        Real.sqrt (PrimePolynomialMeasure.prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) :=
    mul_le_mul_of_nonneg_right (h_le_2943.trans h_loc_10984) hs0
  have mul_106 : ((Fintype.card (AdmissibleScale Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) *
        Real.sqrt (PrimePolynomialMeasure.prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) ≤
      Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * (3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ))) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlo_101 h_mem_1607]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ))⁻¹ *
      ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (PrimePolynomialMeasure.prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n)) ≤
      prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) / 2 := by
    rw [inv_mul_le_iff₀ hA]
    nlinarith [shifted_commutator_sandwich_eq_zero, mul_106]
  have h_loc_2938 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.hundred_le_thirtieth_power]) (by norm_num)
  have frame_sub_ne_zero : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (le_trans (by norm_num) h_le_1176)
  have hx0 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have le_theta_1 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ r * Θ := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (AdmissibleScale Φ β r) : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ))) ≤
      Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by
    rw [Real.sqrt_mul first_period_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt le_theta_1) h_mem_1607
  have scaled_product_le_scaled_sq := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 10 * η)
  have connected_invariant_open_comparison := mul_le_mul_of_nonneg_right h_loc_2938 h_mem_1607
  nlinarith [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, h_mem_1607, frame_sub_ne_zero]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.BoundedDegreeZeros
