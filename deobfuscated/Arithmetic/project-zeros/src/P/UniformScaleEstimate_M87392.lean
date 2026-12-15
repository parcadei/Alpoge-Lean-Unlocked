module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ProjectiveResidueClass_M50558
public import P.ScaleBoundSmul_M73232
public import P.OneLeUltrascaleHeight_M79337
public import P.FiltrationLevelSmul_M51800
public import P.WeightedPairApproximation_M48809
public import P.HeightBoundOfDegreewiseEstimate_M71475
public import P.ProjectiveValueComparison_M47090
public import P.DistNnrealSmul_M46865

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem denominator_growth_mono {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : denominator_growth_condition K Q) (hK : K' ≤ K) :
    denominator_growth_condition K' Q := by
  intro i
  refine le_trans ?_ (h i)
  apply Finset.sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem error_bound_two_le_three_1 {sc : RationalUltrascale} (hT : (100 : ℝ) ^ 27 ≤ sc.T) : 45 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) = 100 ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (42 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) := by rw [h1] at h2; linarith
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  have e2 : -((1 / 3 : ℝ) ^ 3) = -((1 / 3 : ℝ) ^ 2) + 2 / 27 := by norm_num
  rw [e2, Real.rpow_add adj_101]
  have h4 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 2)) := by positivity
  nlinarith

open Classical in
theorem uniform_scale_estimate : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.InvariantPairApproximation sc (Q i) a) (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q), siegel_uniformization_1 B →
      sc.ω.hol_101 (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ sc.n)),
        prime_power_residue_condition_1 sc.τ E (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.map_105 P ((siegel_family_average ϖ R fun v => siegel_family_of_pair_approximations (κ := κ) J v).Y B))
          ((w.core P).exi_102 (ϖ⁻¹ • real_place_factor (P : ℕ) (projective_residues_1 P) (fun x => (ϖ * bounded_weighted_family_estimate (faithful_killing_representation (projective_residue_class P x))) •
            prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
              optional_residue_weight (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (faithful_killing_representation (projective_residue_class P x))) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem P (some 0)))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  obtain ⟨isa_101, hA⟩ := PrimeMeasureProduct.denominator_growth_of_scale
  obtain ⟨coordinate_transform, hB⟩ := PrimeMeasureBound.exists_triple_scale_exponent
  obtain ⟨tot_100, hC⟩ := ModularFilterBounds.exists_uniform_residue_scale_exponent
  obtain ⟨continuous_dbar_norm_sq_sum, h_loc_9630⟩ := ResidueLogParameters.uniform_scale_window_estimate
  refine ⟨0, max (max isa_101 coordinate_transform) (max (max tot_100 continuous_dbar_norm_sq_sum) 30), ?_⟩
  intro w sc g h_le_4956 Θ hΘ h_loc_18456 κ m hm1 h_loc_10017 h_loc_6687 ϖ R h_le_632 h_loc_6679 h_loc_5338 h_loc_22470 Q _ h_loc_10926 exh_100 a J B h_ne_zero_1238
  have h_loc_24499 : isa_101 ≤ max (max isa_101 coordinate_transform) (max (max tot_100 continuous_dbar_norm_sq_sum) 30) := le_trans (le_max_left _ _) (le_max_left _ _)
  have h_loc_13642 : coordinate_transform ≤ max (max isa_101 coordinate_transform) (max (max tot_100 continuous_dbar_norm_sq_sum) 30) := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_loc_19548 : tot_100 ≤ max (max isa_101 coordinate_transform) (max (max tot_100 continuous_dbar_norm_sq_sum) 30) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have h_ne_zero_817 : continuous_dbar_norm_sq_sum ≤ max (max isa_101 coordinate_transform) (max (max tot_100 continuous_dbar_norm_sq_sum) 30) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have h_loc_2626 : 30 ≤ max (max isa_101 coordinate_transform) (max (max tot_100 continuous_dbar_norm_sq_sum) 30) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have h_le_419 : ∀ c' ≤ max (max isa_101 coordinate_transform) (max (max tot_100 continuous_dbar_norm_sq_sum) 30), Θ ^ c' ≤ sc.T := fun c' h =>
    (pow_le_pow_right₀ h_le_5806 h).trans h_loc_18456
  have hβ : sc.T ^ (max (max isa_101 coordinate_transform) (max (max tot_100 continuous_dbar_norm_sq_sum) 30)) ≤ g.β := h_le_4956.log_terms_le_fractional_powers.2.2.2.1
  have h_loc_8098 : 1 ≤ g.β * sc.T := by
    have h1 : 1 ≤ sc.T ^ (max (max isa_101 coordinate_transform) (max (max tot_100 continuous_dbar_norm_sq_sum) 30)) := one_le_pow₀ (by linarith)
    nlinarith
  have h_le_3714 : ∀ c' ≤ max (max isa_101 coordinate_transform) (max (max tot_100 continuous_dbar_norm_sq_sum) 30), denominator_growth_condition ((g.β * sc.T) ^ c') Q := fun c' h =>
    denominator_growth_mono h_loc_10926 (pow_le_pow_right₀ h_loc_8098 h)
  have h_loc_9177 := hA w sc g (h_le_4956.mono h_loc_24499) Θ hΘ (h_le_419 isa_101 h_loc_24499) κ m hm1 h_loc_10017 h_loc_6687 Q (h_le_3714 isa_101 h_loc_24499) exh_100 a J B h_ne_zero_1238
  have h_loc_20242 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_le_335 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ 1 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_loc_9814 := hB w sc g (h_le_4956.mono h_loc_13642) ϖ R h_le_632 h_loc_6679 h_loc_5338 h_loc_22470
    (fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (siegel_family_of_pair_approximations (κ := κ) J (marked_fiber_triple i))) h_loc_20242 h_le_335
    (fun i => hC w sc g (h_le_4956.mono h_loc_19548) Θ hΘ (h_le_419 tot_100 h_loc_19548) κ m hm1 h_loc_10017 h_loc_6687 ϖ R h_le_632 h_loc_5338 Q a J (marked_fiber_triple i))
    (fun i => h_loc_9630 w sc g (h_le_4956.mono h_ne_zero_817) Θ hΘ (h_le_419 continuous_dbar_norm_sq_sum h_ne_zero_817) κ m hm1 h_loc_10017 h_loc_6687 ϖ R h_le_632 h_loc_6679 h_loc_5338 h_loc_22470 Q
      (h_le_3714 continuous_dbar_norm_sq_sum h_ne_zero_817) exh_100 a J (marked_fiber_triple i)) le_rfl B h_ne_zero_1238
  have h_le_8472 : (100 : ℝ) ^ 27 ≤ sc.T :=
    le_trans (pow_le_pow_left₀ (by norm_num) hΘ 27) (h_le_419 27 (by omega))
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ (indexed_polynomial_family_parameter_condition.hol_101.eve_100 _ h_loc_9177 h_loc_9814) (by norm_num) fun P _ hP => ?_
  obtain ⟨hL, hC'⟩ := hP
  intro h7 E hE
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have eva_108 : ∀ k : ℕ, 0 < k → k < (P : ℕ) → ((k : ℕ) : (ZMod (P : ℕ))) ≠ 0 := fun k hk ultrafilter_prime_weight h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have hlo_156 : (1 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast eva_108 1 (by norm_num) (by omega)
  have h_le_6587 : (2 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast eva_108 2 (by norm_num) (by omega)
  have h21 : (2 : (ZMod (P : ℕ))) ≠ 1 := fun h => hlo_156 (by linear_combination h)
  have h_le_4115 : (-2 : (ZMod (P : ℕ))) ≠ -1 := fun h => hlo_156 (by linear_combination -h)
  let uniform_arithmetic_bounds : marked_geometric_fiber → (w.core P).W'.M.F := fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
    optional_residue_weight (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) v
  let y : Fin 3 → (w.core P).W'.M.F := fun i => bounded_weighted_family_estimate (marked_fiber_triple i) • uniform_arithmetic_bounds (marked_fiber_triple i)
  let complex_valuation_condition : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun x => (ϖ * bounded_weighted_family_estimate (faithful_killing_representation (projective_residue_class (P : ℕ) x))) • uniform_arithmetic_bounds (faithful_killing_representation (projective_residue_class (P : ℕ) x))
  let z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun u =>
    if u = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 0 else if u = ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 1 else ϖ • y 2
  have hbase : ∀ i : Fin 3, marked_fiber_triple i = faithful_killing_representation (![2, 1, 0] i) := by
    intro i
    fin_cases i <;> rfl
  have h_loc_8932 : ∀ v : marked_geometric_fiber, (bounded_weighted_family_estimate v : ℝ) ≤ 4 := by
    intro v
    cases v <;> norm_num [bounded_weighted_family_estimate]
  have hy0 : ∀ i, (y i).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro i
    show (bounded_weighted_family_estimate (marked_fiber_triple i) • uniform_arithmetic_bounds (marked_fiber_triple i)).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.residue_weight_eq_succ, hbase i,
      show (uniform_arithmetic_bounds (faithful_killing_representation (![2, 1, 0] i))).mul_volume_ball_le_lintegral_of_circle_average = 0 from (hL h7 E hE (![2, 1, 0] i)).2, mul_zero]
  have h_loc_8439 : z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 0 := by simp [z']
  have coordinate_height_bound_one : z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 1 := by simp [z', hlo_156]
  have hz2 : z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 2 := by simp [z', h_le_6587, h21]
  have hc := hC' h7 y z' hy0 h_loc_8439 coordinate_height_bound_one hz2
  have h_loc_7368 : projective_residue_class (P : ℕ) ((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 0 := by simp [projective_residue_class, faithful_killing_representation, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
  have h_le_812 : projective_residue_class (P : ℕ) ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 1 := by simp [projective_residue_class, faithful_killing_representation, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, h_le_4115]
  have h_loc_22678 : projective_residue_class (P : ℕ) OnePoint.infty = 2 := by simp [projective_residue_class, faithful_killing_representation, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
  have h_loc_2849 := ExtendedRiemannHypothesis_1.complex_period_condition.projective_value_comparison (P : ℕ) hP2 complex_valuation_condition z'
    (by rw [hz2]; simp only [complex_valuation_condition, h_loc_7368, y, mul_smul]; rfl)
    (by rw [coordinate_height_bound_one]; simp only [complex_valuation_condition, h_le_812, y, mul_smul]; rfl)
    (by rw [h_loc_8439]; simp only [complex_valuation_condition, h_loc_22678, y, mul_smul]; rfl)
  have size_le_theta_pow : projective_residues_1 (P : ℕ) = {((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), OnePoint.infty} := by
    ext x
    simp only [projective_residues_1, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      fin_cases v <;> simp [faithful_killing_representation, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [faithful_killing_representation, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]⟩
      · exact ⟨1, by simp [faithful_killing_representation, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]⟩
      · exact ⟨2, by simp [faithful_killing_representation, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]⟩
  have h_loc_2501 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some 0) = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) := by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
  have h_ne_zero_1094 : (ϖ : ℝ≥0) ≠ 0 := by
    intro h
    have : (ϖ : ℝ) = 0 := by rw [h]; rfl
    linarith
  have hinv : ϖ⁻¹ = (3 : ℝ≥0) * (3 * ϖ)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  show dist (w.A.map_105 P ((3 : ℝ≥0) • (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R
      fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (siegel_family_of_pair_approximations (κ := κ) J (marked_fiber_triple i))).Y B))
    ((w.core P).exi_102 (ϖ⁻¹ • real_place_factor (P : ℕ) (projective_residues_1 (P : ℕ)) complex_valuation_condition (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some 0)))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3
  rw [size_le_theta_pow, h_loc_2501, ← h_loc_2849, hinv, mul_smul, Core.map_nnreal_smul, DenseRationalPlaceSystem.map_to_residue_field_smul_2, ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure.dist_nnreal_smul]
  have outside_exceptional_primes : ∀ i : Fin 3, dist (w.A.map_105 P ((Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (siegel_family_of_pair_approximations (κ := κ) J (marked_fiber_triple i))).Y B))
      ((w.core P).exi_102 (y i)) ≤ 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
    intro i
    show dist (w.A.map_105 P (bounded_weighted_family_estimate (marked_fiber_triple i) • (siegel_family_of_pair_approximations (κ := κ) J (marked_fiber_triple i)).Y B))
      ((w.core P).exi_102 (bounded_weighted_family_estimate (marked_fiber_triple i) • uniform_arithmetic_bounds (marked_fiber_triple i))) ≤ 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 2
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, Core.map_nnreal_smul, ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure.dist_nnreal_smul, hbase i]
    have h := (hL h7 E hE (![2, 1, 0] i)).1
    exact mul_le_mul (h_loc_8932 _) h dist_nonneg (by norm_num)
  rw [Fin.sum_univ_three] at hc
  have h_loc_21707 := error_bound_two_le_three_1 h_le_8472
  have hlo_200 := outside_exceptional_primes 0
  have level_ne_one := outside_exceptional_primes 1
  have exc_100 := outside_exceptional_primes 2
  push_cast
  linarith

end ExtendedRiemannHypothesis_1.Filter
