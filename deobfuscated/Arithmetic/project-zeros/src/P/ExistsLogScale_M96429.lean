module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.InvariantPairMidpoint_M57808

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

private theorem window_support_interval {A : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.AffineRelationSystem m k₀ k₁) {h η : ℝ} (hh : h ≠ 0)
    (hη : η ≠ 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) (eva_108 : A.concatenate_intervals h η j μ ≠ 0) :
    μ ∈ Set.Icc (|h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)))
      (|h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) := by
  set K : ℝ := |(k₀ : ℝ)| + |(k₁ : ℝ)| + 1 with hK
  have hne' : A j (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
    intro h0
    apply eva_108
    simp only [RootEnumerationCertificate.concatenate_intervals, hμ, ↓reduceIte, h0]
  have hk := hA.2.2.2 j _ hne'
  set x := Real.log (μ / h) / η with hx
  have hc1 : ((⌈x⌉ : ℤ) : ℝ) < x + 1 := Int.ceil_lt_add_one x
  have nor_101 : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
  have matrix_comparison_of_local_data : ((k₀ : ℤ) : ℝ) ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hk.1
  have val_151 : ((⌈x⌉ - 1 : ℤ) : ℝ) < ((k₁ : ℤ) : ℝ) := by exact_mod_cast hk.2
  push_cast at matrix_comparison_of_local_data val_151
  have hxK : |x| ≤ K := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (k₀ : ℝ), abs_nonneg (k₁ : ℝ)]
    · linarith [le_abs_self (k₁ : ℝ), abs_nonneg (k₀ : ℝ)]
  have exh_100 : Real.log (μ / |h|) = x * η := by
    rw [hx, div_mul_cancel₀ _ hη, ← Real.log_abs (μ / h), abs_div, abs_of_pos hμ]
  have hL : |Real.log (μ / |h|)| ≤ K * |η| := by
    rw [exh_100, abs_mul]
    exact mul_le_mul_of_nonneg_right hxK (abs_nonneg η)
  rw [abs_le] at hL
  have log_height_linear_family : 0 < |h| := abs_pos.mpr hh
  have hy : 0 < μ / |h| := div_pos hμ log_height_linear_family
  have h1 : Real.exp (-(K * |η|)) ≤ μ / |h| := by
    rw [← Real.le_log_iff_exp_le hy]; exact hL.1
  have h2 : μ / |h| ≤ Real.exp (K * |η|) := by
    rw [← Real.log_le_iff_le_exp hy]; exact hL.2
  constructor
  · rw [le_div_iff₀ log_height_linear_family] at h1; linarith
  · rw [div_le_iff₀ log_height_linear_family] at h2; linarith

private theorem measurable_concatenate_intervals (A : RootEnumerationCertificate) (h η : ℝ) (j : ℕ) : Measurable (A.concatenate_intervals h η j) := by
  unfold RootEnumerationCertificate.concatenate_intervals
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable (fun t : ℤ => A j (t - 1))).comp
    ((((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)).ceil)

private theorem concatenate_intervals_degenerate (A : RootEnumerationCertificate) {h η : ℝ} (hz : h = 0 ∨ η = 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    A.concatenate_intervals h η j μ = A j (-1) := by
  unfold RootEnumerationCertificate.concatenate_intervals
  rw [ite_eq_left_iff.mpr (fun h => absurd hμ h)]
  rcases hz with rfl | rfl <;> simp

private theorem window_pair_measure_comparison {A B : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.AffineRelationSystem m k₀ k₁) (hB : B.AffineRelationSystem m k₀ k₁)
    (h η : ℝ) (n : ℕ) : 0 ≤ prime_power_residue_family_condition.weight_pair_discrepancy n (A.concatenate_intervals h η) (B.concatenate_intervals h η) := by
  have h_le_3549 : ∀ (C : RootEnumerationCertificate), C.AffineRelationSystem m k₀ k₁ → ∀ j μ, (C.concatenate_intervals h η j μ : ℝ) ≤ 1 := by
    intro C hC j μ
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · exact_mod_cast hC.2.1 j _
    · simp
  have key : ∀ j, 2 * ∫ μ in Set.Ioi (0 : ℝ), (A.concatenate_intervals h η j μ : ℝ) * B.concatenate_intervals h η j μ / μ ≤
      (∫ μ in Set.Ioi (0 : ℝ), (A.concatenate_intervals h η j μ : ℝ) * A.concatenate_intervals h η j μ / μ) +
        ∫ μ in Set.Ioi (0 : ℝ), (B.concatenate_intervals h η j μ : ℝ) * B.concatenate_intervals h η j μ / μ := by
    intro j
    by_cases hz : h = 0 ∨ η = 0
    · have e : ∀ C D : RootEnumerationCertificate, ∫ μ in Set.Ioi (0 : ℝ), (C.concatenate_intervals h η j μ : ℝ) * D.concatenate_intervals h η j μ / μ =
          ((C j (-1) : ℝ) * D j (-1)) * ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ := by
        intro C D
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
        simp only [concatenate_intervals_degenerate C hz j μ hμ, concatenate_intervals_degenerate D hz j μ hμ]
        ring
      rw [e A B, e A A, e B B]
      have hI : 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ :=
        setIntegral_nonneg measurableSet_Ioi fun μ hμ => inv_nonneg.mpr (le_of_lt hμ)
      nlinarith [mul_nonneg (sq_nonneg ((A j (-1) : ℝ) - B j (-1))) hI]
    · rw [not_or] at hz
      obtain ⟨hh, hη⟩ := hz
      set a0 : ℝ := |h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) with ha0
      set exi_122 : ℝ := |h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|) with analytic_polynomial_condition_of_special_linear
      have h_lt_1039 : 0 < a0 := mul_pos (abs_pos.mpr hh) (Real.exp_pos _)
      have hint : ∀ C D : RootEnumerationCertificate, C.AffineRelationSystem m k₀ k₁ → D.AffineRelationSystem m k₀ k₁ →
          IntegrableOn (fun μ => (C.concatenate_intervals h η j μ : ℝ) * D.concatenate_intervals h η j μ / μ) (Set.Ioi 0) := by
        intro C D hC hD
        have hg : Integrable ((Set.Icc a0 exi_122).indicator fun _ => a0⁻¹) (volume.restrict (Set.Ioi (0 : ℝ))) :=
          ((continuousOn_const (c := a0⁻¹)).integrableOn_Icc.integrable_indicator measurableSet_Icc).restrict
        refine hg.mono' ?_ ?_
        · exact ((((measurable_concatenate_intervals C h η j).coe_nnreal_real).mul
            ((measurable_concatenate_intervals D h η j).coe_nnreal_real)).div measurable_id).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
          have hμ' : (0 : ℝ) < μ := hμ
          by_cases hc : C.concatenate_intervals h η j μ = 0
          · simp only [hc, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr h_lt_1039.le) μ
          · have hmem := window_support_interval hC hh hη j μ hμ' hc
            rw [Set.indicator_of_mem hmem]
            have uniform_point_valuation_bound : (0 : ℝ) ≤ C.concatenate_intervals h η j μ := NNReal.coe_nonneg _
            have hdn : (0 : ℝ) ≤ D.concatenate_intervals h η j μ := NNReal.coe_nonneg _
            have hc1 := h_le_3549 C hC j μ
            have exists_normalized_moment_derivative := h_le_3549 D hD j μ
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg uniform_point_valuation_bound hdn) hμ'.le)]
            calc (C.concatenate_intervals h η j μ : ℝ) * D.concatenate_intervals h η j μ / μ ≤ 1 / μ :=
                  div_le_div_of_nonneg_right (by nlinarith) hμ'.le
              _ ≤ 1 / a0 := one_div_le_one_div_of_le h_lt_1039 hmem.1
              _ = a0⁻¹ := one_div a0
      have hAB := hint A B hA hB
      rw [← integral_add (hint A A hA hA) (hint B B hB hB), ← integral_const_mul]
      refine setIntegral_mono_on (hAB.const_mul 2) ((hint A A hA hA).add (hint B B hB hB))
        measurableSet_Ioi fun μ hμ => ?_
      have hμ' : (0 : ℝ) < μ := hμ
      have e : (A.concatenate_intervals h η j μ : ℝ) * A.concatenate_intervals h η j μ / μ + (B.concatenate_intervals h η j μ : ℝ) * B.concatenate_intervals h η j μ / μ -
          2 * ((A.concatenate_intervals h η j μ : ℝ) * B.concatenate_intervals h η j μ / μ) =
          ((A.concatenate_intervals h η j μ : ℝ) - B.concatenate_intervals h η j μ) ^ 2 / μ := by
        field_simp
        ring
      have : 0 ≤ ((A.concatenate_intervals h η j μ : ℝ) - B.concatenate_intervals h η j μ) ^ 2 / μ := div_nonneg (sq_nonneg _) hμ'.le
      linarith
  unfold prime_power_residue_family_condition.weight_pair_discrepancy profile_comparison
  have hs := Finset.sum_le_sum (s := Finset.range n) fun j _ => key j
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  linarith

private def combine_root_certificates (A B : RootEnumerationCertificate) : RootEnumerationCertificate := (1 / 2 : ℝ≥0) • (A + B)

private theorem average_preserves_affine_relations {A B : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.AffineRelationSystem m k₀ k₁) (hB : B.AffineRelationSystem m k₀ k₁) :
    (combine_root_certificates A B).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨hA1, hA2, complex_derivative_eq, matrix_differential_eq⟩ := hA
  obtain ⟨hB1, submodule_independence, finite_module_eq, finsupp_identity⟩ := hB
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · intro i j hij
    simp only [combine_root_certificates, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hA1 k hij) (hB1 k hij)) (by positivity)
  · simp only [combine_root_certificates, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have h1 := hA2 j k
    have h2 := submodule_independence j k
    calc (1 / 2 : ℝ≥0) * (A j k + B j k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = 1 := by norm_num
  · simp [combine_root_certificates, complex_derivative_eq j k hj, finite_module_eq j k hj]
  · by_cases ha : A j k = 0
    · have hb : B j k ≠ 0 := by
        intro hb
        apply eva_108
        simp [combine_root_certificates, ha, hb]
      exact finsupp_identity j k hb
    · exact matrix_differential_eq j k ha

private theorem window_average_eq_half_sum (A B : RootEnumerationCertificate) (h η : ℝ) :
    (combine_root_certificates A B).concatenate_intervals h η = (1 / 2 : ℝ≥0) • (A.concatenate_intervals h η + B.concatenate_intervals h η) := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, combine_root_certificates, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem exists_log_scale {T lo U : ℝ} {q : ℕ} (hq : q ≠ 0) (hT : (10 : ℝ) ^ 5000 ≤ T)
    (hlo : lo + 30 * Real.log T ≤ U) (h_mem_2319 : Real.log q + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  have he : Real.exp 1 ≤ T := by
    have : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 := by
      calc (3 : ℝ) ≤ 10 := by norm_num
        _ = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (this.le.trans h3).trans hT
  have h_loc_3903 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le adj_101]; exact he
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have h_ne_zero_1243 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ pol_110
  set X : ℝ := max (Real.exp lo) ((q : ℝ) * T ^ 10) with hX
  have hX1 : 1 ≤ X := le_trans (one_le_mul_of_one_le_of_one_le tangent_size_one_of_height_axioms h_ne_zero_1243) (le_max_right _ _)
  have h_loc_24386 : 0 < X := by linarith
  refine ⟨⌈X⌉₊, ?_, ?_, ?_, ?_⟩
  · exact (Nat.ceil_pos.mpr h_loc_24386).ne'
  · exact le_trans (le_max_right _ _) (Nat.le_ceil X)
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos lo) (le_max_left _ _)
      _ ≤ Real.log ⌈X⌉₊ := Real.log_le_log h_loc_24386 (Nat.le_ceil X)
  · have hc : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
      have := Nat.ceil_lt_add_one h_loc_24386.le
      linarith
    have hcpos : (0 : ℝ) < ⌈X⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr h_loc_24386
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_diff_62 : Real.log X ≤ max lo (Real.log q + 10 * Real.log T) := by
      rcases le_total (Real.exp lo) ((q : ℝ) * T ^ 10) with hm | hm
      · rw [hX, max_eq_right hm, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        exact le_max_right _ _
      · rw [hX, max_eq_left hm, Real.log_exp]
        exact le_max_left _ _
    calc Real.log ⌈X⌉₊ ≤ Real.log (2 * X) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) h_loc_24386.ne'
      _ ≤ U := by
        rcases le_total lo (Real.log q + 10 * Real.log T) with hm | hm
        · rw [max_eq_right hm] at h_diff_62; linarith
        · rw [max_eq_left hm] at h_diff_62; linarith

private theorem sqrt_scale_error_le_remainder {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) :
    Real.sqrt (2 / sc.T + prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2 / 50) ≤ o₁ sc := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  set u : ℝ := o₁ sc with hu
  have hu0 : 0 ≤ u := by rw [hu, o₁, prime_power_residue_family_condition.neg_mul_error_bound]; positivity
  have h_le_4976 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ u := by
    rw [hu, o₁, prime_power_residue_family_condition.neg_mul_error_bound, prime_power_residue_family_condition.neg_mul_error_bound]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_6587 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by rw [prime_power_residue_family_condition.neg_mul_error_bound]; positivity
  have hs : (10 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) adj_101.le]
    calc (10 : ℝ) ^ 2 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  have hs0 : 0 < Real.sqrt sc.T := by linarith
  have hu2 : (Real.sqrt sc.T)⁻¹ ≤ u ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg adj_101.le, hu, o₁, prime_power_residue_family_condition.neg_mul_error_bound, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hTs : sc.T = Real.sqrt sc.T * Real.sqrt sc.T := (Real.mul_self_sqrt adj_101.le).symm
  have h_loc_20011 : 2 / sc.T ≤ u ^ 2 / 2 := by
    rw [hTs, div_le_iff₀ (by positivity)]
    have : 2 ≤ u ^ 2 / 2 * Real.sqrt sc.T * Real.sqrt sc.T := by
      have h1 : 1 ≤ u ^ 2 * Real.sqrt sc.T := by
        rw [inv_le_iff_one_le_mul₀ hs0] at hu2
        linarith [mul_comm (u ^ 2) (Real.sqrt sc.T)]
      nlinarith
    linarith
  have hsq : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h_le_6587 h_le_4976 2
  calc Real.sqrt (2 / sc.T + prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2 / 50) ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
    _ = u := Real.sqrt_sq hu0

private theorem sqrt_sum_shifted_squares_le {σ : Type} [Fintype σ] {d : σ → ℝ} {exists_continuous_polynomial_divided_difference κ : ℝ} (hd : ∀ α, 0 ≤ d α) (h_diff_20 : 0 ≤ exists_continuous_polynomial_divided_difference)
    (hκ : 0 ≤ κ) (hs : ∑ α, d α ≤ Fintype.card σ * exists_continuous_polynomial_divided_difference ^ 2) :
    Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ (exists_continuous_polynomial_divided_difference + κ) * Real.sqrt (Fintype.card σ) := by
  set M : ℝ := (Fintype.card σ : ℝ) with h_arg_5284
  have first_period_eq : 0 ≤ M := Nat.cast_nonneg _
  have hsq : ∀ α, Real.sqrt (d α) ^ 2 = d α := fun α => Real.sq_sqrt (hd α)
  have hcs : (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : σ => (1 : ℝ)) (fun α => Real.sqrt (d α))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsq] at this
    simpa [h_arg_5284] using this
  have hS0 : 0 ≤ ∑ α, Real.sqrt (d α) := Finset.sum_nonneg fun α _ => Real.sqrt_nonneg _
  have h_loc_17797 : ∑ α, Real.sqrt (d α) ≤ M * exists_continuous_polynomial_divided_difference := by
    have h2 : (∑ α, Real.sqrt (d α)) ^ 2 ≤ (M * exists_continuous_polynomial_divided_difference) ^ 2 := by
      calc (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := hcs
        _ ≤ M * (M * exists_continuous_polynomial_divided_difference ^ 2) := mul_le_mul_of_nonneg_left hs first_period_eq
        _ = (M * exists_continuous_polynomial_divided_difference) ^ 2 := by ring
    nlinarith [h2, hS0, mul_nonneg first_period_eq h_diff_20]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∑ α, (Real.sqrt (d α) + κ) ^ 2 = ∑ α, d α + 2 * κ * ∑ α, Real.sqrt (d α) + M * κ ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, hsq, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, h_arg_5284]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun α _ => by ring
  have hle : ∑ α, (Real.sqrt (d α) + κ) ^ 2 ≤ ((exists_continuous_polynomial_divided_difference + κ) * Real.sqrt M) ^ 2 := by
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, mul_pow, Real.sq_sqrt first_period_eq]
    nlinarith [mul_le_mul_of_nonneg_left h_loc_17797 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ)]
  calc Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ Real.sqrt (((exists_continuous_polynomial_divided_difference + κ) * Real.sqrt M) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = (exists_continuous_polynomial_divided_difference + κ) * Real.sqrt M := Real.sqrt_sq (mul_nonneg (add_nonneg h_diff_20 hκ) (Real.sqrt_nonneg _))

theorem certificate_family_comparison : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ hle_112 : ℝ}
    (P' : σ → RootEnumerationCertificate) (exists_continuous_polynomial_divided_difference : ℝ),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ exists_continuous_polynomial_divided_difference → (∀ α, (P' α).AffineRelationSystem m k₀ k₁) →
    ∑ α, prime_power_residue_family_condition.weight_pair_discrepancy sc.n (root_window_weight h η P α) (root_window_weight h η P' α) ≤ Fintype.card σ * exists_continuous_polynomial_divided_difference ^ 2 →
    ∀ s : RationalBoxApproximation w sc h η P q D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η P' q D R o (ε + exists_continuous_polynomial_divided_difference + o₁ sc), s'.y = s.y := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ hle_112 P' exists_continuous_polynomial_divided_difference hT _ hSup hP bounded_integral_weighted_coeff _ _ _ _ _ _ _ h_mem_2319 hle_130 _ _
    hUT h_diff_20 hP' hsum s
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    have h := hle_130
    simp only [Nat.cast_zero, zero_add] at h
    exact h
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hcell : ∀ α, ∃ ζ : ResidueCellEstimate w sc (q α) ((P' α).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ := fun α =>
    (hSup (P' α) (hP' α)).2 (q α) (bounded_integral_weighted_coeff α) (by linarith [h_mem_2319 α])
  choose ζ' hζ' using hcell
  have h_loc_19040 : ∀ α, SquareCornerBounds (s.ζ α).toInv_100 (ζ' α).toInv_100
      (Real.sqrt (prime_power_residue_family_condition.weight_pair_discrepancy sc.n (root_window_weight h η P α) (root_window_weight h η P' α)) +
        Real.sqrt (2 / sc.T + prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2 / 50)) := by
    intro α X hX
    obtain ⟨Q, h_ne_zero_368, hQq, h_le_7345, h_loc_3196⟩ :=
      exists_log_scale (NeZero.ne (q α)) hT.1 hlo (h_mem_2319 α)
    have : NeZero Q := ⟨h_ne_zero_368⟩
    have h_le_8270 : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hM := hSup (combine_root_certificates (P α) (P' α)) (average_preserves_affine_relations (hP α) (hP' α))
    rw [window_average_eq_half_sum] at hM
    obtain ⟨MatrixParameterBounds⟩ := (hSup (P α) (hP α)).1 Q h_le_7345 h_le_8270
    obtain ⟨SiegelAnalyticHypotheses⟩ := (hSup (P' α) (hP' α)).1 Q h_le_7345 h_le_8270
    obtain ⟨coordinate_relation_set⟩ := hM.1 Q h_le_7345 h_le_8270
    obtain ⟨h_arg_13010, h_loc_3135⟩ := hM.2 (q α) (bounded_integral_weighted_coeff α) (by linarith [h_mem_2319 α])
    exact prime_power_residue_family_condition.invariant_pair_midpoint hQq h_loc_21966 hT MatrixParameterBounds SiegelAnalyticHypotheses coordinate_relation_set h_loc_3135 (s.good α) (hζ' α) hX
  have hpi := SquareCornerBounds.wei_100 (F := fun α => (s.ζ α).toInv_100) (F' := fun α => (ζ' α).toInv_100) h_loc_19040
  have hd : ∀ α, 0 ≤ prime_power_residue_family_condition.weight_pair_discrepancy sc.n (root_window_weight h η P α) (root_window_weight h η P' α) := fun α =>
    window_pair_measure_comparison (hP α) (hP' α) h η sc.n
  have h_loc_8506 : 0 ≤ Real.sqrt (2 / sc.T + prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2 / 50) := Real.sqrt_nonneg _
  have hsq := sqrt_sum_shifted_squares_le hd h_diff_20 h_loc_8506 hsum
  have hκ := sqrt_scale_error_le_remainder hT
  refine ⟨{ ζ := ζ', good := hζ', y := s.y, rat := s.rat, mab_100 := ?_ }, rfl⟩
  intro X hX
  have h1 := s.mab_100 X hX
  have h2 := hpi X hX
  have first_period_eq : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  calc dist (s.y.Y X) ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y X)
      ≤ dist (s.y.Y X) ((Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y X) +
        dist ((Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y X) ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y X) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ) + (exists_continuous_polynomial_divided_difference + Real.sqrt (2 / sc.T + prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2 / 50)) *
        Real.sqrt (Fintype.card σ) := add_le_add h1 (h2.trans hsq)
    _ ≤ (ε + exists_continuous_polynomial_divided_difference + o₁ sc) * Real.sqrt (Fintype.card σ) := by nlinarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction
