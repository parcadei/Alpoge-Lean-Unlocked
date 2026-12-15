module

public import P.NegMulErrorBound_M48366
public import P.BinarySumComm_M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.IntegrableFunctions_9

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

section Cone

variable {E : Type*} [MetricSpace E] [MetricCone E] [Had_100 E]

theorem local_test_eq_dist_zero_1 (p : E) : isi_100 p = dist p 0 := by
  rw [← dist_add_right_1 (0 : E) p, zero_box_add_1, dist_comm]

theorem local_size_add_le (p r : E) : isi_100 (p ⊞₂ r) ≤ isi_100 p + isi_100 r := by
  have h := dist_translate_scaled_sum p r (0 : E) 0
  rw [box_zero_eq_top] at h
  simpa only [← local_test_eq_dist_zero_1] using h

theorem abs_norm_sq_sub_le (p r : E) :
    |isi_100 p ^ 2 - isi_100 r ^ 2| ≤ dist p r * (isi_100 p + isi_100 r) := by
  have h : |isi_100 p - isi_100 r| ≤ dist p r := by
    rw [local_test_eq_dist_zero_1 p, local_test_eq_dist_zero_1 r]
    exact abs_dist_sub_le p r 0
  have e : isi_100 p ^ 2 - isi_100 r ^ 2 = (isi_100 p - isi_100 r) * (isi_100 p + isi_100 r) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right h (add_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _))

theorem bilinear_pair_error_le (f g Θ : E) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (matrix_family_bilinear_form (f ⊞₂ g) Θ - matrix_family_bilinear_form f Θ - matrix_family_bilinear_form g Θ) ∧
    |matrix_family_bilinear_form f (g ⊞₂ Θ) - matrix_family_bilinear_form f g - matrix_family_bilinear_form f Θ - (matrix_family_bilinear_form (f ⊞₂ g) Θ - matrix_family_bilinear_form f Θ - matrix_family_bilinear_form g Θ)| ≤
      dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) * (isi_100 ((f ⊞₂ g) ⊞₂ Θ) + isi_100 (f ⊞₂ (g ⊞₂ Θ))) / 2 := by
  have n1 := norm_add_sq_1 (f ⊞₂ g) Θ
  have h_loc_10995 := norm_add_sq_1 f g
  have power_growth_estimate_of_le_pow := norm_add_sq_1 f (g ⊞₂ Θ)
  have h_loc_19160 := norm_add_sq_1 g Θ
  have ist_101 := pairing_box_add_of_opposite ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have ite_101 := pairing_box_add_of_opposite f (f ⊞₂ g) Θ
  have e2 := ContinuousWeights.pairing_add_self f g
  have ite_102 := pairing_box_add_of_opposite (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have fou_104 := pairing_box_add_of_opposite (g ⊞₂ Θ) f g
  have finite_prime_condition_of_max_valuation_diff := ContinuousWeights.pairing_add_self g Θ
  have integral_polynomial_hypothesis_of_aux_conditions : matrix_family_bilinear_form Θ (g ⊞₂ Θ) = isi_100 Θ ^ 2 + matrix_family_bilinear_form Θ g := by
    rw [binary_sum_comm g Θ]; exact ContinuousWeights.pairing_add_self Θ g
  have c1 := matrix_family_pairing_comm ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := matrix_family_pairing_comm ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have curve_point_vanishing_of_fiber_hypotheses := matrix_family_pairing_comm (g ⊞₂ Θ) f
  have integer_ring_criterion_of_saturation := matrix_family_pairing_comm (g ⊞₂ Θ) g
  have curve_point_bound_of_auxiliary_bounds := matrix_family_pairing_comm (g ⊞₂ Θ) Θ
  have valuation_extension_of_approximation := matrix_family_pairing_comm Θ g
  have hd := dist_sq_eq_symm_integral ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  refine ⟨by linarith, ?_⟩
  have hA : matrix_family_bilinear_form f (g ⊞₂ Θ) - matrix_family_bilinear_form f g - matrix_family_bilinear_form f Θ - (matrix_family_bilinear_form (f ⊞₂ g) Θ - matrix_family_bilinear_form f Θ - matrix_family_bilinear_form g Θ) =
      (isi_100 (f ⊞₂ (g ⊞₂ Θ)) ^ 2 - isi_100 ((f ⊞₂ g) ⊞₂ Θ) ^ 2) / 2 := by
    rw [n1, h_loc_10995, power_growth_estimate_of_le_pow, h_loc_19160]; ring
  rw [hA, abs_div, abs_two]
  have h3 := abs_norm_sq_sub_le (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
  rw [dist_comm, add_comm] at h3
  exact div_le_div_of_nonneg_right h3 (by norm_num)

theorem bilinear_difference_bound (f g Θ : E) {K δ : ℝ} (hf : isi_100 f ≤ K) (hg : isi_100 g ≤ K) (hΘ : isi_100 Θ ≤ K)
    (hδ : matrix_family_bilinear_form (f ⊞₂ g) Θ - matrix_family_bilinear_form f Θ - matrix_family_bilinear_form g Θ ≤ δ) :
    |matrix_family_bilinear_form (f ⊞₂ Θ) (g ⊞₂ Θ) - matrix_family_bilinear_form f g - matrix_family_bilinear_form f Θ - matrix_family_bilinear_form g Θ - isi_100 Θ ^ 2| ≤
      δ + 3 * K * √(2 * δ) + (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
  have hK : 0 ≤ K := (matrix_norm_nonneg f).trans hf
  obtain ⟨d1, a1⟩ := bilinear_pair_error_le f g Θ
  obtain ⟨d2, a2⟩ := bilinear_pair_error_le (g ⊞₂ Θ) f Θ
  have prime_bound_le : 0 ≤ matrix_family_bilinear_form (f ⊞₂ g) Θ - matrix_family_bilinear_form f Θ - matrix_family_bilinear_form g Θ := by
    have := pairing_box_add_of_opposite Θ f g
    rw [matrix_family_pairing_comm Θ f, matrix_family_pairing_comm Θ g, matrix_family_pairing_comm Θ (f ⊞₂ g)] at this
    linarith
  have hs1 := Real.sqrt_nonneg (2 * δ)
  have hD1 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ≤ √(2 * δ) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hP1 : isi_100 ((f ⊞₂ g) ⊞₂ Θ) ≤ 3 * K := by
    have := local_size_add_le (f ⊞₂ g) Θ; have := local_size_add_le f g; linarith
  have hP2 : isi_100 (f ⊞₂ (g ⊞₂ Θ)) ≤ 3 * K := by
    have := local_size_add_le f (g ⊞₂ Θ); have := local_size_add_le g Θ; linarith
  have h_loc_3705 : isi_100 (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ≤ 4 * K := by
    have := local_size_add_le ((g ⊞₂ Θ) ⊞₂ f) Θ; have := local_size_add_le (g ⊞₂ Θ) f
    have := local_size_add_le g Θ; linarith
  have h_le_3344 : isi_100 ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ 4 * K := by
    have := local_size_add_le (g ⊞₂ Θ) (f ⊞₂ Θ); have := local_size_add_le g Θ
    have := local_size_add_le f Θ; linarith
  have e1 : |matrix_family_bilinear_form f (g ⊞₂ Θ) - matrix_family_bilinear_form f g - matrix_family_bilinear_form f Θ| ≤ δ + 3 * K * √(2 * δ) := by
    have hm : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) *
        (isi_100 ((f ⊞₂ g) ⊞₂ Θ) + isi_100 (f ⊞₂ (g ⊞₂ Θ))) ≤ √(2 * δ) * (6 * K) :=
      mul_le_mul hD1 (by linarith) (add_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)) hs1
    rw [abs_le] at a1 ⊢
    constructor <;> nlinarith [a1.1, a1.2]
  have hδ1 : matrix_family_bilinear_form ((g ⊞₂ Θ) ⊞₂ f) Θ - matrix_family_bilinear_form (g ⊞₂ Θ) Θ - matrix_family_bilinear_form f Θ ≤ δ + K * √(2 * δ) := by
    have ist_101 := pairing_sub_le_dist_mul_norm Θ (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
    have h_loc_19995 : matrix_family_bilinear_form Θ ((f ⊞₂ g) ⊞₂ Θ) = isi_100 Θ ^ 2 + matrix_family_bilinear_form Θ (f ⊞₂ g) := by
      rw [binary_sum_comm (f ⊞₂ g) Θ]; exact ContinuousWeights.pairing_add_self Θ (f ⊞₂ g)
    have h_loc_9570 : matrix_family_bilinear_form Θ (g ⊞₂ Θ) = isi_100 Θ ^ 2 + matrix_family_bilinear_form Θ g := by
      rw [binary_sum_comm g Θ]; exact ContinuousWeights.pairing_add_self Θ g
    have h_diff_20 : isi_100 Θ * dist (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ) ≤ K * √(2 * δ) := by
      rw [dist_comm]; exact mul_le_mul hΘ hD1 dist_nonneg hK
    rw [binary_sum_comm (g ⊞₂ Θ) f, matrix_family_pairing_comm (f ⊞₂ (g ⊞₂ Θ)) Θ, matrix_family_pairing_comm (g ⊞₂ Θ) Θ, h_loc_9570, matrix_family_pairing_comm Θ g]
    rw [matrix_family_pairing_comm Θ (f ⊞₂ g)] at h_loc_19995
    linarith
  have h_le_7635 : 0 ≤ matrix_family_bilinear_form ((g ⊞₂ Θ) ⊞₂ f) Θ - matrix_family_bilinear_form (g ⊞₂ Θ) Θ - matrix_family_bilinear_form f Θ := by
    have := pairing_box_add_of_opposite Θ (g ⊞₂ Θ) f
    rw [matrix_family_pairing_comm Θ (g ⊞₂ Θ), matrix_family_pairing_comm Θ f, matrix_family_pairing_comm Θ ((g ⊞₂ Θ) ⊞₂ f)] at this
    linarith
  have det_eq_weight_two_minor := Real.sqrt_nonneg (2 * (δ + K * √(2 * δ)))
  have analytic_norm_bound_eq : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ √(2 * (δ + K * √(2 * δ))) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := ((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) (y := (g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have e2 : |matrix_family_bilinear_form (g ⊞₂ Θ) (f ⊞₂ Θ) - matrix_family_bilinear_form (g ⊞₂ Θ) f - matrix_family_bilinear_form (g ⊞₂ Θ) Θ| ≤
      (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
    have hm : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) *
        (isi_100 (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) + isi_100 ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ))) ≤
          √(2 * (δ + K * √(2 * δ))) * (8 * K) :=
      mul_le_mul analytic_norm_bound_eq (by linarith) (add_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)) det_eq_weight_two_minor
    rw [abs_le] at a2 ⊢
    constructor <;> nlinarith [a2.1, a2.2]
  have c1 := matrix_family_pairing_comm (f ⊞₂ Θ) (g ⊞₂ Θ)
  have c2 := matrix_family_pairing_comm (g ⊞₂ Θ) f
  have curve_point_vanishing_of_fiber_hypotheses : matrix_family_bilinear_form (g ⊞₂ Θ) Θ = isi_100 Θ ^ 2 + matrix_family_bilinear_form g Θ := by
    rw [matrix_family_pairing_comm, binary_sum_comm g Θ, ContinuousWeights.pairing_add_self, matrix_family_pairing_comm Θ g]
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

theorem integral_square_difference_bound (j c Θ : E) (hc : matrix_family_bilinear_form c Θ = 0) :
    |matrix_family_bilinear_form j Θ| ≤ (dist (j ⊞₂ Θ) (c ⊞₂ Θ) * (isi_100 (j ⊞₂ Θ) + isi_100 (c ⊞₂ Θ)) + |isi_100 j ^ 2 - isi_100 c ^ 2|) / 2 := by
  have h := abs_norm_sq_sub_le (j ⊞₂ Θ) (c ⊞₂ Θ)
  rw [norm_add_sq_1 j Θ, norm_add_sq_1 c Θ, hc] at h
  have e : isi_100 j ^ 2 + isi_100 Θ ^ 2 + 2 * matrix_family_bilinear_form j Θ - (isi_100 c ^ 2 + isi_100 Θ ^ 2 + 2 * 0) =
      2 * matrix_family_bilinear_form j Θ + (isi_100 j ^ 2 - isi_100 c ^ 2) := by ring
  rw [e] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [neg_abs_le (isi_100 j ^ 2 - isi_100 c ^ 2), le_abs_self (isi_100 j ^ 2 - isi_100 c ^ 2)]

end Cone

section FiniteFamilies_3

theorem integrable_supported_profile {c d : ℕ → ℝ → ℝ≥0} (hc : ∀ m, Measurable (c m)) (hd : ∀ m, Measurable (d m))
    (hc1 : ∀ m μ, c m μ ≤ 1) (exists_normalized_moment_derivative : ∀ m μ, d m μ ≤ 1) {Y : ℝ} (hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Y)
    (m : ℕ) : Integrable (fun μ => (c m μ : ℝ) * d m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine hg.mono' ?_ ?_
  · exact (((NNReal.continuous_coe.measurable.comp (hc m)).mul
      (NNReal.continuous_coe.measurable.comp (hd m))).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := hμ
    have hnn : 0 ≤ (c m μ : ℝ) * d m μ / μ := div_nonneg (mul_nonneg (c m μ).2 (d m μ).2) hμ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases h : c m μ = 0
    · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
    · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
      have h1 : (c m μ : ℝ) ≤ 1 := by exact_mod_cast hc1 m μ
      have h2 : (d m μ : ℝ) ≤ 1 := by exact_mod_cast exists_normalized_moment_derivative m μ
      rw [div_eq_mul_inv]
      calc (c m μ : ℝ) * d m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
        _ = μ⁻¹ := by ring

theorem profile_comparison_comm (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : profile_comparison n a b = profile_comparison n b a := by
  unfold profile_comparison
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem integrable_weighted_product_div {n : ℕ} {c a b : ℕ → ℝ → ℝ≥0}
    (h_integrable_69 : ∀ m, Integrable (fun μ => (c m μ : ℝ) * a m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))))
    (h_le_1237 : ∀ m, Integrable (fun μ => (c m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    profile_comparison n c ((1 / 2 : ℝ≥0) • (a + b)) = (profile_comparison n c a + profile_comparison n c b) / 2 := by
  unfold profile_comparison
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * (((1 / 2 : ℝ≥0) • (a + b)) m μ : ℝ) / μ =
      1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * a m μ / μ) +
        1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * b m μ / μ) := by
    intro m
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((h_integrable_69 m).const_mul _) ((h_le_1237 m).const_mul _)]
    congr 1
    funext μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun m _ => key m, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem profile_comparison_self_le_1 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {Q : ℕ} [NeZero Q] {c : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc Q c) {Z : characteristic_locus → ZMod Q} (int_109 : siegel_uniformization_1 Z) : profile_comparison sc.n c c ≤ sc.n * Real.log sc.Y := by
  obtain ⟨P, h_loc_14536, -⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω (J.names Z int_109) sc.ultrascale_error_lt_one
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.seven_le_mem P h_loc_14536
  have h_le_6454 : 1 ≤ sc.Y := by linarith [(sc.exists_computable_growth_exponent P h_loc_14536).2]
  have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.exists_computable_growth_exponent P h_loc_14536).1, (sc.exists_computable_growth_exponent P h_loc_14536).2]⟩
  exact profile_comparison_self_le_log J.concatenate_intervals.1 J.le_one h_le_6454 hs

end FiniteFamilies_3

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.IntegrableFunctions_9
