module

public import P.EqZeroOfGridVanishing_M91130
public import P.AdmissibleScaleOfSmallParameters_M09247
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.HeightLeRadiusAddError_M43701
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.CombineResidueCoordinatesBijective_M11926
public import P.InverseScaleErrorBounds_M05341
public import P.IndexedModulusApproximationBound_M10658
public import P.MeasureValLtLe_M34013
public import P.ConcatenateIntervalsBound_M72443
public import P.ProfileComparisonSelfLe_M45505


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility.NonnegativeSums

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter

private theorem root_certificate_affine_relations_3 {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) (kl i : ℕ) :
    (ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).AffineRelationSystem m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := by
  have hr0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hE : (0 : ℤ) ≤ ⌈Real.log 2 / η⌉ :=
    Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1, ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1, ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have h_loc_17545 : (m : ℝ) ≤ j := by exact_mod_cast hj
    have mul_vec_mem_kernel : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1, ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1] at eva_108
    split_ifs at eva_108 with h1 h2
    all_goals first
      | exact absurd rfl eva_108
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

private theorem affine_relations_shift {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) (s : ℤ) :
    (P.shift s).AffineRelationSystem m (k₀ + s) (k₁ + s) := by
  refine ⟨fun k => hP.1 (k - s), fun j k => hP.2.1 j (k - s), fun j k hj => hP.2.2.1 j (k - s) hj,
    fun j k eva_108 => ?_⟩
  have := hP.2.2.2 j (k - s) eva_108
  constructor <;> omega

private theorem ceil_sum_mul_lt_log_add {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl linear_approximation_filter : ℕ}
    (h_loc_10353 : linear_approximation_filter = ⌈Real.log 2 / η⌉₊) (exists_compatible_local_transform : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ((kl + linear_approximation_filter : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
  have h2 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have hl : 0 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv]
    exact neg_nonneg.2 (Real.log_nonpos hε.le (by linarith))
  have he : 0 ≤ Real.log ε⁻¹ / η := div_nonneg hl hη.le
  have c1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by rw [exists_compatible_local_transform]; exact Nat.ceil_lt_add_one he
  have c2 : (linear_approximation_filter : ℝ) < Real.log 2 / η + 1 := by rw [h_loc_10353]; exact Nat.ceil_lt_add_one h2
  have d1 := mul_lt_mul_of_pos_right c1 hη
  have d2 := mul_lt_mul_of_pos_right c2 hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at d1 d2
  push_cast
  rw [add_mul]
  linarith

theorem finite_ball_parameter_formula {h η ε : ℝ} (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    {m kl linear_approximation_filter : ℕ} (hm : 1 ≤ m) (h_loc_10353 : linear_approximation_filter = ⌈Real.log 2 / η⌉₊) (exists_compatible_local_transform : kl = ⌈Real.log ε⁻¹ / η⌉₊) (i : ℕ) :
    (finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).is_ball_bound ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η) ∧
      com_125.nonnegative_function_family_bound m ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η) ∧
      (∀ j μ, (root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η j μ ≤ 1) ∧
      ∀ n : ℕ, m ≤ n → profile_comparison n ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η) ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η) ≤
        m * (Real.log ε⁻¹ + 2) := by
  have hP : (root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).AffineRelationSystem m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := root_certificate_affine_relations_3 hm hη kl i
  have h0 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have h_loc_24004 : (⌈Real.log 2 / η⌉ : ℤ) = (linear_approximation_filter : ℤ) := by
    rw [h_loc_10353]
    first
      | exact (Int.natCast_ceil_eq_ceil h0).symm
      | exact (Nat.h_arg_3354 h0).symm
  have hβ : (0 : ℝ) < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have hst : (root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η =
      ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).shift (kl : ℤ)).concatenate_intervals (h * Real.exp (-(kl * η))) η := by
    rw [← RootEnumerationCertificate.concatenate_intervals_shift _ hβ hη (kl : ℤ)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    have e0 : -((kl : ℝ) * η) + (((kl : ℤ) : ℝ)) * η = 0 := by push_cast; ring
    rw [e0, Real.exp_zero, mul_one]
  have h_loc_20222 := affine_relations_shift hP (kl : ℤ)
  have h_loc_19803 : (finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter).is_ball_bound ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η) := by
    rw [hst]
    refine RootEnumerationCertificate.interval_condition_of_affine_relation h_loc_20222 (finite_ball_parameters h η hh hη complex_coordinates kl linear_approximation_filter) (by omega) ?_
    show ⌈Real.log 2 / η⌉ + (kl : ℤ) ≤ ((kl + linear_approximation_filter : ℕ) : ℤ)
    rw [h_loc_24004]
    push_cast
    omega
  have hIs := RootEnumerationCertificate.concatenate_intervals_bound_1 hP h η
  have h1 : ∀ j μ, (root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η j μ ≤ 1 := by
    intro j μ
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨h_loc_19803, hIs, h1, fun n hn => ?_⟩
  have trace_bound_of_entry_bounds : profile_comparison n ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η) ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η) =
      profile_comparison m ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η) ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η) := by
    unfold profile_comparison
    symm
    refine Finset.sum_subset (Finset.range_mono hn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, (root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) i).concatenate_intervals h η j μ = 0 := by
      intro μ
      unfold RootEnumerationCertificate.concatenate_intervals
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [trace_bound_of_entry_bounds]
  refine (profile_comparison_self_le_2 h_loc_19803 h1 hIs.1).trans ?_
  show (m : ℝ) * (((kl + linear_approximation_filter : ℕ) : ℝ) * η) ≤ m * (Real.log ε⁻¹ + 2)
  have hl := ceil_sum_mul_lt_log_add hη hε hε' h_loc_10353 exists_compatible_local_transform
  have h2 := Real.log_two_lt_d9
  exact mul_le_mul_of_nonneg_left (by norm_num at h2; linarith) (Nat.cast_nonneg m)

theorem exp_index_le_inv_scale {η ε : ℝ} (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl linear_approximation_filter : ℕ}
    (h_loc_10353 : linear_approximation_filter = ⌈Real.log 2 / η⌉₊) (exists_compatible_local_transform : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    Real.exp (((kl + linear_approximation_filter : ℕ) : ℝ) * η) ≤ 3 / ε := by
  have hl := ceil_sum_mul_lt_log_add hη hε hε' h_loc_10353 exists_compatible_local_transform
  have h32 : 1 - (3 / 2 : ℝ)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h32
  norm_num at h32
  calc Real.exp (((kl + linear_approximation_filter : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 3) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 3 / ε := by
        rw [Real.exp_add, Real.exp_log (inv_pos.2 hε), Real.exp_log (by norm_num)]
        ring

end ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility.NonnegativeSums
