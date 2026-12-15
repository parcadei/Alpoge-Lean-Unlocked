module

public import P.FinitePlaceSumPermLe_M41889
public import P.CubicSplittingHeightData_M17872
public import P.RationalMatrixAlgebraConditions_M91135
public import P.ScaledInterlacedFamilyBound_M47271
public import P.CubicHeightEstimate_M12678
public import P.ConcatenateIntervalsBound_M72443
public import P.BoundedParameterSetAtZero_M43617
public import P.ScaledStepFamilyApply_M82767
public import P.FamilyBoundSmul_M43210
public import P.SumFiltrationIncrementsCongr_M91076
public import P.MatrixSplittingShear_M71721
public import P.EventuallyNormSubFderivLeSecondVariabl_M32731
public import P.FinitePointModificationZero_M91008

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeFiltration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets ExtendedRiemannHypothesis_1.ProjectiveResidues

theorem exists_prime_endpoint_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {Θ : ℝ}
    {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ}
    {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ},
    CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t → RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ Θ →
    sc.T ^ c ≤ (t : ℝ) → ParametricSpecializationBounds a ν Hn wi →
    ∀ π, weighted_split_condition w sc ν a wi t (root_window_weight h η (root_certificate_family A f) (e.up π)) (root_window_weight h η (root_certificate_family A f) (e.lo π))
      (root_window_weight h η (endpoint_root_certificate e h η lam A f) (e.up π)) (root_window_weight h η (endpoint_root_certificate e h η lam A f) (e.lo π))
      (Θ * Real.sqrt η / 2) := by
  refine ⟨1, ?_⟩
  intro w sc h η m k₀ k₁ Θ σ Pl h_arg_11590 _ _ _ _ e f A q a k ν Hn J ϖ lam t wi hH h_le_4956 h_loc_10017 h_loc_10696 h_loc_11712 π
  classical
  have hlt_103 : 0 < η := hH.inv_sq_pos
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast hH.prime_measure_estimate_pos
  have log_height_linear_family : 0 < h := lt_of_lt_of_le exc_101 hH.le_of_maximal_lie_bound
  have h_le_5806 : 1 ≤ Θ := by
    have combined_bound_eq : (3 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hH.exists_small_power_specialization.1
    have h_loc_4200 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    linarith [h_le_4956.scaled_log_sq_le]
  have h_le_3447 : η ≤ 1 := by
    have h1 := h_le_4956.scale_eq_4
    have h2 : Θ ^ (-((1 : ℕ) : ℝ)) ≤ 1 := by
      rw [Nat.cast_one, Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ h_le_5806
    linarith
  have prime_measure_eq_4 : 3 ≤ k := hH.scale_pow_le_current_index_1
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.le_auxiliary_bound
  have hsa : nonnegative_function_family_bound sc.n (root_window_weight h η (root_certificate_family A f) (e.up π)) :=
    nonnegative_family_bound_mono (RootEnumerationCertificate.concatenate_intervals_bound_1 (hH.ok _) h η) hH.nat_abs_le_level_bound
  have exists_bounded_automorphy_factor_1 : nonnegative_function_family_bound sc.n (root_window_weight h η (root_certificate_family A f) (e.lo π)) :=
    nonnegative_family_bound_mono (RootEnumerationCertificate.concatenate_intervals_bound_1 (hH.ok _) h η) hH.nat_abs_le_level_bound
  have hX : nonnegative_function_family_bound sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f) (e.up π)) :=
    nonnegative_family_bound_mono (RootEnumerationCertificate.concatenate_intervals_bound_1 (cubic_height_estimate hH _) h η) hH.nat_abs_le_level_bound
  have hY : nonnegative_function_family_bound sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f) (e.lo π)) :=
    nonnegative_family_bound_mono (RootEnumerationCertificate.concatenate_intervals_bound_1 (cubic_height_estimate hH _) h η) hH.nat_abs_le_level_bound
  have hint : ∀ j μ, root_window_weight h η (root_certificate_family A f) (e.lo π) j μ ≤ root_window_weight h η (root_certificate_family A f) (e.up π) j μ ∧
      root_window_weight h η (root_certificate_family A f) (e.up π) (j + 1) μ ≤ root_window_weight h η (root_certificate_family A f) (e.lo π) j μ := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [root_window_weight_of_nonpos _ hμ]
    · rw [scaled_step_family_apply _ _ hμ, scaled_step_family_apply _ _ hμ, scaled_step_family_apply _ _ hμ]
      obtain ⟨p1, p2⟩ := hH.energy_gap_le_perturbed_norm_sq π (⌈Real.log (μ / h) / η⌉ - 1)
      constructor
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have h_le_3648 : ∀ j μ, (t • root_window_weight h η (root_certificate_family A f) (e.lo π)) j μ ≤ (t • root_window_weight h η (root_certificate_family A f) (e.up π)) j μ ∧
      (t • root_window_weight h η (root_certificate_family A f) (e.up π)) (j + 1) μ ≤ (t • root_window_weight h η (root_certificate_family A f) (e.lo π)) j μ := by
    intro j μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint j μ).1 bot_le, mul_le_mul_of_nonneg_left (hint j μ).2 bot_le⟩
  have weight_difference_bound : ∀ j μ, (t • root_window_weight h η (root_certificate_family A f) (e.up π)) j μ = (t • root_window_weight h η (root_certificate_family A f) (e.lo π)) j μ ∨
      (2 * μ / k ≤ ((t • root_window_weight h η (root_certificate_family A f) (e.up π)) j μ : ℝ) - (t • root_window_weight h η (root_certificate_family A f) (e.lo π)) j μ ∧
        ((t • root_window_weight h η (root_certificate_family A f) (e.up π)) j μ : ℝ) - (t • root_window_weight h η (root_certificate_family A f) (e.lo π)) j μ ≤ μ) := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · left; simp [root_window_weight_of_nonpos _ hμ]
    simp only [Pi.smul_apply, smul_eq_mul, scaled_step_family_apply _ _ hμ]
    obtain ⟨p1, p2⟩ := hH.energy_gap_le_perturbed_norm_sq π (⌈Real.log (μ / h) / η⌉ - 1)
    by_cases hu : j < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) <;>
      by_cases hl : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
    · left; simp [hu, hl]
    · right
      have hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
          f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) := by omega
      obtain ⟨-, h_arg_1780, h_loc_12434, -⟩ := cubic_splitting_height_data hH π j hμ hD
      simp only [hu, hl, if_true, if_false, mul_one, mul_zero, NNReal.coe_mul, NNReal.coe_zero, sub_zero]
      have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.generated_subring_le
      have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have homogeneous_pred : lam = k * (t : ℝ) := hH.log_node_product_eq_sum
      have h_le_4524 : 16 * h ≤ lam := hH.scale_product_le_lambda
      constructor
      · rw [div_le_iff₀ matrix_comparison_of_local_data]
        have : (t : ℝ) * A * k = A * lam := by rw [homogeneous_pred]; ring
        rw [this]
        nlinarith
      · have : (t : ℝ) * A ≤ t := by nlinarith
        linarith [hH.le_of_maximal_lie_bound]
    · exfalso; omega
    · left; simp [hu, hl]
  obtain ⟨h_le_3715, bra_100, h_arg_3708⟩ := difference_support_and_lower_bound (k := k) (family_bound_smul_of_le hsa t) (family_bound_smul_of_le exists_bounded_automorphy_factor_1 t) h_le_3648 weight_difference_bound
  have hfin : η / 4 * Real.sqrt (m * Real.log (2 * h / h)) + η / 4 * Real.sqrt (m * Real.log (2 * h / h)) ≤
      Θ * Real.sqrt η / 2 := by
    have exc_100 : Real.log (2 * h / h) = Real.log 2 := by rw [mul_div_assoc, div_self log_height_linear_family.ne', mul_one]
    rw [exc_100]
    have h_loc_5194 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hle_124 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hsq : Real.sqrt (m * Real.log 2) ≤ Real.sqrt Θ :=
      Real.sqrt_le_sqrt (by nlinarith)
    have complex_coordinates : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hlt_103.le
    have h_ne_zero_973 : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
    have h_lt_554 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr h_le_3447
    have h_loc_25162 : 1 ≤ Real.sqrt Θ := Real.one_le_sqrt.mpr h_le_5806
    have h_le_942 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
    have key : η * Real.sqrt Θ ≤ Θ * Real.sqrt η := by
      have hle : Real.sqrt η ≤ Real.sqrt Θ := le_trans h_lt_554 h_loc_25162
      have e1 : η * Real.sqrt Θ = Real.sqrt η * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt Θ) * complex_coordinates
      have e2 : Θ * Real.sqrt η = Real.sqrt Θ * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt η) * h_ne_zero_973
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg h_le_942 (Real.sqrt_nonneg Θ))
    calc η / 4 * Real.sqrt (m * Real.log 2) + η / 4 * Real.sqrt (m * Real.log 2)
        = η * Real.sqrt (m * Real.log 2) / 2 := by ring
      _ ≤ η * Real.sqrt Θ / 2 := by gcongr
      _ ≤ Θ * Real.sqrt η / 2 := by linarith
  refine holds_outside_exception_of_large_primes _ _ (by norm_num) _ fun P h7 => ?_
  intro E₁ E₂ hU h_inj_110 ha0 _ z hz
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI := (w.core P).dense
  have hcone : ∀ (b : ℕ → ℝ → ℝ≥0) (E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n)),
      w.con_100 P sc.n b E = (w.core P).exi_102 (sum_filtration_increments (w.sys P h7) sc.n b E) := fun b E => by
    simp only [FlatUltrafilterModel.con_100, dif_pos h7]
  have h_inj_69 : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro v v' h_loc_23247
    apply h_inj_110
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) h_loc_23247
    simpa [map_intCast] using this
  have hNcard : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))).card = k := by
    rw [Finset.card_image_of_injective _ (fun v v' h_loc_23247 => h_inj_69 (OnePoint.coe_injective h_loc_23247))]
    simp
  have h_loc_18871 : ((a : ℕ) : ZMod (P : ℕ)) ≠ 0 := by
    intro h0
    apply ha0
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) h0
    simpa [map_natCast] using this
  have h_loc_21316 : siegel_uniformization_1 (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
      (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) := by
    have haU : IsUnit ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => h_loc_18871 ((ZMod.natCast_eq_zero_iff a P).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      exact ⟨ZMod.unitOfCoprime a hcop, ZMod.coe_unitOfCoprime a hcop⟩
    have hg : IsUnit (!![((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)),
        ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) * ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) + 1; 0, 1]) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa [Matrix.det_fin_two_of] using haU
    have h := (PrimeIndexedMeasures.siegel_uniformization_linear_combination hU hg).exists_level_three_translate
    convert h using 1
    funext ω
    simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
    ring
  have double_le_scaled_pow : siegel_uniformization_1 E₂ := hU.snd
  have bounded_specialize_integer_variables : ∀ v, z (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
      (w.core P).exi_102 (Cone.projective_residue_weight (w.sys P h7) sc.n (t • root_window_weight h η (root_certificate_family A f) (e.up π))
        (t • root_window_weight h η (root_certificate_family A f) (e.lo π)) E₁ E₂ (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    intro v
    have hF := characteristic_locus_translate (p := (P : ℕ)) E₁ E₂ (ν v)
    have hL := Cone.PrimeMoments.projective_direction_relation.eventually_norm_sub_fderiv_le_second_variable hF hU
    rw [hz v, Cone.uniformized_line_comparison (w.sys P h7) (family_bound_smul_of_le hsa t) (family_bound_smul_of_le exists_bounded_automorphy_factor_1 t)
      (fun m' μ _ => h_le_3648 m' μ) hU hF, hcone, hcone, Cone.sum_filtration_increments_smul (w.sys P h7) hsa t hL.exists_level_three_translate,
      Cone.sum_filtration_increments_smul (w.sys P h7) exists_bounded_automorphy_factor_1 t hL.snd, ← MetricCone.smul_metric_cone_box, Core.map_nnreal_smul, Core.map_pair_add]
  have hlo_133 := vanishing_on_residue_lifts (w.core P) ν
    (fun u => Cone.projective_residue_weight (w.sys P h7) sc.n (t • root_window_weight h η (root_certificate_family A f) (e.up π))
        (t • root_window_weight h η (root_certificate_family A f) (e.lo π)) E₁ E₂ u) z bounded_specialize_integer_variables
    ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ((((wi : ℤ) : prime_field_alg_closure P) + ((a : ℕ) : prime_field_alg_closure P)⁻¹ : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
      ((algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))
        ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹) : AlgebraicClosure (ZMod (P : ℕ))) :
          OnePoint (AlgebraicClosure (ZMod (P : ℕ)))) := by
    simp [map_add, map_inv₀, map_intCast, map_natCast]
  have hcs := Cone.weight_comparison_of_disjunction (w.sys P h7) w.exists_int_of_linear_tests (family_bound_smul_of_le hsa t) (family_bound_smul_of_le exists_bounded_automorphy_factor_1 t)
    (fun i μ _ => h_le_3648 i μ) (by rw [hNcard]; exact prime_measure_eq_4) (fun m' μ _ => by rw [hNcard]; exact weight_difference_bound m' μ) hU
    (ResidueSums.indep_const_of_loc hU.1) (y := fun _ => (0 : (w.core P).W'.M.F)) (fun _ _ => bounded_parameter_set_at_zero _)
    (((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹ : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  simp only [box_zero_eq_top] at hcs
  rw [hNcard, show real_place_factor (P : ℕ) _ (fun _ => (0 : (w.core P).W'.M.F)) _ = 0 from PrimeResidues_8.finite_point_modification_zero_1 _ _,
    box_zero_eq_top] at hcs
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, hlo_133, hcs, ← Core.map_nnreal_smul, smul_smul]
  have prime_condition_of_integral_matrix : ((k : ℝ≥0) * t)⁻¹ * (k : ℝ≥0) = t⁻¹ := by
    have matrix_comparison_of_local_data : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp
  rw [prime_condition_of_integral_matrix, projective_residue_weight_unit (w.sys P h7) h_le_3715 bra_100 (fun i μ _ => h_arg_3708 i μ) hU wi a h_loc_18871, MetricCone.smul_metric_cone_box,
    ← Cone.sum_filtration_increments_smul (w.sys P h7) h_le_3715 _ h_loc_21316, ← Cone.sum_filtration_increments_smul (w.sys P h7) bra_100 _ double_le_scaled_pow, hcone, hcone, ← Core.map_pair_add,
    (w.core P).coordinate_map_isometry.dist_eq]
  refine (dist_translate_scaled_sum _ _ _ _).trans (le_trans (add_le_add ?_ ?_) hfin)
  · exact uniform_prime_power_estimate (w.sys P h7) (family_bound_smul_of_le h_le_3715 _) hX h_loc_21316 log_height_linear_family (by linarith) (by linarith)
      (fun i μ => (cubic_split_weight_bound hH π i μ).1) (fun i μ eva_108 => (cubic_split_weight_bound hH π i μ).2 eva_108)
  · exact uniform_prime_power_estimate (w.sys P h7) (family_bound_smul_of_le bra_100 _) hY double_le_scaled_pow log_height_linear_family (by linarith) (by linarith)
      (fun i μ => (cubic_split_error_bound hH π i μ).1) (fun i μ eva_108 => (cubic_split_error_bound hH π i μ).2 eva_108)

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeFiltration
