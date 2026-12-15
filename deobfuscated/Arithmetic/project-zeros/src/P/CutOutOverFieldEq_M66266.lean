module
public import P.ScaleStepHypotheses_M34784
public import P.EventuallyScaleStepBound_M67811
public import P.UltrascaleModularBounds_M00699
public import P.FiniteMeasurePrincipleHolds_M23354
public import P.AdmissibleWeightDecay_M66593
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.SquareCornerBoundsOfResidueCell_M94480
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ResidueConditionMono_M52460
public import P.LogTermsLeFractionalPowers_M45359
public import P.RealParameterEstimate_M45381
public import P.Height_M82514
public import P.LogTermAddTwiceRadiusLe_M68454
public import P.BoundedCoefficientsEstimate_M27949
public import P.LogParameterEstimate_M41591

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

def cut_out_over_field_eq (scaled_observable_family : ℕ) (complex_matrix_function_condition C₁ C₂ C₃ C₄ : ℝ) : ℕ :=
  4 * (⌈|complex_matrix_function_condition| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1) ^ 2 + scaled_observable_family + 100

set_option maxHeartbeats 800000 in
theorem exists_uniform_scale_constants_2 (hH : galois_field_measure_condition) : ∃ (h_arg_3977 C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ} {eq eq₁ e' e₂ : ℕ} {D R o ν h_arg_120 U δ δ₁ : ℝ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card (AdmissibleScale Φ β r)) → FiniteScaleParameters h η β r k₀ →
    (coordinates_of_weight_operator β r : ℝ) ≤ h_arg_11094 → 1 / β ≤ h_arg_11094 → Real.exp (-(k₀ * η)) ≤ h_arg_11094 →
    ∀ s : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) h_loc_23096 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ h_arg_11094 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * h_arg_120 → h_arg_120 ≤ Θ →
    e' + 3 * coordinates_of_weight_operator β r + 2 * sc.n ≤ eq → e₂ + 2 * coordinates_of_weight_operator β r + 2 * sc.n ≤ eq₁ → e₂ + 2 * sc.n ≤ e' →
    r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₂ * Real.log 2 →
    ∃ u : UltrafilterBoxFamily w sc h η β r Φ h_loc_23096 k₀ e' e₂
        ((∑ l, (operator_coordinate_weight β r l : ℝ)) * D + C * h * Fintype.card (AdmissibleScale Φ β r) * scale_threshold β r * (h_arg_120 + 1))
        (Θ ^ 6) (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹
        (3 * sc.n * Real.log sc.Y) (U - 3 * Θ) (δ + Real.sqrt η) (8 * δ₁ + Real.sqrt η),
      3 * sc.n * Real.log sc.Y ≤ e' * Real.log 2 → ∀ ζ : ∀ α : Φ × Fin (r + 1), ResidueCellEstimate w sc (2 ^ eq) ((h_loc_23096 α).concatenate_intervals h η),
        (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        SquareCornerBounds s.y (Inv_100.wei_100 fun α => (ζ α).toInv_100) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        ∀ J' : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc (2 ^ e') ((root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).concatenate_intervals h η),
          SquareCornerBounds u.u (Inv_100.wei_100 fun x => (J' x).toEquivariantApproximation.toInv_100)
            ((C * ε + Real.sqrt η) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) := by
  classical
  obtain ⟨scaled_observable_family, complex_matrix_function_condition, C₁, C₂, C₃, C₄, hM⟩ := finite_measure_principle_holds
  obtain ⟨h_arg_8126, h_arg_11831, hS⟩ := scale_step_index_bound hH
  obtain ⟨h_arg_7531, hF⟩ := ultrascale_modular_bounds (max (max scaled_observable_family h_arg_11831) 100)
  refine ⟨max h_arg_7531 h_arg_8126, max (max scaled_observable_family h_arg_11831) 100, 9 * |C₁| + |C₃| + 2,
    by have := abs_nonneg C₁; have := abs_nonneg C₃; linarith, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cS, h_mem_621⟩ := hS ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max cF cS) (cut_out_over_field_eq scaled_observable_family complex_matrix_function_condition C₁ C₂ C₃ C₄), ?_⟩
  intro B x h_arg_11094 Θ w sc h η β r Φ _ _ _ h_loc_23096 k₀ eq eq₁ e' e₂ D R o ν h_arg_120 U δ δ₁ hx hSt hN h_loc_1937 hβ hX s dedekind_valuation double_le_scaled_pow hlo_118 h_loc_5105
    hD0 h_loc_10102 h_le_1001 h_le_8337 hrn heq prime_bound_le hδ1 h_le_1655 h_le_3342 h_loc_5653 h_loc_14183 h_loc_15010 he1 intertwine_transformed_operator h_loc_4200 h_lt_1240
  have h_loc_25175 := hSt.mono hx (le_trans (le_max_left cF cS) (le_max_left _ _)) le_rfl le_rfl
  obtain ⟨h_loc_22471, -, -, h_le_3126, h_le_6472, h_le_4956, h_loc_4634, hlo_101, theta_pow_le_scale_1, -⟩ := hcF hx h_loc_25175
  have h_loc_24753 := hSt.mono hx (le_trans (le_max_right cF cS) (le_max_left _ _))
    (le_trans (le_max_right scaled_observable_family h_arg_11831) (le_max_left _ 100)) le_rfl
  obtain ⟨hsup, -⟩ := h_mem_621 hx h_loc_24753 hN.initial_index_nonpos hX hrn (le_refl (sc.T ^ (1 / 1000 : ℝ)))
  set c := max (max cF cS) (cut_out_over_field_eq scaled_observable_family complex_matrix_function_condition C₁ C₂ C₃ C₄) with h_arg_12545
  have h_le_7788 : 100 ≤ c := le_trans (by unfold cut_out_over_field_eq; omega) (le_max_right _ _)
  set matrices_over_subring : ℝ := ((⌈|complex_matrix_function_condition| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1 : ℕ) : ℝ) with h_le_7632
  have h_le_3473 : |complex_matrix_function_condition| + |C₁| + |C₂| + |C₃| + |C₄| ≤ matrices_over_subring := by
    rw [h_le_7632]; push_cast; linarith [Nat.le_ceil (|complex_matrix_function_condition| + |C₁| + |C₂| + |C₃| + |C₄|)]
  have h_le_4158 : 1 ≤ matrices_over_subring := by rw [h_le_7632]; exact_mod_cast Nat.le_add_left 1 _
  have h_le_8713 : 4 * matrices_over_subring ^ 2 + 100 ≤ (c : ℝ) := by
    have h2 : ((cut_out_over_field_eq scaled_observable_family complex_matrix_function_condition C₁ C₂ C₃ C₄ : ℕ) : ℝ) ≤ c := by exact_mod_cast le_max_right _ _
    rw [h_le_7632]; unfold cut_out_over_field_eq at h2; push_cast at h2 ⊢; linarith [Nat.cast_nonneg (α := ℝ) scaled_observable_family]
  have h_loc_15807 : |complex_matrix_function_condition| ≤ matrices_over_subring := by linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₁ : |C₁| ≤ matrices_over_subring := by linarith [abs_nonneg complex_matrix_function_condition, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₂ : |C₂| ≤ matrices_over_subring := by linarith [abs_nonneg complex_matrix_function_condition, abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄]
  have h_loc_13037 : |C₃| ≤ matrices_over_subring := by linarith [abs_nonneg complex_matrix_function_condition, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₄]
  have h_loc_13704 : |C₄| ≤ matrices_over_subring := by linarith [abs_nonneg complex_matrix_function_condition, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃]
  have h_loc_22210 : (100 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_loc_22471.1
  have h_loc_18580 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_360 : 0 < h_arg_11094 := by linarith [hSt.hundred_le]
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hSt.hundred_le, hSt.theta_lower_bound]
  have h_le_7785 : η * h_arg_11094 ^ 100 ≤ 1 := by
    have h1 := hSt.scale_eq_4
    rw [Real.rpow_neg h_lt_360.le, Real.rpow_natCast] at h1
    have hp : 0 < h_arg_11094 ^ (max (max scaled_observable_family h_arg_11831) 100) := by positivity
    have h3 : η * h_arg_11094 ^ (max (max scaled_observable_family h_arg_11831) 100) ≤ 1 := by
      calc η * h_arg_11094 ^ (max (max scaled_observable_family h_arg_11831) 100) ≤ (h_arg_11094 ^ (max (max scaled_observable_family h_arg_11831) 100))⁻¹ * h_arg_11094 ^ (max (max scaled_observable_family h_arg_11831) 100) :=
            mul_le_mul_of_nonneg_right h1 hp.le
        _ = 1 := inv_mul_cancel₀ hp.ne'
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hSt.hundred_le]) (le_max_right _ _))
      hSt.inv_sq_pos.le) h3
  have b : RealLogarithm_3.Base sc.T h sc.Y h_arg_11094 Θ η (sc.T ^ (1 / 100000 : ℝ)) c matrices_over_subring sc.n :=
    { hundred_le_thirtieth_power := h_loc_22210, scale_eq_rpow := rfl
      scale_pow_le_2 := le_trans (pow_le_pow_right₀ pol_110 h_le_7788) hSt.exists_normal_closure_valuations.scale_pow_le_2
      height_mul_time_le := h_le_3126.trans h_le_6472, hundred_le := hSt.hundred_le, theta_lower_bound := hSt.theta_lower_bound
      theta_pow_le_size := le_trans (pow_le_pow_right₀ h_le_5806 (le_max_right _ _)) (by convert theta_pow_le_scale_1 using 2; norm_num)
      cn := hSt.mul_log_height_le_dim, log_growth_bound_1 := hSt.log_growth_bound_1, quadratic_le_constant := h_le_8713, one_le_parameter_1 := h_le_4158, measure_eq_of_bound := hSt.step.measure_eq_of_bound, inv_sq_pos := hSt.inv_sq_pos
      eta_mul_pow_le_one := h_le_7785, inv_sqrt_le_eta := h_le_4956.log_bound_6 }
  have h_le_4032 : ((10 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast h_le_7788
    push_cast; linarith
  have h_loc_14917 : ((20 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast h_le_7788
    push_cast; linarith
  have h_loc_13406 : (scaled_observable_family : ℝ) ≤ c := by exact_mod_cast (le_trans (by unfold cut_out_over_field_eq; omega) (le_max_right _ _) : scaled_observable_family ≤ c)
  have h_loc_19079 : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have h_loc_3724 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hρ : ((scale_threshold β r : ℕ) : ℝ) = (coordinates_of_weight_operator β r : ℝ) + 2 * r := by unfold scale_threshold; push_cast; ring
  have h_lt_1269 : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM' : (Fintype.card (AdmissibleScale Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) := by
    simp only [AdmissibleScale, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_loc_19522 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ Θ := by exact_mod_cast hSt.step.names
  have hMM' : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by
    rw [hM']; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h_loc_20499 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Θ := hMM'.trans h_loc_19522
  have h_loc_3591 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h_loc_8439 : (0 : ℝ) ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_le_1058 : o ≤ 1 := h_le_8337.trans (Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num))
  obtain ⟨h_loc_16845, hS₁, h_le_5827, h_le_5372⟩ := b.large_degree_power_bounds hlo_118 h_loc_5105 h_le_1001 h_le_1058 h_loc_3724 h_loc_1937 hr1 h_loc_19079 h_lt_1269 h_loc_20499 h_loc_8439 heq h_loc_15807 hρ

  set A := scale_by_seven_fifths h * scale_threshold β r * (complex_matrix_function_condition * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * (eq * Real.log 2) + 1) *
      Real.log sc.T) * (coordinates_of_weight_operator β r + 1) + complex_matrix_function_condition * Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + 1)) + 2 with h_arg_14139
  have h_loc_241 : A ≤ 7 / 5 * h * ((scale_threshold β r : ℕ) : ℝ) * (12 * matrices_over_subring * Θ ^ 4) + 2 := by
    have h0 : 0 ≤ scale_by_seven_fifths h * ((scale_threshold β r : ℕ) : ℝ) :=
      mul_nonneg (by unfold scale_by_seven_fifths; linarith [b.one_le_height_2]) (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left h_loc_16845 h0
    rw [h_arg_14139]; unfold scale_by_seven_fifths at this ⊢; linarith
  obtain ⟨h_arg_5797, h_arg_14022⟩ := b.ceil_size_bounds h_le_5827 h_le_5372 h_loc_241
  have h_loc_9630 := b.weighted_quadratic_error_le h_le_5827 h_le_5372 h_loc_3724 h_loc_1937 hD0 h_loc_10102
  have h_loc_16924 : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := fun k => by push_cast; rfl
  have h_loc_17334 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := fun k => by rw [h_loc_16924, Real.log_pow]
  have h_loc_5904 : (coordinates_of_weight_operator β r : ℝ) + 1 ≤ (2 : ℝ) ^ coordinates_of_weight_operator β r := by
    have : coordinates_of_weight_operator β r + 1 ≤ 2 ^ coordinates_of_weight_operator β r := (coordinates_of_weight_operator β r).lt_two_pow_self
    exact_mod_cast this
  have h4 : (4 : ℝ) ^ coordinates_of_weight_operator β r = 2 ^ (2 * coordinates_of_weight_operator β r) := by rw [pow_mul]; norm_num
  have hq : (4 : ℝ) ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * ((2 ^ e' : ℕ) : ℝ) ≤ ((2 ^ eq : ℕ) : ℝ) := by
    rw [h_loc_16924, h_loc_16924, h4]
    have hlo_156 := b.pow_le_dyadic_bound h_le_4032
    calc (2 : ℝ) ^ (2 * coordinates_of_weight_operator β r) * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * 2 ^ e'
        ≤ 2 ^ (2 * coordinates_of_weight_operator β r) * 2 ^ coordinates_of_weight_operator β r * 2 ^ (2 * sc.n) * 2 ^ e' := by gcongr
      _ = 2 ^ (2 * coordinates_of_weight_operator β r + coordinates_of_weight_operator β r + 2 * sc.n + e') := by rw [pow_add, pow_add, pow_add]
      _ ≤ 2 ^ eq := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_loc_2425 : sc.T ^ complex_matrix_function_condition ≤ ((2 ^ e' : ℕ) : ℝ) := by rw [h_loc_16924]; exact b.rpow_le_two_pow h_loc_15807 (by omega)
  have hz : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ eq * Real.log 2 := (h_loc_17334 eq).le
  have hn2 : 2 ≤ sc.n := hSt.step.measure_eq_of_bound
  have h_loc_18517 : (4 : ℝ) ≤ eq := by exact_mod_cast (by omega : 4 ≤ eq)
  have coordinate_height_bound_one : (1 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul h_loc_18517 h_loc_3591 (by norm_num) (by positivity)
    linarith
  have h_ne_zero_473 : (r : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₂ : ℕ) : ℝ) := by
    rw [h_loc_17334]; exact h_lt_1240
  have hq₂ : (4 : ℝ) ^ coordinates_of_weight_operator β r * sc.T ^ scaled_observable_family * ((2 ^ e₂ : ℕ) : ℝ) ≤ ((2 ^ eq₁ : ℕ) : ℝ) := by
    rw [h_loc_16924, h_loc_16924, h4]
    have hc := b.pow_le_dyadic_bound h_loc_13406
    calc (2 : ℝ) ^ (2 * coordinates_of_weight_operator β r) * sc.T ^ scaled_observable_family * 2 ^ e₂ ≤ 2 ^ (2 * coordinates_of_weight_operator β r) * 2 ^ (2 * sc.n) * 2 ^ e₂ := by
          gcongr
      _ = 2 ^ (2 * coordinates_of_weight_operator β r + 2 * sc.n + e₂) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ eq₁ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_mem_728 : ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 20 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    rw [h_loc_16924, h_loc_16924]
    have h_le_6587 := b.pow_le_dyadic_bound h_loc_14917
    calc (2 : ℝ) ^ e₂ * sc.T ^ 20 ≤ 2 ^ e₂ * 2 ^ (2 * sc.n) := by gcongr
      _ = 2 ^ (e₂ + 2 * sc.n) := by rw [pow_add]
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hP1, hP2⟩ := b.mul_le_small_rpow_1 (Nat.cast_nonneg (Fintype.card (AdmissibleScale Φ β r))) h_loc_19522 h_loc_8439 heq
  have h_loc_16225 : Real.log (∏ _x : AdmissibleScale Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, h_loc_17334]; exact hP1
  have h_loc_2808 : Real.log (∏ _x : AdmissibleScale Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, h_loc_17334]; exact hP2
  obtain ⟨hN1, hN2, size_le_theta_pow, polynomial_relations, polynomial_valuation_data, h_le_5182, polynomial_data_11⟩ := b.log_terms_le_fractional_powers dedekind_valuation double_le_scaled_pow heq h_loc_19522
  have h_loc_2635 : FiniteMeasureScaleBounds scaled_observable_family h_arg_11094 w sc h η β r Φ k₀ (eq * Real.log 2) (3 * sc.n * Real.log sc.Y) U
      (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ)) (r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
      δ δ₁ o (sc.T ^ (-(1 / 2 : ℝ))) (sc.T ^ (1 / 100 : ℝ)) :=
    { env := RationalMatrixAlgebraConditions.mono (le_trans (le_max_left _ _) (le_max_left _ _)) h_le_4956
      weight_coordinate_le_theta := h_loc_1937, valuation_bound_of_transcendental_ratio := heq, exp_le_pow_mul_exp := hX, one_div_beta_le := hβ, r_le := hrn, exists_uniform_prime_thresholds := hsup
      threshold_le_lo := le_rfl, threshold_le_root := hN1, log_margin_le := hN2, small_scale_le := le_rfl, hundred_le_u_of_scale_separation := size_le_theta_pow, log_le_log_mul_right := polynomial_relations
      scale_error_le_2 := polynomial_valuation_data, card_le := h_le_5182, threshold_le_theta_sq := polynomial_data_11, delta_nonneg_1 := prime_bound_le, delta_nonneg_2 := h_le_1655
      offset_nonneg := h_le_1001, nonneg_of_box_bound := Real.rpow_nonneg h_loc_18580.le _, lambda_nonneg := Real.rpow_nonneg h_loc_18580.le _ }
  have H := fun ε : ℝ => hM (q' := 2 ^ e') (Θ := h_arg_11094) (q₂ := 2 ^ e₂) (ε := ε) (base_point_free_affine_embedding_principle := h * sc.T ^ 2) (S₁ := sc.T)
    (hle_112 := sc.T⁻¹) (z := eq * Real.log 2) (R₀ := ⌈A⌉₊)
    hN h_loc_22471 s hq h_loc_2425 h_loc_4634 hz coordinate_height_bound_one (Nat.le_ceil _) h_arg_14022 hS₁ h_loc_9630 hlo_118 pol_110 h_loc_2635 (by linarith)
    h_ne_zero_473 hq₂ h_mem_728 h_loc_16225 h_loc_2808
  obtain ⟨log_height_rat_cast_le_1, orbit_height, h_loc_18341, -, height_linear_forms_le⟩ := H 0
  have h_le_8084 : prime_power_residue_family_condition.neg_mul_error_bound sc 7 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_174 : prime_power_residue_family_condition.neg_mul_error_bound sc 8 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_5161 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg h_loc_18580.le _
  have h_le_8505 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 8 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg h_loc_18580.le _
  have h_loc_16823 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg h_loc_18580.le _
  have h_loc_102 : Θ ^ 100 * prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ η :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_5806 (le_max_right _ _)) h_loc_16823) hlo_101
  have h_loc_5367 : ((⌈A⌉₊ : ℕ) : ℝ) = 0 ∨ 1 ≤ ((⌈A⌉₊ : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos ⌈A⌉₊ with h0 | h0
    · left; rw [h0]; simp
    · right; exact_mod_cast h0
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_le_2133 := b.height_1 (a := scale_by_seven_fifths h) (C₃ := C₃) rfl h_le_5827 h_le_5372 hM' h_lt_1269 h_loc_5653 h_loc_14183 h_le_1001 h_le_1058 h_loc_3724 h_loc_1937 h_loc_5367 h_arg_5797 h_arg_14022 hC₁
  have hrange := b.real_parameter_estimate (a := scale_by_seven_fifths h) rfl h_le_5827 h_le_5372 h_arg_5797 h_loc_3724 h_loc_1937 h_le_1001 h_le_1058 hC₁
  have h_loc_17265 := b.sqrt_error_le_2 (a := scale_by_seven_fifths h) rfl h_le_5827 h_loc_3724 h_loc_1937 h_le_1001 hC₁
  have h_loc_10232 := b.log_term_add_twice_radius_le hC₂ h_loc_1937
  have h_loc_6034 := b.logarithmic_parameter_bound_2 hC₂ h_loc_102 h_le_8084 h_le_5161 hr0 h_loc_19079 h_loc_3724 h_loc_1937 h_le_1001 h_le_8337
  have h_loc_7504 := b.bounded_coefficients_estimate h_loc_13704 h_loc_102 h_le_174 h_le_8505 hr0 h_loc_19079 h_loc_3724 h_loc_1937 h_le_1001 h_le_8337
  refine ⟨{ u := change_siegel_modulus h (2 ^ e') ⌈A⌉₊ (admissible_scale_preimage_shear (β := β) s.y)
            rat := cartier_image_condition_mono log_height_rat_cast_le_1 hrange (by linarith only [h_le_2133]) h_loc_17265
            mod := analytic_matrix_bounds_mono orbit_height le_rfl (b.two_div_product_le_inv (a := scale_by_seven_fifths h) rfl h_le_5827)
            abv := residue_condition_mono (by linarith only [h_loc_10232]) (by linarith only [h_loc_6034]) h_loc_18341
            upper := fun ζ hζ => family_le_mono (height_linear_forms_le ζ hζ) (mul_le_mul_of_nonneg_right
              (by unfold com_125.int_to_lex_product; linarith only [h_loc_7504]) (Real.sqrt_nonneg _)) }, ?_⟩
  intro hlo ζ hζ ε hε0 congruent_one_pow h_loc_19040 J'
  have h_loc_2816 : ∀ α, (h_loc_23096 α).AffineRelationSystem r k₀ (integer_threshold η) := fun α => admissible_weight_decay hN (s.le_mul_successive_sub α) (s.bound_eq α) (s.index_compatibility α)
  have h_le_7272 : 0 ≤ Real.log 2 := by linarith
  have h_loc_12149 : (e' : ℝ) * Real.log 2 ≤ eq * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : e' ≤ eq)) h_le_7272
  obtain ⟨h_mem_2319, h_loc_3196⟩ := b.exists_valuation_unit_family heq
  have h_le_7207 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ eq : ℕ) : ℝ) := by rw [h_loc_17334]; linarith
  have h_loc_19212 : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [h_loc_17334]; exact h_mem_2319
  have h2n : (0 : ℝ) ≤ 2 * (sc.n : ℝ) * Real.log 2 := by positivity
  have h_le_7345 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [h_loc_17334]; push_cast; linarith
  have h_le_8270 : Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_loc_17334]; push_cast; linarith
  have h_loc_1783 : ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [h_loc_16924, h_loc_16924, pow_add]
    exact mul_le_mul_of_nonneg_left (b.pow_le_dyadic_bound h_le_4032) (by positivity)
  set J : ∀ α, w.InvariantPairApproximation sc (2 ^ eq) ((h_loc_23096 α).concatenate_intervals h η) := fun α =>
    Classical.choice ((hsup _ (h_loc_2816 α)).1 (2 ^ eq) h_le_7207 h_loc_19212) with blo_104
  have hnα : ∀ α, SquareCornerBounds (ζ α).toInv_100 (J α).toEquivariantApproximation.toInv_100 (2 / sc.T) := by
    intro α
    obtain ⟨h_arg_7897, h_le_8544, -⟩ := prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds h_loc_22471 h_loc_19212 (J α)
    rw [← h_le_8544]
    exact prime_power_residue_family_condition.square_corner_bounds_of_residue_cell h_loc_1783 h_le_8270 (Classical.choice ((hsup _ (h_loc_2816 α)).1 (2 ^ (eq + 2 * sc.n)) h_le_7345 h_le_8270)) (ζ α) h_arg_7897
  have hpi := SquareCornerBounds.wei_100 hnα
  have hsq : Real.sqrt (∑ _α : Φ × Fin (r + 1), (2 / sc.T) ^ 2) =
      2 / sc.T * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (by positivity), mul_comm]
  have h_loc_11564 : SquareCornerBounds s.y (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)
      ((ε + 2 / sc.T) * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := by
    intro X hX
    have h1 := h_loc_19040 X hX
    have h2 := hpi X hX
    rw [hsq] at h2
    rw [add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have h_loc_4191 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * ((2 ^ e' : ℕ) : ℝ) := by
    rw [h_loc_16924]; exact b.mul_pow_le_of_log_bound hSt.exists_normal_closure_valuations.prime_estimate_identity hlo
  have hfin := (H (ε + 2 / sc.T)).2.2.2.1 h_le_7207 h_loc_4191 J h_loc_11564 J'
  have hm : 1 ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := Real.one_le_sqrt.mpr (h_lt_1269.trans hMM')
  have h_loc_12429 : |C₃| ≤ 9 * |C₁| + |C₃| + 2 := by linarith [abs_nonneg C₁]
  have noe_100 := b.log_parameter_estimate (a := scale_by_seven_fifths h) (ρ := (scale_threshold β r : ℝ)) h_loc_13037 h_loc_102 h_le_8084 h_le_5161 hr0 h_loc_19079 h_loc_3724 h_loc_1937 h_le_1001 h_le_8337 rfl h_le_5827 hε0 hm h_loc_12429
  exact fun X hX => (hfin X hX).trans noe_100

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
