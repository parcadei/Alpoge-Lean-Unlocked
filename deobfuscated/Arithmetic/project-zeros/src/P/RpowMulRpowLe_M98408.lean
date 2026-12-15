module
public import P.FiniteMeasureScaleBounds_M03453
public import P.ScalarExtensionOfRegularity_M69434
public import P.UniformizationMulVec_M53616
public import P.ThresholdAffineRelations_M65739
public import P.FrameMassUnionLeSum_M72227
public import P.WeightScaleCardLowerBound_M02800
public import P.TransformRootCertificateCoordinates_M48431
public import P.ExistsChartForParameterFiber_M97304
public import P.InvariantPairEstimate_M07945
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.UniformizationRowSum_M01645
public import P.NonnegativeFamilyBoundZero_M16394
public import P.ProjectionActionEqZeroOfLoc_M30268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

private theorem rpow_mul_rpow_le {T a b c : ℝ} (hT : 1 ≤ T) (h : a + b ≤ c) : T ^ a * T ^ b ≤ T ^ c := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hT h

def prime_measure_hypothesis_2 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q q₁ measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero q₁] [NeZero measure_index_size],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size ≤ q₁ →
    sc.T ^ C * measure_index_size ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer → Real.log RationalGradedStabilizer ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log measure_index_size → h_arg_10194 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₁ ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) →
        ∀ (v : Fin 3) (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size),
          siegel_uniformization_1 (fun o => (B' o, Z o)) →
            matrix_family_bilinear_form ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ)

theorem prime_log_estimate : prime_measure_hypothesis_2 := by
  obtain ⟨submodule_size_bound, hK⟩ := reindex_root_certificate.finite_measure_bounds_of_scale_parameters
  refine ⟨submodule_size_bound, 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q q₁ measure_index_size _ _ _ _ hN hR h_le_4957 h_arg_6980 h_ne_zero_107 h_loc_13687 h_le_8366 h_arg_13818 h_arg_12155
    h_arg_4376 h_le_7345 h_arg_9688 J h_arg_1601 h_arg_14538 v B' Z h_mem_481
  classical
  have h_loc_5448 : siegel_uniformization_1 B' := ((uniform_pair_iff (E := B') (E' := Z)).1 h_mem_481).1
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hM : Fintype.card (AdmissibleScale Φ β r) = 0 := Fintype.card_eq_zero
    have hH : H B' = 0 := by
      rw [entropy_uniform h_loc_5448, Fintype.card_pi]
      simp
    have h2 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ^ 2 = H B' := local_value_sq_eq h_loc_5448.1
    rw [hH] at h2
    have hn : dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 h2
    rw [dist_eq_zero.1 hn, bilinear_form_zero_right, hM]
    simp
  have aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hR.env.exists_small_power_specialization
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 5000 ≤ sc.T := aev_102.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) continuous_matrix_eq_2
  have h_mem_1604 : (1000 : ℝ) ≤ sc.T := by
    refine le_trans ?_ continuous_matrix_eq_2
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_loc_21160 : (4 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 243).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) continuous_matrix_eq_2
  clear continuous_matrix_eq_2
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_11725 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.step_bound
  have hM1 : (1 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) := by exact_mod_cast Fintype.card_pos
  have first_period_eq : (0 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) := by linarith
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_loc_13511 : (0 : ℝ) < measure_index_size := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne measure_index_size)
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have h_loc_18063 : (Q : ℝ) ≤ RationalGradedStabilizer := by
    have h4 : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 := by
      have ha : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r := one_le_pow₀ (by norm_num)
      have hb : (1 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ coordinates_of_weight_operator β r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) h_ne_zero_1243
    calc (Q : ℝ) = 1 * Q := by ring
      _ ≤ 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h4 h_ne_zero_368.le
      _ ≤ RationalGradedStabilizer := h_le_4957
  have h_loc_3091 : (measure_index_size : ℝ) * sc.T ^ 10 ≤ Q := by
    have e : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
    have h : sc.T ^ (10 : ℝ) * measure_index_size ≤ Q := h_ne_zero_107
    rw [e] at h
    rw [mul_comm]
    exact h
  have h_loc_17952 : (measure_index_size : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right h_loc_13511.le h_ne_zero_1243) h_loc_3091
  have h_le_4631 : Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ) := h_arg_13818.trans hR.small_scale_le
  have h_loc_3196 : Real.log Q ≤ US := (Real.log_le_log h_ne_zero_368 h_loc_18063).trans h_arg_13818
  have h_loc_2990 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_loc_3196.trans hR.small_scale_le
  have h_le_6970 : Real.log measure_index_size ≤ US := (Real.log_le_log h_loc_13511 h_loc_17952).trans h_loc_3196
  have hle_124 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have h_loc_12477 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY adj_101, mul_pos sc.tau_pos h_ne_zero_368]
  set ρ : ℝ≥0 := (scale_threshold β r : ℝ≥0) with h_loc_19799
  have h_le_5827 : (1 : ℝ) ≤ (ρ : ℝ) := by
    have : 1 ≤ scale_threshold β r := by have := hN.one_le_rank; unfold scale_threshold; omega
    rw [h_loc_19799]
    exact_mod_cast this
  have h_lt_505 : (0 : ℝ) < (ρ : ℝ) := by linarith
  obtain ⟨invariant_pair_approx, h_loc_16190⟩ := hK hN (hR.mono le_rfl) h_le_8366 h_arg_13818 J
  have hsup := hR.exists_uniform_prime_thresholds (geometric_root_certificate η r k₀) (threshold_affine_relations η r k₀)
  obtain ⟨Js⟩ := hsup.1 Q h_le_7345 h_loc_3196
  obtain ⟨h_loc_18295, -⟩ := hsup.2 measure_index_size h_arg_4376 h_le_6970
  have wed_100 : ∀ u : ℤ, (some (projective_residue_finset v) : marked_geometric_fiber) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : projective_residue_finset v = u := Option.some.inj hu
    subst hu'
    fin_cases v <;> simp [projective_residue_finset]
  have h_le_2761 : ((coordinates_of_weight_operator β r : ℕ) : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (PrimeMeasure_11.weight_scale_card_lower_bound (Φ := Φ) hN).2.trans h_loc_11725
  have h_loc_21546 : ∀ _ _ : AdmissibleScale Φ β r, (3 : ℝ) ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ RationalGradedStabilizer := by
    intro _ _
    have neg_three_quarters_lt_im : (3 : ℝ) ^ coordinates_of_weight_operator β r ≤ 4 ^ coordinates_of_weight_operator β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hpos : 0 ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    nlinarith [mul_le_mul_of_nonneg_right neg_three_quarters_lt_im hpos]
  have h_loc_20222 := complex_period_condition.invariant_approximation_of_modular_divisibility (w := w) (Φ := Φ × Fin (r + 1)) (r := coordinates_of_weight_operator β r)
    (Q := fun _ => RationalGradedStabilizer) (Q' := fun _ => Q) (g := fun x => reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) aev_102
    (some (projective_residue_finset v)) wed_100 (2 * r : ℝ≥0) h_le_2761 invariant_pair_approx (fun x => (invariant_pair_approx x).concatenate_intervals) (fun x => (invariant_pair_approx x).le_one) h_loc_21546
    (fun _ => h_loc_12477) (fun _ => h_le_4631) h_loc_11725
  have h_loc_13041 : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : characteristic_locus → AdmissibleScale Φ β r → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
      matrix_family_bilinear_form (complex_period_condition.marked_fiber_observable (w := w) P sc.n (complex_period_condition.sign_order_of_weights (2 * r : ℝ≥0)
               (fun x : AdmissibleScale Φ β r => reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) E (some (projective_residue_finset v)))
               (witt_lift_matrix_condition (w.core P).W' B') ≤
        (ρ : ℝ) * matrix_family_bilinear_form (Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n (fun _ => (geometric_root_certificate η r k₀).concatenate_intervals h η) E)
          (witt_lift_matrix_condition (w.core P).W' B') + 0 * isi_100 (witt_lift_matrix_condition (w.core P).W' B') := by
    intro P _ h7 E hE
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hle : ∀ (φ : Φ × Fin (r + 1)) (i : Fin (coordinates_of_weight_operator β r + 1)) m μ,
        complex_period_condition.sign_order_of_weights (2 * r : ℝ≥0) (fun x : AdmissibleScale Φ β r => reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ ≤
          (ρ • (geometric_root_certificate η r k₀).concatenate_intervals h η) m μ := by
      intro φ i m μ
      have e1 := (reindex_root_certificate.transform_root_certificate_coordinates hN hN.one_le_rank (φ.2 : ℕ)).1
      have e2 := (reindex_root_certificate.transform_root_certificate_coordinates hN hN.one_le_rank (φ.2 : ℕ)).2
      have e : complex_period_condition.sign_order_of_weights (2 * r : ℝ≥0)
          (fun x : AdmissibleScale Φ β r => reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ =
          ρ * (reindex_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ (φ.2 : ℕ)) (i : ℕ)).concatenate_intervals h η m μ := by
        rw [show complex_period_condition.sign_order_of_weights (2 * r : ℝ≥0) (fun x : AdmissibleScale Φ β r => reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ =
          complex_period_condition.sign_order_of_weights (Φ := Unit) (r := coordinates_of_weight_operator β r) (2 * r : ℝ≥0)
            (fun b => reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (φ.2 : ℕ) (b.2 : ℕ)) () from rfl, e1, e2]
        rfl
      rw [e]
      show ρ * _ ≤ ρ * _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [RootEnumerationCertificate.concatenate_intervals]
      split_ifs
      · exact root_certificate_of_admissible_scale_1 hN.initial_index_nonpos hN.one_le_rank hN.inv_sq_pos (φ, i) m _
      · exact le_rfl
    have h_loc_6740 := dominated_family_estimate (w := w) P h7 sc.n
      (complex_period_condition.sign_order_of_weights (2 * r : ℝ≥0) (fun x : AdmissibleScale Φ β r => reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (fun φ i => nonnegative_function_family_bound.smul (invariant_pair_approx (φ, i)).concatenate_intervals _) (Js.concatenate_intervals.smul ρ) hle hE (projective_residue_finset v) h_loc_5448.1
    have hm : Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n (fun _ => ρ • (geometric_root_certificate η r k₀).concatenate_intervals h η) E =
        ρ • Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n (fun _ => (geometric_root_certificate η r k₀).concatenate_intervals h η) E :=
      Cone.weighted_span_nnreal_smul (w.sys P h7) (fun _ => Js.concatenate_intervals) ρ hE
    rw [hm, bilinear_form_smul_left] at h_loc_6740
    linarith
  have h_le_1727 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg adj_101.le _
  have submodule_criterion : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; congr 1; norm_num
  have h4 : (4 : ℝ) ≤ sc.T ^ (1 / 243 : ℝ) := by
    have h1 : (4 : ℝ) ^ ((243 : ℕ) : ℝ) ≤ sc.T := by
      rw [Real.rpow_natCast]
      exact h_loc_21160
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 243)
    rw [← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have h_le_8143 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 1 / 4 := by
    rw [submodule_criterion, Real.rpow_neg adj_101.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
    linarith [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  have hD := PrimeCutoffBounds.scale_sequence_estimate (w := w) aev_102 h_loc_11725 (fun _ : AdmissibleScale Φ β r => Js) h_loc_18295 h_loc_3091 h_loc_2990 h_loc_13687
    h_loc_20222 h_le_1727 h_le_8143 (by positivity : (0 : ℝ) ≤ (ρ : ℝ)) le_rfl h_mem_481 h_loc_13041
  set X : characteristic_locus → ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q) := fun o => combine_residue_families_1 (B' o) (Z o) with h_loc_21112
  have hX : siegel_uniformization_1 X := LocalPrimeMeasures.siegel_uniformization_translate h_mem_481 (fun z α => ((z α).val : ZMod Q))
  set ξ := complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset v)) (2 * r : ℝ≥0) (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx)
    with hξ
  have h_loc_19040 : SquareCornerBounds (change_box_modulus (β := β) (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)) (ξ.smul ρ⁻¹)
      ((ρ⁻¹ : ℝ≥0) * ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))) :=
    SquareCornerBounds.smul _ (complex_period_condition.square_corner_comparison _ _ h_loc_16190)
  have hd := h_loc_19040 X hX
  set F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' with hF
  have hn2 : isi_100 F ^ 2 = H B' := local_value_sq_eq h_loc_5448.1
  have hH : H B' = Fintype.card (AdmissibleScale Φ β r) * Real.log Q := by
    rw [entropy_uniform h_loc_5448, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ, Nat.cast_pow,
      Real.log_pow]
  have h_loc_12245 : isi_100 F = Real.sqrt (Fintype.card (AdmissibleScale Φ β r) * Real.log Q) := by
    rw [← hH, ← hn2, Real.sqrt_sq (matrix_norm_nonneg _)]
  have L := MetricCone.pairing_sub_le_dist_mul_norm F ((change_box_modulus (β := β) (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y X)
    ((ξ.smul ρ⁻¹).Y X)
  rw [MetricCone.matrix_family_pairing_comm F, MetricCone.matrix_family_pairing_comm F] at L
  have L' := sub_le_iff_le_add'.mp L
  have hx₁ : matrix_family_bilinear_form ((ξ.smul ρ⁻¹).Y X) F = ((ρ⁻¹ : ℝ≥0) : ℝ) * matrix_family_bilinear_form (ξ.Y X) F := bilinear_form_smul_left _ _ _
  have hρr : ((ρ : ℝ≥0) : ℝ) = (scale_threshold β r : ℝ) := by rw [h_loc_19799]; simp
  have hdist : dist ((change_box_modulus (β := β) (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y X)
      ((ξ.smul ρ⁻¹).Y X) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    refine hd.trans (le_of_eq ?_)
    have hr0 : (scale_threshold β r : ℝ) ≠ 0 := by rw [← hρr]; linarith
    rw [NNReal.coe_inv, hρr]
    field_simp
  set S := Real.sqrt (Fintype.card (AdmissibleScale Φ β r) * Real.log Q) with h_loc_17124
  set M : ℝ := (Fintype.card (AdmissibleScale Φ β r) : ℝ) with h_arg_5284
  set u := sc.T ^ (1 / 2000 : ℝ) with hu
  clear_value S
  clear_value M u
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg adj_101.le _
  have hu2 : u ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_mem_1607 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt first_period_eq
  have h_loc_15991 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have h_loc_16632 : 1 ≤ Real.sqrt M := by
    have h := Real.sqrt_le_sqrt hM1
    rwa [Real.sqrt_one] at h
  have h_loc_3530 : Real.sqrt M ≤ M := by
    calc Real.sqrt M = Real.sqrt M * 1 := by ring
      _ ≤ Real.sqrt M * Real.sqrt M := mul_le_mul_of_nonneg_left h_loc_16632 h_loc_15991
      _ = M := h_mem_1607
  have hS0 : 0 ≤ S := by rw [h_loc_17124]; exact Real.sqrt_nonneg _
  have h_le_7875 : S ≤ Real.sqrt M * u := by
    rw [h_loc_17124, ← Real.sqrt_sq hu0, ← Real.sqrt_mul first_period_eq]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h_loc_2990.trans_eq hu2.symm) first_period_eq)
  have h_le_8454 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 = sc.T ^ (-(2 / 729 : ℝ)) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    congr 1
    norm_num
  have h_le_4193 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := sq_nonneg _
  have f2 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 * u ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := by
    rw [submodule_criterion, hu, h_le_8454]; exact rpow_mul_rpow_le pol_110 (by norm_num)
  have map_ring_bifiltration_exp_mul_exp : u ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * sc.T := by
    rw [hu, h_le_8454]
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (-(2 / 729 : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T ^ (-(2 / 729 : ℝ)) * sc.T := by rw [Real.rpow_add adj_101, Real.rpow_one]
  have number_field_polynomial_4 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; congr 1; norm_num
  have h_le_768 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by rw [number_field_polynomial_4]; exact Real.rpow_nonneg adj_101.le _
  have lie_bracket_matrix_intertwine : prime_power_residue_family_condition.neg_mul_error_bound sc 1 * u ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := by
    rw [number_field_polynomial_4, hu, h_le_8454]; exact rpow_mul_rpow_le pol_110 (by norm_num)
  have bracket_eq_zero_of_fixed : 1000 * sc.e * sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := by
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := aev_102.2.2
    have h0 : 1000 * sc.e ≤ sc.T * sc.T ^ (-20 : ℝ) := mul_le_mul h_mem_1604 he sc.ramification_index_pos.le adj_101.le
    have h1 : 1000 * sc.e * sc.T ≤ sc.T * sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right h0 adj_101.le
    have h2 : sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-18 : ℝ) := by
      rw [show sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (1 : ℝ) * sc.T ^ (-20 : ℝ) * sc.T ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add adj_101, ← Real.rpow_add adj_101]
      norm_num
    rw [h_le_8454]
    exact h1.trans (h2.le.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)))
  have a1 : ((ρ⁻¹ : ℝ≥0) : ℝ) * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * S) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := by
    have hri : ((ρ⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv]; exact inv_le_one_of_one_le₀ h_le_5827
    have par_102 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * S := mul_nonneg h_le_1727 hS0
    have c1 := mul_le_mul_of_nonneg_right hri par_102
    have evr_100 := mul_le_mul_of_nonneg_left h_le_7875 h_le_1727
    have blm_100 : Real.sqrt M * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * u) ≤ Real.sqrt M * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 :=
      mul_le_mul_of_nonneg_left f2 h_loc_15991
    have def_100 : Real.sqrt M * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 ≤ M * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := mul_le_mul_of_nonneg_right h_loc_3530 h_le_4193
    linarith
  have a2 : Real.sqrt M / sc.T * S ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := by
    rw [div_mul_eq_mul_div, div_le_iff₀ adj_101]
    have evr_100 := mul_le_mul_of_nonneg_left h_le_7875 h_loc_15991
    have blm_100 : Real.sqrt M * (Real.sqrt M * u) = M * u := by rw [← mul_assoc, h_mem_1607]
    have c := mul_le_mul_of_nonneg_left map_ring_bifiltration_exp_mul_exp first_period_eq
    linarith
  have a3 : 1000 * sc.e * sc.T * M ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := mul_le_mul_of_nonneg_right bracket_eq_zero_of_fixed first_period_eq
  have le_one_sub_inv_mul : S * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := by
    have evr_100 : S * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M) ≤ Real.sqrt M * u * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M) :=
      mul_le_mul_of_nonneg_right h_le_7875 (mul_nonneg h_le_768 h_loc_15991)
    have blm_100 : Real.sqrt M * u * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M) = M * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * u) := by
      linear_combination (u * prime_power_residue_family_condition.neg_mul_error_bound sc 1) * h_mem_1607
    have c := mul_le_mul_of_nonneg_left lie_bracket_matrix_intertwine first_period_eq
    linarith
  have h_loc_6198 : ((ρ⁻¹ : ℝ≥0) : ℝ) * matrix_family_bilinear_form (ξ.Y X) F ≤
      ((ρ⁻¹ : ℝ≥0) : ℝ) * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * S) + Real.sqrt M / sc.T * S + 1000 * sc.e * sc.T * M := by
    have h := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg (ρ⁻¹))
    have hr : ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ) = 1 := by rw [NNReal.coe_inv]; exact inv_mul_cancel₀ h_lt_505.ne'
    calc ((ρ⁻¹ : ℝ≥0) : ℝ) * matrix_family_bilinear_form (ξ.Y X) F ≤ _ := h
      _ = ((ρ⁻¹ : ℝ≥0) : ℝ) * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * S) + (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (Real.sqrt M / sc.T * S) +
          (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (1000 * sc.e * sc.T * M) := by ring
      _ = _ := by rw [hr]; ring
  have h_le_3771 := mul_le_mul_of_nonneg_left hdist (matrix_norm_nonneg F)
  rw [h_loc_12245] at h_le_3771 L'
  rw [hx₁] at L'
  have hpos := mul_nonneg h_le_4193 first_period_eq
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4
