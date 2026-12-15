module
public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.SmulConcatenateIntervals_M16458
public import P.ExistsUniformFiniteScaleBound_M74462
public import P.ExistsChartForParameterFiber_M97304
public import P.ExistsBoundAfterMatrixMap_M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem finite_measure_bounds_of_scale_parameters : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer : ℕ} [NeZero RationalGradedStabilizer],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    h_arg_10194 ≤ Real.log RationalGradedStabilizer → Real.log RationalGradedStabilizer ≤ US →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∃ invariant_pair_approx : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer (preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        SquareCornerBounds (Inv_100.smul (scale_threshold β r : ℝ≥0) (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)) (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx)
          ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) := by
  obtain ⟨c, hc⟩ := ModularMeasure_5.finite_measure_scale_of_parameters
  exact ⟨c, fun hN hR hlo height_linear_forms_le J => hc hN hR hlo height_linear_forms_le J⟩

theorem transform_root_certificate_coordinates {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : FiniteScaleParameters h η β r k₀) (hr : 1 ≤ r) (i : ℕ) :
    complex_period_condition.sign_order_of_weights (Φ := Unit) (r := coordinates_of_weight_operator β r) (2 * r : ℝ≥0) (fun b => preserves_sum_symplectic_forms h η β r k₀ i (b.2 : ℕ)) () =
        DiscreteScaleBounds.sign_order_of_bounds (coordinates_of_weight_operator β r) ((transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η)
          ((coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η) ∧
      DiscreteScaleBounds.sign_order_of_bounds (coordinates_of_weight_operator β r) ((transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η)
          ((coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η) =
        fun l : Fin (coordinates_of_weight_operator β r + 1) => (scale_threshold β r : ℝ≥0) • (reindex_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) (l : ℕ)).concatenate_intervals h η := by
  have hr' : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
  have h_le_4404 : (0 : ℝ≥0) < 2 * r := mul_pos two_pos (lt_of_lt_of_le one_pos hr')
  refine ⟨?_, ?_⟩
  · funext l j μ
    simp only [complex_period_condition.sign_order_of_weights, preserves_sum_symplectic_forms, root_certificate_at, DiscreteScaleBounds.sign_order_of_bounds, Pi.smul_apply, smul_eq_mul, RootEnumerationCertificate.concatenate_intervals]
    split_ifs with hμ
    · have hd : ((coordinates_of_weight_operator β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) h_le_4404).ne'
      rw [mul_div_cancel₀ _ hd]
    · simp
  · funext l j μ
    simp only [DiscreteScaleBounds.sign_order_of_bounds, reindex_root_certificate, RootEnumerationCertificate.concatenate_intervals, Pi.smul_apply, smul_eq_mul]
    split_ifs with hμ
    · have hρ : (scale_threshold β r : ℝ≥0) ≠ 0 := by
        unfold scale_threshold
        exact_mod_cast (by omega : coordinates_of_weight_operator β r + 2 * r ≠ 0)
      rw [mul_div_cancel₀ _ hρ]
    · simp

theorem exists_finite_scale_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 → rational_scale_bound β r sc h_arg_10194 US RationalGradedStabilizer Q →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (Φ := Φ) (β := β) (r := r) h η k₀ x).concatenate_intervals h η),
      ∃ invariant_pair_approx : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer (preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        SquareCornerBounds (Inv_100.smul (scale_threshold β r : ℝ≥0) (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)) (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx)
            ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) ∧
          (∀ v : marked_geometric_fiber, SquareCornerBounds (change_box_modulus (Φ := Φ) (β := β) (r := r) v Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
            (Inv_100.smul ((scale_threshold β r : ℝ≥0)⁻¹)
              (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q) v (2 * r : ℝ≥0) (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx)))
            (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))) ∧
          ∀ i : Fin 3, wit_102 (change_box_modulus (Φ := Φ) (β := β) (r := r) (some (projective_residue_finset i)) Q
            (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)) (sc.G ^ 2) (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  obtain ⟨c₁, hc₁⟩ := finite_measure_bounds_of_scale_parameters
  obtain ⟨c₂, hc₂⟩ := FiniteTypeMeasure_3.exists_uniform_finite_scale_bound
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q _ _ hN hR hS J
  obtain ⟨invariant_pair_approx, h_loc_16190⟩ := hc₁ hN (FiniteMeasureScaleBounds.mono (le_max_left _ _) hR) hS.2.1 hS.2.2.1 J
  refine ⟨invariant_pair_approx, h_loc_16190, fun v => ?_, hc₂ hN (FiniteMeasureScaleBounds.mono (le_max_right _ _) hR) hS J invariant_pair_approx h_loc_16190⟩
  have hρ : ((scale_threshold β r : ℕ) : ℝ) ≠ 0 := by
    have : scale_threshold β r ≠ 0 := by
      unfold scale_threshold
      have := hN.one_le_rank
      omega
    exact_mod_cast this
  have hn := SquareCornerBounds.smul ((scale_threshold β r : ℝ≥0)⁻¹) (complex_period_condition.square_corner_comparison (q' := fun _ : AdmissibleScale Φ β r => Q) v (2 * r : ℝ≥0) h_loc_16190)
  intro X hX
  refine (hn X hX).trans (le_of_eq ?_)
  push_cast
  field_simp

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate
