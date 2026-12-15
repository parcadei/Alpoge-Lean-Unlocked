module
public import P.FiniteMeasureScaleBounds_M03453
public import P.FiniteMeasureLogConditionHolds_M51685
public import P.FiniteLogComparison_M88017
public import P.RpowMulRpowLe_M98408

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def logarithmic_distance_condition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q q₁ measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero q₁] [NeZero measure_index_size],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size ≤ q₁ →
    sc.T ^ C * measure_index_size ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer → Real.log RationalGradedStabilizer + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log measure_index_size → h_arg_10194 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₁ ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) →
        ∀ (v : Fin 3) (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size),
          siegel_uniformization_1 (fun o => (B' o, Z o)) →
            dist ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y
                  (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
              ((change_box_modulus (some (projective_residue_finset v)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
              C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))

theorem paired_distance_sq_bound {w : com_125.FlatUltrafilterModel} (s o F : w.A.M.F) {eA eB assemble_modular_levels : ℝ}
    (hA : isi_100 o ^ 2 ≤ isi_100 s ^ 2 + eA) (hB : isi_100 s ^ 2 - eB ≤ matrix_family_bilinear_form (o ⊞₂ F) s) (hC : matrix_family_bilinear_form s F ≤ assemble_modular_levels) :
    dist (s ⊞₂ F) (o ⊞₂ F) ^ 2 ≤ eA + 2 * eB + 2 * assemble_modular_levels := by
  have h1 := dist_sq_eq_symm_integral (s ⊞₂ F) (o ⊞₂ F)
  have h2 := norm_add_sq_1 s F
  have h3 := norm_add_sq_1 o F
  have h4 := pairing_box_add_of_opposite (o ⊞₂ F) s F
  have h5 := pairing_box_add_of_opposite F o F
  have abv_100 := matrix_family_pairing_comm (s ⊞₂ F) (o ⊞₂ F)
  have h7 := matrix_family_pairing_comm (o ⊞₂ F) F
  have h_loc_9582 := pairing_self_eq_norm_sq F
  have h_loc_102 := matrix_family_pairing_comm o F
  linarith

theorem finite_log_estimate_9 : logarithmic_distance_condition := by
  obtain ⟨c₁, C₁, h₁⟩ := PrimeResidueMeasure_4.finite_measure_log_condition_holds
  obtain ⟨c₂, C₂, h₂⟩ := PrimeResidueMeasure_4.finite_log_comparison
  obtain ⟨c₃, C₃, h₃⟩ := PrimeResidueMeasure_4.prime_log_estimate
  set C' : ℝ := |C₁| + 2 * |C₂| + 2 * |C₃| with hC'
  refine ⟨max c₁ (max c₂ c₃), max (Real.sqrt C') (max C₁ (max C₂ C₃)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q q₁ measure_index_size _ _ _ _ hN hR h_le_4957 hq₁ hQ hY hl₁ hl₂ h_arg_239 h_arg_13924 h_arg_56 h_arg_2746
    J ζ hζ v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ (max c₂ c₃))
  have hR₂ := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have h_loc_19996 := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hl₂' : Real.log RationalGradedStabilizer ≤ US := by
    have := Real.log_nonneg pol_110
    have := Real.log_nonneg ((one_le_pow₀ pol_110).trans hR.env.cubic_splitting_bound)
    linarith
  have hQi : ∀ is_valuation_admissible : ℝ, is_valuation_admissible ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) → sc.T ^ is_valuation_admissible * (measure_index_size : ℝ) ≤ Q := fun is_valuation_admissible hi =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le pol_110 hi) (Nat.cast_nonneg _)) hQ
  have hQ₁ := hQi C₁ ((le_max_left _ _).trans (le_max_right _ _))
  have hQ₂ := hQi C₂ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_loc_19449 := hQi C₃ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hA := h₁ hN hR₁ h_le_4957 hq₁ hQ₁ hY hl₁ hl₂' h_arg_239 h_arg_13924 h_arg_56 h_arg_2746 J ζ hζ v B' Z hU
  have hB := h₂ hN hR₂ h_le_4957 hq₁ hQ₂ hY hl₁ hl₂ h_arg_239 h_arg_13924 h_arg_56 h_arg_2746 J ζ hζ v B' Z hU
  have hC := h₃ hN h_loc_19996 h_le_4957 hq₁ h_loc_19449 hY hl₁ hl₂' h_arg_239 h_arg_13924 h_arg_56 h_arg_2746 J ζ hζ v B' Z hU
  clear hY
  have hsq := paired_distance_sq_bound _ _ _ hA hB hC
  set M : ℝ := (Fintype.card (AdmissibleScale Φ β r) : ℝ) with hM
  have first_period_eq : 0 ≤ M := Nat.cast_nonneg _
  have h_le_3914 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _
  have h_le_7173 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := mul_nonneg (sq_nonneg _) first_period_eq
  have analytic_geometry : 0 ≤ C' := by positivity
  have key : ∀ d : ℝ, 0 ≤ d →
      d ^ 2 ≤ C₁ * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M + 2 * (C₂ * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M) + 2 * (C₃ * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M) →
      d ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M := by
    intro d has_matrix_derivative_at_ratio hd
    have k₁ : C₁ * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M ≤ |C₁| * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h_le_7173
    have k₂ : C₂ * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M ≤ |C₂| * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h_le_7173
    have k₃ : C₃ * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M ≤ |C₃| * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) h_le_7173
    have hK : (Real.sqrt C' * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M) ^ 2 = C' * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := by
      rw [mul_pow, mul_pow, Real.sq_sqrt analytic_geometry, Real.sq_sqrt first_period_eq]
    have hK0 : 0 ≤ Real.sqrt C' * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M := by positivity
    have has_deriv_at_linear_mul_difference : d ^ 2 ≤ (Real.sqrt C' * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M) ^ 2 := by
      have hsplit : (|C₁| + 2 * |C₂| + 2 * |C₃|) * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M = |C₁| * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M +
          2 * (|C₂| * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M) + 2 * (|C₃| * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M) := by ring
      rw [hK, hC', hsplit]; linarith [k₁, k₂, k₃, hd]
    have h_loc_1026 : d ≤ Real.sqrt C' * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M := by
      nlinarith [has_deriv_at_linear_mul_difference, has_matrix_derivative_at_ratio, hK0]
    exact h_loc_1026.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h_le_3914)
      (Real.sqrt_nonneg _))
  exact key _ dist_nonneg hsq

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
