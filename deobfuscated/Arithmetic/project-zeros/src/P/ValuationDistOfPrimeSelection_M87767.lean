module

public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.FiniteMeasureScaleBounds_M03453
public import P.NonnegativeFamilyOfDegreeLe_M69072
public import P.ExistsSmoothCutoffBall_M09014
public import P.InvariantSiegelFamilyEstimate_M53715
public import P.ExistsUniformDifferentialPointBound_M94457
public import P.NonnegativeFamilyBoundSmul_M10515
public import P.WeightedFibreEstimateAdd_M79588
public import P.PrimeWeightTransfer_M64957
public import P.AdjacentNormDifferenceLe_M58997
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SeparatedScaleBounds_M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.PrimeResidueBounds
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem observable_close_of_dist_bound {w : com_125.FlatUltrafilterModel} {P : Nat.Primes} {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {x y y' : (characteristic_locus → σ → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ d : ℝ} (hxy : observable_family_close δ x y)
    (hd : ∀ E, siegel_uniformization_1 E → dist (y E) (y' E) ≤ d) : observable_family_close (δ + 2 * d) x y' := by
  intro E E' hE
  have hy := hd E' hE.snd
  have h1 := hxy E E' hE
  have a1 : dist (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E') ≤ d := by
    have := dist_translate_scaled_sum (x (fun ω => E ω + E' ω)) (y' E') (x (fun ω => E ω + E' ω)) (y E')
    rw [dist_self, zero_add] at this
    exact this.trans (by rw [dist_comm]; exact hy)
  have a3 : dist (x E ⊞₂ y E') (x E ⊞₂ y' E') ≤ d := by
    have := dist_translate_scaled_sum (x E) (y E') (x E) (y' E')
    rw [dist_self, zero_add] at this
    exact this.trans hy
  linarith [dist_triangle4 (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E')
    (x E ⊞₂ y E') (x E ⊞₂ y' E')]

theorem invariant_siegel_family_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : Inv_100 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : Full_1.siegel_scale_estimate sc τ' y yp e) (he : e ≤ e') : Full_1.siegel_scale_estimate sc τ' y yp e' :=
  fun X hX => com_125.indexed_polynomial_family_parameter_condition.hol_101.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem le_of_one_smul {w : com_125.FlatUltrafilterModel} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ (Inv_100.smul 1 y) δ) : Le act ξ y δ := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  have e : (Inv_100.smul 1 y).Y X = y.Y X := one_smul _ _
  have := h.2 A X h_le_5470
  rwa [e] at this

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.PrimeResidueBounds

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.complex_period_condition.PrimeConfiguration

theorem valuation_dist_of_prime_selection : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q Q₂ : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero Q₂],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 → rational_scale_bound β r sc h_arg_10194 US RationalGradedStabilizer Q →
    h * sc.T ^ 2 * Q₂ ≤ Q → zc ≤ Real.log Q₂ → h_arg_10194 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    ∀ (invariant_pair_approx : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer (preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc Q₂ ((root_enumeration_of_admissible_scale (β := β) h η k₀ x).concatenate_intervals h η)) (α : Φ × Fin (r + 1)),
      Le combine_residue_families_1 (eval_sum_elim_eq_algebra_map_mul h η β r k₀ Q invariant_pair_approx α) (Inv_100.wei_100 fun b : Unit × Fin (coordinates_of_weight_operator β r + 1) => (J₂ (α, b.2)).toEquivariantApproximation.toInv_100)
        (C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 + C * η * Real.sqrt (r * Θ * (coordinates_of_weight_operator β r + 1))) := by
  obtain ⟨cS, hS⟩ := ExtendedRiemannHypothesis_1.CutOutInWeight_1.NonnegativeMeasureBounds_3.exists_uniform_differential_point_bound
  obtain ⟨cF, hF⟩ := measure_scale_bounds_of_parameters
  obtain ⟨eq_zero_of_forall_lie_eq_zero, h_le_5949⟩ := IntegralMajorant.finite_scale_estimate_1
  obtain ⟨coordinate_transform, hB⟩ := finite_scale_implies_measure_bounds
  refine ⟨max 1000 (max cS (max cF (max eq_zero_of_forall_lie_eq_zero coordinate_transform))), 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q Q₂ _ _ _ hN hR hSd hQ₂ h_arg_4794 h_arg_12626 h_le_68 hY invariant_pair_approx J₂ α
  have hRS := hR.mono ((le_max_left cS _).trans (le_max_right 1000 _))
  have h_loc_21359 := hR.mono (((le_max_left cF _).trans (le_max_right cS _)).trans (le_max_right 1000 _))
  have hRT := hR.mono ((((le_max_left eq_zero_of_forall_lie_eq_zero coordinate_transform).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  have h_loc_13832 := hR.mono ((((le_max_right eq_zero_of_forall_lie_eq_zero coordinate_transform).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  obtain ⟨h_loc_3362, h_loc_11378⟩ := hB hN h_loc_13832 hSd invariant_pair_approx α
  obtain ⟨-, -, -, -, h_loc_6340, h_le_1171, -, h_le_2983⟩ := hS hN hRS.env hRS.weight_coordinate_le_theta hRS.one_div_beta_le
  obtain ⟨h_le_4957, -, -, h_le_4890, -⟩ := hSd
  have aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hR.env.exists_small_power_specialization
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) aev_102.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aev_102.1
  obtain ⟨identity_matrix_embedding, h_loc_20585, h_arg_329, -, -, -⟩ := neg_mul_error_comparison aev_102
  have h_loc_18332 : prime_power_residue_family_condition.neg_mul_error_bound sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have h_le_3914 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := Real.rpow_nonneg adj_101.le _
  have h_loc_22993 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have h_loc_19625 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 200 := le_trans (le_mul_of_one_le_left h_le_2983 h_loc_22993) identity_matrix_embedding
  have h_le_1969 : 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_ne_zero_368 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h_loc_5132 : (0 : ℝ) < Q₂ := Nat.cast_pos.mpr (NeZero.pos Q₂)
  have hr1 : (1 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (coordinates_of_weight_operator β r)]
  have h_loc_18063 : (Q : ℝ) ≤ RationalGradedStabilizer := by
    refine le_trans ?_ h_le_4957
    have h4 : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r := one_le_pow₀ (by norm_num)
    have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
    have h1 : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this h_ne_zero_1243 zero_le_one (by linarith)
      linarith
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h1 h_ne_zero_368.le
  have h_le_1508 : 0 ≤ Real.log RationalGradedStabilizer := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne RationalGradedStabilizer))
  have h_loc_2990 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log h_ne_zero_368 h_loc_18063
    linarith
  have h_loc_20140 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_68.trans hR.small_scale_le
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left pol_110 adj_101.le
      _ = sc.T ^ 2 := (sq _).symm
  have h_le_8822 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left h_loc_10516 (mul_nonneg (by norm_num) hy)) hY
    · have h0 : 10 * sc.Y ^ sc.n * sc.T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) adj_101.le
      exact h0.trans (mul_pos sc.tau_pos h_loc_5132).le
  have hnm : (Fintype.card (Unit × Fin (coordinates_of_weight_operator β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
    have := h_loc_6340
    have hi : (0 : ℝ) ≤ (((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have h_le_4404 : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [h_le_4404] at this
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨hyS, hyR⟩ := prime_weight_transfer aev_102 Q₂ 1 (by rw [NNReal.coe_one]; exact h_loc_22993)
    (a' := fun b : Unit × Fin (coordinates_of_weight_operator β r + 1) => (root_enumeration_of_admissible_scale (β := β) h η k₀ (α, b.2)).concatenate_intervals h η)
    (fun b => (J₂ (α, b.2)).concatenate_intervals) (fun b => (J₂ (α, b.2)).le_one) (fun b => J₂ (α, b.2)) hnm h_le_8822
    (fun _ => h_loc_20140)
  have hε : 11 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ 1 / 10 := by linarith
  have h_le_1001 : 0 ≤ 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by linarith
  have h_le_1058 : 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 1 := by linarith
  have h_loc_965 := FiniteIndexData.cartier_image_condition_mono hyR le_rfl le_rfl (show 1 / sc.T ≤ 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 by linarith)
  have h_loc_10052 := PrimeResidueBounds.invariant_siegel_family_estimate hyS (show prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ 11 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 by linarith)
  have hτ : 0 < sc.τ / sc.T := div_pos sc.tau_pos adj_101
  have h_mem_2368 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.tau_pos.le pol_110
  have hq : ∀ _ : Unit × Fin (coordinates_of_weight_operator β r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q₂ := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ adj_101]
    exact h_le_8822
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) hR.env.cubic_splitting_bound
  have hQ' : ∀ _ : Unit × Fin (coordinates_of_weight_operator β r + 1), (Q₂ : ℝ) ≤ sc.τ / sc.T * Q := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ adj_101]
    have log_height_linear_family : 0 < h := by linarith
    have h_mem_2499 : h⁻¹ * Q ≤ sc.τ * Q := mul_le_mul_of_nonneg_right hR.env.prime_estimate_identity h_ne_zero_368.le
    have h2 : sc.T ^ 2 * Q₂ ≤ h⁻¹ * Q := by
      rw [le_inv_mul_iff₀ log_height_linear_family]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h_loc_10516 h_loc_5132.le
    linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ continuous_matrix_eq (le_max_left 1000 _)) hR.env.power_bound
  have h_mem_2080 : ∀ P : Nat.Primes, Eqv fun E : characteristic_locus → Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ sc.n) =>
      residue_weight_element h η β r k₀ w sc.n (α.2 : ℕ) P E := fun P =>
    LocalPrimeMeasure.pointwise_family_equivalence (w := w) P sc.n projective_residue_finset (fun v => some (projective_residue_finset v)) (mem_103 h β r)
      (fun _ => (scale_threshold β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ b => preserves_sum_symplectic_forms h η β r k₀ (α.2 : ℕ) (b.2 : ℕ))
      (fun _ b => (invariant_pair_approx (α, b.2)).concatenate_intervals) _ (0, 1)
  have h_loc_18099 := fun P : Nat.Primes => LocalPrimeMeasure.smul_marked_fiber_observable_1 (w := w) P sc.n
    (fun b : Unit × Fin (coordinates_of_weight_operator β r + 1) => (root_enumeration_of_admissible_scale (β := β) h η k₀ (α, b.2)).concatenate_intervals h η)
    (fun b => (J₂ (α, b.2)).concatenate_intervals) 1 (some 0)
  have hD : sc.ω.hol_101 (1 / 4) fun P => observable_family_close (prime_power_residue_family_condition.neg_mul_error_bound sc 1 + 2 * (10 * η * Real.sqrt (r * Θ * (coordinates_of_weight_operator β r + 1))))
      (fun E : characteristic_locus → Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ sc.n) => residue_weight_element h η β r k₀ w sc.n (α.2 : ℕ) P E)
      (fun E => (1 : ℝ≥0) • complex_period_condition.marked_fiber_observable (w := w) P sc.n
        (fun φ l => (root_enumeration_of_admissible_scale (β := β) h η k₀ (α, l)).concatenate_intervals h η) E (some 0)) := by
    refine com_125.indexed_polynomial_family_parameter_condition.hol_101.mono _ (com_125.indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall _ fun P hP => ?_) (by norm_num) fun _ _ hQ => hQ
    refine PrimeResidueBounds.observable_close_of_dist_bound (hF hN h_loc_21359 P hP (α.2 : ℕ)).1 fun E hE => ?_
    rw [one_smul]
    exact h_le_5949 hN hRT P hP (α.2 : ℕ) E hE
  have h_loc_16413 := Full_1.log_modulus_scale_bound_1 aev_102 hτ h_mem_2368 hnm hq (fun _ => h_loc_20140) hQ' (fun _ => h_loc_2990) hΛ hε h_le_1001 h_le_1058
    h_loc_11378 h_loc_965 h_mem_2080 h_loc_18099 h_loc_3362 h_loc_10052 hD
  refine FiniteIndexData.family_le_mono (PrimeResidueBounds.le_of_one_smul h_loc_16413) ?_
  have hS0 : 0 ≤ η * Real.sqrt (r * Θ * (coordinates_of_weight_operator β r + 1)) := mul_nonneg hN.inv_sq_pos.le (Real.sqrt_nonneg _)
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate
