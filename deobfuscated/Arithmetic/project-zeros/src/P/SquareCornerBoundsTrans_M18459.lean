module

public import P.CubicSplittingHeightData_M17872
public import P.LocalExponentSumSubCorrection_M52190
public import P.SeparatedScaleBounds_M23067
public import P.RationalMatrixAlgebraConditions_M91135
public import P.EndpointMeasureReduction_M18055
public import P.ExistsEndpointScaleExponent_M69843
public import P.ExistsEndpointProfileExponent_M06229
public import P.EndpointResidueSequenceBound_M02530
public import P.UpInjective_M45275
public import P.ResidueConditionMono_M52460
public import P.CubicHeightEstimate_M12678

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

namespace FiniteLogChoice

private theorem square_corner_bounds_trans_1 {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y y' y'' : Inv_100 w Γ} {d d' : ℝ} (h : SquareCornerBounds y y' d)
    (h' : SquareCornerBounds y' y'' d') : SquareCornerBounds y y'' (d + d') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem square_corner_bounds_mono {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} {d d' : ℝ} (h : SquareCornerBounds y y' d)
    (hd : d ≤ d') : SquareCornerBounds y y' d' :=
  fun X hX => (h X hX).trans hd

private theorem witt_complexity_bound_mono {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {R R' o o' : ℝ} (h : wit_102 y R o)
    (hR : R ≤ R') (ho : o ≤ o') : wit_102 y R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd.trans ho⟩

private theorem modulus_le_twice_auxiliary {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {q : σ → ℕ} (ten_101 : ∀ α, ∃ j : ℕ, q α = 2 ^ j) [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction 2 q α)] (α : σ) :
    (q α : ℝ) ≤ 2 * (e.skew_adjoint_of_hermitian_contraction 2 q α : ℝ) ∧ (e.skew_adjoint_of_hermitian_contraction 2 q α : ℝ) ≤ 2 * (q α : ℝ) := by
  have eva_108 := NeZero.ne (e.skew_adjoint_of_hermitian_contraction 2 q α)
  have tan_101 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
  rcases hs : e.symm α with ⟨π, i⟩ | i
  · simp only [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, hs] at eva_108 ⊢
    split_ifs at eva_108 ⊢ with hi
    · push_cast
      constructor <;> linarith
    · obtain ⟨j, hj⟩ := ten_101 α
      have h2 : 2 ∣ q α := by
        rcases j with _ | j
        · simp [hj] at eva_108
        · exact ⟨2 ^ j, by rw [hj, pow_succ]; ring⟩
      obtain ⟨r, hr⟩ := h2
      rw [hr, Nat.mul_div_cancel_left r (by norm_num)]
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      push_cast
      constructor <;> linarith
  · simp only [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, hs]
    constructor <;> linarith

private theorem log_modulus_comparison {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (ten_101 : ∀ α, ∃ j : ℕ, q α = 2 ^ j)
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction 2 q α)] (α : σ) :
    Real.log (q α) ≤ Real.log (e.skew_adjoint_of_hermitian_contraction 2 q α) + Real.log 2 ∧
      Real.log (e.skew_adjoint_of_hermitian_contraction 2 q α) ≤ Real.log (q α) + Real.log 2 := by
  obtain ⟨h1, h2⟩ := modulus_le_twice_auxiliary e ten_101 α
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hqa : (0 : ℝ) < e.skew_adjoint_of_hermitian_contraction 2 q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.skew_adjoint_of_hermitian_contraction 2 q α))
  constructor
  · have := Real.log_le_log hq h1
    rw [Real.log_mul two_ne_zero hqa.ne'] at this
    linarith
  · have := Real.log_le_log hqa h2
    rw [Real.log_mul two_ne_zero hq.ne'] at this
    linarith

private theorem ordered_endpoint_weight_estimate {σ Pl h_arg_11590 : Type} [Fintype σ] [Fintype Pl] {sc : RationalUltrascale} {h η : ℝ} {m : ℕ}
    {k₀ k₁ : ℤ} {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {k c : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0}
    (h_loc_20923 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j) (hη : 0 < η) (hh : 0 ≤ h) (hΘ : 0 ≤ Θ) (homogeneous_pred : 0 ≤ lam)
    (hε : 0 ≤ ε) (hT : 0 ≤ sc.T) : 0 ≤ endpoint_scale_bound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t := by
  unfold endpoint_scale_bound
  have hwt : 0 ≤ ∑ π, ((RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.up π))).wt η m k₀ k₁ - (RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold RootEnumerationCertificate.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : 0 ≤ Real.exp ((i + 1) * η) - Real.exp (i * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))
    refine mul_le_mul_of_nonneg_right ?_ parabolic_lie_automorphism_exp_of_nilpotent_ad
    unfold RootEnumerationCertificate.exists_refined_invariant_approximation
    have := h_loc_20923 π i
    split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num
  have h_loc_5194 : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ (A : ℝ) * h * (∑ π, ((RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.up π))).wt η m k₀ k₁ -
      (RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.lo π))).wt η m k₀ k₁)) * Real.log ((2 : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hwt) h_loc_5194
  have hb : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + (t : ℝ) +
      Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
    have := mul_nonneg homogeneous_pred (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ))
      (Real.rpow_nonneg hη.le (1 / 4 : ℝ))) (Real.sqrt_nonneg (o₁ sc)))
    have := mul_nonneg (add_nonneg homogeneous_pred hh) (Real.rpow_nonneg hT (-(1 / 300 : ℝ)))
    have := Real.sqrt_nonneg (k * lam * h * ϖ)
    have := t.coe_nonneg
    linarith
  have h2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card σ)) (pow_nonneg hΘ c)) hb
  exact add_nonneg h1 h2

private theorem inv_sqrt_le_error {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : 50 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_6153 : (50 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h1 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ = 50 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ ≤ sc.T ^ ((4 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)) (by positivity)
    rw [h1] at h2
    have h4 : ((4 : ℕ) : ℝ)⁻¹ = 1 / 4 := by norm_num
    rwa [h4] at h2
  have hsplit : o₁ sc = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ ((1 / 2 : ℝ) - 1 / 243) := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_add adj_101]
    norm_num
  have hmono : sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ ((1 / 2 : ℝ) - 1 / 243) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  rw [hsplit]
  have hX : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg adj_101.le _
  nlinarith

private theorem combined_scale_error_bound {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {o hle_112 M t : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ)))
    (hδ : hle_112 ≤ (sc.T)⁻¹) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) (ht : sc.T ≤ t) :
    4 * (o + 3 * hle_112 + (M + 3) / sc.T) + 10 / t ≤ o₁ sc := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hX := inv_sqrt_le_error hT
  have hinv : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_11725 : (M + 3) / sc.T ≤ 4 * sc.T ^ (-(1 / 2 : ℝ)) := by
    have bounded_field_representation_one : 1 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
    have h1 : (M + 3) / sc.T ≤ 4 * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 adj_101.le)
    rw [← Real.rpow_add adj_101] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)) (by norm_num))
  have exc_101 : 0 < t := by linarith
  have h_loc_3363 : 10 / t ≤ 10 * (sc.T)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ adj_101 ht) (by norm_num)
  have h_loc_24386 : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg adj_101.le _
  linarith

end FiniteLogChoice

open FiniteLogChoice

theorem finite_endpoint_reduction (hS : com_125.galois_field_measure_condition) : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction 2 q α)] {D R o ε S S₁ hle_112 : ℝ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (e.skew_adjoint_of_hermitian_contraction 2 q α) ≤ z) →
    (∀ α, Real.log (q α) ≤ z) → 1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → hle_112 ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + endpoint_scale_bound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : RationalBoxApproximation w sc h η (root_certificate_family A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), ParametricSpecializationBounds 2 ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6) ∧
        ∃ s₁ : RationalBoxApproximation w sc h η (endpoint_root_certificate e h η lam A f) (e.skew_adjoint_of_hermitian_contraction 2 q)
            (D + endpoint_scale_bound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
            (R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 50 * hle_112 + 10 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc),
          s₁.y = e.inv_100 hH.inj wi t R' hH.val_111 s.y ∧
          ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (root_certificate_family A f)) s.y lo U δ →
            prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (endpoint_root_certificate e h η lam A f)) s₁.y lo (U - Real.log Hn - 20 * Real.log sc.T)
              (δ + 100 * (o + 3 * hle_112) + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₄, h₄⟩ := exists_endpoint_profile_exponent
  obtain ⟨h_loc_8047, h₅⟩ := exists_endpoint_scale_exponent_1 hS
  obtain ⟨c₆, h₆⟩ := endpoint_measure_reduction hS
  refine ⟨c₄ + h_loc_8047 + c₆ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_arg_11590 _ _ _ _ e f A q _ _ D R o ε S S₁ hle_112 k ν Hn J ϖ lam t hH hE ht hSup
    h_loc_22856 hqa hqz coordinate_height_bound_one h_loc_5860 h_loc_10017 h_arg_13508 h_loc_5105 h_arg_11523 h_loc_4634 hδr h_le_7346 h_arg_6189 hD0 h_mem_2232 h_le_1001 h_le_8337 hε0 congruent_one_pow h_loc_1570 h_le_2395 hUT h_loc_22470 h_arg_8680 hM1
    h_arg_12878 h5 h_loc_1238 h_le_6587 s
  have h_loc_22471 := hE.exists_small_power_specialization
  have matrix_submodule_eq : (10 : ℝ) ^ 6 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h_loc_22471.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) matrix_submodule_eq
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_474 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) matrix_submodule_eq
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have h_le_5037 : 0 ≤ Real.log sc.T := by linarith
  have h_le_5513 : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num) (le_trans (by norm_num) matrix_submodule_eq)
  have h_le_5806 : 1 ≤ Θ := h_le_474.trans hE.scaled_log_sq_le
  have hc₄ : c₄ ≤ c₄ + h_loc_8047 + c₆ + 1 := by omega
  have h_loc_11719 : h_loc_8047 ≤ c₄ + h_loc_8047 + c₆ + 1 := by omega
  have h_loc_21644 : c₆ ≤ c₄ + h_loc_8047 + c₆ + 1 := by omega
  have nonvanishing_on_closed_ball_of_frequently : ∀ c' ≤ c₄ + h_loc_8047 + c₆ + 1, (c' : ℝ) * Real.log sc.T ≤ ((c₄ + h_loc_8047 + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T :=
    fun c' hc' => mul_le_mul_of_nonneg_right (by exact_mod_cast hc') h_le_5037
  have hme_102 : ∀ c' ≤ c₄ + h_loc_8047 + c₆ + 1, sc.T ^ c' ≤ (t : ℝ) := fun c' hc' => (pow_le_pow_right₀ pol_110 hc').trans ht
  have h_lt_328 : ∀ c' ≤ c₄ + h_loc_8047 + c₆ + 1, Θ ^ c' ≤ Θ ^ (c₄ + h_loc_8047 + c₆ + 1) := fun c' hc' => pow_le_pow_right₀ h_le_5806 hc'
  have h_loc_10696 : sc.T ≤ (t : ℝ) := (le_self_pow₀ pol_110 (by omega)).trans ht
  have exc_101 : (0 : ℝ) < t := by linarith
  have h_le_3732 : 1 ≤ h := pol_110.trans (h_loc_10696.trans hH.le_of_maximal_lie_bound)
  have log_height_linear_family : 0 ≤ h := by linarith
  have h_le_6593 : 0 ≤ lam := by linarith [hH.scale_product_le_lambda]
  have h_ne_zero_1094 := hH.varpi_nonneg
  have h_loc_5617 : 1 ≤ Hn := by
    have hk := hH.scale_pow_le_current_index_1
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by omega⟩
    have h_loc_21736 : (1 : ℝ) ≤ (ν ⟨0, by omega⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have h_le_6036 : 0 ≤ Real.log Hn := Real.log_nonneg h_loc_5617
  have h_loc_17016 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have h_le_2035 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    have := Real.sqrt_le_sqrt h_loc_17016
    rwa [Real.sqrt_one] at this
  have h_loc_12881 : (1 : ℝ) ≤ S₁ := le_trans (by norm_num) h_loc_4634.power_lower_bound
  have h_le_6312 : 0 ≤ Real.log S₁ := Real.log_nonneg h_loc_12881
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (le_trans (by norm_num) h_loc_4634.bound_refl)
  have h_le_4414 : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) h_le_6312
  have h_loc_6355 := fun α => log_modulus_comparison e hH.primrec_two_pow_1 α
  have h_le_5587 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) coordinate_height_bound_one) h_loc_5860
  have h_le_3300 : 0 ≤ ((c₄ + h_loc_8047 + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_le_5037
  have hG : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have h_le_6588 : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right log_height_linear_family pol_110
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c₄ + h_loc_8047 + c₆ + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_le_3732 pol_110) (by omega)
    exact h1.trans (h2.trans hE.bound_eq_trans)
  have continuous_matrix_eq : (100 : ℝ) ≤ sc.G := le_trans (le_trans (by norm_num) matrix_submodule_eq) hG
  have h_le_2149 : endpoint_scale_bound sc h η m k₀ k₁ e f A 2 k c₆ Θ lam ε ϖ t ≤
      endpoint_scale_bound sc h η m k₀ k₁ e f A 2 k (c₄ + h_loc_8047 + c₆ + 1) Θ lam ε ϖ t :=
    weighted_estimate_mono h_loc_21644 h_le_5806 h_le_6593 hε0 h_ne_zero_1094 log_height_linear_family
  have h_le_4146 : 0 ≤ endpoint_scale_bound sc h η m k₀ k₁ e f A 2 k (c₄ + h_loc_8047 + c₆ + 1) Θ lam ε ϖ t :=
    ordered_endpoint_weight_estimate (fun π j => (hH.energy_gap_le_perturbed_norm_sq π j).1) hH.inv_sq_pos log_height_linear_family (by linarith) h_le_6593 hε0 adj_101.le
  have h_le_3081 : 0 ≤ 100 * S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_le_6265
  have h_le_3096 : D ≤ S / 10 ^ 10 := by linarith
  have hRS : R ≤ S₁ / 2 := by linarith
  have h_loc_2531 : (k : ℝ) * Θ ^ c₆ * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_lt_328 c₆ h_loc_21644) (Nat.cast_nonneg k)) h_ne_zero_1094) h_arg_12878
  obtain ⟨wi, R', h_loc_11712, h_le_4124, h_loc_13186, log_height_rat_cast_le_1⟩ := h₆ hH (RationalMatrixAlgebraConditions.mono h_loc_21644 hE) (hme_102 c₆ h_loc_21644) hSup h_le_2395 h_loc_1570
    (fun α => ⟨by linarith [h_loc_22856 α, (h_loc_6355 α).1, nonvanishing_on_closed_ball_of_frequently c₆ h_loc_21644], hqz α, hqa α⟩) coordinate_height_bound_one h_loc_5860 h_loc_10017 h_arg_13508 h_loc_5105 h_arg_11523 h_loc_4634 hδr
    h_le_7346 h_arg_6189 hD0 (le_trans (by linarith) h_mem_2232) h_arg_8680 hM1 (fun v v' => by omega) h_le_1001 h_le_8337 hε0 congruent_one_pow h_loc_2531
    (fun α => ⟨by linarith [(h5 α).1, nonvanishing_on_closed_ball_of_frequently c₆ h_loc_21644], by linarith [(h5 α).2, nonvanishing_on_closed_ball_of_frequently c₆ h_loc_21644]⟩) h_loc_1238
    (fun α => by linarith [h_le_6587 α, nonvanishing_on_closed_ball_of_frequently c₆ h_loc_21644]) hUT s
  have hcell : ∀ α, ∃ ζ : ResidueCellEstimate w sc (e.skew_adjoint_of_hermitian_contraction 2 q α) (root_window_weight h η (endpoint_root_certificate e h η lam A f) α), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro α
    exact (hSup _ (cubic_height_estimate hH α)).2 (e.skew_adjoint_of_hermitian_contraction 2 q α)
      (by linarith [h_loc_22856 α, (h_loc_6355 α).1])
      (by linarith [h_loc_1570 α, (h_loc_6355 α).2])
  choose ζ' hζ' using hcell
  have h_loc_6670 : (t : ℝ) * sc.G ^ 5 + 2 ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have h_loc_20436 : ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) ≤ sc.G ^ 7 := by
    have hx : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
    have h1 := Nat.ceil_lt_add_one hx
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 :=
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 :=
            mul_le_mul_of_nonneg_right ((hH.le_of_maximal_lie_bound).trans h_le_6588) (by positivity)
        _ = sc.G ^ 6 := by ring
    have h3 : 100 ≤ sc.G ^ 6 := le_trans continuous_matrix_eq (le_self_pow₀ (by linarith) (by norm_num))
    have h5 : sc.G ^ 6 * 2 ≤ sc.G ^ 7 := by
      rw [show sc.G ^ 7 = sc.G ^ 6 * sc.G by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    push_cast
    linarith only [h1, h2, h3, h5]
  have h_le_167 : R' ≤ ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 := by
    have h1 : (R' : ℝ) ≤ (t : ℝ) * sc.G ^ 5 := by
      refine h_loc_13186.trans (mul_le_mul_of_nonneg_left ?_ exc_101.le)
      linarith
    have h2 : (R' : ℝ) ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := h1.trans (by linarith only [h_loc_6670])
    exact_mod_cast h2
  have hrange : R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ exc_101]
    linarith only [h_le_4124, exc_101]
  have outside_exceptional_primes : ∀ v, wit_102 (e.int_100 (ν v) s.y) (R' / t) (o + 3 * hle_112) := fun v =>
    witt_complexity_bound_mono (witt_bound_of_cartier_image (integer_shift_box_bound e (ν v) h_loc_4634 hqz coordinate_height_bound_one h_arg_6189 hRS h_le_3096 s.rat)) hrange le_rfl
  have h_loc_1802 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t := by
    rw [le_div_iff₀ exc_101]
    have hM : (Fintype.card σ : ℝ) ≤ sc.G :=
      h_le_5587.trans ((Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (1 / 1000 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]; exact hG))
    have differential_eq : 2 ≤ sc.G ^ 2 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have lift_compatibility_1 : 2 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have h_loc_3028 : sc.G * Fintype.card σ ≤ sc.G ^ 2 :=
      calc sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left hM (by linarith)
        _ = sc.G ^ 2 := by ring
    have h_mem_1607 : Real.sqrt (Fintype.card σ) ≤ (Fintype.card σ : ℝ) :=
      calc Real.sqrt (Fintype.card σ) = Real.sqrt (Fintype.card σ) * 1 := by ring
        _ ≤ Real.sqrt (Fintype.card σ) * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left h_le_2035 (Real.sqrt_nonneg _)
        _ = Fintype.card σ := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have h_le_5851 : Real.log sc.T ≤ sc.G := by linarith [Real.log_le_sub_one_of_pos adj_101]
    have special_linear : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (h_mem_1607.trans hM) h_le_5851 h_le_5037 (by linarith)
    have h_le_1529 : 62 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have real_log_identity : 61 * sc.G ^ 2 + 1 ≤ sc.G ^ 5 := by
      have h_loc_9582 := mul_le_mul_of_nonneg_left h_le_1529 (by positivity : (0 : ℝ) ≤ sc.G ^ 2)
      have h_loc_102 : sc.G ^ 2 * sc.G ^ 3 = sc.G ^ 5 := by ring
      have hlo_156 : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [h_loc_9582, h_loc_102, differential_eq]
    have h7 : (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) * (t : ℝ) ≤
        sc.G ^ 5 * t := by
      refine mul_le_mul_of_nonneg_right ?_ exc_101.le
      have hlo_156 : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [h_loc_3028, real_log_identity, special_linear, hlo_156]
    linarith only [h7, h_loc_6670]
  have prime_bound_le : 0 ≤ hle_112 := (div_nonneg zero_le_one (by linarith)).trans h_loc_4634.inv_scale_le
  have h_le_5929 : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := div_nonneg (by positivity) adj_101.le
  have h_loc_4552 : ∀ v, wit_102 (e.int_100 (ν v) (Inv_100.wei_100 fun α => (s.ζ α).toInv_100))
      ((((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t) (o + 3 * hle_112 + (Fintype.card σ + 3) / sc.T) := fun v =>
    witt_complexity_bound_mono (residue_cell_family_bound_1 e s.ζ s.good (ν v) h_loc_22471 h_le_5587) h_loc_1802 (by linarith)
  have h_loc_24825 := endpoint_residue_sequence_bound hH.inj hH.val_111 wi (by have := hH.scale_pow_le_current_index_1; omega) h_loc_11712.2.2 hH.prime_measure_estimate_pos h_le_167
    (fun v => witt_complexity_bound_mono (outside_exceptional_primes v) le_rfl (by linarith)) h_loc_4552 s.mab_100
  have h_loc_16051 := h₅ hH (RationalMatrixAlgebraConditions.mono h_loc_11719 hE) (hme_102 h_loc_8047 h_loc_11719) h_loc_10017 hSup h_loc_11712 h_loc_6670 h_loc_20436
    (fun α => ⟨by linarith [h_loc_22856 α, nonvanishing_on_closed_ball_of_frequently h_loc_8047 h_loc_11719, Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)],
      by linarith [h_loc_22856 α, (h_loc_6355 α).1, nonvanishing_on_closed_ball_of_frequently h_loc_8047 h_loc_11719], hqz α, hqa α⟩) h_loc_5860 h_le_2395 h_loc_1570
    (fun α => ⟨by linarith [(h5 α).1, nonvanishing_on_closed_ball_of_frequently h_loc_8047 h_loc_11719], by linarith [(h5 α).2, nonvanishing_on_closed_ball_of_frequently h_loc_8047 h_loc_11719]⟩) h_loc_1238
    (fun α => by linarith [h_le_6587 α, nonvanishing_on_closed_ball_of_frequently h_loc_8047 h_loc_11719]) hUT hM1 s.ζ ζ' s.good hζ'
  have hlo_101 := combined_scale_error_bound h_loc_22471 h_le_8337 hδr h_le_5587 h_loc_10696
  have h_le_1837 : Θ ^ h_loc_8047 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) ≤
      Θ ^ (c₄ + h_loc_8047 + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h_lt_328 h_loc_8047 h_loc_11719)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) (Real.rpow_nonneg hH.inv_sq_pos.le _)) (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _)
  have h_le_7030 : 0 ≤ o₁ sc := Real.rpow_nonneg adj_101.le _
  have hno := mul_le_mul_of_nonneg_left h_le_2035 h_le_7030
  have h_loc_11564 : SquareCornerBounds (e.inv_100 hH.inj wi t R' hH.val_111 s.y) (Inv_100.wei_100 fun α => (ζ' α).toInv_100)
      ((ε + Θ ^ (c₄ + h_loc_8047 + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    refine square_corner_bounds_mono (square_corner_bounds_trans_1 h_loc_24825 h_loc_16051) ?_
    linarith only [h_le_1837, hlo_101, hno]
  refine ⟨wi, R', h_loc_11712, h_le_4124, h_loc_13186.trans (mul_le_mul_of_nonneg_left (by linarith) exc_101.le),
    ⟨ζ', hζ', e.inv_100 hH.inj wi t R' hH.val_111 s.y, cartier_image_condition_mono log_height_rat_cast_le_1 le_rfl (by linarith) le_rfl, h_loc_11564⟩, rfl,
    fun δ hδ => ?_⟩
  exact h₄ hH (RationalMatrixAlgebraConditions.mono hc₄ hE) (hme_102 c₄ hc₄) h_loc_10017 hSup h_loc_11712 hqz h_loc_5860 h_le_2395 hUT h_loc_1570 s.y outside_exceptional_primes hδ

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

end
