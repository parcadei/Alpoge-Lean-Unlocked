module

public import P.WeightedNormMulLe_M04716
public import P.GaloisPrimeWeight_M29208
public import P.InterpolationCoeffEqZero_M16257
public import P.PlaceInterpolationEstimate_M83333
public import P.BoundedVariationAbsLe_M46169
public import P.WeightedLogDerivEqIntegral_M13286

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace IntegrableFunction

open DifferentiableMeasure_1

theorem integral_conj_eq_conj_integral (T : ℝ) (f : ℝ → ℂ) :
    (∫ u in (0 : ℝ)..T, starRingEnd ℂ (f u)) = starRingEnd ℂ (∫ u in (0 : ℝ)..T, f u) := by
  simp only [intervalIntegral, integral_conj, map_sub]

theorem truncated_transform_imaginary (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    truncated_transform T F (t * I) = truncated_transform_integrand T F t := by
  unfold truncated_transform truncated_transform_integrand
  congr 1
  funext u
  ring_nf

theorem truncated_transform_neg_imaginary (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    truncated_transform T F (-(t * I)) = starRingEnd ℂ (truncated_transform_integrand T F t) := by
  unfold truncated_transform truncated_transform_integrand
  rw [← integral_conj_eq_conj_integral]
  congr 1
  funext u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf

theorem sum_complex_transform_factorization (T : ℝ) (F : G → ℝ → ℝ) (z : ℂ) :
    ∑ σ : G, truncated_complex_transform T F σ z =
      (∑ τ : G, truncated_transform T (F τ) z) * ∑ τ : G, truncated_transform T (F τ) (-z) := by
  unfold truncated_complex_transform
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl

theorem transform_product_eq_norm_sq (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, truncated_complex_transform T F σ (t * I) = ((‖∑ τ : G, truncated_transform_integrand T (F τ) t‖ ^ 2 : ℝ) : ℂ) := by
  rw [sum_complex_transform_factorization]
  simp only [truncated_transform_imaginary, truncated_transform_neg_imaginary, ← map_sum, Complex.mul_conj']
  push_cast
  ring

theorem weighted_transform_sum_eq_dual (D : FiniteComplexExpansion sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, D.coef σ k * truncated_complex_transform T F σ (t * I) = D.conjugate_dual_list_criterion T k F F t := by
  simp only [truncated_complex_transform, FiniteComplexExpansion.conjugate_dual_list_criterion, truncated_transform_imaginary, truncated_transform_neg_imaginary]

theorem self_dual_transform_im_eq_zero (D : FiniteComplexExpansion sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    (D.conjugate_dual_list_criterion T k F F t).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [FiniteComplexExpansion.conjugate_dual_list_criterion, map_sum, map_mul, Complex.conj_conj, ← D.ring_eq]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, inv_inv]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  ring

theorem truncated_transform_of_real (T : ℝ) (F : ℝ → ℝ) (r : ℝ) :
    truncated_transform T F r = ((∫ u in (0 : ℝ)..T, F u * Real.exp (r * u) : ℝ) : ℂ) := by
  unfold truncated_transform
  rw [← intervalIntegral.integral_ofReal]
  congr 1
  funext u
  push_cast
  ring_nf

theorem log_deriv_expansion (D : FiniteComplexExpansion sh) {T : ℝ} (F : G → ℝ → ℝ) (δ t : ℝ) :
    (∑ σ : G, truncated_complex_transform T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, truncated_complex_transform T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∑ σ : G, truncated_complex_transform T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [logDeriv_apply]
  rw [show (2 + (t : ℂ) * I - 1) = 2 - 1 + t * I by ring, one_div ((Fintype.card G : ℂ) * _),
    mul_inv]
  ring

end IntegrableFunction

open DifferentiableMeasure_1 IntegrableFunction in
theorem FiniteComplexExpansion.integral_transform_sum_eq (D : FiniteComplexExpansion sh) (h_loc_20222 : com_125.measure_profile_condition sh) {T δ : ℝ} (hT : 0 < T)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {F : G → ℝ → ℝ} (hF : analytic_on_domain_1 T F) :
    shifted_integral_error sh 0 T δ (integral_transform_1 F) =
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
          (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) / Fintype.card G +
        1 / (2 * Real.pi) * (∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
          ‖∑ τ : G, truncated_transform_integrand T (F τ) t‖ ^ 2 / Fintype.card G) -
        1 / (2 * Real.pi) * D.expansion_error T δ F := by
  have e1 := (prime_transform_comparison (δ := δ) hT hF sh).unique
    (place_interpolation_estimate D h_loc_20222 hT hF)
  have h_loc_23654 := fun σ => integrable_vertical_quotient hT hF σ (b := 1 / 2 + δ) (c0 := 1 / 2 + δ) (c1 := 2)
    (by linarith) (by norm_num)
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sub_self, zero_add] at h_loc_23654
  have hL2 : ∀ σ k, Integrable fun t : ℝ =>
      truncated_complex_transform T F σ (2 - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (2 + t * I) := by
    intro σ k
    simpa using integrable_truncated_transform D hT hδ hδ1 hF σ k (c := 2) (by linarith) le_rfl
  have h_ne_zero_1086 : ∀ σ k, Integrable fun t : ℝ =>
      truncated_complex_transform T F σ (t * I) * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro σ k
    have := integrable_truncated_transform D hT hδ hδ1 hF σ k (c := 1 / 2 + δ) le_rfl (by linarith)
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      sub_self, zero_add] at this
    exact this
  have hle_122 : Integrable fun t : ℝ => ∑ σ : G, truncated_complex_transform T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    refine (integrable_finset_sum Finset.univ fun σ _ =>
      integrable_finset_sum Finset.univ fun k _ => (hL2 σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsplit := fun t => log_deriv_expansion D (T := T) F δ t
  have e2 : (∫ t : ℝ, ∑ σ : G, truncated_complex_transform T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, ∫ t : ℝ, truncated_complex_transform T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∫ t : ℝ, ∑ σ : G, truncated_complex_transform T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    simp_rw [hsplit]
    rw [integral_sub ((integrable_finset_sum _ fun σ _ => (h_loc_23654 σ).1).div_const _) hle_122,
      integral_div, integral_finset_sum _ fun σ _ => (h_loc_23654 σ).1]
  have spe_100 := weighted_log_deriv_eq_integral D hT hδ hδ1 hF
  have finite_prime_condition_of_max_valuation_diff : 1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        truncated_complex_transform T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) -
      1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        truncated_complex_transform T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) =
      ∑ σ : G, truncated_complex_transform T F σ (1 - (1 / 2 + δ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (h_loc_23654 σ).2.2
  have integral_polynomial_hypothesis_of_aux_conditions : ∑ σ : G, ∫ t : ℝ, truncated_complex_transform T F σ (t * I) / (1 / 2 + δ - 1 + t * I) =
      ∫ t : ℝ, ∑ σ : G, truncated_complex_transform T F σ (t * I) / (1 / 2 + δ - 1 + t * I) :=
    (integral_finset_sum _ fun σ _ => (h_loc_23654 σ).2.1).symm
  have hC : (shifted_integral_error sh 0 T δ (integral_transform_1 F) : ℂ) =
      (∑ σ : G, truncated_complex_transform T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) +
        1 / (2 * (Real.pi : ℂ)) * (∫ t : ℝ,
          (∑ σ : G, truncated_complex_transform T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
            (Fintype.card G : ℂ)) -
        1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, ∑ σ : G, truncated_complex_transform T F σ (t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    rw [integral_div, ← integral_polynomial_hypothesis_of_aux_conditions]
    linear_combination e1 + 1 / (2 * (Real.pi : ℂ)) * e2 - 1 / (2 * (Real.pi : ℂ)) * spe_100 +
      finite_prime_condition_of_max_valuation_diff / (Fintype.card G : ℂ)
  have hres : (∑ σ : G, truncated_complex_transform T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) =
      (((∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) /
          Fintype.card G : ℝ) : ℂ) := by
    rw [sum_complex_transform_factorization, show (1 : ℂ) - (1 / 2 + δ) = ((1 / 2 - δ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_neg]
    simp only [truncated_transform_of_real, neg_mul]
    push_cast
    ring
  have h_integrable_32 : Integrable fun t : ℝ =>
      (∑ σ : G, truncated_complex_transform T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) / (Fintype.card G : ℂ) :=
    (integrable_finset_sum _ fun σ _ => (h_loc_23654 σ).2.1).div_const _
  have hmid : (∫ t : ℝ,
      (∑ σ : G, truncated_complex_transform T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
        (Fintype.card G : ℂ)).re =
      ∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
        ‖∑ τ : G, truncated_transform_integrand T (F τ) t‖ ^ 2 / Fintype.card G := by
    have h := integral_re h_integrable_32
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    rw [← Finset.sum_div, transform_product_eq_norm_sq,
      show (1 / 2 + (δ : ℂ) - 1 + t * I) = 1 / 2 + δ + t * I - 1 by ring,
      show ((‖∑ τ : G, truncated_transform_integrand T (F τ) t‖ ^ 2 : ℝ) : ℂ) / (1 / 2 + δ + t * I - 1) /
          (Fintype.card G : ℂ) =
        ((‖∑ τ : G, truncated_transform_integrand T (F τ) t‖ ^ 2 / Fintype.card G : ℝ) : ℂ) *
          (1 / 2 + δ + t * I - 1)⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  have house_zero_2 : ∀ t : ℝ, (∑ σ : G, truncated_complex_transform T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)) =
      ∑ k, D.conjugate_dual_list_criterion T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    simp only [← weighted_transform_sum_eq_dual, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hPL : ∀ k, Integrable fun t : ℝ =>
      D.conjugate_dual_list_criterion T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro k
    refine (integrable_finset_sum Finset.univ fun σ _ => (h_ne_zero_1086 σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [← weighted_transform_sum_eq_dual, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have h_loc_14859 : (∫ t : ℝ, ∑ σ : G, truncated_complex_transform T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)).re = D.expansion_error T δ F := by
    simp_rw [house_zero_2]
    rw [integral_finset_sum _ fun k _ => hPL k, Complex.re_sum]
    unfold FiniteComplexExpansion.expansion_error
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := integral_re (hPL k)
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    simp only [FiniteComplexExpansion.weighted_norm_mul_le, Complex.mul_re, self_dual_transform_im_eq_zero, zero_mul, sub_zero]
    ring
  have twisted_real_part_cosine_bound := congrArg Complex.re hC
  rw [hres] at twisted_real_part_cosine_bound
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at twisted_real_part_cosine_bound
  have hc : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h_loc_14859, hmid] at twisted_real_part_cosine_bound
  exact twisted_real_part_cosine_bound

end ExtendedRiemannHypothesis_1
