module

public import P.BoundedOfCompactlySupportedVariation_M96366
public import P.IntegrableTruncatedTransformVertical_M14115

@[expose] public section

namespace ExtendedRiemannHypothesis_1.DifferentiableMeasure_1

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem place_interpolation_estimate (D : FiniteComplexExpansion sh) (h_loc_20222 : com_125.measure_profile_condition sh) {T δ : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : analytic_on_domain_1 T F) :
    HasSum (fun pj : ℕ × ℕ => ∑ σ : G,
        dirichlet_term sh σ (1 / 2 + δ) pj * (place_interpolation_coeff T F σ (pj.2 * Real.log pj.1) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, ∑ σ : G, truncated_complex_transform T F σ (2 - (1 / 2 + δ) + t * I) *
        (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
          ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) := by
  set c : ℝ := 2 - (1 / 2 + δ) with hc
  have hz : ∀ t : ℝ, (2 : ℂ) - (1 / 2 + δ) + t * I = (c : ℂ) + t * I := fun t => by
    rw [hc]; push_cast; ring
  simp_rw [hz]
  have local_valuation_transfer_of_variable_family : ∀ (σ : G) (pj : ℕ × ℕ) (t : ℝ), dirichlet_term sh σ (1 / 2 + δ) pj *
      cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ))) =
        dirichlet_term sh σ (2 + t * I) pj := by
    intro σ pj t
    unfold dirichlet_term
    split_ifs with hp
    · have hp0 : (pj.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
      rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0, mul_assoc,
        ← Complex.exp_add]
      congr 2
      push_cast
      rw [hc]
      push_cast
      ring
    · simp
  have h_mem_2304 : ∀ σ, Integrable (fun t : ℝ => truncated_complex_transform T F σ (c + t * I)) := fun σ =>
    ExtendedRiemannHypothesis_1.FiniteProductMeasure.integrable_truncated_transform_vertical hT hF σ c
  have hnorm : ∀ (σ : G) (pj : ℕ × ℕ) (t : ℝ), ‖dirichlet_term sh σ (2 + t * I) pj‖ =
      ‖dirichlet_term sh σ (2 + ((0 : ℝ) : ℂ) * I) pj‖ := by
    intro σ pj t
    have twisted_real_part_cosine_bound : ∀ s y : ℝ, (-(((c : ℂ) + s * I) * (y : ℂ))).re = -(c * y) := fun s y => by
      simp [Complex.mul_re]
    rw [← local_valuation_transfer_of_variable_family σ pj t, ← local_valuation_transfer_of_variable_family σ pj 0, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, twisted_real_part_cosine_bound,
      twisted_real_part_cosine_bound]
  obtain ⟨w, h_arg_5646⟩ : ∃ w : G → ℕ × ℕ → ℝ,
      w = fun σ pj => ‖dirichlet_term sh σ (2 + ((0 : ℝ) : ℂ) * I) pj‖ := ⟨_, rfl⟩
  have hw : ∀ σ, Summable (w σ) := fun σ => by
    rw [h_arg_5646]
    exact summable_norm_iff.2 (D.specializes_to_endomorphism_polynomial σ _ (by norm_num)).summable
  have h_loc_24120 : ∀ (σ : G) (pj : ℕ × ℕ),
      AEStronglyMeasurable (fun t : ℝ => dirichlet_term sh σ (2 + t * I) pj) volume := by
    intro σ pj
    have e : (fun t : ℝ => dirichlet_term sh σ (2 + t * I) pj) = fun t : ℝ =>
        dirichlet_term sh σ (1 / 2 + δ) pj *
          cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ))) :=
      funext fun t => (local_valuation_transfer_of_variable_family σ pj t).symm
    rw [e]
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  have h_integrable_48 : ∀ (σ : G) (pj : ℕ × ℕ), Integrable (fun t : ℝ =>
      truncated_complex_transform T F σ (c + t * I) * dirichlet_term sh σ (2 + t * I) pj) := by
    intro σ pj
    refine ((h_mem_2304 σ).norm.mul_const (w σ pj)).mono'
      ((h_mem_2304 σ).aestronglyMeasurable.mul (h_loc_24120 σ pj)) (Filter.Eventually.of_forall fun t => ?_)
    exact le_of_eq (by rw [norm_mul, hnorm, h_arg_5646])
  obtain ⟨Mie_100, hFn⟩ : ∃ Mie_100 : ℕ × ℕ → ℝ → ℂ, Mie_100 = fun (pj : ℕ × ℕ) (t : ℝ) =>
      ∑ σ, truncated_complex_transform T F σ (c + t * I) * dirichlet_term sh σ (2 + t * I) pj := ⟨_, rfl⟩
  have h_integrable_17 : ∀ pj, Integrable (Mie_100 pj) := fun pj => by
    simp only [hFn]
    exact integrable_finset_sum _ fun σ _ => h_integrable_48 σ pj
  have hbound : ∀ pj, ∫ t, ‖Mie_100 pj t‖ ≤
      ∑ σ, (∫ t : ℝ, ‖truncated_complex_transform T F σ (c + t * I)‖) * w σ pj := by
    intro pj
    calc ∫ t, ‖Mie_100 pj t‖ ≤ ∫ t : ℝ, ∑ σ, ‖truncated_complex_transform T F σ (c + t * I)‖ * w σ pj := by
          refine integral_mono (h_integrable_17 pj).norm
            (integrable_finset_sum _ fun σ _ => (h_mem_2304 σ).norm.mul_const _) fun t => ?_
          simp only [hFn]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => le_of_eq ?_)
          rw [norm_mul, hnorm, h_arg_5646]
      _ = ∑ σ, (∫ t : ℝ, ‖truncated_complex_transform T F σ (c + t * I)‖) * w σ pj := by
          rw [integral_finset_sum _ fun σ _ => (h_mem_2304 σ).norm.mul_const _]
          exact Finset.sum_congr rfl fun σ _ => integral_mul_const _ _
  have hsum : Summable fun pj => ∫ t, ‖Mie_100 pj t‖ :=
    Summable.of_nonneg_of_le (fun pj => integral_nonneg fun t => norm_nonneg _) hbound
      (summable_sum fun σ _ => (hw σ).mul_left _)
  have h_mem_412 := hasSum_integral_of_summable_integral_norm h_integrable_17 hsum
  have h_loc_23726 : ∀ t : ℝ, ∑' pj, Mie_100 pj t = ∑ σ, truncated_complex_transform T F σ (c + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I))) := fun t => by
    simp only [hFn]
    exact (hasSum_sum fun σ _ => (D.specializes_to_endomorphism_polynomial σ (2 + t * I) (by norm_num)).mul_left
      (truncated_complex_transform T F σ (c + t * I))).tsum_eq
  have h_loc_5629 : ∀ pj : ℕ × ℕ, ∑ σ : G, dirichlet_term sh σ (1 / 2 + δ) pj *
      (place_interpolation_coeff T F σ (pj.2 * Real.log pj.1) : ℂ) = 1 / (2 * Real.pi) * ∫ t, Mie_100 pj t := by
    intro pj
    simp only [hFn]
    rw [integral_finset_sum _ fun σ _ => h_integrable_48 σ pj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    calc dirichlet_term sh σ (1 / 2 + δ) pj * (place_interpolation_coeff T F σ (pj.2 * Real.log pj.1) : ℂ) =
          dirichlet_term sh σ (1 / 2 + δ) pj * (1 / (2 * Real.pi) * ∫ t : ℝ,
            truncated_complex_transform T F σ (c + t * I) *
              cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ)))) := by
          rw [vertical_integral_eq_interpolation_coeff hT hF σ c]
      _ = 1 / (2 * Real.pi) * ∫ t : ℝ, dirichlet_term sh σ (1 / 2 + δ) pj *
            (truncated_complex_transform T F σ (c + t * I) *
              cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ)))) := by
          rw [integral_const_mul]; ring
      _ = 1 / (2 * Real.pi) * ∫ t : ℝ,
            truncated_complex_transform T F σ (c + t * I) * dirichlet_term sh σ (2 + t * I) pj := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [← local_valuation_transfer_of_variable_family σ pj t]
          ring
  have hfin := h_mem_412.mul_left ((1 : ℂ) / (2 * Real.pi))
  convert hfin using 1
  · funext pj
    exact h_loc_5629 pj
  · congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (h_loc_23726 t).symm)

end ExtendedRiemannHypothesis_1.DifferentiableMeasure_1
