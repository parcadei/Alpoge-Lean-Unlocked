module

public import P.VerticalIntegralShift_M42665
public import P.BoundedVariationAbsLe_M17752

@[expose] public section

namespace ExtendedRiemannHypothesis_1.DifferentiableMeasure_1

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem weighted_log_deriv_eq_integral (D : FiniteComplexExpansion sh) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {F : G → ℝ → ℝ} (hF : analytic_on_domain_1 T F) :
    ∫ t : ℝ, ∑ σ : G, truncated_complex_transform T F σ (2 - (1 / 2 + δ) + t * I) *
        ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) =
      ∫ t : ℝ, ∑ σ : G, truncated_complex_transform T F σ (t * I) *
        ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
  classical
  obtain ⟨f, hfd⟩ : ∃ f : ℂ → ℂ, ∀ s, f s = ∑ σ : G, truncated_complex_transform T F σ (s - (1 / 2 + δ)) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) s := ⟨_, fun _ => rfl⟩
  have hδ2 : 1 / 2 + δ ≤ 2 := by linarith
  have h_loc_13903 : ∀ τ, Differentiable ℂ (truncated_transform T (F τ)) := by
    intro τ
    refine differentiable_truncated_transform hT.le (hF τ).1
      (M := |F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal) fun u hu => ?_
    have h := (hF τ).2.1.dist_le hu (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have hpd : ∀ σ, Differentiable ℂ (truncated_complex_transform T F σ) := by
    intro σ
    unfold truncated_complex_transform
    have := h_loc_13903
    fun_prop
  have hf : ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ f z := by
    intro z h_loc_8439 _
    have h_diff_61 : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
      intro k
      have eva_108 : D.fn k z ≠ 0 := D.differential_condition_on k z (by linarith)
      exact (((D.exists_polynomial_of_growth k).analyticAt z).deriv.differentiableAt).div ((D.exists_polynomial_of_growth k) z) eva_108
    rw [show f = fun s => ∑ σ : G, truncated_complex_transform T F σ (s - (1 / 2 + δ)) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) s from funext hfd]
    fun_prop
  have hint : ∀ c : ℝ, 1 / 2 + δ ≤ c → c ≤ 2 → Integrable fun t : ℝ => f (c + t * I) := by
    intro c hc0 hc1
    have e : (fun t : ℝ => f (c + t * I)) = fun t : ℝ => ∑ σ : G, ∑ k, D.coef σ k *
        (truncated_complex_transform T F σ (c - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (c + t * I)) := by
      funext t
      rw [hfd]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e2 : ((c : ℂ) + (t : ℂ) * I - (1 / 2 + (δ : ℂ))) = c - (1 / 2 + δ) + t * I := by ring
      rw [e2]
      ring
    rw [e]
    exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun k _ =>
      (integrable_truncated_transform D hT hδ hδ1 hF σ k hc0 hc1).const_mul _
  choose C hC using fun τ => exists_uniform_truncated_transform_decay hT (hF τ).1 (hF τ).2.1 (-2) 2
  obtain ⟨intermediate_field_matrix_condition_8, -, intermediate_field_matrix_2⟩ := D.galois_embedding_estimate
  set FilteredCoefficientConditions : ℝ := ∑ τ : G, |C τ| with mem_of_coeff_mem
  have h_loc_14170 : 0 ≤ FilteredCoefficientConditions := Finset.sum_nonneg fun τ _ => abs_nonneg _
  have h_loc_21808 : ∀ τ, C τ ≤ FilteredCoefficientConditions := fun τ =>
    (le_abs_self _).trans (Finset.single_le_sum (fun τ _ => abs_nonneg (C τ)) (Finset.mem_univ τ))
  set A : ℝ := (Fintype.card G : ℝ) * FilteredCoefficientConditions ^ 2 with hA
  set B : ℝ := |intermediate_field_matrix_condition_8| / δ with hB
  set has_scaled_derivative_denominators : ℝ := ∑ σ : G, ∑ k, ‖D.coef σ k‖ with h_loc_4856
  set K : ℝ := A * B * has_scaled_derivative_denominators with hK
  have noe_100 : ∀ x y : ℝ, 1 / 2 + δ ≤ x → x ≤ 2 → ‖f (x + y * I)‖ ≤ K / (|y| + 1) := by
    intro x y hx0 hx1
    have hu0 : 0 < |y| + 1 := by positivity
    have h_le_3234 : ∀ τ, ‖truncated_transform T (F τ) ((x : ℂ) + y * I - (1 / 2 + δ))‖ ≤ FilteredCoefficientConditions / (|y| + 1) := by
      intro τ
      have e : ((x : ℂ) + y * I - (1 / 2 + δ)) = ((x - (1 / 2 + δ) : ℝ) : ℂ) + y * I := by
        push_cast; ring
      rw [e]
      refine (hC τ _ y (by linarith) (by linarith)).trans ?_
      rw [add_comm 1 |y|]
      exact div_le_div_of_nonneg_right (h_loc_21808 τ) hu0.le
    have h_ne_zero_1086 : ∀ τ, ‖truncated_transform T (F τ) (-((x : ℂ) + y * I - (1 / 2 + δ)))‖ ≤ FilteredCoefficientConditions / (|y| + 1) := by
      intro τ
      have e : -((x : ℂ) + y * I - (1 / 2 + δ)) = ((-(x - (1 / 2 + δ)) : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [e]
      refine (hC τ _ (-y) (by linarith) (by linarith)).trans ?_
      rw [abs_neg, add_comm 1 |y|]
      exact div_le_div_of_nonneg_right (h_loc_21808 τ) hu0.le
    have h_loc_7251 : ∀ σ, ‖truncated_complex_transform T F σ ((x : ℂ) + y * I - (1 / 2 + δ))‖ ≤ A / (|y| + 1) ^ 2 := by
      intro σ
      unfold truncated_complex_transform
      refine (norm_sum_le _ _).trans ?_
      calc ∑ τ : G, ‖truncated_transform T (F (σ * τ)) ((x : ℂ) + y * I - (1 / 2 + δ)) *
              truncated_transform T (F τ) (-((x : ℂ) + y * I - (1 / 2 + δ)))‖
          ≤ ∑ τ : G, FilteredCoefficientConditions / (|y| + 1) * (FilteredCoefficientConditions / (|y| + 1)) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            rw [norm_mul]
            exact mul_le_mul (h_le_3234 _) (h_ne_zero_1086 _) (norm_nonneg _) (by positivity)
        _ = A / (|y| + 1) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA]
            field_simp
    have twisted_real_part_cosine_bound : ((x : ℂ) + y * I).re = x := by simp
    have has_fderiv_at_im_of_has_deriv_at : ((x : ℂ) + y * I).im = y := by simp
    have hle_124 : 0 ≤ Real.log (2 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    have h_loc_12726 : Real.log (2 + |y|) ≤ |y| + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + |y| by positivity)
      linarith
    have h_diff_61 : ∀ k, ‖logDeriv (D.fn k) ((x : ℂ) + y * I)‖ ≤ B * (|y| + 1) := by
      intro k
      have h := intermediate_field_matrix_2 k δ ((x : ℂ) + y * I) hδ (by linarith) (by rw [twisted_real_part_cosine_bound]; exact hx0)
        (by rw [twisted_real_part_cosine_bound]; linarith)
      rw [has_fderiv_at_im_of_has_deriv_at] at h
      refine h.trans ?_
      rw [hB, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hδ.le
      exact (mul_le_mul_of_nonneg_right (le_abs_self intermediate_field_matrix_condition_8) hle_124).trans
        (mul_le_mul_of_nonneg_left h_loc_12726 (abs_nonneg intermediate_field_matrix_condition_8))
    have hB0 : 0 ≤ B := by positivity
    rw [hfd]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : G, ‖truncated_complex_transform T F σ ((x : ℂ) + y * I - (1 / 2 + δ)) *
            ∑ k, D.coef σ k * logDeriv (D.fn k) ((x : ℂ) + y * I)‖
        ≤ ∑ σ : G, A / (|y| + 1) ^ 2 * ((∑ k, ‖D.coef σ k‖) * (B * (|y| + 1))) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [norm_mul]
          refine mul_le_mul (h_loc_7251 σ) ?_ (norm_nonneg _) (by positivity)
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (h_diff_61 k) (norm_nonneg _)
      _ = K / (|y| + 1) := by
          rw [hK, h_loc_4856, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => ?_
          field_simp
  have hε : Tendsto (fun y : ℝ => K / (y + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have key := vertical_integral_shift (f := f) hδ2 hf (hint _ le_rfl hδ2) (hint 2 hδ2 le_rfl) hε noe_100
  have eL : ∀ t : ℝ, f ((2 : ℝ) + t * I) = ∑ σ : G, truncated_complex_transform T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    intro t
    rw [hfd]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    ring
  have projection_relations_vanish : ∀ t : ℝ, f ((1 / 2 + δ : ℝ) + t * I) = ∑ σ : G, truncated_complex_transform T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    rw [hfd]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    ring
  calc _ = ∫ t : ℝ, f ((2 : ℝ) + t * I) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => (eL t).symm)
    _ = ∫ t : ℝ, f ((1 / 2 + δ : ℝ) + t * I) := key.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => projection_relations_vanish t)

end ExtendedRiemannHypothesis_1.DifferentiableMeasure_1
