import P.NumberFieldHeightBoundCondition_M45419
import P.HeightOneMulOfValuationLeOne_M16563
import P.EvalEqNestedEval_M41531

noncomputable section

open MvPolynomial Finset

namespace w_arith.Hyperbolic_1

namespace PolynomialHom_1

theorem root_le_scaled_coeff_sum {d : ℕ} (hd : 0 < d) {x ρ : ℝ} (c : ℕ → ℝ) (hρ : 0 ≤ ρ)
    (hc : ∀ r, 0 ≤ c r) (h : x ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r) :
    x ≤ (1 + ∑ r ∈ range d, c r) * ρ := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hsum : 0 ≤ ∑ r ∈ range d, c r := sum_nonneg fun r _ => hc r
  have h_loc_25062 : ρ ≤ x := by nlinarith
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hlt
  have key : ∀ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ c r * ρ * x ^ (d - 1) := by
    intro r hr
    have hr' : r < d := mem_range.mp hr
    obtain ⟨s, hs⟩ : ∃ s, d - r = s + 1 := ⟨d - r - 1, by omega⟩
    have exists_normalized_moment_derivative : d - 1 = s + r := by omega
    rw [hs, exists_normalized_moment_derivative, pow_succ, pow_add, mul_assoc, mul_assoc, mul_assoc]
    gcongr (c r) * ?_
    · exact hc r
    rw [← mul_assoc, mul_comm (ρ ^ s) ρ, mul_assoc]
    gcongr
  have h2 : ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) := by
    rw [sum_mul, sum_mul]
    exact sum_le_sum key
  have h3 : (∑ r ∈ range d, c r) * ρ < x := by nlinarith
  have h4 : (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) < x * x ^ (d - 1) :=
    mul_lt_mul_of_pos_right h3 (pow_pos hx0 _)
  have h5 : x * x ^ (d - 1) = x ^ d := by
    rw [← pow_succ']
    congr 1
    omega
  linarith

variable {k κ : Type} [Field k] [Algebra k ℂ]

def mvp_100 (H : MvPolynomial κ k) : ℝ := ∑ m ∈ H.support, ‖algebraMap k ℂ (H.coeff m)‖

theorem polynomial_absolute_size_nonneg_1 (H : MvPolynomial κ k) : 0 ≤ mvp_100 H :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem embedding_bound_of_bounded_values [Finite κ] {H : MvPolynomial κ k} {e : ℕ} (hH : H.IsHomogeneous e)
    (y : κ → ℂ) {ρ : ℝ} (hy : ∀ j, ‖y j‖ ≤ ρ) : ‖aeval y H‖ ≤ mvp_100 H * ρ ^ e := by
  have := Fintype.ofFinite κ
  rw [aeval_def, eval₂_eq', mvp_100, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  have exists_weighted_homogeneous_monic_relation : ∑ i, m i = e := by
    have := hH (mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp
    · simp
  calc ∏ i, ‖y i ^ m i‖ ≤ ∏ i, ρ ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _
    _ = ρ ^ e := by rw [prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]

end PolynomialHom_1

open PolynomialHom_1 in
theorem polynomial_property_holds_1 : comparison_condition_9 := by
  intro _ k K κ _ _ _ _ _ n ξ t Δ Z F G int_109 hdom
  obtain ⟨d, H, hd, hH, heq⟩ := hdom.level_bound_of_free_family
  set c : ℕ → ℝ := fun r => mvp_100 (H r)
  refine ⟨((1 + ∑ r ∈ range d, c r)) ^ 2, fun p hp => ?_⟩
  set y : κ → ℂ := fun j => eval_nested_mv_polynomial (complexify_polynomial (G j)) p
  set x : ℂ := eval_nested_mv_polynomial (complexify_polynomial F) p
  set S : Polynomial (MvPolynomial (Fin n) k) := F ^ d + ∑ r ∈ range d, aeval G (H r) * F ^ r
  have com_102 : point_value_alg_hom ξ t S = 0 := by
    have hcomp : ∀ r, point_value_alg_hom ξ t (aeval G (H r)) = aeval (fun j => eval_section_at_point ξ t (G j)) (H r) := by
      intro r
      rw [aeval_def, aeval_def, eval₂_comp_left]
      congr 1
      ext a
      simp [point_value_alg_hom]
    simp only [S, map_add, map_sum, map_mul, map_pow, hcomp, polynomial_eval_eq_metric_eval]
    exact heq
  have exists_ad_nilpotent_eigenvector_of_row_pairings : eval_at_generic_point p S = 0 := int_109.eval_generic_point_eq_zero com_102 hp
  have h_loc_25073 : ∀ r, eval_at_generic_point p (aeval G (H r)) = aeval y (H r) := by
    intro r
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    · ext a
      simp [eval_at_generic_point]
    · funext j
      exact eval_eq_nested_eval_1 p (G j)
  have h_mem_1454 : x ^ d + ∑ r ∈ range d, aeval y (H r) * x ^ r = 0 := by
    simpa only [S, map_add, map_sum, map_mul, map_pow, h_loc_25073, eval_eq_nested_eval_1] using exists_ad_nilpotent_eigenvector_of_row_pairings
  set ρ : ℝ := Real.sqrt (exists_bounded_radical_certificate y)
  have h_lt_505 : 0 ≤ ρ := Real.sqrt_nonneg _
  have h_loc_16538 : 0 ≤ exists_bounded_radical_certificate y := sum_nonneg fun _ _ => by positivity
  have hy : ∀ j, ‖y j‖ ≤ ρ := by
    intro j
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun _ _ => by positivity) (mem_univ j)
  have hbound : ‖x‖ ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * ‖x‖ ^ r := by
    have : x ^ d = -∑ r ∈ range d, aeval y (H r) * x ^ r := eq_neg_of_add_eq_zero_left h_mem_1454
    rw [← norm_pow, this, norm_neg]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    exact embedding_bound_of_bounded_values (hH r) y hy
  have scaled_root_bound := root_le_scaled_coeff_sum hd c h_lt_505 (fun r => polynomial_absolute_size_nonneg_1 _) hbound
  calc ‖x‖ ^ 2 ≤ ((1 + ∑ r ∈ range d, c r) * ρ) ^ 2 := by gcongr
    _ = (1 + ∑ r ∈ range d, c r) ^ 2 * exists_bounded_radical_certificate y := by rw [mul_pow, Real.sq_sqrt h_loc_16538]

end w_arith.Hyperbolic_1
