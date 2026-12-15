import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.DifferentiableMvPolynomialEval_M19857
import P.RootNormLeCoefficientSum_M65649

noncomputable section

open Polynomial

namespace w_arith.Hyperbolic_1.DifferentialIntegration.differential_measure_of_analytic_matrix.PolynomialGrowth_3

open w_arith.Hyperbolic_1 w_arith.Hyperbolic_1.DifferentialIntegration.differential_measure_of_analytic_matrix.sharp_mordell_conjecture_7
open w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_bound_of_box_measure.PolynomialDifferentiation_5

variable {n : ℕ} (Z : SeparatingFormFamily n)

private theorem specialize_comp_eq (ξ : Space_1 n) (t : ℂ) :
    eval_nested_mv_polynomial Z.eqn (ξ, t) = (Z.eqn.map (MvPolynomial.eval ξ)).eval t :=
  (eval_map _ _).symm

private theorem monic_map_eval (ξ : Space_1 n) : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _

private theorem nat_degree_specialization_eq (ξ : Space_1 n) :
    (Z.eqn.map (MvPolynomial.eval ξ)).natDegree = Z.eqn.natDegree := Z.monic.natDegree_map _

private theorem mem_specialized_roots_iff (ξ : Space_1 n) (t : ℂ) :
    t ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots ↔ eval_nested_mv_polynomial Z.eqn (ξ, t) = 0 := by
  rw [mem_roots (monic_map_eval Z ξ).ne_zero, IsRoot.def, specialize_comp_eq]

theorem plane_root_polynomial_growth : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : Space_1 n) (t : ℂ),
    eval_nested_mv_polynomial Z.eqn (ξ, t) = 0 → ‖t‖ ≤ K * (1 + ‖ξ‖) ^ L := by
  choose c m hc hm using fun i => exists_norm_mv_polynomial_eval_le_pow (Z.eqn.coeff i)
  have hc0 : 0 ≤ ∑ k ∈ Finset.range Z.eqn.natDegree, c k := Finset.sum_nonneg fun k _ => hc k
  refine ⟨1 + ∑ k ∈ Finset.range Z.eqn.natDegree, c k, ∑ k ∈ Finset.range Z.eqn.natDegree, m k,
    by linarith, fun ξ t ht => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h1 := root_norm_le_coefficient_sum (monic_map_eval Z ξ) ((mem_specialized_roots_iff Z ξ t).2 ht |> fun h =>
    (mem_roots (monic_map_eval Z ξ).ne_zero).1 h)
  rw [nat_degree_specialization_eq Z ξ] at h1
  have h_loc_4964 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := one_le_pow₀ hX
  have hsum : ∑ k ∈ Finset.range Z.eqn.natDegree, ‖(Z.eqn.map (MvPolynomial.eval ξ)).coeff k‖ ≤
      (∑ k ∈ Finset.range Z.eqn.natDegree, c k) *
        (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [coeff_map]
    exact (hm k ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX
      (Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) hk)) (hc k))
  rw [add_mul, one_mul]
  linarith

theorem root_separation_bound : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : Space_1 n) (t t' : ℂ),
    MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0 → eval_nested_mv_polynomial Z.eqn (ξ, t) = 0 → eval_nested_mv_polynomial Z.eqn (ξ, t') = 0 → t ≠ t' →
      ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖ := by
  obtain ⟨bounded_linear_family, Lr, hKr, scaled_root_bound⟩ := plane_root_polynomial_growth Z
  obtain ⟨a, b, hab⟩ := Z.exists_integer_of_power_basis_exists_root
  obtain ⟨Cb, analytic_growth_bound_of_local_estimates, hb⟩ := norm_eval_le_of_unit_polydisc b
  refine ⟨(|Cb| + 1) * (1 + bounded_linear_family) ^ analytic_growth_bound_of_local_estimates * (2 * bounded_linear_family) ^ (Z.eqn.natDegree - 2),
    analytic_growth_bound_of_local_estimates + Lr * analytic_growth_bound_of_local_estimates + Lr * (Z.eqn.natDegree - 2), by positivity, fun ξ t t' _ ht ht' eva_108 => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h_le_3843 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ bounded_linear_family * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => scaled_root_bound ξ u ((mem_specialized_roots_iff Z ξ u).1 hu)
  have has_deriv_at_radial_eval := norm_derivative_le_root_gap_mul_pow (monic_map_eval Z ξ) hR ((mem_specialized_roots_iff Z ξ t).2 ht)
    ((mem_specialized_roots_iff Z ξ t').2 ht') eva_108
  rw [nat_degree_specialization_eq Z ξ] at has_deriv_at_radial_eval
  have h_loc_9115 : (b.map (MvPolynomial.eval ξ)).eval t *
      (Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t = MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral := by
    have h := congrArg (fun P => (P.map (MvPolynomial.eval ξ)).eval t) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
      eval_C, ← derivative_map] at h
    have hq : (Z.eqn.map (MvPolynomial.eval ξ)).eval t = 0 := by rw [← specialize_comp_eq]; exact ht
    rw [hq, mul_zero, zero_add] at h
    exact h
  have h1t : 1 + ‖t‖ ≤ (1 + bounded_linear_family) * (1 + ‖ξ‖) ^ Lr := by
    have := scaled_root_bound ξ t ht
    rw [add_mul, one_mul]
    linarith
  have hbt : ‖(b.map (MvPolynomial.eval ξ)).eval t‖ ≤
      |Cb| * (1 + ‖ξ‖) ^ analytic_growth_bound_of_local_estimates * ((1 + bounded_linear_family) * (1 + ‖ξ‖) ^ Lr) ^ analytic_growth_bound_of_local_estimates := by
    rw [eval_map]
    refine (hb ξ t).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      (pow_le_pow_left₀ (by positivity) h1t analytic_growth_bound_of_local_estimates) (by positivity) (by positivity))
  calc ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖
      = ‖(b.map (MvPolynomial.eval ξ)).eval t‖ *
          ‖(Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t‖ := by rw [← h_loc_9115, norm_mul]
    _ ≤ (|Cb| * (1 + ‖ξ‖) ^ analytic_growth_bound_of_local_estimates * ((1 + bounded_linear_family) * (1 + ‖ξ‖) ^ Lr) ^ analytic_growth_bound_of_local_estimates) *
          (‖t - t'‖ * (2 * (bounded_linear_family * (1 + ‖ξ‖) ^ Lr)) ^ (Z.eqn.natDegree - 2)) :=
        mul_le_mul hbt has_deriv_at_radial_eval (norm_nonneg _) (by positivity)
    _ = |Cb| * (1 + bounded_linear_family) ^ analytic_growth_bound_of_local_estimates * (2 * bounded_linear_family) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (analytic_growth_bound_of_local_estimates + Lr * analytic_growth_bound_of_local_estimates + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        simp only [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ (|Cb| + 1) * (1 + bounded_linear_family) ^ analytic_growth_bound_of_local_estimates * (2 * bounded_linear_family) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (analytic_growth_bound_of_local_estimates + Lr * analytic_growth_bound_of_local_estimates + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        gcongr
        linarith

theorem eval_le_mul_dist_root : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : Space_1 n) (t s : ℂ),
    eval_nested_mv_polynomial Z.eqn (ξ, t) = 0 → ‖s - t‖ ≤ 1 → ‖eval_nested_mv_polynomial Z.eqn (ξ, s)‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖s - t‖ := by
  obtain ⟨bounded_linear_family, Lr, hKr, scaled_root_bound⟩ := plane_root_polynomial_growth Z
  refine ⟨(2 * bounded_linear_family + 1) ^ (Z.eqn.natDegree - 1), Lr * (Z.eqn.natDegree - 1), by positivity,
    fun ξ t s ht hst => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h_le_3843 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ bounded_linear_family * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => scaled_root_bound ξ u ((mem_specialized_roots_iff Z ξ u).1 hu)
  have h := norm_eval_le_root_distance_mul_pow (monic_map_eval Z ξ) hR ((mem_specialized_roots_iff Z ξ t).2 ht) s
  rw [nat_degree_specialization_eq Z ξ, ← specialize_comp_eq] at h
  have hs : ‖s‖ + bounded_linear_family * (1 + ‖ξ‖) ^ Lr ≤ (2 * bounded_linear_family + 1) * (1 + ‖ξ‖) ^ Lr := by
    have h1 := norm_sub_norm_le s t
    have h2 := scaled_root_bound ξ t ht
    nlinarith
  calc ‖eval_nested_mv_polynomial Z.eqn (ξ, s)‖ ≤ ‖s - t‖ * (‖s‖ + bounded_linear_family * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := h
    _ ≤ ‖s - t‖ * ((2 * bounded_linear_family + 1) * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := by gcongr
    _ = (2 * bounded_linear_family + 1) ^ (Z.eqn.natDegree - 1) * (1 + ‖ξ‖) ^ (Lr * (Z.eqn.natDegree - 1)) *
          ‖s - t‖ := by
        simp only [mul_pow, ← pow_mul]; ring

theorem exists_nearby_root (ξ : Space_1 n) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ‖eval_nested_mv_polynomial Z.eqn (ξ, s)‖ < ρ ^ Z.eqn.natDegree) :
    ∃ t, eval_nested_mv_polynomial Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < ρ := by
  rw [specialize_comp_eq, ← nat_degree_specialization_eq Z ξ] at hs
  obtain ⟨t, ht, hst⟩ := exists_near_root_of_small_eval_2 (monic_map_eval Z ξ) hρ hs
  exact ⟨t, (mem_specialized_roots_iff Z ξ t).1 ht, hst⟩

end w_arith.Hyperbolic_1.DifferentialIntegration.differential_measure_of_analytic_matrix.PolynomialGrowth_3
