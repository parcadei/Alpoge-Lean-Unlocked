import Mathlib
import P.ExistsPolynomialSpecialization_M38989
import P.IsOpenMatrixCompatibility_M54433
import P.ExistsQuarticDuplicationMatrix_M28201
import P.EvalAddEqMul_M24904

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.PolynomialDifferentiation_3

open Complex Metric

theorem exists_uniform_jet_bound {N : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ (K : ℕ) (K0 : ℝ), 1 ≤ K0 ∧ ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, EllipticFunctionArithmetic.complex_structure_intertwine l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖EllipticFunctionArithmetic.complex_structure_intertwine l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), EllipticFunctionArithmetic.complex_structure_intertwine k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1) := by
  obtain ⟨mu_ne_zero, h_ne_zero_319, hA⟩ := EllipticFunctionArithmetic.A.finite_differential_criterion N g (ball 0 1) {0} (1 / 2) isOpen_ball
    (isConnected_ball one_pos) hg isCompact_singleton (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ball_subset_ball (by norm_num))
  refine ⟨mu_ne_zero, max h_ne_zero_319 1, le_max_right _ _, fun c => ⟨?_, ?_⟩⟩
  · intro h0 q hq
    by_contra eva_108
    obtain ⟨-, -, l, hl, dependent_of_height_axioms, -⟩ := hA c ⟨q, hq, eva_108⟩ 0 rfl
    exact dependent_of_height_axioms (h0 l hl)
  · intro M hM h_loc_16179 q hq
    set φ : ℂ → ℂ := fun q => ∑ j, c j * g j q with hφ
    have hdiff : DifferentiableOn ℂ φ (ball 0 1) := EllipticFunctionArithmetic.A.ContinuousDerivative_2.differentiable_on_linear_combination g _ hg c
    have hK1 : 0 ≤ max h_ne_zero_319 1 := le_trans zero_le_one (le_max_right _ _)
    have noe_100 : ∀ t ∈ closedBall (0 : ℂ) (1 / 2), ‖φ t‖ ≤ max h_ne_zero_319 1 * M := by
      intro t ht
      have denominator_mul_height_le_prod : t ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) ht
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, φ u ≠ 0
      · obtain ⟨-, -, l, hl, -, hsup⟩ := hA c hz 0 rfl
        have h1 : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : 0 ≤ (1 / 2 : ℝ) ^ l := by positivity
        calc ‖φ t‖ ≤ h_ne_zero_319 * ‖EllipticFunctionArithmetic.complex_structure_intertwine l φ 0‖ * (1 / 2) ^ l := hsup t ht
          _ ≤ max h_ne_zero_319 1 * M * 1 :=
            mul_le_mul (mul_le_mul (le_max_left _ _) (h_loc_16179 l hl) (norm_nonneg _) hK1) h1 h2
              (mul_nonneg hK1 hM)
          _ = max h_ne_zero_319 1 * M := mul_one _
      · push_neg at hz
        rw [hz t denominator_mul_height_le_prod, norm_zero]
        exact mul_nonneg hK1 hM
    have hdc : DiffContOnCl ℂ φ (ball 0 (1 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num)]
      exact hdiff.mono (closedBall_subset_ball (by norm_num))
    have h := EllipticFunctionArithmetic.A.elliptic_finite_set_condition φ 0 (1 / 2) (max h_ne_zero_319 1 * M) (by norm_num) hdc noe_100 (mu_ne_zero + 1) q
      (by rw [sub_zero]; linarith)
    have e : ‖q - 0‖ / (1 / 2 : ℝ) = 2 * ‖q‖ := by rw [sub_zero]; ring
    simp only [sub_zero] at h
    rw [← e, sub_zero]
    exact h

end EllipticFunctionArithmetic.A.PolynomialDifferentiation_3

namespace EllipticFunctionArithmetic.A

open Complex Metric EllipticFunctionArithmetic.A.PolynomialDifferentiation_3

theorem elliptic_differential_condition : EllipticFunctionArithmetic.A.period_differentiability_condition_1 := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := exists_uniform_jet_bound g hg
  refine ⟨K, (δ + 1) * (2 * K0 * 2 ^ (K + 1)), by positivity, fun w => ⟨?_, ?_⟩⟩
  · intro u hu
    set M := ‖weighted_derivative_table K g w‖ with hM
    have hhead : exists_polynomial_specialization K g w u = ∑ i : Fin (δ + 1),
        u ^ (i : ℕ) * ∑ k ∈ Finset.range (K + 1), complex_structure_intertwine k (weighted_function_value g w i) 0 * eval_product_coeff_relation u ^ k := by
      simp only [exists_polynomial_specialization, complex_polynomial_family_eval, weighted_derivative_table, product_coeff_relation_nat_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => complex_structure_intertwine k (weighted_function_value g w i) 0 * eval_product_coeff_relation u ^ k), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have h_loc_10914 : weighted_complex_sum g w u - exists_polynomial_specialization K g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) *
        (weighted_function_value g w i (eval_product_coeff_relation u) - ∑ k ∈ Finset.range (K + 1), complex_structure_intertwine k (weighted_function_value g w i) 0 * eval_product_coeff_relation u ^ k) := by
      rw [power_sum_expansion, hhead, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hi : ∀ i : Fin (δ + 1), ‖u ^ (i : ℕ) *
        (weighted_function_value g w i (eval_product_coeff_relation u) - ∑ k ∈ Finset.range (K + 1), complex_structure_intertwine k (weighted_function_value g w i) 0 * eval_product_coeff_relation u ^ k)‖ ≤
        2 * K0 * 2 ^ (K + 1) * M * ‖eval_product_coeff_relation u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
      intro i
      have hc : ∀ l ≤ K, ‖complex_structure_intertwine l (fun q => ∑ j, w i j * g j q) 0‖ ≤ M := by
        intro l hl
        have h1 : ‖weighted_derivative_table K g w ⟨l, by omega⟩ i‖ ≤ ‖weighted_derivative_table K g w ⟨l, by omega⟩‖ := norm_le_pi_norm _ i
        have h2 : ‖weighted_derivative_table K g w ⟨l, by omega⟩‖ ≤ M := norm_le_pi_norm _ _
        exact le_trans h1 h2
      have hr := (hS (w i)).2 M (norm_nonneg _) hc (eval_product_coeff_relation u) hu
      have hu1 : ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ δ := by
        calc ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ (i : ℕ) := by gcongr; linarith
          _ ≤ (1 + ‖u‖) ^ δ := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
      rw [norm_mul, norm_pow]
      calc ‖u‖ ^ (i : ℕ) * ‖weighted_function_value g w i (eval_product_coeff_relation u) -
            ∑ k ∈ Finset.range (K + 1), complex_structure_intertwine k (weighted_function_value g w i) 0 * eval_product_coeff_relation u ^ k‖
          ≤ (1 + ‖u‖) ^ δ * (2 * (K0 * M) * (2 * ‖eval_product_coeff_relation u‖) ^ (K + 1)) :=
            mul_le_mul hu1 hr (norm_nonneg _) (by positivity)
        _ = 2 * K0 * 2 ^ (K + 1) * M * ‖eval_product_coeff_relation u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by ring
    rw [h_loc_10914]
    calc ‖∑ i : Fin (δ + 1), u ^ (i : ℕ) *
          (weighted_function_value g w i (eval_product_coeff_relation u) - ∑ k ∈ Finset.range (K + 1), complex_structure_intertwine k (weighted_function_value g w i) 0 * eval_product_coeff_relation u ^ k)‖
        ≤ ∑ i : Fin (δ + 1), 2 * K0 * 2 ^ (K + 1) * M * ‖eval_product_coeff_relation u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => hi i))
      _ = (δ + 1) * (2 * K0 * 2 ^ (K + 1)) * M * ‖eval_product_coeff_relation u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · rintro ⟨u, hu, hfu⟩ he
    apply hfu
    rw [power_sum_expansion]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have h0 : ∀ l ≤ K, complex_structure_intertwine l (fun q => ∑ j, w i j * g j q) 0 = 0 := by
      intro l hl
      exact congrFun (congrFun he ⟨l, by omega⟩) i
    have := (hS (w i)).1 h0 (eval_product_coeff_relation u) (place_parameter_mem_unit_ball hu)
    simp only [weighted_function_value]
    rw [this, mul_zero]

end EllipticFunctionArithmetic.A
