import P.PolynomialExpressionBoundMapOfMonomial_M81678
import P.PolynomialSizeNonneg_M66195

noncomputable section
namespace w_arith.IntegralPoints_1.intermediate_number_field_condition_2
open NumberField Polynomial PlaneModel_1

variable {K : Type} [Field K] [NumberField K]

theorem height_constant_eq_house (r : 𝓞 K) : bivariate_polynomial_height_1 (C (C r)) = house (r : K) := by
  rw [bivariate_height_const_eq_sum_house]
  by_cases h : r = 0
  · subst h
    simp [house]
  · rw [support_C h, Finset.sum_singleton, coeff_C_zero]

theorem bivariate_height_variable_le_one : bivariate_polynomial_height_1 (X : (𝓞 K)[X][X]) ≤ 1 := by
  have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
  rw [bivariate_polynomial_height_1, support_X, Finset.sum_singleton, coeff_X_one, ← C_1, support_C one_ne_zero, Finset.sum_singleton,
    coeff_C_zero]
  simp [h1]

theorem bivariate_height_const_x_le_one : bivariate_polynomial_height_1 (C X : (𝓞 K)[X][X]) ≤ 1 := by
  rw [bivariate_height_const_eq_sum_house]
  simp [house]

theorem bivariate_height_sum_le_1 {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    bivariate_polynomial_height_1 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, bivariate_polynomial_height_1 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bivariate_polynomial_height_1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (bivariate_polynomial_height_add_le _ _).trans (by linarith)

theorem bivariate_height_pow_le {P : (𝓞 K)[X][X]} {B : ℝ} (hB : 1 ≤ B) (h : bivariate_polynomial_height_1 P ≤ B) (n : ℕ) :
    bivariate_polynomial_height_1 (P ^ n) ≤ B ^ n :=
  (polynomial_norm_pow_le P n).trans (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hB h) n)

theorem house_nat_cast_3 (n : ℕ) : house (((n : 𝓞 K) : K)) = n := by
  simpa using house_intCast (K := K) (n : ℤ)

theorem binary_support_card_le_sq {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ local_congruence_of_intertwining ∈ G.support, local_congruence_of_intertwining 0 ≤ δ ∧ local_congruence_of_intertwining 1 ≤ δ := by
    intro local_congruence_of_intertwining hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun local_congruence_of_intertwining ↦ (local_congruence_of_intertwining 0, local_congruence_of_intertwining 1)) ?_ ?_
        · intro local_congruence_of_intertwining hmo
          have := hle local_congruence_of_intertwining hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem house_eval_le_of_coeff_bound (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ N κ : ℕ} (hN : 1 ≤ N) (h_le_1458 : N ≤ δ)
    (hG : G₀.totalDegree ≤ N) (hκ : κ ≤ N) {E : ℝ} (number_field_polynomial_4 : 1 ≤ E) (hE : ∀ d, house ((G₀.coeff d : 𝓞 K) : K) ≤ E) :
    house (((binary_specialization_1 G₀ N).eval (κ : 𝓞 K) : 𝓞 K) : K) ≤ 2 * E * ((δ : ℝ) + 1) ^ (δ + 2) ∧
      bivariate_polynomial_height_1 (finite_polynomial_system_estimate G₀ N ((binary_specialization_1 G₀ N).eval (κ : 𝓞 K)) κ) ≤ (2 * E * ((δ : ℝ) + 1) ^ (δ + 2)) ^ (2 * δ + 2) := by
  set D : ℝ := (δ : ℝ) + 1 with h_arg_1973
  set a : 𝓞 K := (binary_specialization_1 G₀ N).eval (κ : 𝓞 K) with ha
  set B : ℝ := 2 * E * D ^ (δ + 2) with hB
  have hδ1 : (1 : ℝ) ≤ δ := by exact_mod_cast hN.trans h_le_1458
  have hD1 : 1 ≤ D := by rw [h_arg_1973]; linarith
  have h_loc_8141 : (κ : ℝ) ≤ D := by
    rw [h_arg_1973]
    have : (κ : ℝ) ≤ δ := by exact_mod_cast hκ.trans h_le_1458
    linarith
  have h_le_2837 : (δ : ℝ) ≤ D := by rw [h_arg_1973]; linarith
  have hS : (G₀.support.card : ℝ) ≤ D ^ 2 := by
    rw [h_arg_1973]; exact_mod_cast binary_support_card_le_sq G₀ (hG.trans h_le_1458)
  have h_loc_6066 : ∀ n, 1 ≤ D ^ n := fun n ↦ one_le_pow₀ hD1
  have h_le_1681 : 1 ≤ E * D ^ (δ + 2) := by nlinarith [h_loc_6066 (δ + 2)]
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  have submodule_independence : 2 ≤ B := by rw [hB]; nlinarith
  have hB0 : 0 ≤ B := by linarith
  have h_loc_16078 : D ≤ B := by
    have h := pow_le_pow_right₀ hD1 (show 1 ≤ δ + 2 by omega)
    rw [pow_one] at h
    rw [hB]; nlinarith
  have haK : ((a : 𝓞 K) : K) = ∑ d ∈ G₀.support,
      (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0) := by
    rw [ha, binary_specialization_1, eval_finset_sum]
    change algebraMap (𝓞 K) K _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have h_loc_20700 : house ((a : 𝓞 K) : K) ≤ E * D ^ (δ + 2) := by
    rw [haK]
    refine (house_sum_le_sum_house _ _).trans ?_
    have h_loc_5629 : ∀ d ∈ G₀.support, house (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0)
        ≤ E * D ^ δ := fun d hd ↦ by
      have hs := support_degree_le_product hG hd
      split_ifs
      · refine (house_mul_le _ _).trans ?_
        refine mul_le_mul (hE d) ((house_pow_le _ _).trans ?_) (house_nonneg _) (by linarith)
        have hk : house (κ : K) = κ := by simpa using house_nat_cast_3 (K := K) κ
        rw [hk]
        calc (κ : ℝ) ^ d 0 ≤ D ^ d 0 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_8141 _
          _ ≤ D ^ δ := pow_le_pow_right₀ hD1 (by omega)
      · simp only [house, map_zero, norm_zero]
        positivity
    calc _ ≤ ∑ d ∈ G₀.support, E * D ^ δ := Finset.sum_le_sum h_loc_5629
      _ = G₀.support.card * (E * D ^ δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D ^ δ) := mul_le_mul_of_nonneg_right hS (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      _ = E * D ^ (δ + 2) := by ring
  refine ⟨h_loc_20700.trans (by rw [hB]; linarith), ?_⟩
  have hc : ∀ d, bivariate_polynomial_height_1 (C (C (G₀.coeff d))) ≤ E := fun d ↦ by rw [height_constant_eq_house]; exact hE d
  have hA : bivariate_polynomial_height_1 (C (C a)) ≤ E * D ^ (δ + 2) := by rw [height_constant_eq_house]; exact h_loc_20700
  have hκs : bivariate_polynomial_height_1 (C (C (κ : 𝓞 K))) ≤ D := by rw [height_constant_eq_house, house_nat_cast_3]; exact h_loc_8141
  have h_loc_21407 : ∀ r : 𝓞 K, bivariate_polynomial_height_1 (C (C r * X)) ≤ bivariate_polynomial_height_1 (C (C r)) := fun r ↦ by
    rw [map_mul]
    refine (polynomial_height_mul_le _ _).trans ?_
    nlinarith [bivariate_height_const_x_le_one (K := K), polynomial_size_nonneg (C (C r))]
  have h_loc_12860 : bivariate_polynomial_height_1 (C (C (κ : 𝓞 K)) * X) ≤ D := by
    refine (polynomial_height_mul_le _ _).trans ?_
    nlinarith [bivariate_height_variable_le_one (K := K), polynomial_size_nonneg (C (C (κ : 𝓞 K)))]
  have coefficient_linear_map_3 : bivariate_polynomial_height_1 (polynomial_expression_bound_map_of_monomials a κ) ≤ B := by
    rw [polynomial_expression_bound_map_of_monomials]
    refine (bivariate_polynomial_height_add_le _ _).trans ?_
    have h1 := (h_loc_21407 a).trans hA
    have h2 : D ≤ E * D ^ (δ + 2) := by nlinarith [pow_le_pow_right₀ hD1 (by omega : 1 ≤ δ + 2), pow_one D]
    rw [hB]; linarith
  have hX1 : ∀ n, bivariate_polynomial_height_1 ((X : (𝓞 K)[X][X]) ^ n) ≤ 1 := fun n ↦ by
    simpa using bivariate_height_pow_le le_rfl bivariate_height_variable_le_one n
  have htail : ∀ p, bivariate_polynomial_height_1 (chart_comparison_of_graded_generators a κ p) ≤ p * B ^ (p - 1) := fun p ↦ by
    refine (bivariate_height_sum_le_1 _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range p, B ^ (p - 1) := Finset.sum_le_sum fun i hi ↦ by
            rw [Finset.mem_range] at hi
            refine (polynomial_height_mul_le _ _).trans ?_
            calc _ ≤ B ^ i * B ^ (p - 1 - i) := mul_le_mul (bivariate_height_pow_le hB1 coefficient_linear_map_3 i)
                    (bivariate_height_pow_le hB1 (h_loc_12860.trans h_loc_16078) _) (polynomial_size_nonneg _)
                    (by positivity)
              _ = B ^ (p - 1) := by rw [← pow_add]; congr 1; omega
      _ = p * B ^ (p - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h_loc_5629 : ∀ d ∈ G₀.support, bivariate_polynomial_height_1 (term G₀ N a κ d) ≤ E * δ * B ^ (2 * δ) := fun d hd ↦ by
    have hs := support_degree_le_product hG hd
    unfold term
    split_ifs with h
    · rw [map_mul, map_pow, map_mul, map_pow]
      refine (polynomial_height_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (polynomial_size_nonneg _)).trans ?_
      rw [mul_one]
      refine (polynomial_height_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (polynomial_height_mul_le _ _) (polynomial_size_nonneg _)).trans ?_
      have h1 := bivariate_height_pow_le hB1 (hA.trans (by rw [hB]; linarith)) (N - 1 - (d 0 + d 1))
      have h2 := bivariate_height_pow_le hB1 coefficient_linear_map_3 (d 0)
      have h4 : 0 ≤ B ^ (2 * δ) := pow_nonneg hB0 _
      calc bivariate_polynomial_height_1 (C (C (G₀.coeff d))) * bivariate_polynomial_height_1 (C (C a) ^ (N - 1 - (d 0 + d 1))) *
            bivariate_polynomial_height_1 (polynomial_expression_bound_map_of_monomials a κ ^ d 0) ≤ E * B ^ (N - 1 - (d 0 + d 1)) * B ^ d 0 :=
            mul_le_mul (mul_le_mul (hc d) h1 (polynomial_size_nonneg _) (by linarith)) h2 (polynomial_size_nonneg _)
              (mul_nonneg (by linarith) (pow_nonneg hB0 _))
        _ = E * B ^ (N - 1 - (d 0 + d 1) + d 0) := by rw [pow_add]; ring
        _ ≤ E * B ^ (2 * δ) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by linarith)
        _ = E * 1 * B ^ (2 * δ) := by ring
        _ ≤ E * δ * B ^ (2 * δ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ1 (by linarith)) h4
    · refine (polynomial_height_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (polynomial_size_nonneg _)).trans ?_
      rw [mul_one]
      refine (polynomial_height_mul_le _ _).trans ?_
      have has_matrix_derivative_at_ratio : (d 0 : ℝ) ≤ δ := by exact_mod_cast (show d 0 ≤ δ by omega)
      calc bivariate_polynomial_height_1 (C (C (G₀.coeff d) * X)) * bivariate_polynomial_height_1 (chart_comparison_of_graded_generators a κ (d 0)) ≤ E * (δ * B ^ (2 * δ)) := by
            refine mul_le_mul ((h_loc_21407 _).trans (hc d)) ((htail _).trans ?_) (polynomial_size_nonneg _) (by linarith)
            exact mul_le_mul has_matrix_derivative_at_ratio (pow_le_pow_right₀ hB1 (by omega)) (pow_nonneg hB0 _) (by linarith)
        _ = E * δ * B ^ (2 * δ) := by ring
  have hsum : bivariate_polynomial_height_1 (∑ d ∈ G₀.support, term G₀ N a κ d) ≤ B ^ (2 * δ + 1) := by
    refine (bivariate_height_sum_le_1 _ _).trans ?_
    calc _ ≤ ∑ d ∈ G₀.support, E * δ * B ^ (2 * δ) := Finset.sum_le_sum h_loc_5629
      _ = G₀.support.card * (E * δ * B ^ (2 * δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D * B ^ (2 * δ)) := mul_le_mul hS (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_le_2837 (by linarith)) (pow_nonneg hB0 _)) (mul_nonneg (mul_nonneg (by linarith)
            (by linarith)) (pow_nonneg hB0 _)) (pow_nonneg (by linarith) _)
      _ = (E * D ^ 3) * B ^ (2 * δ) := by ring
      _ ≤ B * B ^ (2 * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB0 _)
          have h3 : D ^ 3 ≤ D ^ (δ + 2) := pow_le_pow_right₀ hD1 (by omega)
          have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ E)
          rw [hB]; nlinarith [h_le_1681]
      _ = B ^ (2 * δ + 1) := by ring
  rw [finite_polynomial_system_estimate]
  refine (bivariate_polynomial_height_add_le _ _).trans ?_
  have h1 := hX1 N
  have h2 : 1 ≤ B ^ (2 * δ + 1) := one_le_pow₀ hB1
  calc _ ≤ B ^ (2 * δ + 1) + B ^ (2 * δ + 1) := by linarith
    _ = 2 * B ^ (2 * δ + 1) := by ring
    _ ≤ B * B ^ (2 * δ + 1) := mul_le_mul_of_nonneg_right submodule_independence (pow_nonneg hB0 _)
    _ = B ^ (2 * δ + 2) := by ring

end w_arith.IntegralPoints_1.intermediate_number_field_condition_2
