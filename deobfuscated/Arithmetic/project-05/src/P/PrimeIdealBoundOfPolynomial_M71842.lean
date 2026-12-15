module
public import P.ProjectiveHeightBound_M17639
public import P.ConstantPowerFreeCount_M96904

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

def exists_nonneg_prime_ideal_bound : Prop := ∀ q t : ℕ, 3 ≤ q → ∃ A : ℝ, 0 ≤ A ∧ w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 q (1 / ((t : ℝ) + 1)) A

theorem prime_polynomial_corollary_of_zero_estimate (hH : number_field_degree_condition_3) (hS : polynomial_zero_condition_2) (hC : number_field_polynomial_solution_condition)
    (hE : number_field_height_condition_13) (hT : number_field_polynomial_degree_condition_1) (hR : number_field_polynomial_specialization_condition) (hQ : number_field_polynomial_condition_2) (h : exists_nonneg_prime_ideal_bound) : exists_nonneg_polynomial_approximation_constant := by
  intro n t hn
  obtain ⟨A, hA, hF⟩ := h (n + 1) t (by omega)
  exact ⟨A, hA, log_bound_of_prime_ideal_bound hH hS hC hE hT hR hQ (by omega) hF⟩

theorem prime_ideal_bound_of_polynomial (h : exists_nonneg_prime_ideal_bound) (r : ℕ) (hr : 1 ≤ r) :
    ∃ A : ℝ, 0 ≤ A ∧ w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 (3 * r + 1) (1 / 4) A := by
  obtain ⟨A, hA, hF⟩ := h (3 * r + 1) 3 (by omega)
  refine ⟨A, hA, ?_⟩
  convert hF using 2
  norm_num

open scoped Classical in
theorem combined_sieve_and_polynomial_estimate (hH : number_field_degree_condition_3) (hS : polynomial_zero_condition_2) (hC : number_field_polynomial_solution_condition)
    (hE : number_field_height_condition_13) (hT : number_field_polynomial_degree_condition_1) (hR : number_field_polynomial_specialization_condition) (hQ : number_field_polynomial_condition_2) (analytic_condition_12 : prime_polynomial_condition_8)
    (h3 : prime_polynomial_condition_10) (hW : sieve_count_bound) (hM : polynomial_sieve_condition) (h_loc_22855 : prime_ideal_estimate_1) (h_loc_16225 : polynomial_prime_growth_condition)
    (hK : constant_power_free_count) (h : exists_nonneg_prime_ideal_bound) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      |(((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card : ℝ) -
          Corollaries_1.four_term_relation.logarithmic_coefficient_size f 2 * X| ≤ C * (X : ℝ) ^ (1 - η) := by
  intro f hsep
  have h_loc_18314 : ∀ X : ℕ, ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card = polynomial_solution_count f 2 X := by
    intro X
    unfold polynomial_solution_count
    congr 1
    ext m
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => h_loc_16225 _
  rw [← h_loc_22855 f hsep 2 le_rfl]
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · refine ⟨1, one_pos, 0, fun X _ => ?_⟩
    rw [h_loc_18314, hK f hsep h0 2 le_rfl X, sub_self, abs_zero, zero_mul]
  · obtain ⟨A, -, hF⟩ := prime_ideal_bound_of_polynomial h f.natDegree hr
    obtain ⟨C, hC'⟩ := separable_sieve_of_ring_bound hH hS hC hE hT hR hQ analytic_condition_12 h3 hW hM hsep hr le_rfl hF
    exact ⟨prime_polynomial_real_bound_1 f.natDegree A / 2, by unfold prime_polynomial_real_bound_1; positivity, C, fun X _ => by rw [h_loc_18314]; exact hC' X⟩

theorem polynomial_estimate_of_prime_reduction (hH : number_field_degree_condition_3) (hS : polynomial_zero_condition_2) (hC : number_field_polynomial_solution_condition)
    (hE : number_field_height_condition_13) (hT : number_field_polynomial_degree_condition_1) (hR : number_field_polynomial_specialization_condition) (hQ : number_field_polynomial_condition_2) (analytic_condition_12 : prime_polynomial_condition_8)
    (h3 : prime_polynomial_condition_10) (hW : sieve_count_bound) (hP : infinite_primes_with_squarefree_values_1) (hK : infinite_squarefree_prime_values_of_constant) (hL : polynomial_prime_size_condition)
    (h : exists_nonneg_prime_ideal_bound) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
      (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
        {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  intro f hsep hloc
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · exact hK f hsep h0 hloc
  · obtain ⟨A, -, hF⟩ := prime_ideal_bound_of_polynomial h f.natDegree hr
    exact separable_sieve_of_prime_bound hH hS hC hE hT hR hQ analytic_condition_12 h3 hW hP hsep hr (hL f hloc) hF

end w_arith.FinitePolynomialEstimates
