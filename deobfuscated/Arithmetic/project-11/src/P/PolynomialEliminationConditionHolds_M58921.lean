import P.Core_M46214

open MvPolynomial
noncomputable section
namespace ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
open w_arith
open Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private theorem weighted_exponent_subspace_antitone {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {v : Fin 3}
    {e : ℕ} {g g' : ℝ}
    {P : Pol_101 K (exponent_vector 2 (m + 1))} (h : P ∈ weighted_exponent_subspace p K m v e g) (hg : g' ≤ g) :
        P ∈ weighted_exponent_subspace p K m v e g' := by
  refine mem_iff_derivative_eval_bounds.2 fun I => ?_
  have hI := mem_iff_derivative_eval_bounds.1 h I
  rw [filtered_polynomial_space, mem_restrictSupport_iff] at hI ⊢
  intro a ha
  exact (sub_le_sub_right hg _).trans (hI ha)

private theorem coeff_mem_weight_filtration {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m d i N : ℕ}
    {P : Pol_101 K (exponent_vector 2 (m + 1))} (hr : r < p) (hi : 1 ≤ i) (hPN : P ∈ weighted_polynomial_subspace p _ K 1 N)
    (h_loc_21592 : ∀ j : Fin 2, P ∈ weight_filtration_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) (N - d - i))
    (h_mem_1051 : ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ weighted_exponent_subspace p K m v e ((e - 1) * d))
    {I : Mat_100 (exponent_vector 2 (m + 1))} (hI : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 4 * m + 3) :
        D p K I P ∈ bounded_atlas_submodule p K r m d N := by
  have h1 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (fun _ => zero_le_one) I
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  simp only [bounded_atlas_submodule, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he torsion_points_modular_matrix_property => ?_⟩
  · have hD := derivative_mem_weight_filtration_2 I (mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hPN a ha).le)
    exact mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hD a ha).trans (by linarith)
  · have hj : 0 ≤ finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) I := degree_nonneg_of_effective
      (fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num) I
    have hD := derivative_mem_weight_filtration_2 I (h_loc_21592 j)
    exact mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hD a ha).trans (by linarith)
  · have hpe : ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine weighted_exponent_subspace_antitone (filtered_coefficient_weight_bound (h_mem_1051 v e hpe) I) ?_
    have : (0 : ℝ) ≤ e + m + 1 := by positivity
    nlinarith

theorem polynomial_elimination_condition_holds_7 : substitution_of_integral_polynomial_tests := by
  intro aux elim r m d i N T hT hm hi hN h_loc_2028 p _ hr hκ
  obtain ⟨P, hP0, hPN, h_loc_21592, h_mem_1051⟩ := aux p (padic_matrix_set_transform p) m d i N T hT hm hi h_loc_2028
  obtain ⟨h, δ, log_height_linear_family, hh, hδ, hI⟩ := elim p (padic_matrix_set_transform p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, log_height_linear_family, hh, hδ, ?_⟩
  refine Submodule.span_le.2 ?_ (exists_filtered_derivative_representation hPN (homogeneous_transform_mem (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (coeff_mem_weight_filtration hr hi hPN h_loc_21592 h_mem_1051 ?_) hA
  push_cast at hIc
  linarith

end ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
