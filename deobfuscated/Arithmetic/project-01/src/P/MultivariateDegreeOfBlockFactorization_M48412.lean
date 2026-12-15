import P.MvPolynomialCoordinateCondition_M29530

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition (witt_weight_submodule_1)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (eval_polynomial_on_witt_lifts semilinear_degree_transfer relation_term_weight_2)

theorem multivariate_degree_of_block_factorization (hF : block_power_factorization) : multivariate_polynomial_degree_condition := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (eventually_distance_bound_of_rationality p (exponent_vector 2 (m + 1)) K P).support.filter (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1),
      ∃ R : Pol_101 K (block_index r m), ev K (exponent_vector 2 (m + 1))
        ![L, WittVector.map C θ * L + exists_universal_support_polynomial p (block_index r m) K y ^ e * U] (D p K I P) = idempotent_block_polynomial p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (eventually_distance_bound_of_rationality p (exponent_vector 2 (m + 1)) K P).support.filter (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1),
    (if hI : I ∈ (eventually_distance_bound_of_rationality p (exponent_vector 2 (m + 1)) K P).support.filter (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1) then R I hI else 0) *
      ev K (exponent_vector 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [eval_polynomial_on_witt_lifts, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
