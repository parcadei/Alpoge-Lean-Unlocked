import P.PrimePolynomialReduction_M47801

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff exists_integral_lift_of_integer augmented_weights augmented_exponent weighted_polynomial_atlas_transform weighted_atlas_transform augmented_variable_hom weighted_polynomial_submodule adjoint_relation_of_comparison)

namespace prime_polynomial_reduction_2

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem weighted_monomial_index_le_1 (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : Mat_100 (fun _ : augmented_variable_index ι Unit s => n))
    (h : finrank_adjoin_le_card_of_galois_labels p (augmented_weights n k τ) a ≤ E) : w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : augmented_variable_index ι Unit s, augmented_weights n k τ t = (augmented_exponent n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [augmented_weights, augmented_exponent]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * finrank_adjoin_le_card_of_galois_labels p (augmented_weights (m + 1) k τ) a := by
    simp only [w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, exists_monic_division_degree_bound]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p (m + 1) k τ a ≤ p ^ m * E)

theorem transform_mem_weighted_submodule (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n))
    (hF : ∀ a ∈ F.support, w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ a ≤ N) :
    weighted_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ N F ∈ weighted_polynomial_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ _ = N
  have h1 : w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ (Finsupp.single (adjoint_relation_of_comparison (ι := ι) (φ := Unit) (s := s) n hn) (N - w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ a)) =
      N - w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ a := by
    show Finsupp.weight (fun v : RelationTerm (fun _ : augmented_variable_index ι Unit s => n) => augmented_exponent n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ (a + _) = w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ a + w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index p n k τ _ from map_add _ _ _, h1]
  omega

end prime_polynomial_reduction_2

open prime_polynomial_reduction_2 in
theorem selected_coordinate_submodule : prime_polynomial_reduction_2 := by
  intro _ _ h_loc_8485 h_loc_15349 h_loc_7879 ι s n k hn τ p _ E P hP m z' h_le_8158 house_zero_2
  set c : PrimeLocalAnalysis.padic_matrix_set_transform p := (z' aeval_sum_eq_zero_iff).coeff 0 with h_arg_12545
  have parabolic_automorphism_and_mul_inv : m.coeff 0 * c = 1 := by
    rw [h_arg_12545, ← WittVector.mul_coeff_zero, h_le_8158, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at parabolic_automorphism_and_mul_inv
    exact zero_ne_one parabolic_automorphism_and_mul_inv
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : augmented_variable_index ι Unit s → witt_vector_ring p := fun l => WittVector.teichmuller p (c⁻¹ ^ augmented_exponent n k τ l) * z' l with hx
  have hxt : (x aeval_sum_eq_zero_iff).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show augmented_exponent n k τ (aeval_sum_eq_zero_iff : augmented_variable_index ι Unit s) = 1 from rfl, pow_one, ← h_arg_12545, inv_mul_cancel₀ hc]
  have hW := transform_mem_weighted_submodule (k := k) hn τ (p ^ (n - 1) * E)
    (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P)
    fun a ha => weighted_monomial_index_le_1 hn τ E a (((Finsupp.mem_supported (PrimeLocalAnalysis.padic_matrix_set_transform p) _).mp hP) ha)
  have h1 := h_loc_8485 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ z' (weighted_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (p ^ (n - 1) * E)
      (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P)) = 0 := house_zero_2
  rw [h0, mul_zero] at h1
  have h2 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P) = 0 := by
    rw [← h_loc_15349 ι s n k hn τ p E _ x hxt]
    exact h1
  have wed_100 : (WittVector.teichmuller p c * m) * x aeval_sum_eq_zero_iff = 1 := by
    simp only [hx]
    rw [show augmented_exponent n k τ (aeval_sum_eq_zero_iff : augmented_variable_index ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' aeval_sum_eq_zero_iff) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' aeval_sum_eq_zero_iff) by ring, hcc, h_le_8158, one_mul]
  rw [h_loc_7879 ι s n k τ p P x _ hn hxt wed_100] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show augmented_exponent n k τ (Sum.inl l : augmented_variable_index ι Unit s) = exists_integral_lift_of_integer n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ exists_integral_lift_of_integer n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ exists_integral_lift_of_integer n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ exists_integral_lift_of_integer n k τ l *
        (m ^ exists_integral_lift_of_integer n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
