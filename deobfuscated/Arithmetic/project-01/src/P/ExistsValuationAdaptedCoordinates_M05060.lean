import P.PrimeSubmoduleBound_M80970
import P.FgAdjoinAndIsTranscendenceBasis_M81492

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm
open Ari_102.Pri_101 (sig)
open Ari_102.Pri_101.PrimeSupport_2 (ex exp_div_mem_ball)

namespace PolynomialSpecialization_12

theorem map_aeval_of_commutes {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A) (f : MvPolynomial ι ℤ) :
    φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem evaluation_comp_substitution {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : WittCoordinateLift p ι S) (f : κ → MvPolynomial ι ℤ)
    (Q : Pol_101 K fun _ : κ => n) :
    ev K (fun _ : ι => n) z (ev K (fun _ : κ => n) (fun k => aeval (exists_universal_support_polynomial p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun k => ?_) Q
  rw [WittCoordinateLift.map, map_aeval_of_commutes, map_aeval_of_commutes, map_aeval_of_commutes]
  congr 2
  funext i
  exact truncate_eval_universal_witt (K := K) (dep := fun _ : ι => n) z i

theorem exponent_le_of_prime_pow_dvd {ι : Type} {dep : ι → ℕ} {A : Pol_101 K dep} {v : RelationTerm dep} {M : ℕ} (h : X v ^ M ∣ A) {a : Mat_100 dep}
    (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

theorem single_add_mem_support_mul {ι : Type} {dep : ι → ℕ} {Q : Pol_101 K dep} (v : RelationTerm dep) (k : ℕ) {a : Mat_100 dep}
    (ha : a ∈ Q.support) : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

theorem filtered_coordinate_degree_estimate {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3} {g : ℝ} (z : WittCoordinateLift p (Fin 3) S)
    {Q : Pol_101 K (exponent_vector 2 (m + 1))} (hQ : ev K _ (joint_or_coordinate_function p K m v e) Q ∈ filtered_polynomial_space p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (exponent_vector 2 (m + 1)) (fun k => sig v e z (MultivariatePolynomials_1.norm_bound_operator_action k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (relation_term_value m) ^ M ∣ ev K _ (joint_or_coordinate_function p K m v e) Q := MultivariatePolynomials_1.x_pow_dvd_of_support fun a ha => by
    have h2 : g ≤ (a (relation_term_value m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (exponent_vector 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (MultivariatePolynomials_1.norm_bound_operator_action k)) = sig v e y (MultivariatePolynomials_1.norm_bound_operator_action k) := by
    intro A _ y k
    have := MultivariatePolynomials_1.map_sig v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
    simpa using this
  have h3 : joint_or_coordinate_function p K m v e = fun k => aeval (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (MultivariatePolynomials_1.norm_bound_operator_action k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, ev_variable, h3, evaluation_comp_substitution] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

theorem constant_coeff_box_parameter (y : IntegralLieBracketBasis r) : (exists_universal_support_polynomial p (block_index r m) K y).coeff 0 = X (block_relation_term_1 y) := by
  simp [exists_universal_support_polynomial, WittVector.coeff_mk, block_relation_term_1]

theorem idempotent_block_polynomial_eq_pow (y : IntegralLieBracketBasis r) : idempotent_block_polynomial p K r m y = X (block_relation_term_1 y) ^ p ^ m := by
  rw [idempotent_block_polynomial, disjoint_average_norm_dist_bounds, aeval_X, constant_coeff_box_parameter]
  rfl

theorem directional_difference_variable {y : IntegralLieBracketBasis r} (h0 : y ≠ IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) (h1 : y ≠ IntegralLieBracketBasis.exi_122) : vector_covector_operator p K r m (X (block_relation_term_1 y)) = X (block_relation_term_1 y) := by
  rw [vector_covector_operator, ev_variable]
  show (if y = IntegralLieBracketBasis.exists_polynomial_circuit_coefficients then _ else if y = IntegralLieBracketBasis.exi_122 then _ else exists_universal_support_polynomial p (block_index r m) K y).coeff 0 = _
  rw [if_neg h0, if_neg h1, constant_coeff_box_parameter]

variable (p K r m) in
def exists_valuation_adapted_coordinates : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)) :=
  ![exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_equation r),
    exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.loc_100 ^ r * aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_polynomial r)]

theorem eval_binary_witt_lift_add (P : Pol_101 K (exponent_vector 2 (m + 1))) :
    vector_covector_operator p K r m (ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p K r m) P) = ev K (exponent_vector 2 (m + 1)) (exists_valuation_adapted_coordinates p K r m + binary_witt_lift_2 p K r m) P := by
  have h1 : binary_witt_lift_2 p K r m = fun k => aeval (exists_universal_support_polynomial p (block_index r m) K)
      ((![X IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * X IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, X IntegralLieBracketBasis.loc_100 ^ r * X IntegralLieBracketBasis.exi_122] : Fin 2 → MvPolynomial (IntegralLieBracketBasis r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [binary_witt_lift_2]
  conv_lhs => rw [h1, vector_covector_operator, evaluation_comp_substitution]
  congr 2
  funext k
  fin_cases k
  · simp [exists_valuation_adapted_coordinates, binary_witt_lift_2]
    ring
  · simp [exists_valuation_adapted_coordinates, binary_witt_lift_2]
    ring

theorem ordinary_witt_lift_bound (k : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (block_index r m) K (m + 1) {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} (0 : WittCoordinateLift p (IntegralLieBracketBasis r) K)) (-1) m (binary_witt_lift_2 p K r m k) := by
  have h : ∀ y : IntegralLieBracketBasis r, MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (block_index r m) K (m + 1) {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} (0 : WittCoordinateLift p (IntegralLieBracketBasis r) K))
      (if y ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) then -1 else 0) m (exists_universal_support_polynomial p (block_index r m) K y) := fun y => by
    have := witt_coordinate_difference (dep := block_index r m) (K := K) (n := m + 1) {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} (0 : WittCoordinateLift p (IntegralLieBracketBasis r) K) y
      (Nat.lt_succ_self m)
    simpa [WittCoordinateLift.map] using this
  fin_cases k
  · exact (((h IntegralLieBracketBasis.exists_bounded_projective_scaling).pow r).mul (h IntegralLieBracketBasis.exists_polynomial_circuit_coefficients)).ideal_morphism_transport (by simp)
  · exact (((h IntegralLieBracketBasis.loc_100).pow r).mul (h IntegralLieBracketBasis.exi_122)).ideal_morphism_transport (by simp)

theorem two_coordinate_evaluations {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (MultivariatePolynomials_1.norm_bound_operator_action k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (MultivariatePolynomials_1.norm_bound_operator_action k)) = ![x, y ^ e * z] ∧
    (fun k => sig 2 e ![x, y, z] (MultivariatePolynomials_1.norm_bound_operator_action k)) = ![y ^ e * z - x, x] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

theorem scaled_coordinate_eval_identity {A : Type} [CommRing A] (w : IntegralLieBracketBasis r → A) (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Fin 3 → A,
    z 1 = w (IntegralLieBracketBasis.u v j) ∧ ![w IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * aeval w (idempotent_equation r), w IntegralLieBracketBasis.loc_100 ^ r * aeval w (idempotent_polynomial r)] =
      fun k => sig v (ex r j) z (MultivariatePolynomials_1.norm_bound_operator_action k) := by
  have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  obtain ⟨c, hc⟩ : ∃ c, aeval w (exists_uniform_valuation_bound_of_is_algebraic r v) = w (IntegralLieBracketBasis.u v j) ^ ex r j * c := by
    rw [exists_uniform_valuation_bound_of_is_algebraic, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have complex_linear_part_basis : aeval w (idempotent_equation r) = aeval w (exists_uniform_valuation_bound_of_is_algebraic r 0) *
      (aeval w (exists_uniform_valuation_bound_of_is_algebraic r 2) * w (IntegralLieBracketBasis.q 1) + w IntegralLieBracketBasis.loc_100 ^ r * aeval w (exists_uniform_valuation_bound_of_is_algebraic r 1) * w (IntegralLieBracketBasis.q 2)) := by
    simp only [idempotent_equation, map_mul, map_add, map_pow, aeval_X]
  have antilinear_part_eq : aeval w (idempotent_polynomial r) = aeval w (exists_uniform_valuation_bound_of_is_algebraic r 1) *
      (aeval w (exists_uniform_valuation_bound_of_is_algebraic r 2) * w (IntegralLieBracketBasis.q 0) - w IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * aeval w (exists_uniform_valuation_bound_of_is_algebraic r 0) * w (IntegralLieBracketBasis.q 2)) := by
    simp only [idempotent_polynomial, map_mul, map_sub, map_pow, aeval_X]
  rcases h3 with rfl | rfl | rfl
  · refine ⟨![w IntegralLieBracketBasis.loc_100 ^ r * aeval w (idempotent_polynomial r), w (IntegralLieBracketBasis.u 0 j), c * w IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r *
      (aeval w (exists_uniform_valuation_bound_of_is_algebraic r 2) * w (IntegralLieBracketBasis.q 1) + w IntegralLieBracketBasis.loc_100 ^ r * aeval w (exists_uniform_valuation_bound_of_is_algebraic r 1) * w (IntegralLieBracketBasis.q 2))], rfl, ?_⟩
    rw [(two_coordinate_evaluations _ _ _ _).1]
    congr 1
    rw [complex_linear_part_basis, hc]
    ring
  · refine ⟨![w IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * aeval w (idempotent_equation r), w (IntegralLieBracketBasis.u 1 j), c * w IntegralLieBracketBasis.loc_100 ^ r *
      (aeval w (exists_uniform_valuation_bound_of_is_algebraic r 2) * w (IntegralLieBracketBasis.q 0) - w IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * aeval w (exists_uniform_valuation_bound_of_is_algebraic r 0) * w (IntegralLieBracketBasis.q 2))], rfl, ?_⟩
    rw [(two_coordinate_evaluations _ _ _ _).2.1]
    congr 2
    rw [antilinear_part_eq, hc]
    ring
  · refine ⟨![w IntegralLieBracketBasis.loc_100 ^ r * aeval w (idempotent_polynomial r), w (IntegralLieBracketBasis.u 2 j), c *
      (w IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * aeval w (exists_uniform_valuation_bound_of_is_algebraic r 0) * w (IntegralLieBracketBasis.q 1) + w IntegralLieBracketBasis.loc_100 ^ r * aeval w (exists_uniform_valuation_bound_of_is_algebraic r 1) * w (IntegralLieBracketBasis.q 0))], rfl, ?_⟩
    rw [(two_coordinate_evaluations _ _ _ _).2.2]
    congr 1
    rw [complex_linear_part_basis, antilinear_part_eq, hc]
    ring

theorem exists_scaled_affine_parameters (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : WittCoordinateLift p (Fin 3) (Pol_101 K (block_index r m)),
    z 1 = exists_universal_support_polynomial p (block_index r m) K (IntegralLieBracketBasis.u v j) ∧ exists_valuation_adapted_coordinates p K r m = fun k => sig v (ex r j) z (MultivariatePolynomials_1.norm_bound_operator_action k) :=
  scaled_coordinate_eval_identity (exists_universal_support_polynomial p (block_index r m) K) v j

theorem log_nonneg_and_size_bound {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s) (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

theorem rational_adjoint_block_condition.presentation_support_restriction {s l : ℕ} {y : IntegralLieBracketBasis r} (h0 : y ∉ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r))) (h1 : ∀ v j, y ≠ IntegralLieBracketBasis.u v j)
    {N : ℕ} {a : Mat_100 (block_index r m)} (h : rational_adjoint_block_condition p r s l m (Finsupp.single (block_relation_term_1 y) N + a)) : rational_adjoint_block_condition p r s l m a := by
  rcases h with h | h
  · left
    have e : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r))) (Finsupp.single (block_relation_term_1 (m := m) y) N) = 0 := by
      rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]
      show N • (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero _ y * _) = 0
      rw [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, if_neg h0, zero_mul, smul_zero]
    rwa [support_partial_degree_add, e, zero_add] at h
  · right
    intro v j hj
    have ne : block_relation_term_1 (m := m) (IntegralLieBracketBasis.u v j) ≠ block_relation_term_1 y := fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    have := h v j hj
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne ne, zero_add] at this

end PolynomialSpecialization_12
open PolynomialSpecialization_12

theorem prime_polynomial_condition_6 : polynomial_specialization_condition_55 := by
  classical
  intro p _ r s l m P WittCoordinateLift hr hl _ hP hE a ha
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := congrArg (vector_covector_operator p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m) hE
  rw [eval_binary_witt_lift_add, exists_eval_sub_eq_sum _ _ P subset_rfl, idempotent_block_polynomial_eq_pow, idempotent_block_polynomial_eq_pow, map_mul, map_pow, map_mul, map_pow, map_pow,
    directional_difference_variable (by simp) (by simp), directional_difference_variable (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul, mul_assoc] at h1
  have h2 := single_add_mem_support_mul (block_relation_term_1 IntegralLieBracketBasis.exists_bounded_projective_scaling) (p ^ m * polynomial_complexity_bound_2 r s l m)
    (single_add_mem_support_mul (block_relation_term_1 IntegralLieBracketBasis.loc_100) (p ^ m * polynomial_complexity_bound_2 r s l m) ha)
  rw [← h1] at h2
  refine rational_adjoint_block_condition.presentation_support_restriction (y := IntegralLieBracketBasis.loc_100) (N := p ^ m * polynomial_complexity_bound_2 r s l m) (by simp) (by simp)
    (rational_adjoint_block_condition.presentation_support_restriction (y := IntegralLieBracketBasis.exists_bounded_projective_scaling) (N := p ^ m * polynomial_complexity_bound_2 r s l m) (by simp) (by simp) ?_)
  generalize Finsupp.single (block_relation_term_1 IntegralLieBracketBasis.exists_bounded_projective_scaling) (p ^ m * polynomial_complexity_bound_2 r s l m) + (Finsupp.single (block_relation_term_1 IntegralLieBracketBasis.loc_100) (p ^ m * polynomial_complexity_bound_2 r s l m) + a) = a'
    at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := exists_add_of_mem_mul_support hI
    have h3 := MultivariatePolynomials_1.valuation_bound_monomial_eval (dep := block_index r m) (fun _ => le_rfl) (ordinary_witt_lift_bound (p := p)
      (K := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (r := r) (m := m)) I
    rw [period_action_zero, AlgHom.id_apply] at h3
    have h4 := mem_filtration_iff_support.1 h3 c hc
    have h5 := degree_nonneg_of_effective (p := p) (MultivariatePolynomials_1.coefficient_bound_nonneg ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r))) b
    rw [support_partial_degree_add]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := exists_scaled_affine_parameters (p := p) (K := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (m := m) v j
    have h3 := mem_iff_derivative_eval_bounds.1 ((mem_joint_weight_filtration_iff.1 hP).2 v (ex r j) (by omega) (exp_div_mem_ball (by omega) j).2) I
    have h4 := filtered_coordinate_degree_estimate (M := (ex r j - 1) * (cross_ratios_in_subfield m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := log_nonneg_and_size_bound (T := cross_ratios_in_subfield m) (e := ex r j) (l := l) (s := s) (m := m) (x := finrank_adjoin_le_card_of_galois_labels p 1 I)
        (by rw [cross_ratios_in_subfield]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [cross_ratios_in_subfield] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, constant_coeff_box_parameter, ← hb] at h4
    exact exponent_le_of_prime_pow_dvd (h4.mul_right _) hI

end w_arith.A
