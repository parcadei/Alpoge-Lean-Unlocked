import P.PresentationBound_M80614
import P.MemBinaryPadicWeightFiltrationOfLe_M50092
import P.FgAdjoinAndIsTranscendenceBasis_M81492
import P.MemWeightFiltrationMono_M01690

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ExplicitBounds_1.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open Ari_102.Pri_101 (sig)
open Ari_102.Pri_101.PrimeSupport_2 (ex exp_div_mem_ball)

private theorem map_polynomial_substitution {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f :=
  comp_aeval_apply u φ.toIntAlgHom f

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem eval_substitution_universal_coordinates {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ}
    (z : WittCoordinateLift p ι S) (f : κ → MvPolynomial ι ℤ) (Q : Pol_101 K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (exists_universal_support_polynomial p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun k => ?_) Q
  rw [WittCoordinateLift.map, map_polynomial_substitution, map_polynomial_substitution, map_polynomial_substitution]
  congr 2
  funext i
  exact truncate_eval_universal_witt (K := K) (dep := fun _ : ι => n) z i

private theorem exponent_ge_of_var_pow_dvd {ι : Type} {dep : ι → ℕ} {A : Pol_101 K dep} {v : RelationTerm dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : Mat_100 dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [X_pow_eq_monomial] at hb
  simp [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem single_add_mem_support_mul_1 {ι : Type} {dep : ι → ℕ} {Q : Pol_101 K dep}
    (v : RelationTerm dep) (k : ℕ) {a : Mat_100 dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rwa [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul, ← mem_support_iff]

private theorem filtered_coordinate_degree_bound {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : WittCoordinateLift p (Fin 3) S) {Q : Pol_101 K (exponent_vector 2 (m + 1))}
    (hQ : ev K _ (joint_or_coordinate_function p K m v e) Q ∈ filtered_polynomial_space p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (exponent_vector 2 (m + 1)) (fun k => sig v e z (MultivariatePolynomials_1.norm_bound_operator_action k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (relation_term_value m) ^ M ∣ ev K _ (joint_or_coordinate_function p K m v e) Q := MultivariatePolynomials_1.x_pow_dvd_of_support fun a ha => by
    have h2 : g ≤ (a (relation_term_value m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (MultivariatePolynomials_1.norm_bound_operator_action k)) =
        sig v e y (MultivariatePolynomials_1.norm_bound_operator_action k) := fun y k => by
    simpa using MultivariatePolynomials_1.map_sig v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] _).toRingHom X k
  have h3 : joint_or_coordinate_function p K m v e = fun k => aeval (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (MultivariatePolynomials_1.norm_bound_operator_action k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  have h2 := map_dvd (ev K (exponent_vector 3 (m + 1)) z) h1
  rw [map_pow, ev_variable, h3, eval_substitution_universal_coordinates] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

omit [Fact p.Prime] in
private theorem universal_polynomial_coeff_zero (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) :
    (exists_universal_support_polynomial p (presentation_bound r m) K y).coeff 0 = X (idempotent_relation_term y) := by
  simp [exists_universal_support_polynomial, WittVector.coeff_mk, idempotent_relation_term]

omit [Fact p.Prime] in
private theorem idempotent_polynomial_eq_frobenius (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) :
    idempotent_presentation_polynomial p K r m y = X (idempotent_relation_term y) ^ p ^ m := by
  rw [idempotent_presentation_polynomial, disjoint_average_norm_dist_bounds, aeval_X, universal_polynomial_coeff_zero]
  rfl

private theorem vector_covector_operator_fixes_relation {y : w_arith.translated_modular_norm.IntegralLieBracketBasis r} (h0 : y ≠ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) (h1
    : y ≠ w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122) :
    vector_covector_operator p K r m (X (idempotent_relation_term y)) = X (idempotent_relation_term y) := by
  rw [vector_covector_operator, ev_variable]
  change (if y = w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients then _ else if y = w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 then _ else exists_universal_support_polynomial p
      (presentation_bound r m) K y).coeff 0 =
    _
  simp only [h0, h1, ↓reduceIte, universal_polynomial_coeff_zero]

variable (p K r m) in
private def presentation_polynomial_map : WittCoordinateLift p (Fin 2) (Pol_101 K (presentation_bound r m)) :=
  ![exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * aeval (exists_universal_support_polynomial p (presentation_bound r m) K)
      (idempotent_relation_polynomial r),
    exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 ^ r * aeval (exists_universal_support_polynomial p (presentation_bound r m) K) (presentation_polynomial
            r)]

private theorem eval_binary_witt_lift_1 (P : Pol_101 K (exponent_vector 2 (m + 1))) :
    vector_covector_operator p K r m (ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_3 p K r m) P) =
      ev K (exponent_vector 2 (m + 1)) (presentation_polynomial_map p K r m + binary_witt_lift_3 p K r m) P := by
  have h1 : binary_witt_lift_3 p K r m = fun k => aeval (exists_universal_support_polynomial p (presentation_bound r m) K)
      ((![X w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * X w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, X w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 ^ r * X
          w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122] : Fin 2 → MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [binary_witt_lift_3]
  conv_lhs => rw [h1, vector_covector_operator, eval_substitution_universal_coordinates]
  congr 2
  funext k
  fin_cases k <;> simp [presentation_polynomial_map, binary_witt_lift_3] <;> ring

private theorem binary_witt_lift_bound (k : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (presentation_bound r m) K (m + 1) {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} (0 :
        WittCoordinateLift p (w_arith.translated_modular_norm.IntegralLieBracketBasis r) K)) (-1) m
      (binary_witt_lift_3 p K r m k) := by
  have h : ∀ y : w_arith.translated_modular_norm.IntegralLieBracketBasis r, MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (presentation_bound r m) K (m + 1) {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients,
      w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}
      (0 : WittCoordinateLift p (w_arith.translated_modular_norm.IntegralLieBracketBasis r) K)) (if y ∈ ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset
          (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) then -1 else 0) m
      (exists_universal_support_polynomial p (presentation_bound r m) K y) := fun y => by
    simpa [WittCoordinateLift.map] using witt_coordinate_difference (dep := presentation_bound r m) (K := K) (n := m + 1)
      {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} (0 : WittCoordinateLift p (w_arith.translated_modular_norm.IntegralLieBracketBasis r) K) y (Nat.lt_succ_self
          m)
  fin_cases k
  · exact (((h w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling).pow r).mul (h w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients)).ideal_morphism_transport (by simp)
  · exact (((h w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100).pow r).mul (h w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122)).ideal_morphism_transport (by simp)

private theorem witt_coordinate_eq (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    ∃ z : WittCoordinateLift p (Fin 3) (Pol_101 K (presentation_bound r m)), z 1 = exists_universal_support_polynomial p (presentation_bound r m) K
        (w_arith.translated_modular_norm.IntegralLieBracketBasis.u v j) ∧
      presentation_polynomial_map p K r m = fun k => sig v (ex r j) z (MultivariatePolynomials_1.norm_bound_operator_action k) := by
  set w := exists_universal_support_polynomial p (presentation_bound r m) K
  obtain ⟨c, hc⟩ : ∃ c, aeval w (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r v) = w (w_arith.translated_modular_norm.IntegralLieBracketBasis.u v j) ^ ex r j * c := by
    rw [w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have complex_linear_part_basis : aeval w (idempotent_relation_polynomial r) = aeval w (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 0) *
      (aeval w (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 2) * w (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 1) + w w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 ^ r * aeval w
          (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 1) * w (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 2)) := by
    simp [idempotent_relation_polynomial]
  have antilinear_part_eq : aeval w (presentation_polynomial r) = aeval w (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 1) *
      (aeval w (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 2) * w (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 0) - w w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * aeval w
          (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 0) * w (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 2)) := by
    simp [presentation_polynomial]
  have sig_eq : ∀ (e : ℕ) (x y z : WittVector p (Pol_101 K (presentation_bound r m))),
      (fun k => sig 0 e ![x, y, z] (MultivariatePolynomials_1.norm_bound_operator_action k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (MultivariatePolynomials_1.norm_bound_operator_action k)) = ![x, y ^ e * z] ∧
      (fun k => sig 2 e ![x, y, z] (MultivariatePolynomials_1.norm_bound_operator_action k)) = ![y ^ e * z - x, x] := fun _ _ _ _ =>
    ⟨by funext k; fin_cases k <;> rfl, by funext k; fin_cases k <;> rfl,
      by funext k; fin_cases k <;> rfl⟩
  obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  · refine ⟨![w w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 ^ r * aeval w (presentation_polynomial r), w (w_arith.translated_modular_norm.IntegralLieBracketBasis.u 0 j), c * w
      w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r *
      (aeval w (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 2) * w (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 1) + w w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 ^ r * aeval w
          (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 1) * w (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).1, presentation_polynomial_map, complex_linear_part_basis, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring
  · refine ⟨![w w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * aeval w (idempotent_relation_polynomial r), w (w_arith.translated_modular_norm.IntegralLieBracketBasis.u 1 j), c *
      w w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 ^ r *
      (aeval w (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 2) * w (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 0) - w w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * aeval w
          (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 0) * w (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.1, presentation_polynomial_map, antilinear_part_eq, hc]
    refine congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons ?_ rfl)
    ring
  · refine ⟨![w w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 ^ r * aeval w (presentation_polynomial r), w (w_arith.translated_modular_norm.IntegralLieBracketBasis.u 2 j), c *
      (w w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * aeval w (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 0) * w (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 1) + w
          w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 ^ r * aeval w (w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic r 1) *
        w (w_arith.translated_modular_norm.IntegralLieBracketBasis.q 0))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.2, presentation_polynomial_map, complex_linear_part_basis, antilinear_part_eq, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring

private theorem mul_lt_of_auxiliary_parameter_bounds {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s)
    (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

private theorem admissible_presentation_index.idempotent_variable_support_bound {s l : ℕ} {y : w_arith.translated_modular_norm.IntegralLieBracketBasis r}
    (h0 : y ∉ ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r))) (h1 : ∀ v j,
        y ≠ w_arith.translated_modular_norm.IntegralLieBracketBasis.u v j) {N : ℕ}
    {a : Mat_100 (presentation_bound r m)}
    (h : admissible_presentation_index p r s l m (Finsupp.single (idempotent_relation_term y) N + a)) :
    admissible_presentation_index p r s l m a := by
  refine h.imp (fun h => ?_) fun h v j hj => ?_
  · have e : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)))
        (Finsupp.single (idempotent_relation_term (m := m) y) N) = 0 := by
      rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]
      change N • (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero _ y * _) = 0
      simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h0]
    rwa [support_partial_degree_add, e, zero_add] at h
  · have ne : idempotent_relation_term (m := m) (w_arith.translated_modular_norm.IntegralLieBracketBasis.u v j) ≠ idempotent_relation_term y :=
      fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    simpa [Finsupp.single_eq_of_ne ne] using h v j hj

theorem joint_weight_filtration_estimate (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : Pol_101 (padic_matrix_set_transform p) (exponent_vector 2 (m + 1))) (WittCoordinateLift : Pol_101 (padic_matrix_set_transform p) (presentation_bound r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hP : P ∈ joint_weight_filtration p (padic_matrix_set_transform p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ)
        : ℝ) s)
    (hE : ev (p := p) (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_3 p (padic_matrix_set_transform p) r m) P =
      (idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100) ^ elimination_degree_bound_by_parameters
          r s l m * WittCoordinateLift) :
    ∀ a ∈ (vector_covector_operator p (padic_matrix_set_transform p) r m WittCoordinateLift).support, admissible_presentation_index p r s l m a := by
  classical
  intro a ha
  have h1 := congrArg (vector_covector_operator p (padic_matrix_set_transform p) r m) hE
  rw [eval_binary_witt_lift_1, exists_eval_sub_eq_sum _ _ P subset_rfl, idempotent_polynomial_eq_frobenius, idempotent_polynomial_eq_frobenius, map_mul,
    map_pow, map_mul, map_pow, map_pow, vector_covector_operator_fixes_relation (by simp) (by simp),
    vector_covector_operator_fixes_relation (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul,
    mul_assoc] at h1
  have h2 := single_add_mem_support_mul_1 (idempotent_relation_term w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling)
    (p ^ m * elimination_degree_bound_by_parameters r s l m)
    (single_add_mem_support_mul_1 (idempotent_relation_term w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100) (p ^ m * elimination_degree_bound_by_parameters r s
        l m) ha)
  rw [← h1] at h2
  refine .idempotent_variable_support_bound (y := w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100) (N := p ^ m * elimination_degree_bound_by_parameters r s l m)
      (by simp) (by simp)
    (.idempotent_variable_support_bound (y := w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling) (N := p ^ m * elimination_degree_bound_by_parameters r s l m)
        (by simp) (by simp) ?_)
  generalize Finsupp.single _ _ + (Finsupp.single _ _ + a) = a' at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := exists_add_of_mem_mul_support hI
    have h3 := MultivariatePolynomials_1.valuation_bound_monomial_eval (dep := presentation_bound r m) (fun _ => le_rfl)
      (binary_witt_lift_bound (p := p) (K := padic_matrix_set_transform p) (r := r) (m := m)) I
    rw [period_action_zero, AlgHom.id_apply] at h3
    have h4 := mem_filtration_iff_support.1 h3 c hc
    have h5 := degree_nonneg_of_effective (p := p) (MultivariatePolynomials_1.coefficient_bound_nonneg ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients,
        w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r))) b
    rw [support_partial_degree_add]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := witt_coordinate_eq (p := p) (K := padic_matrix_set_transform p) (m := m) v j
    have h3 := mem_iff_derivative_eval_bounds.1 ((mem_joint_weight_filtration_iff.1 hP).2 v (ex r j) (by omega) (exp_div_mem_ball (by omega) j).2) I
    have h4 := filtered_coordinate_degree_bound
      (M := (ex r j - 1) * (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := mul_lt_of_auxiliary_parameter_bounds (T := w_arith.translated_modular_norm.cross_ratios_in_subfield m) (e := ex r j) (l := l) (s := s) (m := m) (x :=
          finrank_adjoin_le_card_of_galois_labels p 1 I)
        (by rw [w_arith.translated_modular_norm.cross_ratios_in_subfield]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [w_arith.translated_modular_norm.cross_ratios_in_subfield] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, universal_polynomial_coeff_zero, ← hb] at h4
    exact exponent_ge_of_var_pow_dvd (h4.mul_right _) hI

end ExplicitBounds_1.PolynomialDegree_4
