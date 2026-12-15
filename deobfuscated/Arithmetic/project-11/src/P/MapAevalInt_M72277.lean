import P.PresentationBound_M80614
import P.MemBinaryPadicWeightFiltrationOfLe_M50092
import P.FgAdjoinAndIsTranscendenceBasis_M81492
import P.TruncateEqIffCoeffEq_M14500

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ExplicitBounds_1.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open Ari_102.Pri_101 (sig)

section Division

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem map_aeval_int {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

private theorem universal_support_aeval_eq {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : WittCoordinateLift p ι S)
    (f : κ → MvPolynomial ι ℤ) (Q : Pol_101 K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (exists_universal_support_polynomial p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun k => ?_) Q
  rw [WittCoordinateLift.map, map_aeval_int, map_aeval_int, map_aeval_int]
  congr 2
  funext i
  exact truncate_eval_universal_witt (K := K) (dep := fun _ : ι => n) z i

private theorem exponent_ge_of_var_pow_dvd {ι : Type} {dep : ι → ℕ} {A : Pol_101 K dep} {v : RelationTerm dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : Mat_100 dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem single_add_mem_support_mul_1 {ι : Type} {dep : ι → ℕ} {Q : Pol_101 K dep}
    (v : RelationTerm dep) (k : ℕ) {a : Mat_100 dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

private theorem filtered_polynomial_degree_estimate {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : WittCoordinateLift p (Fin 3) S) {Q : Pol_101 K (exponent_vector 2 (m + 1))}
    (hQ : ev K _ (joint_or_coordinate_function p K m v e) Q ∈ filtered_polynomial_space p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (exponent_vector 2 (m + 1)) (fun k => sig v e z (MultivariatePolynomials_1.norm_bound_operator_action k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (relation_term_value m) ^ M ∣ ev K _ (joint_or_coordinate_function p K m v e) Q := MultivariatePolynomials_1.x_pow_dvd_of_support fun a ha => by
    have h2 : g ≤ (a (relation_term_value m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (exponent_vector 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (MultivariatePolynomials_1.norm_bound_operator_action k)) =
        sig v e y (MultivariatePolynomials_1.norm_bound_operator_action k) := by
    intro A _ y k
    simpa using MultivariatePolynomials_1.map_sig v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
  have h3 : joint_or_coordinate_function p K m v e = fun k => aeval (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (MultivariatePolynomials_1.norm_bound_operator_action k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, ev_variable, h3, universal_support_aeval_eq] at h2
  simp only [key] at h2
  exact h2

private theorem eval_pair_eq_mul_pow {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (MultivariatePolynomials_1.norm_bound_operator_action k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (MultivariatePolynomials_1.norm_bound_operator_action k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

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

private theorem idempotent_relation_identity :
    (idempotent_relation_term (m := m) (w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling : w_arith.translated_modular_norm.IntegralLieBracketBasis r)) ≠ idempotent_relation_term
        w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 := by
  intro h
  have := congrArg (fun v : RelationTerm (presentation_bound r m) => v.1.1) h
  simp [idempotent_relation_term] at this

private theorem scaling_pow_dvd_binary_eval {M : ℕ} {g : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))}
    (wed_100 : P ∈ weighted_exponent_subspace p K m 0 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (idempotent_relation_term w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling) ^ M ∣ ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_3 p K r m) P := by
  have h0 := mem_iff_derivative_eval_bounds.1 wed_100 0
  have hd : finrank_adjoin_le_card_of_galois_labels p (1 : Fin 2 → ℝ) (0 : Mat_100 (exponent_vector 2 (m + 1))) = 0 := map_zero _
  rw [degree_zero_1, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := filtered_polynomial_degree_estimate (![binary_witt_lift_3 p K r m 1, exists_universal_support_polynomial p (presentation_bound r m) K
      w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling,
    exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients] : WittCoordinateLift p (Fin 3) (Pol_101 K (presentation_bound r m))) h0 hM
  rw [(eval_pair_eq_mul_pow r _ _ _).1] at h
  rw [← universal_polynomial_coeff_zero (p := p) (K := K)]
  exact h

private theorem local_statistic_pow_dvd_binary_eval {M : ℕ} {g : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))}
    (wed_100 : P ∈ weighted_exponent_subspace p K m 1 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (idempotent_relation_term w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100) ^ M ∣ ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_3 p K r m) P := by
  have h0 := mem_iff_derivative_eval_bounds.1 wed_100 0
  have hd : finrank_adjoin_le_card_of_galois_labels p (1 : Fin 2 → ℝ) (0 : Mat_100 (exponent_vector 2 (m + 1))) = 0 := map_zero _
  rw [degree_zero_1, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := filtered_polynomial_degree_estimate (![binary_witt_lift_3 p K r m 0, exists_universal_support_polynomial p (presentation_bound r m) K
      w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100,
    exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122] : WittCoordinateLift p (Fin 3) (Pol_101 K (presentation_bound r m))) h0 hM
  rw [(eval_pair_eq_mul_pow r _ _ _).2] at h
  rw [← universal_polynomial_coeff_zero (p := p) (K := K)]
  exact h

private theorem witt_condition_of_prime_power_weights (U : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) U) (if y ∈ U then 1 else 0) m
      (exists_universal_support_polynomial p (presentation_bound r m) K y) := by
  simpa [presentation_bound] using
    witt_coeff_universal_support (p := p) (dep := presentation_bound r m) (K := K) (n := m + 1) U y m

private theorem universal_support_product_bound (U : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) (y y' : w_arith.translated_modular_norm.IntegralLieBracketBasis r) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) U)
      ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (exists_universal_support_polynomial p (presentation_bound r m) K y ^ r * exists_universal_support_polynomial p (presentation_bound r m) K y') :=
  ((witt_condition_of_prime_power_weights U y).pow r).mul (witt_condition_of_prime_power_weights U y')

private theorem presentation_coeff_filtration_bound (U : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) (c0 c1 : ℕ)
    (h0 : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) U) (c0 : ℤ) m (binary_witt_lift_3 p K r m 0))
    (h1 : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) U) (c1 : ℤ) m (binary_witt_lift_3 p K r m 1))
    {B : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ weight_filtration_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i}) B) :
    ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_3 p K r m) P ∈
      weight_filtration_1 p (presentation_bound r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : ∀ i : Fin 2, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) U)
      ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m (binary_witt_lift_3 p K r m i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have hlo_166 : ∀ a ∈ P.support, ∀ i : Fin 2, (exists_ring_maps_with_nilpotent_images p a i : ℝ) ≤ B * (p : ℝ) ^ m := by
    intro a ha i
    have h := mem_iff_support_weight_le.1 (hP i) a ha
    rw [adjoint_weight_one_eq_sum, Finset.sum_eq_single i (fun b _ hb => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, hb]) (by simp)] at h
    simp only [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Finset.mem_singleton_self, ↓reduceIte, one_mul, exponent_vector] at h
    rw [div_le_iff₀ (pow_pos hp _), pow_succ] at h
    nlinarith
  have h_loc_2669 := witt_eval_mem_filtration (Q := P) (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) U)
    MultivariatePolynomials_1.polynomial_filtration_monotone_2 MultivariatePolynomials_1.algebra_map_mem_witt_filtration_zero (z := binary_witt_lift_3 p K r m)
    (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have pair_eq_code_of_equality := mul_le_mul_of_nonneg_left (hlo_166 a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (hlo_166 a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      nlinarith
  have h3 := MultivariatePolynomials_1.mem_weight_filtration_2 (fun _ => le_refl _) h_loc_2669
  refine mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m))
    hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith

private theorem relation_single_weight (ω : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ) (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) (g : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single (idempotent_relation_term (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [MultivariatePolynomials_1.weight_single_1, exists_monic_division_degree_bound]
  simp only [idempotent_relation_term, presentation_bound, zero_add, pow_one]
  push_cast
  field_simp
  ring

end Division

theorem exists_bounded_witt_lift_1 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : Pol_101 (padic_matrix_set_transform p) (exponent_vector 2 (m + 1))) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hP : P ∈ joint_weight_filtration p (padic_matrix_set_transform p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s) :
    ∃ WittCoordinateLift : Pol_101 (padic_matrix_set_transform p) (presentation_bound r m),
      ev (p := p) (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_3 p (padic_matrix_set_transform p) r m) P =
      (idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100) ^ elimination_degree_bound_by_parameters
          r s l m * WittCoordinateLift ∧
      WittCoordinateLift ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients}) ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s)
          : ℕ) : ℝ) ∧
      WittCoordinateLift ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}) ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s)
          : ℕ) : ℝ) ∧
      WittCoordinateLift ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling}) ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + 2 * s
          * r) : ℕ) : ℝ) ∧
      WittCoordinateLift ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}) ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + 2 * s *
          r) : ℕ) : ℝ) ∧
      WittCoordinateLift ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122,
          w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling, w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}ᶜ)) 0 := by
  classical
  obtain ⟨hPi, wed_100⟩ := mem_joint_weight_filtration_iff.1 hP
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  set g := elimination_degree_bound_by_parameters r s l m
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = g := by
    simp only [g, elimination_degree_bound_by_parameters, w_arith.translated_modular_norm.cross_ratios_in_subfield]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have height_cons_one_le_sum := wed_100 0 r hr1 (by nlinarith)
  have hv1 := wed_100 1 r hr1 (by nlinarith)
  rw [hg] at height_cons_one_le_sum hv1
  have hM : ((p ^ m * g : ℕ) : ℝ) ≤ (g : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := scaling_pow_dvd_binary_eval height_cons_one_le_sum hM
  have h_le_6850 : ∀ b ∈ F.support, p ^ m * g ≤ b (idempotent_relation_term w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100) := by
    intro b hb
    have h := exponent_ge_of_var_pow_dvd (local_statistic_pow_dvd_binary_eval hv1 hM)
      (by rw [hF]; exact single_add_mem_support_mul_1 _ _ hb)
    simpa [Finsupp.single_apply, idempotent_relation_identity] using h
  obtain ⟨WittCoordinateLift, h_loc_11712⟩ := MultivariatePolynomials_1.x_pow_dvd_of_support h_le_6850
  rw [h_loc_11712] at hF
  have hB : ∀ (U : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) (c0 c1 : ℕ),
      MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) (padic_matrix_set_transform p) (m + 1) U) (c0 : ℤ) m
        (binary_witt_lift_3 p (padic_matrix_set_transform p) r m 0) →
      MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) (padic_matrix_set_transform p) (m + 1) U) (c1 : ℤ) m
        (binary_witt_lift_3 p (padic_matrix_set_transform p) r m 1) →
      ∀ b ∈ WittCoordinateLift.support, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero U w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling * (g : ℝ) + (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero U w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 * (g : ℝ) +
          finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := mem_iff_support_weight_le.1 (presentation_coeff_filtration_bound U c0 c1 h0 h1 hPi) _ (by
      rw [hF]
      exact single_add_mem_support_mul_1 _ _ (single_add_mem_support_mul_1 _ _ hb))
    rwa [support_partial_degree_add, support_partial_degree_add, relation_single_weight, relation_single_weight] at h
  have eT : ∀ x : ℕ, ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) :=
      by
    intro x; rw [w_arith.translated_modular_norm.cross_ratios_in_subfield, Nat.cast_mul]
  refine ⟨WittCoordinateLift, by rw [hF, idempotent_polynomial_eq_frobenius, idempotent_polynomial_eq_frobenius, mul_pow, ← pow_mul, ← pow_mul, mul_assoc],
    ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_iff_support_weight_le.2 fun b hb => ?_
    have h := hB {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} 1 0 ((universal_support_product_bound _ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling
        w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).ideal_morphism_transport (by simp))
      ((universal_support_product_bound _ w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122).ideal_morphism_transport (by simp)) b hb
    have ist_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling = 0 :=
        by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    have ite_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 = 0 :=
        by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [ist_101, ite_101] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_iff_support_weight_le.2 fun b hb => ?_
    have h := hB {w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} 0 1 ((universal_support_product_bound _ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling
        w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).ideal_morphism_transport (by simp))
      ((universal_support_product_bound _ w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122).ideal_morphism_transport (by simp)) b hb
    have ist_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling = 0 :=
        by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    have ite_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 = 0 :=
        by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [ist_101, ite_101] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_iff_support_weight_le.2 fun b hb => ?_
    have h := hB {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling} r 0 ((universal_support_product_bound _ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling
        w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).ideal_morphism_transport (by simp))
      ((universal_support_product_bound _ w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122).ideal_morphism_transport (by simp)) b hb
    have ist_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling = 1 :=
        by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    have ite_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 = 0 :=
        by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [ist_101, ite_101, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_iff_support_weight_le.2 fun b hb => ?_
    have h := hB {w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100} 0 r ((universal_support_product_bound _ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling
        w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).ideal_morphism_transport (by simp))
      ((universal_support_product_bound _ w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122).ideal_morphism_transport (by simp)) b hb
    have ist_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling = 0 :=
        by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    have ite_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 = 1 :=
        by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [ist_101, ite_101, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_iff_support_weight_le.2 fun b hb => ?_
    have h := hB {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122, w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling, w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}ᶜ
        0 0 ((universal_support_product_bound _ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).ideal_morphism_transport (by simp))
      ((universal_support_product_bound _ w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122).ideal_morphism_transport (by simp)) b hb
    have ist_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122, w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling,
        w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}ᶜ : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling = 0 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    have ite_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122, w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling,
        w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}ᶜ : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 = 0 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [ist_101, ite_101] at h
    push_cast at h
    linarith

theorem local_statistic_mul_lift_eq (p : ℕ) [Fact p.Prime] (r m g : ℕ)
    (WittCoordinateLift h_arg_9987 : Pol_101 (padic_matrix_set_transform p) (presentation_bound r m))
    (h : (idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100) ^ g * WittCoordinateLift =
      (idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100) ^ g * h_arg_9987) : WittCoordinateLift
          = h_arg_9987 := by
  refine mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero ?_ ?_)) h <;>
    simp [idempotent_polynomial_eq_frobenius, X_ne_zero]

private theorem projective_scaling_sum_eq {r : ℕ} (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) :
    (1 : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ) y ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} y + coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} y + coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
        {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling} y + coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100} y +
      coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122, w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling, w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}ᶜ) y :=
          by
  simp only [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Pi.one_apply, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem circuit_coefficients_sum_eq {r : ℕ} (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) :
    coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) y ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
        {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} y + coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} y := by
  simp only [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem weighted_degree_add_weights {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (ω₁ + ω₂) a = finrank_adjoin_le_card_of_galois_labels p ω₁ a + finrank_adjoin_le_card_of_galois_labels p ω₂ a := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by simp only [Pi.add_apply]; ring

theorem presentation_circuit_bound (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (WittCoordinateLift : Pol_101 (padic_matrix_set_transform p) (presentation_bound r m)) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (h₁ : WittCoordinateLift ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients}) ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l +
        s) : ℕ) : ℝ))
    (h₂ : WittCoordinateLift ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}) ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l +
        s) : ℕ) : ℝ))
    (h₃ : WittCoordinateLift ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling}) ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + 2
        * s * r) : ℕ) : ℝ))
    (h₄ : WittCoordinateLift ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}) ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + 2 *
        s * r) : ℕ) : ℝ))
    (h₅ : WittCoordinateLift ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122,
        w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling, w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}ᶜ)) 0) :
    WittCoordinateLift ∈ weight_filtration_1 p (presentation_bound r m) _ 1 (((r + 1) * (2 * w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s)) : ℕ) : ℝ) ∧
      WittCoordinateLift ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}) ((2 *
          w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) := by
  have hA : w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s) + w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s) + w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l
      + 2 * s * r) + w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + 2 * s * r) ≤
      (r + 1) * (2 * w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s)) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
    have key : 2 * s + 1 + l' + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
      ring_nf; nlinarith
    nlinarith [Nat.mul_le_mul_left (2 * w_arith.translated_modular_norm.cross_ratios_in_subfield m) key]
  refine ⟨mem_iff_support_weight_le.2 fun a ha => ?_, mem_iff_support_weight_le.2 fun a ha => ?_⟩
  · have hm := adjoint_bound_mono (p := p) projective_scaling_sum_eq a
    simp only [← Pi.add_def, weighted_degree_add_weights] at hm
    have hA' : ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) + ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ)
        +
        ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + 2 * s * r) : ℕ) : ℝ) + ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + 2 * s * r)
            : ℕ) : ℝ) ≤
        (((r + 1) * (2 * w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s)) : ℕ) : ℝ) := by exact_mod_cast hA
    linarith [mem_iff_support_weight_le.1 h₁ a ha, mem_iff_support_weight_le.1 h₂ a ha, mem_iff_support_weight_le.1 h₃ a ha, mem_iff_support_weight_le.1 h₄ a ha,
      mem_iff_support_weight_le.1 h₅ a ha]
  · have hm := adjoint_bound_mono (p := p) circuit_coefficients_sum_eq a
    simp only [← Pi.add_def, weighted_degree_add_weights] at hm
    have hA' : ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) + ((w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ)
        =
        ((2 * w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) := by push_cast; ring
    linarith [mem_iff_support_weight_le.1 h₁ a ha, mem_iff_support_weight_le.1 h₂ a ha]

end ExplicitBounds_1.PolynomialDegree_4
