import P.MappedPolynomialMemWittRelationSpan_M63488
import P.FgAdjoinAndIsTranscendenceBasis_M81492

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm
open Ari_102.Pri_101 (sig)

namespace EvaluationBaseChange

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

theorem two_coordinate_evaluations {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (MultivariatePolynomials_1.norm_bound_operator_action k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (MultivariatePolynomials_1.norm_bound_operator_action k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

variable {r m : ℕ}

def mem_zero_locus_iff (y : IntegralLieBracketBasis r) : RelationTerm (block_index r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem constant_coeff_box_parameter (y : IntegralLieBracketBasis r) : (exists_universal_support_polynomial p (block_index r m) K y).coeff 0 = X (mem_zero_locus_iff y) := by
  simp [exists_universal_support_polynomial, WittVector.coeff_mk, mem_zero_locus_iff]

theorem idempotent_block_polynomial_eq_pow (y : IntegralLieBracketBasis r) : idempotent_block_polynomial p K r m y = X (mem_zero_locus_iff y) ^ p ^ m := by
  rw [idempotent_block_polynomial, disjoint_average_norm_dist_bounds, aeval_X, constant_coeff_box_parameter]
  rfl

theorem zero_locus_membership : (mem_zero_locus_iff (r := r) (m := m) IntegralLieBracketBasis.exists_bounded_projective_scaling) ≠ mem_zero_locus_iff IntegralLieBracketBasis.loc_100 := by
  intro h
  have := congrArg (fun v : RelationTerm (block_index r m) => v.1.1) h
  simp [mem_zero_locus_iff] at this

theorem power_dvd_binary_witt_eval {M : ℕ} {g : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))} (wed_100 : P ∈ weighted_exponent_subspace p K m 0 r g)
    (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) : X (mem_zero_locus_iff IntegralLieBracketBasis.exists_bounded_projective_scaling) ^ M ∣ ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p K r m) P := by
  have h0 := mem_iff_derivative_eval_bounds.1 wed_100 0
  have hd : finrank_adjoin_le_card_of_galois_labels p (1 : Fin 2 → ℝ) (0 : Mat_100 (exponent_vector 2 (m + 1))) = 0 := map_zero _
  rw [degree_zero_1, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := filtered_coordinate_degree_estimate (![binary_witt_lift_2 p K r m 1, exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exists_bounded_projective_scaling, exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exists_polynomial_circuit_coefficients] :
    WittCoordinateLift p (Fin 3) (Pol_101 K (block_index r m))) h0 hM
  rw [(two_coordinate_evaluations r _ _ _).1] at h
  rw [← constant_coeff_box_parameter (p := p) (K := K)]
  exact h

theorem local_power_dvd_binary_witt_eval {M : ℕ} {g : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))} (wed_100 : P ∈ weighted_exponent_subspace p K m 1 r g)
    (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) : X (mem_zero_locus_iff IntegralLieBracketBasis.loc_100) ^ M ∣ ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p K r m) P := by
  have h0 := mem_iff_derivative_eval_bounds.1 wed_100 0
  have hd : finrank_adjoin_le_card_of_galois_labels p (1 : Fin 2 → ℝ) (0 : Mat_100 (exponent_vector 2 (m + 1))) = 0 := map_zero _
  rw [degree_zero_1, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := filtered_coordinate_degree_estimate (![binary_witt_lift_2 p K r m 0, exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.loc_100, exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exi_122] :
    WittCoordinateLift p (Fin 3) (Pol_101 K (block_index r m))) h0 hM
  rw [(two_coordinate_evaluations r _ _ _).2] at h
  rw [← constant_coeff_box_parameter (p := p) (K := K)]
  exact h

theorem witt_condition_of_prime_power_weights (U : Finset (IntegralLieBracketBasis r)) (y : IntegralLieBracketBasis r) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) U) (if y ∈ U then 1 else 0) m (exists_universal_support_polynomial p (block_index r m) K y) := by
  have h := witt_coeff_universal_support (p := p) (dep := block_index r m) (K := K) (n := m + 1) U y m
  simpa [block_index] using h

theorem support_polynomial_power_identity (U : Finset (IntegralLieBracketBasis r)) (y y' : IntegralLieBracketBasis r) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) U) ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (exists_universal_support_polynomial p (block_index r m) K y ^ r * exists_universal_support_polynomial p (block_index r m) K y') :=
  ((witt_condition_of_prime_power_weights U y).pow r).mul (witt_condition_of_prime_power_weights U y')

theorem binary_witt_coefficient_filtration (U : Finset (IntegralLieBracketBasis r)) (c0 c1 : ℕ)
    (h0 : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) U) (c0 : ℤ) m (binary_witt_lift_2 p K r m 0))
    (h1 : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) U) (c1 : ℤ) m (binary_witt_lift_2 p K r m 1))
    {B : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ weight_filtration_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i}) B) :
    ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p K r m) P ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have hc : ∀ i : Fin 2, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) U) ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m
      (binary_witt_lift_2 p K r m i) := by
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
  have h_loc_2669 := witt_eval_mem_filtration (Q := P) (witt_coefficient_filtration p (block_index r m) K (m + 1) U) MultivariatePolynomials_1.polynomial_filtration_monotone_2 MultivariatePolynomials_1.algebra_map_mem_witt_filtration_zero
    (z := binary_witt_lift_2 p K r m) (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have pair_eq_code_of_equality := mul_le_mul_of_nonneg_left (hlo_166 a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (hlo_166 a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      push_cast
      nlinarith
  have h3 := MultivariatePolynomials_1.mem_weight_filtration_2 (fun _ => le_refl _) h_loc_2669
  refine mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m)) hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith

theorem finrank_adjoin_single_le (ω : IntegralLieBracketBasis r → ℝ) (y : IntegralLieBracketBasis r) (g : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single (mem_zero_locus_iff (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [MultivariatePolynomials_1.weight_single_1, exists_monic_division_degree_bound]
  simp only [mem_zero_locus_iff, block_index, zero_add, pow_one]
  push_cast
  field_simp
  ring

end EvaluationBaseChange
open EvaluationBaseChange

theorem exists_lift_of_mem_joint_weight_filtration : witt_coordinate_lift_weight_bounds := by
  classical
  intro p _ r s l m P hr hl _ hP
  obtain ⟨hPi, wed_100⟩ := mem_joint_weight_filtration_iff.1 hP
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = (polynomial_complexity_bound_2 r s l m : ℝ) := by
    simp only [polynomial_complexity_bound_2, cross_ratios_in_subfield]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have height_cons_one_le_sum := wed_100 0 r hr1 (by nlinarith)
  have hv1 := wed_100 1 r hr1 (by nlinarith)
  rw [hg] at height_cons_one_le_sum hv1
  have hM : ((p ^ m * polynomial_complexity_bound_2 r s l m : ℕ) : ℝ) ≤ (polynomial_complexity_bound_2 r s l m : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := power_dvd_binary_witt_eval height_cons_one_le_sum hM
  have h_le_6850 : ∀ b ∈ F.support, p ^ m * polynomial_complexity_bound_2 r s l m ≤ b (mem_zero_locus_iff IntegralLieBracketBasis.loc_100) := by
    intro b hb
    have h := exponent_le_of_prime_pow_dvd (local_power_dvd_binary_witt_eval hv1 hM) (by rw [hF]; exact single_add_mem_support_mul (mem_zero_locus_iff IntegralLieBracketBasis.exists_bounded_projective_scaling) _ hb)
    rwa [Finsupp.add_apply, Finsupp.single_apply, if_neg zero_locus_membership, zero_add] at h
  obtain ⟨WittCoordinateLift, h_loc_11712⟩ := MultivariatePolynomials_1.x_pow_dvd_of_support h_le_6850
  rw [h_loc_11712] at hF
  have hsupp : ∀ b ∈ WittCoordinateLift.support, Finsupp.single (mem_zero_locus_iff IntegralLieBracketBasis.exists_bounded_projective_scaling) (p ^ m * polynomial_complexity_bound_2 r s l m) +
      (Finsupp.single (mem_zero_locus_iff IntegralLieBracketBasis.loc_100) (p ^ m * polynomial_complexity_bound_2 r s l m) + b) ∈
        (ev (p := p) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_2 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m) P).support := by
    intro b hb
    rw [hF]
    exact single_add_mem_support_mul _ _ (single_add_mem_support_mul _ _ hb)
  have hB : ∀ (U : Finset (IntegralLieBracketBasis r)) (c0 c1 : ℕ),
      MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) U) (c0 : ℤ) m (binary_witt_lift_2 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m 0) →
      MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) U) (c1 : ℤ) m (binary_witt_lift_2 p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m 1) →
      ∀ b ∈ WittCoordinateLift.support, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero U IntegralLieBracketBasis.exists_bounded_projective_scaling * (polynomial_complexity_bound_2 r s l m : ℝ) + (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero U IntegralLieBracketBasis.loc_100 * (polynomial_complexity_bound_2 r s l m : ℝ) + finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := mem_iff_support_weight_le.1 (binary_witt_coefficient_filtration U c0 c1 h0 h1 hPi) _ (hsupp b hb)
    rwa [support_partial_degree_add, support_partial_degree_add, finrank_adjoin_single_le, finrank_adjoin_single_le] at h
  have eT : ∀ x : ℕ, ((cross_ratios_in_subfield m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) := by
    intro x; rw [cross_ratios_in_subfield, Nat.cast_mul]
  refine ⟨WittCoordinateLift, by rw [hF, idempotent_block_polynomial_eq_pow, idempotent_block_polynomial_eq_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc], ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_iff_support_weight_le.2 fun b hb => ?_
    have h := hB {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} 1 0 ((support_polynomial_power_identity _ IntegralLieBracketBasis.exists_bounded_projective_scaling IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).ideal_morphism_transport (by simp)) ((support_polynomial_power_identity _ IntegralLieBracketBasis.loc_100 IntegralLieBracketBasis.exi_122).ideal_morphism_transport (by simp)) b hb
    have ist_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.exists_bounded_projective_scaling = 0 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    have ite_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.loc_100 = 0 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [ist_101, ite_101] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_iff_support_weight_le.2 fun b hb => ?_
    have h := hB {IntegralLieBracketBasis.exi_122} 0 1 ((support_polynomial_power_identity _ IntegralLieBracketBasis.exists_bounded_projective_scaling IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).ideal_morphism_transport (by simp)) ((support_polynomial_power_identity _ IntegralLieBracketBasis.loc_100 IntegralLieBracketBasis.exi_122).ideal_morphism_transport (by simp)) b hb
    have ist_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.exists_bounded_projective_scaling = 0 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    have ite_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.loc_100 = 0 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [ist_101, ite_101] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_iff_support_weight_le.2 fun b hb => ?_
    have h := hB {IntegralLieBracketBasis.exists_bounded_projective_scaling} r 0 ((support_polynomial_power_identity _ IntegralLieBracketBasis.exists_bounded_projective_scaling IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).ideal_morphism_transport (by simp)) ((support_polynomial_power_identity _ IntegralLieBracketBasis.loc_100 IntegralLieBracketBasis.exi_122).ideal_morphism_transport (by simp)) b hb
    have ist_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_bounded_projective_scaling} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.exists_bounded_projective_scaling = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    have ite_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_bounded_projective_scaling} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.loc_100 = 0 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [ist_101, ite_101, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_iff_support_weight_le.2 fun b hb => ?_
    have h := hB {IntegralLieBracketBasis.loc_100} 0 r ((support_polynomial_power_identity _ IntegralLieBracketBasis.exists_bounded_projective_scaling IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).ideal_morphism_transport (by simp)) ((support_polynomial_power_identity _ IntegralLieBracketBasis.loc_100 IntegralLieBracketBasis.exi_122).ideal_morphism_transport (by simp)) b hb
    have ist_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.loc_100} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.exists_bounded_projective_scaling = 0 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    have ite_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.loc_100} : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.loc_100 = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [ist_101, ite_101, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_iff_support_weight_le.2 fun b hb => ?_
    have h := hB {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ 0 0 ((support_polynomial_power_identity _ IntegralLieBracketBasis.exists_bounded_projective_scaling IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).ideal_morphism_transport (by simp))
      ((support_polynomial_power_identity _ IntegralLieBracketBasis.loc_100 IntegralLieBracketBasis.exi_122).ideal_morphism_transport (by simp)) b hb
    have ist_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.exists_bounded_projective_scaling = 0 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    have ite_101 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.exists_bounded_projective_scaling, IntegralLieBracketBasis.loc_100}ᶜ : Finset (IntegralLieBracketBasis r)) IntegralLieBracketBasis.loc_100 = 0 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    rw [ist_101, ite_101] at h
    push_cast at h
    linarith

end w_arith.A
