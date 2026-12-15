import P.WeightedRankCongr_M93339
import P.WeightSingle_M81211

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ExplicitBounds_1.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

theorem translated_polynomial_eq_rename (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (i : Fin d) :
    indexed_bivariate_lift K d r h i =
      rename (fun y => (y, i))
        (aeval (![X w_arith.translated_modular_norm.IntegralLieBracketBasis.a, X w_arith.translated_modular_norm.IntegralLieBracketBasis.c - X w_arith.translated_modular_norm.IntegralLieBracketBasis.a]  :
          Fin 2 → MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) K)
          h) := by
  rw [indexed_bivariate_lift, comp_aeval_apply]
  exact congrArg (fun f => aeval f h) (funext fun j => by fin_cases j <;> simp)

section h_arg_851

variable {p : ℕ} {K : Type} [Field K] {r m : ℕ}

private def presentation_polynomial_1 (K : Type) [Field K] (r : ℕ) : Fin 2 → MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) K :=
  ![X w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * X w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, X w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 ^ r * X
      w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122]

private theorem transform_variable (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) :
    disjoint_average_norm_dist_bounds p (presentation_bound r m) K (X y) = (exists_universal_support_polynomial p (presentation_bound r m) K y).coeff 0 ^ p ^ m := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, Nat.add_sub_cancel]

private theorem eval_witt_variable_2 {ι S : Type} [CommRing S] [Algebra K S] (ζ : WittCoordinateLift p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (exists_universal_support_polynomial p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [exists_universal_support_polynomial, WittVector.coeff_mk]
  rw [disjoint_average_norm_dist_bounds, aeval_X, this, map_pow, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (ev_variable (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem presentation_substitution_identity [Fact p.Prime] (h : MvPolynomial (Fin 2) K) :
    ev K (exponent_vector 2 (m + 1)) (binary_witt_lift_3 p K r m) (disjoint_average_norm_dist_bounds p (exponent_vector 2 (m + 1)) K h) =
      disjoint_average_norm_dist_bounds p (presentation_bound r m) K (aeval (presentation_polynomial_1 K r) h) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, eval_witt_variable_2]
  fin_cases i <;>
    simp only [binary_witt_lift_3, presentation_polynomial_1, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_pow, transform_variable,
      ← WittVector.constantCoeff_apply] <;>
    ring

private theorem presentation_coeff_mem_filtration [Fact p.Prime] (j : Fin 2) :
    disjoint_average_norm_dist_bounds p (presentation_bound r m) K ((![X w_arith.translated_modular_norm.IntegralLieBracketBasis.a, X w_arith.translated_modular_norm.IntegralLieBracketBasis.c - X w_arith.translated_modular_norm.IntegralLieBracketBasis.a] :
            Fin 2 → MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) K) j) ∈
      weight_filtration_1 p (presentation_bound r m) K 1 1 := by
  have hj : ((![X w_arith.translated_modular_norm.IntegralLieBracketBasis.a, X w_arith.translated_modular_norm.IntegralLieBracketBasis.c - X w_arith.translated_modular_norm.IntegralLieBracketBasis.a] : Fin 2 →
      MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) K) j).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K _
    · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
  simpa using average_mem_weight_filtration (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem presentation_coordinate_mem_filtration [Fact p.Prime] (j : Fin 2) :
    disjoint_average_norm_dist_bounds p (presentation_bound r m) K (presentation_polynomial_1 K r j) ∈ weight_filtration_1 p (presentation_bound r m) K 1 ((r : ℝ) + 1) := by
  have hj : (presentation_polynomial_1 K r j).IsHomogeneous (1 * r + 1) := by
    fin_cases j <;> exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  simpa using average_mem_weight_filtration (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem presentation_variable_difference [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (h : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) {δ : ℕ} (hh : h.totalDegree ≤ δ) :
    disjoint_average_norm_dist_bounds p (presentation_bound r m) _
              (aeval (![X w_arith.translated_modular_norm.IntegralLieBracketBasis.a, X w_arith.translated_modular_norm.IntegralLieBracketBasis.c - X w_arith.translated_modular_norm.IntegralLieBracketBasis.a] : Fin 2 →
                  MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) (padic_matrix_set_transform p)) h) -
            disjoint_average_norm_dist_bounds p (presentation_bound r m) _ (aeval (presentation_polynomial_1 (padic_matrix_set_transform p) r) h) ∈
      bounded_presentation_submodule p (padic_matrix_set_transform p) r m k * weight_filtration_1 p (presentation_bound r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have e₀ : (![X w_arith.translated_modular_norm.IntegralLieBracketBasis.a, X w_arith.translated_modular_norm.IntegralLieBracketBasis.c - X w_arith.translated_modular_norm.IntegralLieBracketBasis.a] 0 : MvPolynomial
      (w_arith.translated_modular_norm.IntegralLieBracketBasis r) (padic_matrix_set_transform p)) - presentation_polynomial_1 (padic_matrix_set_transform p) r 0 =
      map (Int.castRingHom _) (w_arith.translated_modular_norm.rel r 2) := by
    simp [w_arith.translated_modular_norm.rel, presentation_polynomial_1]
  have e₁ : (![X w_arith.translated_modular_norm.IntegralLieBracketBasis.a, X w_arith.translated_modular_norm.IntegralLieBracketBasis.c - X w_arith.translated_modular_norm.IntegralLieBracketBasis.a] 1 : MvPolynomial
      (w_arith.translated_modular_norm.IntegralLieBracketBasis r) (padic_matrix_set_transform p)) - presentation_polynomial_1 (padic_matrix_set_transform p) r 1 =
      map (Int.castRingHom _) (w_arith.translated_modular_norm.rel r 4) + map (Int.castRingHom _) (w_arith.translated_modular_norm.rel r 3) :=
          by
    simp [w_arith.translated_modular_norm.rel, presentation_polynomial_1]
    ring
  rw [comp_aeval_apply, comp_aeval_apply]
  refine weight_filtration_congr _ (by positivity) _ _
    (fun j => mem_binary_padic_weight_filtration_of_le (presentation_coeff_mem_filtration j) (le_add_of_nonneg_left r.cast_nonneg))
    presentation_coordinate_mem_filtration (Fin.forall_fin_two.2 ⟨?_, ?_⟩) h δ hh <;>
    refine mem_mul_weight_filtration_zero _ ?_ <;> rw [← map_sub]
  · rw [e₀]
    exact translated_relation_mem_submodule p r m k 2 hk
  · rw [e₁, map_add]
    exact add_mem (translated_relation_mem_submodule p r m k 4 hk)
      (translated_relation_mem_submodule p r m k 3 hk)

private theorem filtered_presentation_product [Fact p.Prime] {Q : Pol_101 K (presentation_bound r m)}
    (τ : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ) (hτ : ∀ x, 0 ≤ τ x) {A B : ℝ}
    (h₁ : Q ∈ weight_filtration_1 p (presentation_bound r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients}) A)
    (h₂ : Q ∈ weight_filtration_1 p (presentation_bound r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}) A)
    (h₃ : Q ∈ weight_filtration_1 p (presentation_bound r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling}) B)
    (h₄ : Q ∈ weight_filtration_1 p (presentation_bound r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}) B)
    (h₅ : Q ∈ weight_filtration_1 p (presentation_bound r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122,
        w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling, w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}ᶜ)) 0) :
    Q ∈ weight_filtration_1 p (presentation_bound r m) K τ (τ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * A + τ w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 * A + τ
        w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling * B + τ w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 * B) := by
  set S := ∑ y, τ y
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => hτ y
  set w : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ :=
      fun x => τ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients} x + τ w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} x +
    τ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling} x + τ w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}
        x + S * coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122, w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling, w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}ᶜ x
    with hw
  have hle : ∀ x, τ x ≤ w x := by
    intro x
    by_cases h : x ∈ ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122, w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling,
        w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [hw, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      have hx : τ x ≤ S := Finset.single_le_sum (fun y _ => hτ y) (Finset.mem_univ x)
      simpa [hw, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h₁, h₂, h₃, h₄] using hx
  refine mem_iff_support_weight_le.2 fun a ha => (adjoint_bound_mono hle a).trans ?_
  have e : finrank_adjoin_le_card_of_galois_labels p w a = τ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients}) a + τ
      w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}) a +
      τ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling}) a + τ w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
          {w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}) a +
      S * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122, w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling,
          w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100}ᶜ)) a := by
    simp only [hw, weighted_degree_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h₁ a ha) (hτ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients),
    mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h₂ a ha) (hτ w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122),
    mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h₃ a ha) (hτ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling),
    mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h₄ a ha) (hτ w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100),
    mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h₅ a ha) hS]

private theorem binary_witt_lift_bound [Fact p.Prime] (j : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) (padic_matrix_set_transform p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (binary_witt_lift_3 p (padic_matrix_set_transform p) r m j) := by
  have hu (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) (padic_matrix_set_transform p) (m + 1) Finset.univ) 1 m
      (exists_universal_support_polynomial p (presentation_bound r m) (padic_matrix_set_transform p) y) :=
    (witt_coeff_universal_support Finset.univ y m).ideal_morphism_transport (by simp)
  fin_cases j
  · exact (((hu w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling).pow r).mul (hu w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients)).ideal_morphism_transport (by push_cast; ring)
  · exact (((hu w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100).pow r).mul (hu w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122)).ideal_morphism_transport (by push_cast; ring)

private theorem auxiliary_presentation_bound [Fact p.Prime] {s l k : ℕ} (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : auxiliary_degree_bound_1 r s l m ≤ k) (τ : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : Pol_101 (padic_matrix_set_transform p) (exponent_vector 2 (m + 1))}
    (hx : x ∈ perturbed_joint_filtration p (padic_matrix_set_transform p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_3 p _ r m) x ∈
      Submodule.span (padic_matrix_set_transform p) (bounded_presentation_atlas p r s l m k τ) *
        weight_filtration_1 p (presentation_bound r m) _ 1 (2 * elimination_degree_bound_by_parameters r s l m + ((r : ℝ) + 1) * δ) := by
  suffices perturbed_joint_filtration p (padic_matrix_set_transform p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (padic_matrix_set_transform p) (bounded_presentation_atlas p r s l m k τ) *
        weight_filtration_1 p (presentation_bound r m) _ 1 (2 * elimination_degree_bound_by_parameters r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_3 p _ r m)).toLinearMap from this hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨P, hP, A, hA, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
  obtain ⟨WittCoordinateLift, hE, h₁, h₂, h₃, h₄, h₅⟩ := exists_bounded_witt_lift_1 p r s l m P hr hl hp hP
  have exists_weighted_homogeneous_monic_relation : (r + 1) * (2 * w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s)) ≤ auxiliary_degree_bound_1 r s l m :=
    Nat.mul_le_mul_right _ (by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) r; omega)
  have h_loc_11712 : WittCoordinateLift ∈ bounded_presentation_atlas p r s l m k τ :=
    ⟨auxiliary_polynomial_of_degree_bound p r s l m k P WittCoordinateLift hr hl hp hk hP hE,
      mem_binary_padic_weight_filtration_of_le (presentation_circuit_bound p r s l m WittCoordinateLift hr hl h₁ h₂ h₃ h₄ h₅).1
        (by exact_mod_cast exists_weighted_homogeneous_monic_relation),
      filtered_presentation_product τ hτ h₁ h₂ h₃ h₄ h₅⟩
  have hX (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) : idempotent_presentation_polynomial p (padic_matrix_set_transform p) r m y ∈ weight_filtration_1 p (presentation_bound r m) (padic_matrix_set_transform p) 1 1 :=
      by
    unfold idempotent_presentation_polynomial
    simpa using average_mem_weight_filtration (p := p) (fun _ => Nat.le_add_left 1 m)
      (isHomogeneous_X (padic_matrix_set_transform p) y)
  have h_loc_10077 := MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) (binary_witt_lift_bound (r := r)) hA
  rw [hE, mul_assoc, mul_left_comm]
  refine Submodule.mul_mem_mul (Submodule.subset_span h_loc_11712)
    (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (mul_mem_weight_filtration_add_2 (hX _) (hX _)) _) h_loc_10077) (le_of_eq ?_))
  push_cast
  ring

end h_arg_851

theorem translated_norm_degree_bound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    disjoint_average_norm_dist_bounds p (presentation_bound r m) K (aeval (![X w_arith.translated_modular_norm.IntegralLieBracketBasis.a, X w_arith.translated_modular_norm.IntegralLieBracketBasis.c - X
            w_arith.translated_modular_norm.IntegralLieBracketBasis.a] : Fin 2 → MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) K)
            h) ∈
      weight_filtration_1 p (presentation_bound r m) K 1 δ := by
  rw [comp_aeval_apply]
  simpa using aeval_mem_weight_filtration_1 zero_le_one _ presentation_coeff_mem_filtration h δ hh

theorem binary_form_weighted_slice_estimate (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : auxiliary_degree_bound_1 r s l m ≤ k) (τ : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (h : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (δ : ℕ) (hh : h.totalDegree ≤ δ)
    (h_loc_16015 : disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) h ∈ perturbed_joint_filtration p (padic_matrix_set_transform p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    disjoint_average_norm_dist_bounds p (presentation_bound r m) _
            (aeval (![X w_arith.translated_modular_norm.IntegralLieBracketBasis.a, X w_arith.translated_modular_norm.IntegralLieBracketBasis.c - X w_arith.translated_modular_norm.IntegralLieBracketBasis.a] : Fin 2 →
                MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) (padic_matrix_set_transform p)) h) ∈
      Submodule.span _ (bounded_presentation_atlas p r s l m k τ) *
          weight_filtration_1 p (presentation_bound r m) _ 1 (2 * elimination_degree_bound_by_parameters r s l m + ((r : ℝ) + 1) * δ) ⊔
        bounded_presentation_submodule p _ r m k * weight_filtration_1 p (presentation_bound r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have hk₁ : 1 ≤ k := le_trans (Nat.mul_pos (by positivity) (Nat.mul_pos
    (by unfold w_arith.translated_modular_norm.cross_ratios_in_subfield; positivity) (by omega))) hk
  have hE := auxiliary_presentation_bound hr hl hp hk τ hτ δ h_loc_16015
  rw [presentation_substitution_identity] at hE
  have hsum := add_mem (Submodule.mem_sup_right (presentation_variable_difference hk₁ h hh))
    (Submodule.mem_sup_left hE)
  rwa [sub_add_cancel] at hsum

end ExplicitBounds_1.PolynomialDegree_4
