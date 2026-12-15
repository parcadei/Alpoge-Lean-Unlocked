import P.ExistsChartForParameterFiber_M53904
import P.ExistsUniformTraceBound_M44118
import P.WeightSingle_M81211

open MvPolynomial
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_1

namespace w_arith.witt_lift_polynomial_condition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem degree_eq_sum_coordinate_degrees (a : Mat_100 (exponent_vector 2 (m + 1))) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0}) a + finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {1}) a := by
  simp [adjoint_weight_one_eq_sum, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Fin.sum_univ_two]

private theorem configuration_matrix_zero (P : Pol_101 K (exponent_vector 2 (m + 1))) :
    configuration_matrix_condition p K m (matrix_triple (WittVector p K) 0) P = P := by
  rw [configuration_matrix_condition, show matrix_triple (WittVector p K) 0 = 1 from rfl, MultivariatePolynomial_2.one_matrix_action, eval_elimination_coordinate]

private def binary_index_map_1 : Fin 2 → Fin 2 := ![1, 0]

private theorem index_embedding_injective : Function.Injective binary_index_map_1 := by decide

private theorem configuration_matrix_one_eq_rename (P : Pol_101 K (exponent_vector 2 (m + 1))) :
    configuration_matrix_condition p K m (matrix_triple (WittVector p K) 1) P =
      rename (MultivariatePolynomials_1.map_val_1 (dep := exponent_vector 2 (m + 1)) binary_index_map_1 fun _ => rfl) P := by
  have huni : exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K = ![exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0, exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 1] := by
    funext l; fin_cases l <;> rfl
  have hact : MultivariatePolynomial_2.arithmeticAction_1 (matrix_triple (WittVector p K) 1) (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K) =
      fun k => exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K (binary_index_map_1 k) := by
    rw [huni, matrix_triple_action_pair]
    funext k; fin_cases k <;> rfl
  rw [configuration_matrix_condition, hact, MultivariatePolynomials_1.eval_universal_eq_rename]

private theorem le_coordinate_degree_of_mem_support {P : Pol_101 K (exponent_vector 2 (m + 1))} {γ : ℝ}
    (h : configuration_matrix_condition p K m (matrix_triple (WittVector p K) 1) P ∈ weighted_polynomial_submodule_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0}) γ) {a : Mat_100 (exponent_vector 2 (m + 1))}
    (ha : a ∈ P.support) : γ ≤ finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {1}) a := by
  classical
  have hinj : Function.Injective (MultivariatePolynomials_1.map_val_1 (dep := exponent_vector 2 (m + 1)) binary_index_map_1 fun _ => rfl) := by
    intro v w hvw
    have h1 := congrArg (fun x : RelationTerm (exponent_vector 2 (m + 1)) => x.1) hvw
    simp only [MultivariatePolynomials_1.map_val_1, Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (index_embedding_injective h1.1) h1.2)
  rw [configuration_matrix_one_eq_rename] at h
  have hmem := mem_filtration_iff_support.1 h _
    (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
  rw [MultivariatePolynomials_1.weight_rename_of_proportional] at hmem
  have hω : (fun k => coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {(0 : Fin 2)} (binary_index_map_1 k)) = coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {1} := by
    funext k; fin_cases k <;> simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, binary_index_map_1]
  rwa [hω] at hmem

private theorem eval_witt_action (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ) (Q : Pol_101 K (exponent_vector 2 (m + 1))) :
    ev K _ (binary_witt_polynomials p K m e) (configuration_matrix_condition p K m B' Q) = ev K _ (MultivariatePolynomial_2.arithmeticAction_1 B' (binary_witt_polynomials p K m e)) Q := by
  rw [configuration_matrix_condition, map_coordinate_eval (ev K _ (binary_witt_polynomials p K m e))]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  rw [WittCoordinateLift.map, MultivariatePolynomial_2.witt_map_action]
  exact MultivariatePolynomial_2.truncate_action_congr B' (fun i => truncate_eval_universal_witt (binary_witt_polynomials p K m e) i) l

private theorem witt_matrix_action_identity (v : Fin 3) (e : ℕ) :
    joint_or_coordinate_function p K m v e = MultivariatePolynomial_2.arithmeticAction_1 (matrix_triple (WittVector p K) v) (binary_witt_polynomials p K m e) := by
  have local_valuation_transfer_of_variable_family : ∀ {ι : Type} (z : WittCoordinateLift p ι (Pol_101 K (exponent_vector 3 (m + 1)))), WittCoordinateLift.map (RingHom.id _) z = z :=
    fun z => funext fun l => WittVector.ext fun j => by simp [WittCoordinateLift.map]
  have h := matrix_triple_action_witt_lift (p := p) (K := K) (m := m) (RingHom.id _) v e
  rw [local_valuation_transfer_of_variable_family, local_valuation_transfer_of_variable_family] at h
  exact h

private theorem exponent_le_of_variable_pow_dvd {σ : Type} [DecidableEq σ] {R : MvPolynomial σ K} {u : σ} {g k : ℕ}
    (h : X u ^ g ∣ X u ^ k * R) {b : σ →₀ ℕ} (hb : b ∈ R.support) : g ≤ k + b u := by
  obtain ⟨S, hS⟩ := h
  have hc : (X u ^ k * R).coeff (Finsupp.single u k + b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left, one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)

theorem multivariate_polynomial_condition_of_elimination : mv_polynomial_of_elimination_and_specialization := by
  intro hex hloc has_deriv_at_radial_eval p _ K _ _ m D i N T hT hm hi h_loc_2028
  obtain ⟨P, hP0, hPN, h_mem_1051⟩ := hex p K m 3 D i N T (matrix_triple (WittVector p K)) (by norm_num) hT hm hi h_loc_2028
  refine ⟨P, hP0, hPN, fun j => mem_iff_support_weight_le.2 fun a ha => ?_, fun v e hpe => ?_⟩
  ·
    have hsum := degree_eq_sum_coordinate_degrees (p := p) a
    rw [mem_weighted_polynomial_subspace_iff.1 hPN a ha] at hsum
    fin_cases j
    · have h1 := le_coordinate_degree_of_mem_support (h_mem_1051 1).1 ha
      show finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0}) a ≤ _
      linarith
    · have h0 := mem_filtration_iff_support.1 (h_mem_1051 0).1 a (by rwa [configuration_matrix_zero])
      show finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {1}) a ≤ _
      linarith
  ·
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.2 fun h => hpe (h ▸ dvd_zero p)
    have h_loc_84 := (h_mem_1051 v).2 e he
    have h_loc_21458 := hloc p K m e _ _ hpe h_loc_84
    rw [eval_witt_action] at h_loc_21458
    refine mem_iff_derivative_eval_bounds.2 fun I b hb => ?_
    have hd := has_deriv_at_radial_eval p K m (valuation_comparison_of_linear_forms (WittVector p K) v) (matrix_triple (WittVector p K) v) e _ P I
      (matrix_triple_mul_inverse _ v) h_loc_21458
    rw [witt_matrix_action_identity] at hb
    have hle := exponent_le_of_variable_pow_dvd hd hb
    have hle' := (Nat.cast_le (α := ℝ)).2 hle
    have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 I = ((exists_ring_maps_with_nilpotent_images p I 0 : ℝ) + exists_ring_maps_with_nilpotent_images p I 1) / (p : ℝ) ^ m := by
      rw [adjoint_weight_one_eq_sum, Fin.sum_univ_two]
      field_simp
      simp only [exponent_vector, Pi.one_apply, pow_succ]
      ring
    have hlo_166 : (0 : ℝ) ≤ (exists_ring_maps_with_nilpotent_images p I 0 : ℝ) + exists_ring_maps_with_nilpotent_images p I 1 := by positivity
    show (_ : ℝ) ≤ _
    rw [le_div_iff₀ hq, sub_mul, exists_weighted_homogeneous_monic_relation, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast [Nat.cast_sub he] at hle'
    nlinarith

end w_arith.witt_lift_polynomial_condition
