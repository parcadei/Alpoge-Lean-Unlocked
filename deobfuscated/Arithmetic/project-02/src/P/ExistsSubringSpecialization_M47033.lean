import P.BlockPolynomialEvaluation_M21775
import P.MemWeightFiltrationMono_M64811

noncomputable section
namespace w_arith.Flat.One
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (eval_polynomial_on_witt_lifts)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition.weighted_filtration_membership (weight_filtration_index_type_1 weighted_polynomial_index polynomial_index_weight_3 indexed_witt_vector mv_polynomial_witt_vector witt_coordinate_pair_1 monomial_exponent_array right_exponent_eq_prime_power
  cast_weight_eq_pow_mul weight_monomial_exponent mem_weight_filtration_mono_2 prod_mem_weight_filtration_sum witt_coefficient_weight_bound)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace finite_place_sum_bounds

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {m k : ℕ} {y w : WittVector p (Pol_101 K (constant_multi_index ι m))}

private def exi_118 (y w : WittVector p (Pol_101 K (constant_multi_index ι m))) : MvPolynomial (weight_filtration_index_type_1 m) K →ₐ[K] Pol_101 K (constant_multi_index ι m) :=
  aeval (Sum.elim (fun v => y.coeff v.1.2) fun j => w.coeff j)

private theorem specialize_monomial_eq (I : Mat_100 (exponent_vector 2 (m + 1))) :
    ev K (exponent_vector 2 (m + 1)) (![0, y * w] : WittCoordinateLift p (Fin 2) (Pol_101 K (constant_multi_index ι m))) (monomial I 1) =
      exi_118 y w (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m 1 0) (monomial I 1)) := by
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) _
  fin_cases l
  · simp [WittCoordinateLift.map, witt_coordinate_pair_1]
  · show WittVector.truncate (m + 1) (y * w) =
      WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C 1 * indexed_witt_vector p K m 0 * mv_polynomial_witt_vector p K m))
    rw [map_one, one_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) ?_ ?_ <;> refine (MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun j hj => ?_).symm
    · simp only [indexed_witt_vector, exi_118, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [mv_polynomial_witt_vector, exi_118, hj]

private theorem eval_monomial_eq_coeff_prod (d : weight_filtration_index_type_1 m →₀ ℕ) :
    exi_118 y w (monomial d 1) = ev K (fun _ : Fin 5 => m + 1) (fun _ => y) (monomial (monomial_exponent_array d) 1) *
      ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [exi_118, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [monomial_exponent_array]

private theorem coeff_prod_mem_weight_filtration {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (constant_multi_index ι m) K 1 (Γ * p ^ j / p ^ m))
    (d : weight_filtration_index_type_1 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weight_filtration_1 p (constant_multi_index ι m) K 1 (Γ * ((Finsupp.weight (polynomial_index_weight_3 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine mem_weight_filtration_mono_2 (le_of_eq ?_)
    (prod_mem_weight_filtration_sum Finset.univ _ _ fun j _ => pow_mem_weight_filtration_4 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [polynomial_index_weight_3, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem eval_monomial_mem_weight_filtration (ρ : WittCoordinateLift p κ (Pol_101 K (constant_multi_index ι m))) (i₀ : κ) {a : Mat_100 fun _ : Fin 5 => m + 1}
    (h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 a) (hk : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (fun _ => ρ i₀) (monomial a 1) ∈ associated_submodule_2 p K (m + 1) k ρ := by
  let f : RelationTerm (fun _ : Fin 5 => m + 1) → RelationTerm fun _ : κ => m + 1 := fun v => ⟨(i₀, v.1.2), v.2⟩
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 (a.mapDomain f) = finrank_adjoin_le_card_of_galois_labels p 1 a := by
    rw [finrank_adjoin_le_card_of_galois_labels, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.weight_apply]
    exact Finsupp.sum_mapDomain_index (h := fun v c => c • ((1 : κ → ℝ) v.1.1 * exists_monic_division_degree_bound p v)) (fun _ => zero_smul _ _)
      fun _ _ _ => add_smul _ _ _
  refine ⟨monomial (a.mapDomain f) 1, Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h1.trans exists_weighted_homogeneous_monic_relation.ge
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact exists_weighted_homogeneous_monic_relation.le.trans hk
  · rw [AlgHom.toLinearMap_apply, ← rename_monomial, ev, ev, aeval_rename]
    rfl

private theorem weight_bound_of_coeff_filtration (ρ : WittCoordinateLift p κ (Pol_101 K (constant_multi_index ι m))) (i₀ : κ) {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (constant_multi_index ι m) K 1 (Γ * p ^ j / p ^ m)) (I : Mat_100 (exponent_vector 2 (m + 1)))
    (h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I) (hID : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ D') (hD' : D' ≤ k) {Q : Pol_101 K (constant_multi_index ι m)}
    (hQ : Q ∈ weight_filtration_1 p (constant_multi_index ι m) K 1 (Λ * (D' - finrank_adjoin_le_card_of_galois_labels p 1 I))) :
    Q * ev K (exponent_vector 2 (m + 1)) (![0, ρ i₀ * w] : WittCoordinateLift p (Fin 2) (Pol_101 K (constant_multi_index ι m))) (monomial I 1) ∈
      associated_submodule_2 p K (m + 1) k ρ * weight_filtration_1 p (constant_multi_index ι m) K 1 ((Λ + Γ) * D') := by
  have hrel := right_exponent_eq_prime_power (K := K) (w := weighted_polynomial_index p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero)
    (1 : WittVector p K) 0
  have h_loc_11972 := right_exponent_eq_prime_power (K := K) (w := polynomial_index_weight_3 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j)
    (1 : WittVector p K) 0
  rw [specialize_monomial_eq, (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m 1 0) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m 1 0) (monomial I 1)).coeff d) =
      (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m 1 0) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 (monomial_exponent_array d) = finrank_adjoin_le_card_of_galois_labels p 1 I := by rw [weight_monomial_exponent, cast_weight_eq_pow_mul hrel I hd]
  have h_loc_16860 := coeff_prod_mem_weight_filtration hw d
  rw [cast_weight_eq_pow_mul h_loc_11972 I hd] at h_loc_16860
  rw [hm, map_smul, eval_monomial_eq_coeff_prod, mul_smul_comm, mul_comm Q, mul_assoc]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
    (eval_monomial_mem_weight_filtration ρ i₀ (exists_weighted_homogeneous_monic_relation ▸ h1) (exists_weighted_homogeneous_monic_relation ▸ hID.trans hD')) (mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 h_loc_16860 hQ)))
  nlinarith [degree_nonneg_of_effective (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end

theorem witt_moment_substitution {p : ℕ} [Fact p.Prime] {ι κ : Type} {m k : ℕ} (ρ : κ → MvPolynomial ι ℤ) (i₀ : κ)
    (P : Pol_101 (padic_matrix_set_transform p) (exponent_vector 2 (m + 1))) (x : WittCoordinateLift p (Fin 2) (NormalizedMomentBounds p (m + 1) ι)) (w : WittVector p (NormalizedMomentBounds p (m + 1) ι))
    (D' Λ Γ : ℝ) (hP : P ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D') (hD' : D' ≤ k) (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_filtration_1 p (constant_multi_index ι m) (padic_matrix_set_transform p) 1 (Λ * p ^ j / p ^ m))
    (hw : ∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (constant_multi_index ι m) (padic_matrix_set_transform p) 1 (Γ * p ^ j / p ^ m)) :
    ev (padic_matrix_set_transform p) _ (x + ![0, Flat.symbol p (m + 1) (ρ i₀) * w]) P -
        eval_polynomial_on_witt_lifts p (padic_matrix_set_transform p) m P x ![0, Flat.symbol p (m + 1) (ρ i₀) * w] ∈
      associated_submodule_2 p (padic_matrix_set_transform p) (m + 1) k (fun i => Flat.symbol p (m + 1) (ρ i)) * weight_filtration_1 p (constant_multi_index ι m) (padic_matrix_set_transform p) 1 ((Λ + Γ) * D') := by
  rw [exists_eval_sub_eq_sum x _ P (subset_refl _), eval_polynomial_on_witt_lifts,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ D'
  · exact weight_bound_of_coeff_filtration (fun i => Flat.symbol p (m + 1) (ρ i)) i₀ hΛ hΓ hw I h1 hID hD'
      (witt_coefficient_weight_bound (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (derivative_mem_weight_filtration_2 I hP))
  · have house_zero_2 : D p (padic_matrix_set_transform p) I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ D' - finrank_adjoin_le_card_of_galois_labels p 1 I := derivative_mem_weight_filtration_2 I hP ha
      rw [not_le] at hID
      linarith [degree_nonneg_of_effective (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [house_zero_2, map_zero, zero_mul]
    exact zero_mem _

end finite_place_sum_bounds
end w_arith.Flat.One
