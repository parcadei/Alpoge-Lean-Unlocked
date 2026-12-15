import P.MvPolynomialCoordinateCondition_M29530
import P.MemWeightFiltrationMono_M64811

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (eval_polynomial_on_witt_lifts)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition.weighted_filtration_membership (weight_filtration_index_type_1 weighted_polynomial_index polynomial_index_weight_3 indexed_witt_vector mv_polynomial_witt_vector witt_coordinate_pair_1 monomial_exponent_array right_exponent_eq_prime_power
  cast_weight_eq_pow_mul weight_monomial_exponent mem_weight_filtration_mono_2 prod_mem_weight_filtration_sum witt_coefficient_weight_bound)

namespace weighted_filtration_membership

section exi_118
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)}
  {w : WittVector p (Pol_101 K (block_index r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def exi_118 (r : ℕ) (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) (w : WittVector p (Pol_101 K (block_index r m))) :
    MvPolynomial (weight_filtration_index_type_1 m) K →ₐ[K] Pol_101 K (block_index r m) :=
  aeval (Sum.elim (fun v => (witt_lift_of_constraints p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem truncate_witt_pair (l : Fin 2) :
    WittVector.truncate (m + 1)
        (WittCoordinateLift.map (exi_118 p K m r ρ w : MvPolynomial (weight_filtration_index_type_1 m) K →+* Pol_101 K (block_index r m)) (witt_coordinate_pair_1 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m))) l) := by
  fin_cases l
  · simp [WittCoordinateLift.map, witt_coordinate_pair_1]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * indexed_witt_vector p K m j₀ * mv_polynomial_witt_vector p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
    · simp [exi_118]
    · simp only [indexed_witt_vector, exi_118, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [mv_polynomial_witt_vector, exi_118, hj]

theorem specialize_monomial_eq (I : Mat_100 (exponent_vector 2 (m + 1))) :
    ev K (exponent_vector 2 (m + 1)) (![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)))
        (monomial I 1) =
      exi_118 p K m r ρ w (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)) := by
  rw [map_coordinate_eval, ev_eq_of_truncate_eq (fun l => (truncate_witt_pair l).symm)]

theorem eval_monomial_eq_coeff_prod (d : weight_filtration_index_type_1 m →₀ ℕ) :
    exi_118 p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (witt_lift_of_constraints p K r m ρ) (monomial (monomial_exponent_array d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [exi_118, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [monomial_exponent_array]

theorem coeff_prod_mem_weight_filtration {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Γ * p ^ j / p ^ m))
    (d : weight_filtration_index_type_1 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weight_filtration_1 p (block_index r m) K 1 (Γ * ((Finsupp.weight (polynomial_index_weight_3 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine mem_weight_filtration_mono_2 (le_of_eq ?_)
    (prod_mem_weight_filtration_sum Finset.univ _ _ fun j _ => pow_mem_weight_filtration_4 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [polynomial_index_weight_3, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end exi_118

section holomorphic_family_compact_estimate
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)} {w : WittVector p (Pol_101 K (block_index r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem monomial_mem_witt_relation_span {d : weight_filtration_index_type_1 m →₀ ℕ} (h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 (monomial_exponent_array d)) (hk : finrank_adjoin_le_card_of_galois_labels p 1 (monomial_exponent_array d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (witt_lift_of_constraints p K r m ρ) (monomial (monomial_exponent_array d) 1) ∈ witt_relation_span p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem weight_bound_of_coeff_filtration {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Γ * p ^ j / p ^ m)) (I : Mat_100 (exponent_vector 2 (m + 1)))
    (h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I) (hID : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ D') (hD' : D' ≤ k) {Q : Pol_101 K (block_index r m)}
    (hQ : Q ∈ weight_filtration_1 p (block_index r m) K 1 (Λ * (D' - finrank_adjoin_le_card_of_galois_labels p 1 I))) :
    Q * ev K (exponent_vector 2 (m + 1))
        (![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m))) (monomial I 1) ∈
      witt_relation_span p K r m k ρ * weight_filtration_1 p (block_index r m) K 1 ((Λ + Γ) * D') := by
  have hrel := right_exponent_eq_prime_power (K := K) (w := weighted_polynomial_index p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have h_loc_11972 := right_exponent_eq_prime_power (K := K) (w := polynomial_index_weight_3 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [specialize_monomial_eq, (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 (monomial_exponent_array d) = finrank_adjoin_le_card_of_galois_labels p 1 I := by rw [weight_monomial_exponent, cast_weight_eq_pow_mul hrel I hd]
  have h_loc_16860 := coeff_prod_mem_weight_filtration hw d
  rw [cast_weight_eq_pow_mul h_loc_11972 I hd] at h_loc_16860
  rw [hm, map_smul, eval_monomial_eq_coeff_prod, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (witt_lift_of_constraints p K r m ρ) (monomial (monomial_exponent_array d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (witt_lift_of_constraints p K r m ρ) (monomial (monomial_exponent_array d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (monomial_mem_witt_relation_span (exists_weighted_homogeneous_monic_relation ▸ h1) (exists_weighted_homogeneous_monic_relation ▸ hID.trans hD'))
    (mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 h_loc_16860 hQ)))
  nlinarith [degree_nonneg_of_effective (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end holomorphic_family_compact_estimate

end weighted_filtration_membership

open weighted_filtration_membership in
theorem witt_component : weighted_filtration_membership := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [exists_eval_sub_eq_sum x _ P (subset_refl _), eval_polynomial_on_witt_lifts,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ D'
  · exact weight_bound_of_coeff_filtration hΛ hΓ hw I h1 hID hD'
      (witt_coefficient_weight_bound (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (derivative_mem_weight_filtration_2 I hP))
  · have house_zero_2 : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ D' - finrank_adjoin_le_card_of_galois_labels p 1 I := derivative_mem_weight_filtration_2 I hP ha
      rw [not_le] at hID
      linarith [degree_nonneg_of_effective (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [house_zero_2, map_zero, zero_mul]
    exact zero_mem _

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
