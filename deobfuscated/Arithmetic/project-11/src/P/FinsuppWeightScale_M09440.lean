import P.ExistsChartForParameterFiber_M53904

open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

namespace w_arith.witt_lift_polynomial_condition

theorem finsupp_weight_scale {σ : Type*} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

theorem weight_decomposition (p : ℕ) {m : ℕ} (b : Mat_100 (exponent_vector 2 (m + 1))) :
    exists_ring_maps_with_nilpotent_images p b 0 + exists_ring_maps_with_nilpotent_images p b 1 = PolynomialIdentities_1.wt p b := by
  simp only [exists_ring_maps_with_nilpotent_images, PolynomialIdentities_1.wt, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

theorem weighted_adjoint_span_bound {u ω : RelationTerm (exponent_vector 2 (m + 1)) → ℤ}
    {z : WittCoordinateLift p (Fin 2) (Pol_101 K (exponent_vector 2 (m + 1)))}
    (hz : ∀ v : RelationTerm (exponent_vector 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (ω v))
    (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 (MultivariatePolynomial_2.Mri_100.eval_mem_complexity_filtration _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]
    exact MultivariatePolynomial_2.constant_mem_weight_zero_2 u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem universal_support_coeff_mem_1 {ι : Type} {dep : ι → ℕ} (l : ι) {u : RelationTerm dep → ℤ} {c : ℕ → ℤ}
    (hc : 0 ≤ c 0) (hle : ∀ j (hj : j < dep l), 0 < j → u ⟨(l, j), hj⟩ ≤ c j) (j : ℕ) :
    (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p dep K l).coeff).coeff j ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (c j) := by
  simp only [MultivariatePolynomial_2.map_one_intertwine_iff, exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with degree_budget hj
  · subst degree_budget
    exact MultivariatePolynomial_2.monotone_weight_filtration u hc (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).one
  · exact MultivariatePolynomial_2.monotone_weight_filtration u (hle j hj (Nat.pos_of_ne_zero degree_budget)) (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration u _)
  · exact zero_mem _

end w_arith.witt_lift_polynomial_condition
