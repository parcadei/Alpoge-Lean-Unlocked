import P.FinsuppWeightScale_M09440
import P.TruncateEqIffCoeffEq_M14500

open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

namespace w_arith.witt_lift_polynomial_condition

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem constant_selector_apply (b : Mat_100 (exponent_vector 2 (m + 1))) :
    Finsupp.weight (fun v : RelationTerm (exponent_vector 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ wed_100
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) wed_100]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem coeff_mem_weighted_filtration_1 {u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (hle : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 1).coeff j ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (c j) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with hj
  · exact MultivariatePolynomial_2.monotone_weight_filtration u (hle j hj) (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration u _)
  · exact zero_mem _

private theorem weighted_filtration_coeff_condition_1 [Fact p.Prime] (e : ℕ) {u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ} {δ : ℤ}
    (hδ : 0 ≤ δ)
    (hle : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ δ * (p : ℤ) ^ j) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) (u ⟨(0, 0), Nat.succ_pos m⟩ + e * δ) m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : Pol_101 K (exponent_vector 2 (m + 1))) *
        MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff ^ e) :=
  have bounded_field_representation_one : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) δ m (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff) :=
    fun j _ => universal_support_coeff_mem_1 0 (c := fun j => δ * (p : ℤ) ^ j) (by simpa using hδ) hle j
  (MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration u _)).mul (bounded_field_representation_one.pow e)

private theorem universal_support_intertwining [Fact p.Prime] (e : ℕ) {u ω : RelationTerm (exponent_vector 2 (m + 1)) → ℤ}
    (h_loc_15793 : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : Pol_101 K (exponent_vector 2 (m + 1))) *
        MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (ω ⟨(0, j), hj⟩))
    (h_loc_13279 : ∀ j (hj : j < m + 1),
      (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 1).coeff j ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (ω ⟨(1, j), hj⟩))
    (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (exists_chart_for_parameter_fiber p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [exists_chart_for_parameter_fiber, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := exponent_vector 2 (m + 1)) (l := 0) (Nat.succ_pos m)]
  refine weighted_adjoint_span_bound (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact h_loc_15793 j hj
  · exact h_loc_13279 j hj

private theorem scaled_constant_coefficient_le [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (exists_chart_for_parameter_fiber p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * exists_ring_maps_with_nilpotent_images p a 0 := by
  intro b hb
  let u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have h_loc_15793 := weighted_filtration_coeff_condition_1 (p := p) (K := K) e (u := u) le_rfl fun j _ degree_budget => by
    simp [u, degree_budget.ne']
  have h_loc_17619 := universal_support_intertwining (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using h_loc_15793 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_mem_weighted_filtration_1 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [finsupp_weight_scale, finsupp_weight_scale, constant_selector_apply] at h_loc_17619

private theorem valuation_refinement_comparison [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (exists_chart_for_parameter_fiber p K m e (monomial a 1)).support, s * exists_ring_maps_with_nilpotent_images p b 1 ≤ s * exists_ring_maps_with_nilpotent_images p a 1 := by
  intro b hb
  let u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have h_loc_15793 := weighted_filtration_coeff_condition_1 (p := p) (K := K) e (u := u) le_rfl fun j _ _ => by simp [u]
  have h_loc_17619 := universal_support_intertwining (u := u) (ω := u) e
    (fun j hj => by simpa [u] using h_loc_15793 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using coeff_mem_weighted_filtration_1 (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [finsupp_weight_scale, finsupp_weight_scale] at h_loc_17619

private theorem valuation_refinement_le_double [Fact p.Prime] (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (exists_chart_for_parameter_fiber p K m 1 (monomial a 1)).support, exists_ring_maps_with_nilpotent_images p b 0 ≤ 2 * exists_ring_maps_with_nilpotent_images p a 0 := by
  intro b hb
  let u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ := fun v => ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have h_loc_15793 := weighted_filtration_coeff_condition_1 (p := p) (K := K) 1 (u := u) zero_le_one fun j _ _ => by simp [u]
  have h_loc_17619 := universal_support_intertwining (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by simpa [u] using h_loc_15793 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_mem_weighted_filtration_1 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [finsupp_weight_scale, MultivariatePolynomial_2.weight_int_cast] at h_loc_17619
  unfold exists_ring_maps_with_nilpotent_images
  exact_mod_cast h_loc_17619

private theorem support_weight_le_monomial [Fact p.Prime] [CharP K p] (e : ℕ) (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (exists_chart_for_parameter_fiber p K m e (monomial a 1)).support, exponent_weight p m b ≤ exponent_weight p m a := by
  intro b hb
  let u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := MultivariatePolynomial_2.monotone_weight_filtration (R := K) u
  have bounded_field_representation_one : MultivariatePolynomial_2.wit_102 (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) 0 m (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff) :=
    fun j _ => by
      simpa using universal_support_coeff_mem_1 (dep := exponent_vector 2 (m + 1)) 0 (c := fun j => j * (p : ℤ) ^ j)
        (by simp) (fun j hj _ => by simp [u]) j
  have h_loc_6084 : MultivariatePolynomial_2.wit_102 (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : Pol_101 K (exponent_vector 2 (m + 1)))) :=
    MultivariatePolynomial_2.witt_coefficient_condition.toR hm
      (MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller (by simpa [u] using MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have h_loc_15793 := MultivariatePolynomial_2.wit_102.mul hm h_loc_6084 (MultivariatePolynomial_2.wit_102.pow hm bounded_field_representation_one e)
  have h_loc_17619 := universal_support_intertwining (u := u) (ω := u) e
    (fun j hj => by simpa [u] using h_loc_15793 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => coeff_mem_weighted_filtration_1 (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [MultivariatePolynomial_2.weight_int_cast, MultivariatePolynomial_2.weight_int_cast] at h_loc_17619
  exact_mod_cast h_loc_17619

theorem natural_prime_condition_1 : weighted_degree_condition_1 := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, support_weight_le_monomial e a b hb⟩, fun b hb => ?_⟩
  · have hle := scaled_constant_coefficient_le 1 e a b hb
    have has_independent_restrictions := scaled_constant_coefficient_le (-1) e a b hb
    omega
  · have hle := valuation_refinement_comparison 1 e a b hb
    have has_independent_restrictions := valuation_refinement_comparison (-1) e a b hb
    omega
  ·
    have has_independent_restrictions := scaled_constant_coefficient_le (-1) 1 a b hb
    have hlo_166 := valuation_refinement_le_double a b hb
    omega

end w_arith.witt_lift_polynomial_condition
