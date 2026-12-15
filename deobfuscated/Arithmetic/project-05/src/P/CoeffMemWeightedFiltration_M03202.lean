import P.ExistsChartForParameterFiber_M53904

open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

namespace w_arith.witt_lift_polynomial_condition

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem weight_const_mul {σ : Type} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem indicator_zero_pair_apply (b : Mat_100 (exponent_vector 2 (m + 1))) :
    Finsupp.weight (fun v : RelationTerm (exponent_vector 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ wed_100
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) wed_100]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem weighted_filtration_of_generator_bounds {u ω : RelationTerm (exponent_vector 2 (m + 1)) → ℤ}
    {z : WittCoordinateLift p (Fin 2) (Pol_101 K (exponent_vector 2 (m + 1)))}
    (hz : ∀ v : RelationTerm (exponent_vector 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (ω v))
    (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 (MultivariatePolynomial_2.Mri_100.eval_mem_complexity_filtration _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]; exact MultivariatePolynomial_2.constant_mem_weight_zero_2 u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem coeff_zero_eq_origin_variable :
    (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff 0 = (X ⟨(0, 0), Nat.succ_pos m⟩ : Pol_101 K (exponent_vector 2 (m + 1))) := by
  simp [exists_universal_support_polynomial]

private theorem coefficient_mem_weighted_filtration {u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ} {c : ℕ → ℤ} (h₀ : 0 ≤ c 0)
    (h : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ c j) (j : ℕ) :
    (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff).coeff j ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (c j) := by
  simp only [MultivariatePolynomial_2.map_one_intertwine_iff, exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h₁ h₂
  · subst h₁; exact MultivariatePolynomial_2.monotone_weight_filtration u h₀ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).one
  · exact MultivariatePolynomial_2.monotone_weight_filtration u (h j h₂ (Nat.pos_of_ne_zero h₁)) (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration u _)
  · exact zero_mem _

private theorem coeff_mem_weighted_filtration_1 {u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (h : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 1).coeff j ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (c j) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h₁
  · exact MultivariatePolynomial_2.monotone_weight_filtration u (h j h₁) (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration u _)
  · exact zero_mem _

private theorem universal_support_intertwining [Fact p.Prime] (e : ℕ) {u ω : RelationTerm (exponent_vector 2 (m + 1)) → ℤ}
    (h₀ : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : Pol_101 K (exponent_vector 2 (m + 1))) *
        MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (ω ⟨(0, j), hj⟩))
    (h₁ : ∀ j (hj : j < m + 1),
      (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 1).coeff j ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (ω ⟨(1, j), hj⟩))
    (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (exists_chart_for_parameter_fiber p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [exists_chart_for_parameter_fiber, coeff_zero_eq_origin_variable]
  refine weighted_filtration_of_generator_bounds (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact h₀ j hj
  · exact h₁ j hj

private theorem scaled_constant_coefficient_le [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (exists_chart_for_parameter_fiber p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * exists_ring_maps_with_nilpotent_images p a 0 := by
  intro b hb
  let u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have hW : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) 0 m (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coefficient_mem_weighted_filtration (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj degree_budget => by simp [u, degree_budget.ne']) j
  have hz := (MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller (m := m) (p := p)
    (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := universal_support_intertwining (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_mem_weighted_filtration_1 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [weight_const_mul, weight_const_mul, indicator_zero_pair_apply] at this

private theorem valuation_approximation_comparison [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (exists_chart_for_parameter_fiber p K m e (monomial a 1)).support, s * exists_ring_maps_with_nilpotent_images p b 1 ≤ s * exists_ring_maps_with_nilpotent_images p a 1 := by
  intro b hb
  let u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) 0 m (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coefficient_mem_weighted_filtration (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller (m := m) (p := p)
    (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := universal_support_intertwining (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using coeff_mem_weighted_filtration_1 (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [weight_const_mul, weight_const_mul] at this

private theorem valuation_le_twice_of_support [Fact p.Prime] [CharP K p] (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (exists_chart_for_parameter_fiber p K m 1 (monomial a 1)).support, exists_ring_maps_with_nilpotent_images p b 0 ≤ 2 * exists_ring_maps_with_nilpotent_images p a 0 := by
  intro b hb
  let u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ := fun v => 1 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) 1 m (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coefficient_mem_weighted_filtration (m := m) (c := fun j => 1 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller (m := m) (p := p)
    (MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow 1)
  have := universal_support_intertwining (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by
      convert hz j (Nat.lt_succ_iff.mp hj) using 2
      simp [u])
    (fun j hj => by
      simpa [u] using
        coeff_mem_weighted_filtration_1 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [weight_const_mul, weight_const_mul, one_mul] at this
  unfold exists_ring_maps_with_nilpotent_images
  exact_mod_cast this

private theorem support_weight_le_of_monomial [Fact p.Prime] [CharP K p] (e : ℕ) (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (exists_chart_for_parameter_fiber p K m e (monomial a 1)).support, exponent_weight p m b ≤ exponent_weight p m a := by
  intro b hb
  let u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := MultivariatePolynomial_2.monotone_weight_filtration (R := K) u
  have hW : MultivariatePolynomial_2.wit_102 (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) 0 m (MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coefficient_mem_weighted_filtration (m := m) (c := fun j => (0 + j) * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hT : MultivariatePolynomial_2.wit_102 (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : Pol_101 K (exponent_vector 2 (m + 1)))) :=
    MultivariatePolynomial_2.witt_coefficient_condition.toR hm
      (MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller (by simpa [u] using MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have hz := MultivariatePolynomial_2.wit_102.mul hm hT (MultivariatePolynomial_2.wit_102.pow hm hW e)
  have := universal_support_intertwining (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => coeff_mem_weighted_filtration_1 (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [MultivariatePolynomial_2.weight_int_cast, MultivariatePolynomial_2.weight_int_cast] at this
  exact_mod_cast this

theorem natural_prime_condition_1 : weighted_degree_condition_1 := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, support_weight_le_of_monomial e a b hb⟩, fun b hb => ?_⟩
  · have h₁ := scaled_constant_coefficient_le 1 e a b hb
    have h₂ := scaled_constant_coefficient_le (-1) e a b hb
    omega
  · have h₁ := valuation_approximation_comparison 1 e a b hb
    have h₂ := valuation_approximation_comparison (-1) e a b hb
    omega
  · have h₁ := scaled_constant_coefficient_le 1 1 a b hb
    have h₂ := scaled_constant_coefficient_le (-1) 1 a b hb
    have h₃ := valuation_le_twice_of_support a b hb
    omega

end w_arith.witt_lift_polynomial_condition
