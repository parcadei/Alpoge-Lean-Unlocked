import P.ExistsPhaseOfCongruence_M45004
import P.ExistsBoundedCounterexampleCondition_M25243

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

open ArithmeticAnalysis

variable {g N M : ℕ} {a : V (Fin g)} {χ : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) M} {γ : PhasedCongruenceEquiv (Fin g)}

private theorem phased_period_coordinate_scale (hP : local_factor_finite_matrix_condition) (hE : finite_matrix_estimate_6) (hM : M ≠ 0) (h₂ : Even M)
    (ha : congruent_mod_valuation M a 0) (j : Option (Fin g)) : has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.phased_period_coordinate (exists_pos_period_on M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.exists_phase_of_congruence hP hM h₂ ha
  refine ((hE g M b j).mul_mem_add_filtration (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem finite_order_symmetric_phase (hM : M ≠ 0) {a' : V (Fin g)} (ha : congruent_mod_valuation M a 0) (ha' : congruent_mod_valuation M a' 0) :
    IsOfFinOrder (ex (sym a' a)) := by
  obtain ⟨l, rfl⟩ := level_zero_iff_exists_torsion.1 ha
  obtain ⟨l', rfl⟩ := level_zero_iff_exists_torsion.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [sym, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem phased_period_coordinate_products (hP : local_factor_finite_matrix_condition) (hE : finite_matrix_estimate_6) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : congruent_mod_valuation M a 0) (i : matrix_level_data g N M) : has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (matrix_dimension_bound_3 g)
      fun ξ => theta_coordinate_products N M a χ (γ.phased_period_coordinate (exists_pos_period_on M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : FiniteRelationWitnesses (Fin g) n), n ∣ M → congruent_mod_valuation M (field_range_le_of_ratios_generate b) 0 := fun b hn => by
    simpa using (congruent_add_multiple 0 b).integral_condition_of_dvd hM hn
  have h₀ : ∀ b : FiniteRelationWitnesses (Fin g) M, has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (2 * g + 2) fun ξ => γ.phased_period_coordinate (exists_pos_period_on M ξ) (field_range_le_of_ratios_generate b) none :=
    fun b => by simpa using phased_period_coordinate_scale hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((has_bounded_polynomial_representation_1.witt_filtration_finset_prod fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, ← hn',
      matrix_dimension_bound_3, matrix_dimension, matrix_index_size, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := has_bounded_polynomial_representation_1.det (F := fun ξ => of fun i j => ex (sym (field_range_le_of_ratios_generate (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.phased_period_coordinate (exists_pos_period_on M ξ) (a + field_range_le_of_ratios_generate (I i)) j)) fun i j =>
        (phased_period_coordinate_scale hP hE hM h₂ (((congruent_add_multiple a (I i)).integral_condition_of_dvd hM hN).trans ha) j).mul_mem_add_filtration
          (finite_order_symmetric_phase hM ha (hp _ hN))
    refine (((hd.pow (matrix_index_size g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [theta_coordinate_products, mul_left_comm (ex _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => ex (sym (field_range_le_of_ratios_generate (I i)) a) * γ.phased_period_coordinate (exists_pos_period_on M ξ) (a + field_range_le_of_ratios_generate (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', matrix_dimension_bound_3, matrix_dimension, ← he]
      generalize matrix_index_size g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end NumberFieldEmbeddings_1
