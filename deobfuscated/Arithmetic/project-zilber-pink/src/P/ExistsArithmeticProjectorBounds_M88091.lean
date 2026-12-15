import P.ExistsQuarticDuplicationMatrix_M08156
import P.ExistsUniversalSupportPolynomial_M39543

set_option autoImplicit false
namespace PolynomialMethods.K.IntermediateFieldArithmetic_1
open Module IntermediateField

theorem exists_arithmetic_projector_bounds (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) {R : ℕ} (exi_138 : 4 ≤ R) : ∃ c, Ari_100 R 20 c ∧ ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (x : σ → ℂ) (z : τ → ℂ) k η,
    Fintype.card σ ≤ R → Fintype.card τ ≤ R → finite_place_sum k η x → ArithmeticProjectorData ℂ R x z → ∀ c' ≥ c, ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c' * finrank ℚ k ∧
      finite_place_sum k' (c' * (η + 1)) z := by
  obtain ⟨-, d, exists_extension_matrix_data, -⟩ := exists_quartic_duplication_matrix arithmetic_valuation_condition_holds exi_138 (finite_dependent_elements R).toFinset fun z => (finite_dependent_elements R).mem_toFinset.1
  obtain ⟨K, d, f, m⟩ : ∃ K : IntermediateField ℚ ℂ, Ari_100 R 6 (finrank ℚ K) ∧ FiniteDimensional ℚ K ∧ ∀ z, is_dependent_over_set R z → z ∈ K :=
    ⟨_, d, exists_extension_matrix_data.to_finiteDimensional, fun z a => subset_adjoin _ _ ((finite_dependent_elements R).mem_toFinset.2 a)⟩
  have r : Ari_100 R 0 R := ⟨exi_138, le_rfl⟩
  have t : Ari_100 R 0 2 := r.reindex_bounded_family (by omega)
  have o := r.add (t.reindex_bounded_family one_le_two)
  have exists_symplectic_action_with_shift : 1 ≤ (R + 1) ^ (R + 1) * (R.factorial * (R + 1)) := Nat.succ_le_of_lt (by positivity)
  refine ⟨_, (((d.mul (r.pow r)).add ((t.mul ((o.pow o).mul (r.factorial_mem_prime_of_log_norm_bound.mul o))).pow r)).add (r.mul r)).mono (by omega),
    fun σ τ _ _ x z k η n n' ⟨_, eta_pos, s, s0, hs⟩ definable_coordinate_bounds c l => ?_⟩
  have e1 : 1 ≤ Real.exp η ^ R := one_le_pow₀ (Real.one_le_exp eta_pos)
  obtain ⟨k', a, b, g, s', s1, w⟩ := integral_family_over_fraction_field (k := k ⊔ K) (h := ((R + 1) ^ (R + 1) * (R.factorial * (R + 1)) : ℕ) * Real.exp η ^ R) (by omega) n'
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 exists_symplectic_action_with_shift) e1) z fun j => by
      obtain ⟨P, ⟨p, q⟩, e, u, e'⟩ := definable_coordinate_bounds (j, ())
      obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := exists_universal_support_polynomial (ι := σ × Unit) (k := k ⊔ K) (h := (R.factorial * (R + 1) : ℕ)) (P := P) p (r := R.factorial)
        (v := fun i => x i.1) (fun i => ⟨mul_mem ((k ⊔ K).natCast_mem _) ((le_sup_right : K ≤ k ⊔ K) (m _ (q i))), (arithmetic_valuation_condition_holds R _ (q i)).2.2.2.2.1, fun θ => by
          rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_succ]
          exact mul_le_mul_of_nonneg_left (arithmetic_valuation_condition_holds R _ ((arithmetic_valuation_condition_holds R _ (q i)).2.2.2.1 θ)).1 (Nat.cast_nonneg _)⟩)
        (mul_one s ▸ analytic_image_condition.mono (hs none) le_sup_left le_rfl) fun i => analytic_image_condition.mono (hs (some i.1)) le_sup_left le_rfl
      refine ⟨Q, fun y => mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 R.factorial_ne_zero) (pow_ne_zero R s0)) e'
        ((eva_104 u).symm.trans (by rw [y, Polynomial.eval_zero])), bracket_quadratic_form_le, fun i => (definable_formula_exists_arrays i).mono le_rfl ?_, (eva_104 _).trans (mul_eq_zero_of_right _ e)⟩
      rw [← mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul_right _ ((ultrametric_theta_torsion_criterion (ι := σ × Unit ⊕ Unit) p).trans
        (Nat.pow_le_pow_right R.succ_pos (by simpa using n))))) (zero_le_one.trans e1)
  refine ⟨k', le_sup_left.trans a, g.trans ((Nat.mul_le_mul_right _ (finrank_sup_le k K)).trans ?_), b, by positivity, s', s1,
    fun i => (w i).mono le_rfl ?_⟩
  · rw [mul_assoc, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · generalize (R + 1) ^ (R + 1) * (R.factorial * (R + 1)) = N at l
    rw [← mul_assoc, mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_add, mul_one, add_comm, Real.exp_add]
    refine mul_le_mul (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp c)))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) eta_pos)) (Real.exp_pos _).le (Real.exp_pos _).le
    exact_mod_cast (by omega : (2 * N) ^ R ≤ c)

theorem theta_field_of_binary_cubic_value (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) : theta_field_condition := fun σ τ _ _ R x z k η exi_138 n n' h r =>
  have exi_138 : 65536 ≤ R := exi_138
  (exists_arithmetic_projector_bounds arithmetic_valuation_condition_holds (R := R) (by omega)).elim fun _ c => c.2 σ τ x z k η n n' h r _ (c.1.fin (by omega))

end PolynomialMethods.K.IntermediateFieldArithmetic_1
