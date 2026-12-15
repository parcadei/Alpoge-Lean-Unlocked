import P.PolynomialExpressionBoundMapOfMonomial_M56439
import P.ExistsIntegralTupleNonvanishing_M09199

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.MatrixSpecialization
open Matrix Complex SiegelGeometry.scaled_corrections_mem_valuation_subring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition

theorem prime_valuation_of_uniform_points (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (operator_relations_of_anticommutation : galois_level_intertwining_congruence) (aut : F.zilber_pink_height_bound_13) (sys : valuative_matrix_condition_2) : growth_ideal_transform_congruence := by
  rintro g M lv c₀ τ k 𝔥 N₀ v l a₁ O z π ⟨hτ, fd, h_arg_9783, rk⟩ n0 a p lp lt v1 h_loc_8287 h_loc_21154 h_loc_16222 homogeneous_relation_matrix mem_zero_locus_iff la
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have : NumberField k := ⟨⟩
  have analytic_at_of_local_condition := lp.pos
  have : NeZero l := ⟨analytic_at_of_local_condition.ne'⟩
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 d; omega)
  obtain ⟨S, H⟩ := doubled_coordinates_vanish sys analytic_at_of_local_condition hτ n0
  rw [← Nat.cast_mul] at v1
  have eigenvalue_valuation_eq_of_integral_left_mul := matrix_difference_mem O (Dvd.intro_left M rfl) v1
  have v2 : O.valuation 2 = 1 := matrix_difference_mem O (a := 2) ((Dvd.dvd.trans (by norm_num) d).mul_right l) v1
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π analytic_at_of_local_condition
  have t0 : t ≠ 0 := by rintro rfl; exact h_loc_21154 (zero_pow analytic_at_of_local_condition.ne')
  have ta := (ArithmeticMatrixTheory.is_algebraic_of_mem_1 k h_loc_8287).of_pow analytic_at_of_local_condition
  obtain ⟨q, q0, exists_homogeneous_polynomial_over_algebra⟩ := ArithmeticMatrixTheory.exists_nat_valuation_lt_one O (ArithmeticMatrixTheory.is_algebraic_of_mem_1 k h_loc_8287) h_loc_21154 h_loc_16222
  rw [map_pow] at h_loc_16222 homogeneous_relation_matrix mem_zero_locus_iff
  have filtered_prime_power_condition : O.valuation t < 1 := (pow_lt_one_iff_of_nonneg zero_le' analytic_at_of_local_condition.ne').1 h_loc_16222
  obtain ⟨σ, fx, successor_submodule_condition, ne⟩ := ArithmeticMatrixTheory.derivation_of_leibniz_1 k (ArithmeticMatrixTheory.transformation_condition_of_mem aut) O q0 exists_homogeneous_polynomial_over_algebra ta fun b hb e =>
    (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 t0)) filtered_prime_power_condition lp.one_lt).not_ge (e ▸ homogeneous_relation_matrix b hb (e ▸ filtered_prime_power_condition))
  have pr := ex_one_div_is_primitive_root analytic_at_of_local_condition
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by
    rw [div_pow, ← map_pow, fx _ h_loc_8287, div_self h_loc_21154])
  have hi1 : ex (1 / l) ^ i ≠ 1 := fun e => ne ((div_eq_one_iff_eq t0).1 (hi ▸ e))
  obtain ⟨u, mk, eventually_one_le_weighted_norm_sq, κ, hκ⟩ := uniform_points_of_local_bounds_2 g M lv σ c₀ τ hτ τ hτ n0 (fx _ h_arg_9783) fun c => fx _ (rk c₀ c)
  have local_property_of_uniform_presentations : 0 < 32 * l ^ 2 := by positivity
  have h_loc_6072 : congruent_at_prime 32 (u 32) 1 := by
    have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
    exact congruent_at_prime_trans (mk.cyclotomic_exponents_compatible _ _ (by omega) this) (congruent_of_dvd this eventually_one_le_weighted_norm_sq)
  have cm := filtered_coefficients_of_congruent (mk.cyclotomic_exponents_compatible (2 * l * l) _ local_property_of_uniform_presentations ⟨16, by ring⟩) (operator_relations_of_anticommutation g σ τ u 𝔥 N₀ v mk
    (.inl (congruent_at_prime_trans (mk.cyclotomic_exponents_compatible 4 32 (by norm_num) (by norm_num)) (congruent_of_dvd (by norm_num) h_loc_6072))) a p _ (by positivity))
  replace h_loc_6072 := congruent_at_prime_trans (congruent_at_prime_symm (mk.cyclotomic_exponents_compatible _ _ local_property_of_uniform_presentations (Dvd.intro _ rfl))) h_loc_6072
  have auxiliary_polynomial_substitution_1 : OrthogonalMatrixSplitting (32 * l ^ 2) (u (32 * l ^ 2)) := by
    obtain ⟨m, h1, h2⟩ := mk.mul _ local_property_of_uniform_presentations
    have p1 := ex_one_div_is_primitive_root local_property_of_uniform_presentations
    rw [fixes_root_of_unity_of_unit_order successor_submodule_condition (by
      rw [show ((32 * l ^ 2 : ℕ) : ℂ) = 2 ^ 5 * l ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, eigenvalue_valuation_eq_of_integral_left_mul]
      simp) p1.pow_eq_one, div_eq_mul_one_div (m : ℂ), ArithmeticMatrixTheory.quadratic_exp_invariant_int_shift] at h1
    obtain ⟨c, hc⟩ := (p1.zpow_eq_one_iff_dvd (m - 1)).1 (by
      rw [zpow_sub_one₀ (ex_pow_succ_ne_zero _), ← h1, mul_inv_cancel₀ (ex_pow_succ_ne_zero _)])
    exact congruent_at_prime_trans h2 (ArithmeticMatrixTheory.congruent_iff_eq_add_smul.2 ⟨c • J (Fin g) ℤ, by rw [smul_smul, ← hc, sub_smul, one_smul]; abel⟩)
  replace hκ := hκ l _ local_property_of_uniform_presentations dvd_rfl
  generalize u (32 * l ^ 2) = h at *
  obtain ⟨h', -, ite_101⟩ := different_bounds_mul_eq_one (K := l) (congruent_of_dvd ⟨32 * l, by ring⟩ auxiliary_polynomial_substitution_1)
  obtain ⟨m, lm, hm⟩ := exists_coprime_matrix_exponent lp (by simp; omega) (IsUnit.of_mul_eq_one _ ite_101)
  obtain ⟨N, hN⟩ := ArithmeticMatrixTheory.congruent_iff_eq_add_smul.1 (ArithmeticMatrixTheory.congruent_at_prime_mul lo (A := h ^ (m * l * (8 * M ^ 2)))
    (by rw [congruent_iff_eq_add_smul] at h_loc_6072 ⊢; rw [map_pow, h_loc_6072, map_one, one_pow]) (congruent_at_prime_refl _ _)
    (by rw [congruent_iff_eq_add_smul, map_pow, pow_mul, hm, one_pow, map_one]))
  have lie_adjoint_matrix : h ^ (m * l * (8 * M ^ 2)) = 1 + (2 * l : ℤ) • (16 : ℤ) • N := by rw [hN]; push_cast; module
  have ideal_bounds_of_representation : OrthogonalMatrixSplitting (2 * l * l) h := congruent_of_dvd ⟨16, by ring⟩ auxiliary_polynomial_substitution_1
  have it : ∀ n x, σ^[n] (bounded_doubled_coordinates l c₀ τ x) = (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * bounded_doubled_coordinates l c₀ τ (h ^ n *ᵥ x) := fun n x => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_pow, fx _ h_arg_9783, hκ, mulVec_mulVec, ← pow_succ',
        ← mul_assoc, ← pow_succ]
  have map_zeta_ratio_inv_action : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (ex_one_div_is_primitive_root (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨(16 : ℤ) • N, (i * (m * (8 * M ^ 2)) * a₁ : ℕ), fun e => ?_,
    growth_ideal_of_filtered_coefficients analytic_at_of_local_condition (lie_adjoint_matrix ▸ orthogonal_splitting_pow ideal_bounds_of_representation _) (lie_adjoint_matrix ▸ filtered_coefficients_pow ideal_bounds_of_representation cm _), fun b η D j ⟨padic_field_derivation, wed_100⟩ => ?_⟩
  · have exists_uniform_length_of_degree_growth : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
    have h_loc_10482 : ¬ l ∣ 8 := fun e => exists_uniform_length_of_degree_growth (e.trans (Dvd.dvd.trans (by norm_num) lv.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (fun e => hi1 ((pr.pow_eq_one_iff_dvd i).2 e))
      (lp.not_dvd_mul lm (lp.not_dvd_mul   h_loc_10482 fun e => exists_uniform_length_of_degree_growth (lp.dvd_of_dvd_pow e)))) la (Int.natCast_dvd_natCast.1 e)
  · rw [mem_zero_locus_iff, ← pow_mul, ← pow_mul] at wed_100
    obtain ⟨c, s, hs, e⟩ := inertia_action_of_finite_order (q := map_aeval_eq_zero_of_ker_le (((16 : ℤ) • N) *ᵥ b) b) (n := m * l * (8 * M ^ 2)) successor_submodule_condition lp eigenvalue_valuation_eq_of_integral_left_mul t0 ta
      (algebraic_of_idempotent_presentation M0 d analytic_at_of_local_condition S (fun c => ArithmeticMatrixTheory.is_algebraic_of_mem_1 k (rk c₀ c)) _) pr.pow_eq_one hi1
      (by rw [hi, div_mul_cancel₀ _ t0]) (by
        have e1 : ∀ x, h ^ (m * l * (8 * M ^ 2)) *ᵥ x = x + (4 * (2 * l) : ℤ) • (4 : ℤ) • N *ᵥ x := fun x => by
          rw [lie_adjoint_matrix, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]; module
        rw [it, pow_right_comm, pow_mul', map_zeta_ratio_inv_action, one_pow, one_pow, one_mul, e1, ArithmeticMatrixTheory.theta_pair_lattice_translation S, ← ArithmeticMatrixTheory.phase_eq_ex_pow analytic_at_of_local_condition.ne']
        congr 1
        refine ArithmeticMatrixTheory.theta_periodic S (8 * map_aeval_eq_zero_of_ker_le (N *ᵥ b) η + 8 * map_aeval_eq_zero_of_ker_le (N *ᵥ η) b + 4 * l * map_aeval_eq_zero_of_ker_le (N *ᵥ η) η) ?_
        simp only [smul_mulVec, mulVec_add, mulVec_smul, ArithmeticMatrixTheory.chart_pairing_add_left, ArithmeticMatrixTheory.linearized_chart_add_right, ArithmeticMatrixTheory.linearized_chart_zsmul_left, ArithmeticMatrixTheory.chart_pairing_zsmul_right]
        ring) padic_field_derivation wed_100
    exact ⟨c, s, hs, by rw [← e]; push_cast; ring⟩

end SiegelGeometry.MatrixSpecialization
