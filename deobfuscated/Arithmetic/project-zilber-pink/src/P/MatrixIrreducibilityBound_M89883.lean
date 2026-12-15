import P.ExistsUniformResidueBound_M86769
import P.NormalizedInverseBranchMul_M70462
import P.ExistsPositiveTraceRatio_M89270
import P.FiniteExponentialSumEstimate_M59870
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
local instance (priority := 500) PolynomialMethods.FiniteVariableFamily.h_arg_12828 {Sₜ h_arg_4810} {h_arg_1623 : Type} {h_arg_14485 : h_arg_1623 → ℝ} {n : h_arg_1623 → ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => delta% finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation (n h_arg_2744)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation (n h_arg_2744)) h_arg_4810 := h_arg_10291
local instance PolynomialMethods.FiniteVariableFamily.h_arg_740 {Sₜ h_arg_4810} {n : ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (delta% finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation n)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation n)) h_arg_4810 := h_arg_10291
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.G.I
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.U Filter Topology
open W (BoundedCentralizerWitness isi_100 valuative_differential_condition)
open NormedSpace (exp)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift)
open scoped N.monodromy_comparison_condition
open Complex hiding exp
open P (exists_bounded_polynomial_coefficients local_parameter_action_1)
open B (prime_transform_condition FiniteRelationWitnesses int_cast_matrix_mul strict_valuation_product_bounds)
variable {D : IsHypersurfacePresentation} {T : ℝ} {x : complex_coordinate_condition D.n ℝ} {P : matrix_transformation_group D.n} {F F' : transform_compatible D.n ℝ}
theorem matrix_irreducibility_bound (z : differential_independence_condition_1) (n ν j : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds ν).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds j))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 10) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (D : IsHypersurfacePresentation) (T N m : ℕ) x P (u : Fin m → complex_coordinate_condition D.n ℤ), D.n ≤ n → N ≤ n →
    Fintype.card (Fin N → Fin D.n) ≤ ν → matrix_action_bound D x P T → (∀ i, quadratic_forms_eq_sum_embeddings D x (projective_line_zero_count (u i)) ≤ T ^ j) →
    ∃ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ), d ≤ ν ∧ recursive_degree_bound_1 (W.map (Int.castRingHom ℝ) * lie_representation_of_adjoint_generation (Fin N) (exists_congruent_lift_of_small_coordinates ℝ P)) (T ^ c) ∧
      (∀ e : Fin m × complex_coordinate_condition D.n ℤ, W * bilinear_indexed_matrix D.L (Fin N) ℤ (u e.1) e.2 = 0) ∧ Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
      ∀ w, (∀ e : Fin m × complex_coordinate_condition D.n ℤ, w ᵥ* (bilinear_indexed_matrix D.L (Fin N) ℤ (u e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨c, z⟩ := exists_uniform_matrix_card_bound z ν
  refine ⟨(n + (j + 1 + 1 + eval_product_coeff_relation n) + 1 + 1 + 1) * c, fun D T N m x P u l l' l'' s q => ?_⟩
  have t := s.2.1
  have C := matrix_reduction_of_auxiliary_bounds s.1
  obtain ⟨d, W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩ := z _ _ (fun e : Fin m × Fin D.n => lie_representation_of_adjoint_generation (Fin N) P⁻¹.1 *
      (bilinear_indexed_matrix D.L (Fin N) ℤ (u e.1) (P.1ᵀ e.2) * lie_representation_of_adjoint_generation (Fin N) P.1)) (T ^ (n + (j + 1 + 1 + eval_product_coeff_relation n) + 1 + 1)) l'' fun e I J => by
    have k := zero_free_polydisc_mul t (quadratic_form_eq_neg_dot_product x _ ▸ q e.1) (s.tendsto_of_flat_valuation_transfer e.2) (C.dot_mul_vec_nonneg_of_mem _)
    have shifted_commutator_sandwich_eq_zero := tensor_action_degree_bound (κ := Fin N) (X := exists_congruent_lift_of_small_coordinates ℝ P⁻¹ * (ad D.L ℝ ⁅projective_line_zero_count (u e.1), exists_common_pullback_ring P e.2⁆ * exists_congruent_lift_of_small_coordinates ℝ P)) (fun a b => norm_bound_operator_action t (by
      rw [exists_uniform_residue_bound, ← mulVec_mulVec, ← column_eq_mul_single]
      exact s.scalar_tower_polynomial_comparison l ((C.power_series_lift_of_generators _ _).trans (zero_free_polydisc_mul t ((C.power_series_lift_of_generators _ _).trans k) (s.tendsto_of_flat_valuation_transfer b) (C.dot_mul_vec_nonneg_of_mem _))) a) le_rfl) I J
    replace shifted_commutator_sandwich_eq_zero := shifted_commutator_sandwich_eq_zero.trans (zero_free_polydisc_mul t (nat_cast_le_pow_of_le ((Fintype.card_fin N).trans_le l') t) le_rfl (by positivity))
    have mul_106 := (mul_le_of_le_one_right (abs_nonneg _) (identity_matrix_bound I J)).trans (norm_bound_operator_action t (j := n + (j + 1 + 1 + eval_product_coeff_relation n) + 1) ((C.triple_iterate_le_of_ack_bound _ _).trans k)
      (by omega))
    have r : ∀ v : complex_coordinate_condition D.n ℤ, Int.castRingHom ℝ ∘ v = projective_line_zero_count v := fun v => funext fun i => (cast_vector_apply v i).symm
    rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_natCast, Nat.cast_pow]
    change |(Matrix.map _ (Int.castRingHom ℝ)) I J| ≤ _
    rw [Matrix.map_mul, Matrix.map_mul, map_binary_specialization, map_binary_specialization, map_bilinear_indexed_matrix, r, r, ← pullback_eq_cast_transpose_row, bilinear_indexed_matrix, LinearMap.mk₂_apply, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul, ← tensor_action_intertwining (g := P.1.map (Int.castRingHom ℝ)) (x' := ad D.L ℝ (_ *ᵥ _)) ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) (lift_mul_inv_and_inv_mul P).1).trans (one_mul _))), mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      mul_eq_one_comm.1 (representation_mul_inv ℝ N P), one_mul, two_smul]
    exact (abs_add_le _ _).trans (zero_free_polydisc_add t ((abs_add_le _ _).trans (zero_free_polydisc_add t shifted_commutator_sandwich_eq_zero shifted_commutator_sandwich_eq_zero)) ((abs_mul _ _).trans_le mul_106))
  have ist_101 : lie_representation_of_adjoint_generation (Fin N) P.1 * lie_representation_of_adjoint_generation (Fin N) P⁻¹.1 = 1 := by rw [← matrix_map_mul_2, P.mul_inv, point_representation_one]
  refine ⟨d, W * lie_representation_of_adjoint_generation (Fin N) P⁻¹.1, tez_100, fun a b => ?_, fun e => ?_, vec_mul_injective_mul_representation invariant_period_coefficient _, fun w k => ?_⟩
  · rw [Matrix.map_mul, map_binary_specialization, Matrix.mul_assoc, show _ * lie_representation_of_adjoint_generation (Fin N) (exists_congruent_lift_of_small_coordinates ℝ P) = 1 from representation_mul_inv ℝ N P⁻¹, Matrix.mul_one, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (zero_free_polydisc_add t le_rfl (t.trans (le_self_pow₀ (by linarith) (by omega)))) c)
    rw [map_apply, eq_intCast]
    exact_mod_cast twm_100 a b
  · rw [← one_mulVec e.2, ← P.mul_inv, ← mulVec_mulVec, ← vecMul_transpose, vecMul_eq_sum, map_sum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrArg (· * lie_representation_of_adjoint_generation (Fin N) P⁻¹.1) (analytic_tensor_entry (e.1, i))
    simp only [Matrix.mul_assoc, ist_101, mul_one, Matrix.zero_mul] at this
    rw [map_smul, Matrix.mul_smul, Matrix.mul_assoc, this, smul_zero]
  obtain ⟨v, wed_100⟩ := h_le_6298 (w ᵥ* lie_representation_of_adjoint_generation (Fin N) (P.1.map (Int.castRingHom ℂ))) fun e => by
    rw [Matrix.map_mul, Matrix.map_mul, map_binary_specialization, vecMul_vecMul, ← mul_assoc, representation_mul_inv, one_mul, ← vecMul_vecMul, k (e.1, _), zero_vecMul]
  exact ⟨v, by rw [Matrix.map_mul, map_binary_specialization, ← vecMul_vecMul, ← wed_100, vecMul_vecMul, representation_mul_inv, vecMul_one]⟩
theorem uniform_matrix_exponent (nu : bounded_presentation_pair_estimates) (n ν c : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds ν).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds c))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 9) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (a : ℕ) => PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds ν).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds c))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 9) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (e : ℕ) => ∀ (D : IsHypersurfacePresentation) (T : ℝ) x P (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℝ),
    D.n ≤ n → N ≤ n → Fintype.card (Fin N → Fin D.n) ≤ ν → d ≤ ν → d ≠ 0 → matrix_action_bound D x P T → recursive_degree_bound_1 (W * lie_representation_of_adjoint_generation (Fin N) (exists_congruent_lift_of_small_coordinates ℝ P)) (T ^ c) →
    ∀ (Z : Matrix (Fin d) (Fin N → Fin D.n) ℤ) (F p k : transform_compatible D.n ℝ) (L : Matrix (Fin N → Fin D.n) (Fin N → Fin D.n) ℝ) (R : transform_compatible d ℂ) (ℓ σ j G : ℝ), ∀ y ∈ D.X,
      (∀ j, 𝐐[D, y] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) → recursive_degree_bound_1 L ℓ → 0 ≤ ℓ → 0 < G → 0 < σ → differential_height_family_condition D p → differential_height_family_condition D k → k *ᵥ y = x →
      R.det ^ 2 = 1 → Function.Injective (Z.map (Int.castRingHom ℂ)).vecMul →
      Z.map (Int.castRingHom ℝ) = σ • (W * lie_representation_of_adjoint_generation (Fin N) p * lie_representation_of_adjoint_generation (Fin N) F * L) →
      Z.map (Int.castRingHom ℂ) = (σ : ℂ) • (R * Matrix.map (W * lie_representation_of_adjoint_generation (Fin N) k * lie_representation_of_adjoint_generation (Fin N) F * L) ofRealHom) →
      j ^ 2 * polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D (p *ᵥ y) x = σ ^ 2 * G →
        T ≤ T ^ a * ℓ ^ 2 / G * j ^ 2 ∧ recursive_degree_bound_1 (Z.map (Int.castRingHom ℝ)) ((T ^ a * ℓ ^ 2 / G * j ^ 2) ^ (e + 1)) := by
  obtain ⟨c₀, c0, nu⟩ := nu n
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = fun i => ν + (ν + c + i * n) := ⟨_, rfl⟩
  have h_loc_15278 : ∀ i, PolynomialMethods.FiniteVariableFamily.EtaleSolution (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (ν + (ν + c + i * n))) (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (b i)) 0 := fun i => PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq (congrFun hb i)
  refine ⟨ν + b (eval_product_coeff_relation n) + b (eval_product_coeff_relation n) + ν.factorial + 1, b ((c₀ + 1 + 1) * c₀ + eval_product_coeff_relation n),
    fun D T x P N d W l l1 exists_square_decomposition_of_quartic exi_119 d0 s w Z F p k L R ℓ σ j G y m hF hL analytic_at_of_local_condition period_function_space h_loc_2974 exists_finite_level_representatives rk prime_bound_of_valuation_reduction hR sum_imaginary_smul_eq e1 e2 spe_100 => ?_⟩
  have t := s.2.1
  have exists_uniform_lattice_bound_1 : ∀ g (u : ℝ) i, differential_height_family_condition D g → T ≤ u → (∀ j, 𝐐[D, g *ᵥ y] (derivation_eq_on_transcendence_basis P j) (derivation_eq_on_transcendence_basis P j) ≤ u ^ i) →
      recursive_degree_bound_1 (W * lie_representation_of_adjoint_generation (Fin N) g * lie_representation_of_adjoint_generation (Fin N) F * L) (u ^ b i * ℓ) := fun g u i r v q => by
    have mem_subfield_of_algebraic_sequence := t.trans v
    have := matrix_bound_mul_1 mem_subfield_of_algebraic_sequence exists_square_decomposition_of_quartic (fun a b => (w a b).trans (pow_le_pow_left₀ (by linarith) v c)) (representation_power_bound mem_subfield_of_algebraic_sequence l1 (A := exists_congruent_lift_of_small_coordinates ℝ P⁻¹ * (g * F))
      fun a b => norm_bound_operator_action mem_subfield_of_algebraic_sequence (by
        rw [exists_uniform_residue_bound, ← mulVec_mulVec]
        exact (scalar_tower_polynomial_comparison (r.2 y m) _ a).trans (by rw [quadratic_form_map_mul_vec r.1, hF, one_mul]; exact q a)) le_rfl) (by positivity)
    rw [← pow_add, Matrix.mul_assoc, ← matrix_map_mul_2, ← mul_assoc, (lift_mul_inv_and_inv_mul P).1, one_mul, matrix_map_mul_2, ← Matrix.mul_assoc] at this
    exact hb ▸ matrix_bound_mul_1 mem_subfield_of_algebraic_sequence exists_square_decomposition_of_quartic this hL analytic_at_of_local_condition
  have shifted_commutator_sandwich_eq_zero := matrix_bound_of_det_sq_eq_one d0 Z sum_imaginary_smul_eq hR (exists_uniform_lattice_bound_1 k T _ rk le_rfl (prime_bound_of_valuation_reduction ▸ (s.exists_dual_coordinate_expansion l).2)) e2
  have mul_106 := mul_le_mul_of_nonneg_left (zero_free_polydisc_mul t (zero_free_polydisc_mul t (zero_free_polydisc_mul t (nat_cast_le_pow_of_le exists_square_decomposition_of_quartic t) (le_refl (T ^ b (eval_product_coeff_relation n))) (by positivity))
    (le_refl (T ^ b (eval_product_coeff_relation n))) (by positivity)) (nat_cast_le_pow_of_le (Nat.factorial_le exi_119) t) (by positivity)) (sq_nonneg (σ * ℓ))
  replace mul_106 := (shifted_commutator_sandwich_eq_zero.trans_eq (by ring)).trans mul_106
  obtain ⟨tendsto_inv_pow_at_top_zero, r1, -, r2, -⟩ := nu D l _ (exists_finite_level_representatives.2 y m) x s.1
  have q0 : 0 ≤ deriv_div_sub_of_eigenvectors D x (p *ᵥ y) := (quadratic_form_eq_neg_dot_product _ _).ge.trans' ((matrix_reduction_of_auxiliary_bounds s.1).dot_mul_vec_nonneg_of_mem _)
  have a1 : 1 ≤ T ^ (ν + b (eval_product_coeff_relation n) + b (eval_product_coeff_relation n) + ν.factorial) := one_le_pow₀ (by linarith)
  rw [pow_succ T]
  generalize T ^ (ν + b (eval_product_coeff_relation n) + b (eval_product_coeff_relation n) + ν.factorial) = A, polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D (p *ᵥ y) x = ρ, deriv_div_sub_of_eigenvectors D x (p *ᵥ y) = δ at *
  obtain ⟨u, hu⟩ : ∃ u, u = A * T * ℓ ^ 2 / G * j ^ 2 := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hu
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : u * ρ = T * ((σ * ℓ) ^ 2 * A) := by rw [hu, mul_assoc, spe_100]; field_simp
  have scaled_product_le_scaled_sq : u * ρ ≤ u := mul_le_of_le_one_right (by rw [hu]; positivity) ((le_mul_of_one_le_right tendsto_inv_pow_at_top_zero.le
    (le_add_of_nonneg_right (by positivity))).trans r1)
  have connected_invariant_open_comparison : T ≤ u * ρ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection ▸ le_mul_of_one_le_right (by linarith) mul_106
  have v := connected_invariant_open_comparison.trans scaled_product_le_scaled_sq
  have mem_subfield_of_algebraic_sequence := t.trans v
  have card_orthogonal_set_le : (σ * ℓ) ^ 2 ≤ u ^ 1 := by nlinarith [le_mul_of_one_le_right (sq_nonneg (σ * ℓ)) a1]
  have differential_generating_system_seven : δ / c₀ ≤ u ^ 1 := le_of_mul_le_mul_left (by linarith) tendsto_inv_pow_at_top_zero
  rw [div_le_iff₀' (Nat.cast_pos.2 c0)] at differential_generating_system_seven
  have differential_generating_system_2 := zero_free_polydisc_add mem_subfield_of_algebraic_sequence (one_le_pow₀ (by linarith)) ((le_abs_self _).trans (norm_bound_operator_action mem_subfield_of_algebraic_sequence ((Real.sq_sqrt q0).trans_le (differential_generating_system_seven.trans
    (zero_free_polydisc_mul mem_subfield_of_algebraic_sequence (nat_cast_le_pow_of_le le_rfl mem_subfield_of_algebraic_sequence) le_rfl (by positivity)))) le_rfl))
  rw [← hu, e1]
  refine ⟨v, fun a i => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h_loc_2974]
  refine (mul_le_mul_of_nonneg_left (exists_uniform_lattice_bound_1 p u _ exists_finite_level_representatives v (fun j => (quadratic_form_eq_neg_dot_product _ _).ge.trans ((r2 _).trans (zero_free_polydisc_mul mem_subfield_of_algebraic_sequence ((pow_le_pow_left₀
    (by positivity) differential_generating_system_2 _).trans_eq (pow_mul _ _ _).symm) ((quadratic_form_eq_neg_dot_product _ _).trans_le (((s.exists_dual_coordinate_expansion l).2 j).trans (pow_le_pow_left₀ (by linarith) v _)))
      ((quadratic_form_eq_neg_dot_product _ _).ge.trans' ((matrix_reduction_of_auxiliary_bounds s.1).dot_mul_vec_nonneg_of_mem _))))) a i) h_loc_2974.le).trans ((mul_left_comm _ _ _).trans_le ?_)
  exact zero_free_polydisc_mul mem_subfield_of_algebraic_sequence le_rfl ((le_abs_self _).trans (norm_bound_operator_action mem_subfield_of_algebraic_sequence card_orthogonal_set_le le_rfl)) (by positivity)
end finite_scale_index.analytic_on_complex_ball.G.I
