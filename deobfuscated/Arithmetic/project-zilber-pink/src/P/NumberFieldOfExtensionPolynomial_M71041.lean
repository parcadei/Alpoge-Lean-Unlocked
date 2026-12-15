import P.ValuationAevalLtOneIffSpecialize_M23889
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.UniformPowerMemTransformSet_M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix Polynomial
open scoped IntermediateField
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis pairing_condition_of_abs_det_le)
open N.IntermediateFieldIntegrality_2 (HeightGrowthBounds is_integral_nat_cast_complex_1)
variable {p n m l : ℕ} (e : Loc p)
theorem number_field_of_extension_polynomial (lb : growth_subalgebra.torus_translate_denominator_bound) (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : bounded_equivariant_orbit_data := fun D C g _ => by
  obtain ⟨c, -, lb⟩ := lb _ _ _ g.hH.1
  refine ⟨(4 * D.n + 1) * c + 1, by positivity, fun p _ e eg l Λ ϱ j hj E δ x N ⟨t1, t2, matrix_submodule_bound_combined⟩ it ne rk odd_box_size_mul_square homogeneous_relation_matrix hk fx => ?_⟩
  subst eg
  have σ := e.hH.1
  have hp := e.v.hp.1
  have lc : c < p := (Nat.le_mul_of_pos_left c (Nat.succ_pos _)).trans_lt (Nat.lt_of_succ_lt l)
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := inv_mem_and_mul_inv σ t1
  obtain ⟨is_compatible_lie_extension, h1, h2, -, ⟨A, hA⟩, -⟩ := K.weighted_pullback_self_iff.1 hk
  obtain ⟨S, hS⟩ := mulVec_surjective_iff_exists_right_inverse.1 ((LinearMap.range_eq_top (f := E.mulVecLin)).1
    (Submodule.eq_top_of_finrank_eq (rk.trans (Module.finrank_fin_fun ℂ).symm)))
  obtain ⟨η, -, hη, -⟩ := exists_algebraic_diagonal_data e.toLoc it.2
  have mixed_anticommutator_eq_scaled_delta : ϱ⁻¹ * E * (S * ϱ) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, hS, one_mul, add_le_mul_add_div]
  have frame_residual : diagonal η * ϱ⁻¹ = ϱ⁻¹ * e.C j := by rw [← hη, mul_assoc, r2, mul_one]
  have y2 : ϱ⁻¹ * E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ = diagonal η * (ϱ⁻¹ * E) := by
    rw [Matrix.mul_assoc, ← odd_box_size_mul_square, ← Matrix.mul_assoc, ← Matrix.mul_assoc, frame_residual]
  have h_le_4472 : ∀ P : ℚ[X], aeval δ P = 0 → ∀ i, aeval (η i) P = 0 := fun P z i =>
    (eval_map_algebraMap P _).symm.trans (eval_diagonal_root_of_aeval_eq_zero mixed_anticommutator_eq_scaled_delta y2 (exists_bounded_integral_polynomial z) i)
  have distinguished_value_2 : ∀ i, IsIntegral ℤ (N * η i) := fun i => ⟨_, A.charpoly_monic, by
    have := eval_diagonal_root_of_aeval_eq_zero (A := A.map (algebraMap ℤ ℂ)) (d := (N : ℂ) • η) mixed_anticommutator_eq_scaled_delta (by
      rw [diagonal_smul, Matrix.smul_mul, ← y2, ← Matrix.mul_smul]
      exact congrArg _ (Matrix.ext fun a b => by
        have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ hA a b)
        simpa [pairing_condition_of_abs_det_le] using this)) (aeval_self_charpoly _) i
    rwa [charpoly_map, eval_map] at this⟩
  have local_congruence_of_intertwining := minpoly.monic (Matrix.isIntegral δ)
  have exi_136 : growth_subalgebra.G e.H Λ (⊤ : Subring ℂ) ≤ growth_subalgebra.G e.H ⊤ ⊤ := by
    refine sup_le le_sup_left (Submonoid.closure_le.2 ?_)
    rintro _ ⟨i, a, -, b⟩
    exact Submonoid.mem_sup_right (Submonoid.subset_closure ⟨i, a, trivial, b⟩)
  have nm := (weighted_projectors_mul_inverse D x homogeneous_relation_matrix δ h2.1 ((isUnit_iff_isUnit_det δ).1 (IsUnit.of_mul_eq_one _ h1)).ne_zero fx).2.2.1
  obtain ⟨t, u1, mem_subfield_of_algebraic_sequence⟩ := lb ⊤ ℂ e.w.V ⟨_, (e.valuation_le_pow_of_mem_pow _).2 (by
      rw [map_inv₀, e.exists_fixed_tripotent_of_idempotent (hp.coprime_iff_not_dvd.2 (mt hp.dvd_factorial.1 lc.not_ge)).symm, inv_one]),
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩ _ (pow_mem (natCast_mem _ p) (Nat.log p ((2 * N) ^ (4 * D.n + 1))))
    _ it.2 (fun i o _ => by
      have n1 := ne i o
      rw [hη, diagonal_apply_eq] at n1 ⊢
      have := exists_prime_pow_multiple e.toLoc is_compatible_lie_extension n1 (distinguished_value_2 i) δ.charpoly_monic (h_le_4472 _ (aeval_self_charpoly δ) i) fun τ => nm _ (local_congruence_of_intertwining.mem_rootSet.2
        ((aeval_algHom_apply τ.toRingHom.toRatAlgHom _ _).trans (by rw [h_le_4472 _ (minpoly.aeval ℚ δ), map_zero])))
      rwa [charpoly_natDegree_eq_dim, Fintype.card_fin] at this)
    _ (exi_136 r1) (e.C j)
    (map_mem_growth_subalgebra two_ne_zero.isUnit e.K.subtype (fun _ h => h) hj) (by rw [hη, frame_residual])
  obtain ⟨d, d₀, rfl, v1, v2⟩ := exists_algebraic_diagonal_data e.toLoc u1
  have z : ∀ i, d i * d₀ i ≠ 0 := fun i => e.v.ν.ne_zero_iff.1 ((v2 i).2.trans_ne one_ne_zero)
  have exists_uniform_adjoint_residual_bound : ∀ d : complex_coordinate_condition e.s.N ℂ, (∀ i, d i ≠ 0) → (diagonal d)⁻¹ = diagonal fun i => (d i)⁻¹ := fun d h => inv_eq_right_inv (by
    rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun i => mul_inv_cancel₀ (h i)))
  have m0 : diagonal d₀ ∈ growth_subalgebra.G e.H Λ ⊤ := Submonoid.mem_sup_left (v1 (.id ℂ))
  refine ⟨ϱ * diagonal d₀, Nat.log p ((2 * N) ^ (4 * D.n + 1)) * c, ⟨mul_mem t1 m0, fun i j => by
    rw [mul_diagonal]; exact (t2 i j).mul (v2 j).1, fun τ h => ?_⟩, fun g h => ⟨h.1, ?_⟩, ?_, fun i j => ?_⟩
  · obtain ⟨a, b⟩ := matrix_submodule_bound_combined τ h
    rw [Matrix.mul_inv_rev, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    refine ⟨mul_mem (inv_mem_and_mul_inv σ m0).1 (mul_mem a (Submonoid.mem_sup_left (v1 τ))), fun j o => (b j o).imp fun i k i' n => ?_⟩
    rw [exists_uniform_adjoint_residual_bound _ fun i => right_ne_zero_of_mul (z i), diagonal_mul, diagonal_map (map_zero τ), mul_diagonal, k i' n, zero_mul, mul_zero]
  · obtain ⟨d', -, k, -⟩ := exists_algebraic_diagonal_data e.toLoc h.2
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc _ ϱ⁻¹, mul_assoc _ _ ϱ, k, mul_assoc, (commute_diagonal d' d₀).eq, ← mul_assoc,
      (inv_mem_and_mul_inv σ m0).2.2, one_mul, ← k]
    exact h.2
  · rw [pow_mul]
    refine ((Nat.pow_le_pow_left ((Nat.pow_log_le_self p (by positivity)).trans (Nat.pow_le_pow_left ((mul_comm _ _).trans_le
      (Nat.mul_le_mul_left N hp.two_le)) _)) c).trans_eq (pow_mul _ _ _).symm).trans
      (Nat.pow_le_pow_right (mul_pos is_compatible_lie_extension hp.pos) (Nat.le_succ _))
  · have := (e.valuation_le_pow_of_mem_pow _).1 (mem_subfield_of_algebraic_sequence i j).2
    rw [Matrix.mul_inv_rev, inv_eq_left_inv r2, exists_uniform_adjoint_residual_bound _ fun i => left_ne_zero_of_mul (z i), mul_diagonal, ← pow_mul, map_mul, map_pow,
      e.v.hp.2, inv_pow, inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) _), mul_one, ← mul_one (e.v.ν _), ← (v2 j).2, ← map_mul,
      mul_assoc, inv_mul_cancel_left₀ (left_ne_zero_of_mul (z j))] at this
    rwa [mul_diagonal]
end finite_scale_index.RankedValueSpace.B
