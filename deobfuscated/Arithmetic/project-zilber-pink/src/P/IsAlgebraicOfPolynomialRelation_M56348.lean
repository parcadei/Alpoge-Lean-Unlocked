import P.NormSqMulPowLeSumOfSquares_M43680
import P.EvalAddEqMul_M59845
import P.UniformizedTorsionSubgroup_M90350
import P.ExistsBoxDivisorOfRationalSpan_M32496
import P.EvalAddEqMul_M43675
import P.AdditionLawSubstitutionBound_M59653
import P.EmbeddingNormBoundOfGaloisBounds_M46177

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField is_admissible_matrix.galois_equivariant_correspondence_growth
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator exists_bounded_radical_certificate mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization EvenAutomorphicFunctionConditions GeneratedDegreeBound Std theta_transformation_law_3 mat_110 IsRat pairing_condition_of_abs_det_le exists_positive_trace_ratio period_endomorphism_algebra projective_point_field_condition dist_le_of_rare_residue_error)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

theorem norm_q_param_1 (t : ℝ) : ‖MatrixSubmoduleGeometry.eval_product_coeff_relation t‖ = 1 := by simp [MatrixSubmoduleGeometry.eval_product_coeff_relation, norm_exp]
theorem exists_exponent_sub_ne_zero (t : ℝ) : MatrixSubmoduleGeometry.eval_product_coeff_relation t ≠ 0 := exp_ne_zero _
theorem product_coefficient_zero : MatrixSubmoduleGeometry.eval_product_coeff_relation 0 = 1 := by simp [MatrixSubmoduleGeometry.eval_product_coeff_relation]
theorem period_uniformization_comp (y z : ι → ℝ) (f : (ι → ℝ) → ℂ) : PeriodUniformization E y (PeriodUniformization E z f) = MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E z y / 2) • PeriodUniformization E (y + z) f :=
  (MatrixSubmoduleGeometry.uniform_lie_comparison_holds ι E 0).1 y z f
omit [Fintype ι] [DecidableEq ι] in
theorem reduce_vector_add (N : ℕ) (x y : ι → ℤ) : exists_fraction_of_adjoin_eq N (x + y) = exists_fraction_of_adjoin_eq N x + exists_fraction_of_adjoin_eq N y := funext fun i => by simp [exists_fraction_of_adjoin_eq, add_div]
omit [Fintype ι] [DecidableEq ι] in
theorem normalize_nsmul {N : ℕ} (h : 0 < N) (M : ℕ) (x : ι → ℤ) : exists_fraction_of_adjoin_eq (N * M) (N • x) = exists_fraction_of_adjoin_eq M x := funext fun i => by
  simp [exists_fraction_of_adjoin_eq, mul_div_mul_left _ _ (show (N : ℝ) ≠ 0 by positivity)]
omit [Fintype ι] [DecidableEq ι] in
theorem is_algebraic_of_polynomial_relation (x : ι → ℤ) : exists_fraction_of_adjoin_eq 1 x = mixed_monomial_coordinate x := funext fun i => by simp [exists_fraction_of_adjoin_eq, mixed_monomial_coordinate]
omit [Fintype ι] [DecidableEq ι] in
theorem normalize_nat_smul_eq_cast {N : ℕ} (h : 0 < N) (x : ι → ℤ) : exists_fraction_of_adjoin_eq N (N • x) = mixed_monomial_coordinate x := by rw [← is_algebraic_of_polynomial_relation, ← normalize_nsmul h 1, mul_one]
omit [DecidableEq ι] in
theorem quadratic_form_orthogonal_sum {N : ℕ} {σ : ℂ → ℂ} {u w c} (H : theta_transformation_law_1 E θ N σ u w c) (a b : ι → ℤ) :
    σ (MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N a) (exists_fraction_of_adjoin_eq N b) / 2)) = MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N (u *ᵥ a)) (exists_fraction_of_adjoin_eq N (u *ᵥ b)) / 2) := by
  simpa only [is_admissible_matrix.eval_product_coeff_relation, MatrixSubmoduleGeometry.eval_product_coeff_relation, ofReal_div, ofReal_ofNat] using H.2 a b
omit [DecidableEq ι] in
theorem valuation_polynomial_smul (y : ι → ℝ) (s : ℂ) : PeriodUniformization E y (s • θ) = s • PeriodUniformization E y θ := funext fun p => mul_left_comm _ _ _
omit [DecidableEq ι] in
theorem period_block_identities (E : Matrix ι ι ℤ) (N : ℕ) (a b : ι → ℤ) :
    MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N a) (exists_fraction_of_adjoin_eq N b) / 2) = exp (2 * Real.pi * I / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N a) (exists_fraction_of_adjoin_eq N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [exists_integral_adjoint_separator, exists_fraction_of_adjoin_eq, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← exp_int_mul, this, MatrixSubmoduleGeometry.eval_product_coeff_relation]
  congr 1
  push_cast
  ring

omit [DecidableEq ι] in
theorem separator_congr_of_residue_eq {N : ℕ} (h : 0 < N) {a a' b b' : ι → ℤ} (ha : dist_le_of_rare_residue_error N a = dist_le_of_rare_residue_error N a') (hb : dist_le_of_rare_residue_error N b = dist_le_of_rare_residue_error N b') :
    MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N a) (exists_fraction_of_adjoin_eq N b) / 2) = MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N a') (exists_fraction_of_adjoin_eq N b') / 2) := by
  have z := isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
  rw [period_block_identities, period_block_identities, ← div_eq_one_iff_eq (zpow_ne_zero _ (exp_ne_zero _)), ← zpow_sub₀ (exp_ne_zero _),
    z.zpow_eq_one_iff_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have e : ∀ a : ι → ℤ, ∀ i, (a i : ZMod (2 * N ^ 2)) = dist_le_of_rare_residue_error N a i := fun _ _ => rfl
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, e, ha, hb]

theorem translated_fraction_normalization (T : EvenAutomorphicFunctionConditions E J θ) {N : ℕ} (h : 0 < N) (a l : ι → ℤ) :
    ∃ z : ℂ, z ^ (2 * N) = 1 ∧ PeriodUniformization E (exists_fraction_of_adjoin_eq N a) θ = z • PeriodUniformization E (exists_fraction_of_adjoin_eq N (a + N • l)) θ := by
  have p := MatrixSubmoduleGeometry.D.phase_pow_eq_one_2 E one_pos h l a
  have e := period_uniformization_comp (E := E) (exists_fraction_of_adjoin_eq N a) (mixed_monomial_coordinate l) θ
  rw [reduce_vector_add, normalize_nat_smul_eq_cast h]
  rw [one_mul, is_algebraic_of_polynomial_relation] at p
  obtain t | t := T.eve_101 l <;> rw [t] at e
  · exact ⟨_, p, e⟩
  · exact ⟨_, ((even_two_mul N).neg_pow _).trans p, by rw [neg_smul, ← e, ← neg_one_smul ℂ θ, valuation_polynomial_smul]; simp⟩

theorem uniformization_eq_scalar_mul_lift (T : EvenAutomorphicFunctionConditions E J θ) {N : ℕ} (h : 0 < N) (a : ι → ℤ) :
    ∃ (z : ℂ) (c : ι → Fin N), z ^ (2 * N) = 1 ∧ ∀ p, PeriodUniformization E (exists_fraction_of_adjoin_eq N a) θ p = z * is_algebraic_of_mem_adjoin_1 E θ N p c := by
  have : ∀ i, ∃ (c : Fin N) (m : ℤ), a i + N * m = (c : ℕ) := fun i => by
    have := Int.emod_nonneg (a i) (show (N : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos (a i) (show (0 : ℤ) < N by omega)
    exact ⟨⟨(a i % N).toNat, by omega⟩, -(a i / N), by rw [Int.toNat_of_nonneg (by omega), Int.emod_def]; ring⟩
  choose c m hc using this
  obtain ⟨z, map_zeta_ratio_inv_action, e⟩ := translated_fraction_normalization T h a m
  exact ⟨z, c, map_zeta_ratio_inv_action, fun p => by rw [e, is_algebraic_of_mem_adjoin_1, ← funext hc]; rfl⟩

theorem period_uniformization_eq (T : EvenAutomorphicFunctionConditions E J θ) {N : ℕ} (h : 0 < N) {a a' : ι → ℤ} (ha : dist_le_of_rare_residue_error N a = dist_le_of_rare_residue_error N a') :
    PeriodUniformization E (exists_fraction_of_adjoin_eq N a) θ = PeriodUniformization E (exists_fraction_of_adjoin_eq N a') θ := by
  choose m hm using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun ha i)
  have e0 : PeriodUniformization E (mixed_monomial_coordinate (N • m)) (PeriodUniformization E (mixed_monomial_coordinate (N • m)) θ) = θ := by
    obtain t | t := T.eve_101 (N • m) <;> rw [t]
    exacts [t, by rw [← neg_one_smul ℂ θ, valuation_polynomial_smul, t]; simp]
  have e1 : mixed_monomial_coordinate (N • m) = exists_fraction_of_adjoin_eq N (N • N • m) := by rw [← is_algebraic_of_polynomial_relation, ← normalize_nsmul h, mul_one]
  have r : ∀ b, MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N (N • N • m + N • N • m)) (exists_fraction_of_adjoin_eq N b) / 2) = 1 := fun b => by
    rw [separator_congr_of_residue_eq h (a' := 0) (funext fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨-m i, by simp; ring⟩) rfl,
      period_block_identities, zero_dotProduct, zpow_zero]
  have s : exists_integral_adjoint_separator E (mixed_monomial_coordinate (N • m)) (mixed_monomial_coordinate (N • m)) = 0 := by
    have : (E.map (Int.cast : ℤ → ℝ))ᵀ = -E.map Int.cast := by rw [← transpose_map, T.cont_diff_and_polynomial_of_linear_generators.ad_kernel_stable, Matrix.map_neg _ Int.cast_neg]
    rw [← add_self_eq_zero]
    nth_rw 1 [exists_integral_adjoint_separator, dotProduct_mulVec, ← mulVec_transpose, this, neg_mulVec, dotProduct_comm, dotProduct_neg]
    exact neg_add_cancel _
  rw [period_uniformization_comp, s, zero_div, product_coefficient_zero, one_smul, e1, ← reduce_vector_add] at e0
  conv_lhs => rw [← e0, period_uniformization_comp, r, one_smul, ← reduce_vector_add]
  congr 2
  ext i
  have := hm i
  simp only [Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  push_cast at this
  linear_combination -this

theorem map_root_of_unity_eq_one_1 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {z : ℂ} {n : ℕ} (h : n ≠ 0)
    (hz : z ^ n = 1) : ν z = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le h).1 ((map_pow _ _ _).symm.trans ((congrArg _ hz).trans (map_one _)))

theorem root_value_le_of_monic {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {y : κ' → ℂ}
    (h : ∀ i, ∃ (z : ℂ) (n : ℕ) (j : κ'), n ≠ 0 ∧ z ^ n = 1 ∧ x i = z * y j) : Le 0 x y := fun Γ _ ν t _ => by
  rw [pow_zero, one_mul]
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨z, n, j, n0, map_zeta_ratio_inv_action, e⟩ := h i
  rw [e, map_mul, map_root_of_unity_eq_one_1 ν n0 map_zeta_ratio_inv_action, one_mul]
  exact Finset.le_sup (f := fun i => ν (y i)) (Finset.mem_univ j)

theorem exists_nonzero_dependent_rescaling {κ : Type} [Fintype κ] {x : κ → ℂ} (h : NaturalScalarFamilyCondition x) : x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ is_dependent_over_set (s • x) := by
  obtain ⟨t, K, _, y, s, s0, frame_residual, e, -⟩ := h
  refine ⟨fun h => frame_residual (funext fun i => Subtype.ext ((mul_eq_zero.1 ((e i).symm.trans (congrFun h i))).resolve_left s0)),
    s⁻¹, inv_ne_zero s0, fun i => ?_⟩
  rw [Pi.smul_apply, e, smul_eq_mul, inv_mul_cancel_left₀ s0]
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (y i))

theorem exists_galois_lift_subgroup (k K : Equ_100) [NumberField k] [NumberField K] [IsGalois ℚ K] (le : k ≤ K) {A : Type} [Group A] [Finite A]
    (S : Submonoid ((K ≃ₐ[ℚ] K) × A)) (h : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, x.1 ∈ k → σ x = x) → ∃ a, (σ, a) ∈ S) :
    ∃ G : Subgroup ((K ≃ₐ[ℚ] K) × A), (∀ γ ∈ G, γ ∈ S) ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp G.subtype).range := by
  refine ⟨⟨S, fun {x} hx => Submonoid.powers_le.2 hx
    ((isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers x)))⟩, fun _ h => h, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ (IntermediateField.restrict le) K,
    ← (IntermediateField.restrictAlgEquiv le).toLinearEquiv.finrank_eq, ← IsGalois.card_fixingSubgroup_eq_finrank]
  refine Nat.mul_le_mul_left _ (Subgroup.card_le_of_le fun σ hσ => ?_)
  obtain ⟨a, ha⟩ := h σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict le x).2 hx⟩
  exact ⟨⟨_, ha⟩, rfl⟩

end is_admissible_matrix.complex_span_of_rational_vectors
