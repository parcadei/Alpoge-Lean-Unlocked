import P.ExistsCommonCoordinateIndexing_M27992
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.ModularMatrix_2
open Matrix Finset ArithmeticRepresentations NumberFieldPrimes
open E (Equ_100)
open W (aeval_eq_zero_iff_of_prime_relation)
section
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {v : Val K} {r r' b : ℝ} {g k : GL (Fin n) K}
end
section
variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q)
end
variable {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q c₁ C C' q₁ : ℕ} {s : AbelianUniformizationData_1 i c q} {τ : LocalModelCompatibility s}
theorem residue_set_of_intermediate_field [PolynomialMethods.T.Sc] (lim : paired_orbit_test_and_nontriviality) (exists_complex_point_of_maximal_ideal : finite_scale_index.finitary_prime_condition.T.subfield_generation_condition_2) (lie_102 : count_of_invariant_set_family) (ex : intermediate_field_matrix_condition_4) (prime_matrix_integrality : integral_field_condition) (exists_local_derivation_coordinates : finite_scale_index.finitary_prime_condition.T.polynomial_scale_condition) : finite_scale_index.finitary_prime_condition.T.scalar_field_descent_condition := by
  intro C₃ c c₁
  obtain ⟨C₀, exists_complex_point_of_maximal_ideal⟩ := exists_complex_point_of_maximal_ideal c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨_, exists_complex_point_of_maximal_ideal⟩ := exists_complex_point_of_maximal_ideal C C' hC
  refine ⟨C₃ + (C + 3 * C') * c₁ ^ 2, fun D D' i q s τ q₁ κ => ?_⟩
  replace exists_complex_point_of_maximal_ideal := exists_complex_point_of_maximal_ideal D D' i q s τ q₁ κ
  have h_loc_23634 := s.mul_ad_eq_zero_of_weights.1.fa.2.2.1
  choose Φ hΦ using fun l : IntegralFieldRealization => (ex _ _ _ _ _ κ.b h_loc_23634).1 _ (τ.v l).κ
  have M0 : 0 < κ.M ^ 3 := pow_pos κ.g.pos.2.1 3
  refine ⟨⟨⟨{X | ∃ A : transform_compatible D.n ℤ, A.map Int.cast = X ∧ ∀ l : IntegralFieldRealization, ∃ k, has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) 1 k.1 ∧ (Φ l k).1 ∈ κ.g.P l ∧
    SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (k.1.1 - finite_type_countable_fibre_relations _ A)}, ?_⟩, 1, Matrix.map_one _ Int.cast_zero Int.cast_one, fun l =>
      ⟨1, ⟨separating_identity, separating_identity⟩, by rw [map_one]; exact one_mem _, fun a b => by simp [finite_type_countable_fibre_relations]⟩⟩, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl, a⟩ ⟨B, rfl, b⟩
    refine ⟨A * B, Matrix.map_mul (f := Int.castRingHom _), fun l => ?_⟩
    obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := a l
    obtain ⟨k', k1', ad_inclusion_eq, h_arg_11510⟩ := b l
    refine ⟨k * k', one_mul (1 : ℝ) ▸ normalized_inverse_data_mul_2 shifted_commutator_sandwich_eq_zero k1' one_pos.le one_pos.le, by rw [map_mul]; exact mul_mem mul_106 ad_inclusion_eq, ?_⟩
    rw [show (k * k').1.1 - finite_type_countable_fibre_relations _ (A * B) = k.1.1 * (k'.1.1 - finite_type_countable_fibre_relations _ B) + (k.1.1 - finite_type_countable_fibre_relations _ A) * finite_type_countable_fibre_relations _ B by
      rw [show finite_type_countable_fibre_relations ℚ_[l] (A * B) = finite_type_countable_fibre_relations _ A * finite_type_countable_fibre_relations _ B from Matrix.map_mul (f := Int.castRingHom _), Subgroup.coe_mul, Units.val_mul]
      noncomm_ring]
    exact SeparatingLevelCoordinates.add (by simpa only [one_mul] using shifted_commutator_sandwich_eq_zero.1.mul h_arg_11510 one_pos.le (norm_nonneg _))
      (by simpa only [mul_one] using ad_mul_vec_eq_inclusion_mul_ad_mul_projection.mul (separating_coordinates_int_matrix B) (norm_nonneg _) one_pos.le)
  · rintro R r2 mul_pow_add_sq_le γ₀ hγ ⟨A, hA, a⟩ α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hα
    obtain ⟨coordinate_valuation, preserves_sum_symplectic_forms⟩ := (((prime_matrix_integrality D).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ₀, hγ, rfl⟩
    obtain ⟨γ₁, g1, g2, lift_compatibility_of_intertwining⟩ := admissible_polynomial_family_bounds κ.b prime_matrix_integrality ex h_loc_23634 coordinate_valuation
    obtain ⟨y, hy, γ, hγ, e⟩ := mul_pow_add_sq_le (γ₁⁻¹ * x) ⟨mul_mem (inv_mem g1) (r2 hx).1, fun l => by
      obtain ⟨k₀, p₀, p₁⟩ := (r2 hx).2 l
      obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := a l
      obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := (mem_congruence_subgroup_iff_1 (norm_nonneg _)).1 (preserves_sum_symplectic_forms l)
      have unit_equation_ratio_height_le : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (finite_type_countable_fibre_relations _ A - (admissible_polynomial_family_estimate l (exists_factorial_unit_threshold_of_std γ₀)).1) := fun a b => by
        obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ hA a b).symm
        change ‖((A a b : ℤ) : ℚ_[l]) - ((γ₀.1 a b : ℚ) : ℚ_[l])‖ ≤ _
        rw [Rat.cast_intCast, ← Int.cast_sub, hz, Int.cast_mul, norm_mul, Int.cast_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one z)
      have := height_parameter_estimate_1 κ.g l (mul_mem (inv_mem mul_106) p₀) (map_mem_bounded_family κ.b (fun k => (hΦ l k).1) (norm_nonneg _) (⟨_, map_zeta_ratio_inv_action⟩⁻¹ * k)
        ((mem_congruence_subgroup_iff_1 (norm_nonneg _)).2 ⟨Subtype.property _, one_mul (1 : ℝ) ▸ normalized_inverse_data_mul_2 ⟨determinant_product_equations_of_fintype.2, determinant_product_equations_of_fintype.1⟩ shifted_commutator_sandwich_eq_zero one_pos.le one_pos.le, by
          have := determinant_product_equations_of_fintype.2.mul (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.add unit_equation_ratio_height_le) one_pos.le (norm_nonneg _)
          rwa [one_mul, sub_add_sub_cancel, mul_sub, Units.inv_mul] at this⟩))
      rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        show (Φ l ⟨_, map_zeta_ratio_inv_action⟩).1 = admissible_polynomial_family_estimate l γ₁ from Units.ext ((hΦ l _).1.trans (lift_compatibility_of_intertwining l).1.symm)] at this
      exact ⟨_, mul_mem (inv_mem mul_106) p₀, by simpa [mul_assoc] using mul_mem this p₁⟩⟩
    refine ⟨_, mem_image_of_mem _ hy, γ⁻¹, inv_mem hγ, ?_⟩
    change _ * (exists_factorial_unit_threshold_of_std γ₀).1 = (exists_factorial_unit_threshold_of_std γ⁻¹).1 * _
    rw [map_inv, e, Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group
  intro Γ _ ρ exists_finite_level_representatives h
  choose ϱ li _ using fun l : IntegralFieldRealization => lim D Γ ρ l (τ.v l) exists_finite_level_representatives
  have exists_bounded_integer_kernel_generators : ∀ (l : IntegralFieldRealization) j, j ≤ (C + 3 * C') * q₁.factorization l → let H := (bounded_linear_family D.L (exists_homogeneous_polynomial_over_algebra l) (l.1 ^ j)⁻¹).comap (ϱ l)
      H.index ≠ 0 ∧ H.index ≤ l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) := fun l j hj => by
    obtain ⟨t, t1, t2⟩ := lie_102 _ D.L l 0 j
    have := exists_common_coordinate_indexing (ϱ l) _ t fun g => t2 _ (li l g).1.1 ((pow_zero (l.1 : ℝ)).symm ▸ ((mem_congruence_subgroup_iff_1 (norm_nonneg _)).1 (li l g).1).2.1)
    refine ⟨this.1, this.2.trans (t1.trans (Nat.pow_le_pow_right l.2.pos ?_))⟩
    rw [mul_zero, zero_add, mul_right_comm]
    exact Nat.mul_le_mul hj (Nat.pow_le_pow_left (scale_error_le_fourth_pow κ) 2)
  classical
  have key : ∀ l : IntegralFieldRealization, ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ (if l ∈ τ.𝓛 then C₃ else 1) *
      l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) ∧ ∀ g ∈ H, (Φ l ⟨_, (li l g).1.1⟩).1 ∈ κ.g.P l := fun l => by
    split_ifs with m
    · obtain ⟨a, b⟩ := h l m _ (li l)
      obtain ⟨a', b'⟩ := exists_bounded_integer_kernel_generators l (C * q₁.factorization l) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      exact ⟨_, Subgroup.index_inf_ne_zero a a', Subgroup.index_inf_le.trans (Nat.mul_le_mul b b'), fun g k =>
        exists_complex_point_of_maximal_ideal l m _ k.2 k.1 _ (Subtype.property _) (hΦ l _).1⟩
    · obtain ⟨a', b'⟩ := exists_bounded_integer_kernel_generators l (3 * κ.M.factorization l) (by nlinarith only [factorization_le_outside_bad_primes κ m, Nat.zero_le (C * q₁.factorization l)])
      exact ⟨_, a', b'.trans_eq (one_mul _).symm, fun g k => (κ.off l m).2.1 ▸
        map_mem_bounded_family κ.b (fun k => (hΦ l k).1) (by positivity) _ k⟩
  choose H h1 h2 h3 using key
  refine ⟨⨅ l : κ.g.T, H l, Subgroup.index_iInf_ne_zero fun l => h1 l, (Subgroup.index_iInf_le _).trans ?_, fun g m =>
    ⟨_, rfl, fun l => ?_⟩⟩
  · have is_compatible_lie_extension : 0 < i.N := s.hy.2.2.2.2.2.2.2.2.1.1
    obtain ⟨_, exists_monic_division_degree_bound⟩ := exists_local_derivation_coordinates 0
    rw [prod_coe_sort κ.g.T fun l => (H l).index]
    refine (prod_le_prod' fun l _ => h2 l).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_const, pow_add]
    refine Nat.mul_le_mul ((pow_le_span_bounded_monomials (truncated_cubic_coefficient_le le_rfl C₃) _).trans ?_) ((Nat.le_of_dvd (pow_pos κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1 _) (prod_prime_pow_dvd _ _ fun l _ => by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)).trans (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ ((pow_pos two_pos _).trans_le (exists_monic_division_degree_bound _ is_compatible_lie_extension).2)) _))
    rw [pow_mul']
    refine Nat.pow_le_pow_left (((Nat.pow_le_pow_right two_pos (card_le_card_of_injOn Subtype.val (fun l m => ?_)
      Subtype.val_injective.injOn)).trans (exists_monic_division_degree_bound _ is_compatible_lie_extension).2).trans (Nat.le_mul_of_pos_left _ κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1)) _
    obtain ⟨-, a, b, -⟩ := τ.pl l (mem_inter.1 m).2
    exact Nat.mem_primeFactors.2 ⟨l.2, (dvd_pow_self _ a.ne').trans b, is_compatible_lie_extension.ne'⟩
  by_cases t : l ∈ κ.g.T
  · exact ⟨_, ((mem_congruence_subgroup_iff_1 (norm_nonneg _)).1 (li l g).1).2.1, h3 l g (Subgroup.mem_iInf.1 m ⟨l, t⟩), (li l g).2 _ M0⟩
  · refine ⟨1, ⟨separating_identity, separating_identity⟩, by rw [map_one]; exact one_mem _, ?_⟩
    rw [Nat.cast_pow, norm_pow, isi_100 l κ.g.pos.2.1, Nat.factorization_eq_zero_of_not_dvd (mt (κ.g.pos.2.2.2 l).2 t), pow_zero,
      inv_one, one_pow, sub_eq_add_neg]
    exact separating_identity.add (separating_coordinates_neg (separating_coordinates_int_matrix _))
end finite_scale_index.finitary_prime_condition.ModularMatrix_2
