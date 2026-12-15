import P.AnalyticAtMatrixOf_M58825
import P.PolynomialBoundCondition_M68205
import P.FinitePolynomialSystemEstimate_M86796
import P.EvalWeightedHomogeneousScale_M57492
set_option autoImplicit false
noncomputable section
section
namespace SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1
open MvPolynomial
theorem growth_step_le_pow {m C C' a e : ℕ} (he : e ≤ 64) (ha : a ≤ 2 * C + 5) (h : C' ≤ (512 * 64 ^ m * (e * C + 1)) ^ m) :
    a * C' * e + 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ (m + 1) := by
  have p : 1 ≤ 64 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 512 * 64 ^ m * (e * C + 1) ≤ 512 * 64 ^ (m + 1) * (C + 1) := by
    rw [pow_succ, mul_assoc, mul_assoc, mul_assoc]
    gcongr
    nlinarith
  have h2 := h.trans (Nat.pow_le_pow_left h1 m)
  have h3 : 320 * (C + 1) + 1 ≤ 512 * 64 ^ (m + 1) * (C + 1) := by rw [pow_succ]; nlinarith
  have h4 : 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ m := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ (512 * 64 ^ (m + 1) * (C + 1))]
  generalize (512 * 64 ^ (m + 1) * (C + 1)) ^ m = V at h2 h4
  have h5 : a * C' * e ≤ 5 * (C + 1) * V * 64 := by gcongr; omega
  nlinarith [Nat.mul_le_mul_left V h3]
theorem polynomial_specialization_of_integral_hypotheses (h1 : scaled_corrections_mem_valuation_subring) (hS : binary_polynomial_valuation_compatibility) (h0 : integral_differential_tensor_lattice) (h4 : valuation_absolute_value_bound_2) : ∃ e : ℕ, e ≤ 64 ∧ ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → ZeroFreePolydisc f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (coordinate_values : Fin m → L)
      (ev : divisor_section_space_1 T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → ProjectiveImageCriterion S' X Z T coordinate_values ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), ProjectiveImageCriterion S (X ^ e) Z T ξ ev N' := by
  have p2 := PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.add PolynomialMatrix_4.period_lattice.analytic_at_matrix_of
  have pr : PolynomialMatrix_4.period_lattice _ fun X => definable_coordinate_bounds (X + X) := ((((((PolynomialMatrix_4.period_lattice.const 2).mul p2).mul p2).add p2).add (PolynomialMatrix_4.period_lattice.const 1)).add
    (p2.mul ((p2.mul p2).add p2))).add p2
  obtain ⟨e, e₁, he⟩ := PolynomialMatrix_4.period_lattice.ex <| (pr.add (p2.mul p2)).add ((PolynomialMatrix_4.period_lattice.const 8).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of)
  refine ⟨e, by rw [e₁]; decide, fun m F _ _ _ S f Y pair_eq_code_of_equality hf hS0 => ?_⟩
  clear e₁ pr
  obtain ⟨c, N₁, Q, is_compatible_lie_extension, hc, nd, lift_radius, lc, hQ, h_arg_2501⟩ := finite_polynomial_system_estimate h1 hS pair_eq_code_of_equality hf
  refine ⟨fun j => c 0 * S j.succ - c j.succ * S 0, fun σ L _ _ _ _ T coordinate_values ev N X Z log_product_ratio_le_matrix_bound h_loc_3287 M => ?_⟩
  have he : definable_coordinate_bounds (X + X) + (X + X) * (X + X) + 8 * X ≤ X ^ e := he X log_product_ratio_le_matrix_bound
  refine ⟨by omega, ?_⟩
  have total_degree_X_and_coeff_le_one : ∀ i, c i ≤ 2 ^ X := fun i => padic_conjugate_estimate (hc i).2 (by omega)
  have c0 : (c 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  have h_loc_2249 : (c 0 : F) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  obtain ⟨w, wei_121, tez_100⟩ : ∃ w : Fin (m + 1) → L, w 0 = 0 ∧ ∀ j : Fin m, c 0 * w j.succ = coordinate_values j :=
    ⟨Fin.cons 0 fun j => coordinate_values j / c 0, rfl, fun j => mul_div_cancel₀ _ c0⟩
  have h_loc_2383 : 0 < N * c 0 := Nat.mul_pos M.pos (hc 0).1
  have hν := finite_span_pow_mul_and_finrank_le M.le (total_degree_X_and_coeff_le_one 0)
  have hw : ∀ i, BoundedAlgebraicInteger T ((N * c 0 : ℕ) * w i) (X + X) := Fin.cases (by rw [wei_121, mul_zero]; exact bounded_algebraic_integer_zero) fun j => by
    rw [Nat.cast_mul, mul_assoc, tez_100]; exact bounded_algebraic_integer_mono (M.hs j) (Nat.le_add_right _ _)
  have exists_homogeneous_auxiliary_family : ∀ i, w i ∈ divisor_section_space_1 T := fun i => mem_section_of_nat_mul_mem h_loc_2383 (hw i).matrix_relation_of_mem
  have valuation_le_pow_of_mem_pow : ∀ i, val ev (w i) + c i * (S 0 / c 0) = S i := Fin.cases (by rw [wei_121, place_val_zero]; field_simp; simp) fun j => by
    have := M.eval_eq_quadratic_remainder j
    rw [← tez_100, residue_congr_mul ev (natCast_mem _ _) (exists_homogeneous_auxiliary_family _), val_nat_cast] at this
    field_simp
    linear_combination this
  obtain ⟨p, pm, pd, pc, valuation_bound_polynomial_eval⟩ := exists_polynomial_with_coeff w (s := 0) nd lc is_compatible_lie_extension (by simp)
  simp only [map_zero, Polynomial.coeff_zero, sub_zero] at pc
  obtain ⟨t, exists_uniform_fixed_space_bounds, ht, filtered_prime_power_condition⟩ := (h0 σ L T M.basis F).2 ev p (S 0 / c 0) pm
    (fun k => pc k ▸ mul_mem (aeval_mem_of_integral_coeffs _ exists_homogeneous_auxiliary_family _) (rat_cast_mem T _)) (by
      have a := h_arg_2501 F (fun i => val ev (w i)) (S 0 / c 0)
      simp only [valuation_le_pow_of_mem_pow] at a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (nd.trans pd.symm).le))] at a
      have b := congrArg (· * (((N₁ : ℚ)⁻¹ : ℚ) : F)) (a.trans hS0)
      simp only [Finset.sum_mul, zero_mul] at b
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) b
      rw [pc, residue_congr_mul ev (aeval_mem_of_integral_coeffs _ exists_homogeneous_auxiliary_family _) (rat_cast_mem T _), place_aeval ev exists_homogeneous_auxiliary_family, val_rat_cast, Polynomial.coeff_map, eval_int_eq_aeval]
      ring)
  have hQ' : ∀ k, ZeroFreePolydisc (Q.coeff k) (X + X) := fun k => closed_projective_embedding_mono (hQ k) (by omega)
  have hr := scaled_correction_lift h1 h4 M.basis nd (by omega) lc is_compatible_lie_extension hQ' h_loc_2383 hν hw bounded_algebraic_integer_zero (by simp) ((valuation_bound_polynomial_eval t).1 ht)
  have hA := pow_mul_le_two_pow hν (nat_abs_le_of_constant_bound (lc ▸ hQ' _))
  have exists_preimage_of_mem_degree_zero : 0 < (N * c 0) ^ (X + X) * N₁.natAbs := Nat.mul_pos (pow_pos h_loc_2383 _) (Int.natAbs_pos.2 is_compatible_lie_extension)
  generalize (N * c 0) ^ (X + X) * N₁.natAbs = A at hr hA exists_preimage_of_mem_degree_zero
  have sq : (X + X) * (X + X) = 4 * (X * X) := by ring
  refine ⟨fun i => w i + c i * t, N * c 0 * A, M.basis, Nat.mul_pos h_loc_2383 exists_preimage_of_mem_degree_zero, padic_conjugate_estimate (finite_span_pow_mul_and_finrank_le hν hA) (by omega), fun i => ?_,
    fun i => ?_, fun j => ?_, (algebraic_of_affine_coordinates _ ?_).2, M.indep⟩
  · have e1 : ((N * c 0 * A : ℕ) : L) * (w i + c i * t) =
        A * ((N * c 0 : ℕ) * w i) + (N * c 0 * c i : ℕ) * (A * t) := by push_cast; ring
    rw [e1]
    exact bounded_algebraic_integer_mono (bounded_algebraic_integer_add (Y := definable_coordinate_bounds (X + X) + (X + X) * (X + X) + 4 * X) (bounded_algebraic_integer_mono (bounded_algebraic_integer_mul (bounded_algebraic_integer_nat hA) (hw i)) (by omega))
      (bounded_algebraic_integer_mono (bounded_algebraic_integer_mul (bounded_algebraic_integer_nat (finite_span_pow_mul_and_finrank_le hν (total_degree_X_and_coeff_le_one i))) hr) (by omega))) (by omega)
  · rw [has_value_at_add ev (exists_homogeneous_auxiliary_family i) (mul_mem (natCast_mem _ _) exists_uniform_fixed_space_bounds), residue_congr_mul ev (natCast_mem _ _) exists_uniform_fixed_space_bounds, val_nat_cast, filtered_prime_power_condition, valuation_le_pow_of_mem_pow]
  · obtain ⟨G, hG, h_loc_16674⟩ := M.poly j
    have deformed_anticommutator : (X + 1 + 1) * X = X * X + 2 * X := by ring
    refine ⟨_, closed_projective_embedding_mono (zero_free_polydisc_aeval hG fun i => bounded_linear_binomial (total_degree_X_and_coeff_le_one 0) (total_degree_X_and_coeff_le_one i.succ) i.succ 0) (by omega), ?_⟩
    rw [comp_aeval_apply, ← h_loc_16674]
    congr 2
    funext i
    simp [wei_121, ← tez_100]
    ring
  · have al : Algebra.IsAlgebraic (matrix_submodule T) L := M.basis.isAlgebraic_field
    have := finite_dimensional_adjoin_finite (K := matrix_submodule T) coordinate_values
    have h_mem_747 : ∀ i, w i ∈ IntermediateField.adjoin (matrix_submodule T) (Set.range coordinate_values) :=
      Fin.cases (wei_121 ▸ zero_mem _) fun j => by
        rw [eq_div_of_mul_eq c0 ((mul_comm _ _).trans (tez_100 j))]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (natCast_mem _ _)
    have r1 := adjoin_bound_of_root (K := IntermediateField.adjoin (matrix_submodule T) (Set.range coordinate_values)) pm.ne_zero (fun k => by
      rw [range_intermediate_field_map, pc]; exact mul_mem (aeval_mem_of_integral_coeffs _ h_mem_747 _) (SubfieldClass.ratCast_mem _ _)) ht
    rw [range_intermediate_field_map] at r1
    refine ((quotient_coordinate_adjoin _).trans r1).mono subset_rfl (mem_valuation_subring_of_mem_adjoin (E := (IntermediateField.adjoin _ {t}).toSubfield)
      (fun a => IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ a⟩ :
        IntermediateField.adjoin (matrix_submodule T) (Set.range coordinate_values))) (Set.range_subset_iff.2 fun i => add_mem
        (IntermediateField.algebraMap_mem _ (⟨w i, h_mem_747 i⟩ : IntermediateField.adjoin (matrix_submodule T) (Set.range coordinate_values)))
        (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ t))))
      ((Nat.mul_le_mul (show p.natDegree ≤ X by omega) M.rank).trans (by omega))
theorem exists_integral_descent_data (h1 : scaled_corrections_mem_valuation_subring) (hS : binary_polynomial_valuation_compatibility) (h0 : integral_differential_tensor_lattice) (h4 : valuation_absolute_value_bound_2) : ∀ m C : ℕ, ∃ C' : ℕ, C' ≤ (512 * 64 ^ m * (C + 1)) ^ m ∧
    ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
    2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
      (ev : divisor_section_space_1 T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ProjectiveImageCriterion S X (X ^ C) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := polynomial_specialization_of_integral_hypotheses h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, by simp, fun F _ _ _ S P BinaryPolynomial_1 => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top h0 S (Z := P ^ C) BinaryPolynomial_1 fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', b₁, ih⟩ := ih (e * C)
    have period_field_value : PolynomialMatrix_4.period_lattice C fun P => P ^ C := fun _ _ => le_rfl
    obtain ⟨a, e₁, ha⟩ := PolynomialMatrix_4.period_lattice.ex <| (((period_field_value.add (PolynomialMatrix_4.period_lattice.const 2)).mul period_field_value).add period_field_value).add PolynomialMatrix_4.period_lattice.analytic_at_matrix_of
    refine ⟨a * C' * e + 1, growth_step_le_pow b₀ (by omega) b₁, fun F _ _ _ S P BinaryPolynomial_1 => ?_⟩
    clear e₁ b₁
    by_cases h : Indep S (P ^ C)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top h0 S BinaryPolynomial_1 h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, Nat.le_self_pow (by omega) P, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, pair_eq_code_of_equality⟩ := h
    obtain ⟨S', st⟩ := st m F S f _ pair_eq_code_of_equality hf e0
    have ha : (P ^ C + 2) * P ^ C + P ^ C + P ≤ P ^ a := ha P BinaryPolynomial_1
    obtain ⟨r, X, L, _, _, _, T, coordinate_values, ev, N, matrix_map_mul_1, homogeneous_component_function, MatrixNorm_1, M⟩ := ih F S' (P ^ a) (by omega)
    obtain ⟨h_loc_5076, ξ, N', M'⟩ := st _ L T coordinate_values ev N X _ (by omega) (by omega) M
    rw [pow_mul] at M'
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, by omega, ?_, M'⟩
    refine (Nat.pow_le_pow_left MatrixNorm_1 e).trans ?_
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
theorem field_condition_of_tensor_bounds (h1 : scaled_corrections_mem_valuation_subring) (hS : binary_polynomial_valuation_compatibility) (h0 : integral_differential_tensor_lattice) (h4 : valuation_absolute_value_bound_2) : projective_image_with_power_bounds := fun m C R₀ hR hm₀ hC₀ =>
  let ⟨C', b, h⟩ := exists_integral_descent_data h1 hS h0 h4 m C
  ⟨C', b.trans (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hm₀)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hC₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), h⟩
end SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1
end

section
namespace SiegelGeometry.scalar_extension_condition_1
open Polynomial
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}
theorem polynomial_condition_of_semiconjugacy (p1 : scaled_corrections_mem_valuation_subring) (sh : binary_polynomial_valuation_compatibility) (h3 : binary_cubic_covariant) (abv_100 : binary_polynomial_absolute_value_condition) (semiconj_complexify_pow : projective_image_with_power_bounds) : integer_witness_or_projective_image := by
  intro m C R₀ hR hm₀ hC₀
  let transformed_component : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let spec_sup_to_inverse : ℕ → ℕ := fun X => 8 * (transformed_component X * transformed_component X)
  obtain ⟨c, b₀, hc⟩ : ∃ c, c ≤ R₀ ∧ ∀ W, 2 ≤ W → (fun X => 4 * (spec_sup_to_inverse X * X) + 4 * (X * transformed_component X) + 4 * transformed_component X) W ≤ W ^ c := by
    have indexed_univariate_polynomial := PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of
    have extend_rational_matrix_algebra : PolynomialMatrix_4.period_lattice _ transformed_component := (((((indexed_univariate_polynomial.add (PolynomialMatrix_4.period_lattice.const 2)).mul indexed_univariate_polynomial).add ((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.add (PolynomialMatrix_4.period_lattice.const 1)).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of)).add indexed_univariate_polynomial).add
      PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).add (PolynomialMatrix_4.period_lattice.const 3)
    refine ⟨_, ?_, (((PolynomialMatrix_4.period_lattice.const 4).mul (((PolynomialMatrix_4.period_lattice.const 8).mul (extend_rational_matrix_algebra.mul extend_rational_matrix_algebra)).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of)).add ((PolynomialMatrix_4.period_lattice.const 4).mul (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.mul extend_rational_matrix_algebra))).add
      ((PolynomialMatrix_4.period_lattice.const 4).mul extend_rational_matrix_algebra)⟩
    exact le_trans (by decide) hR
  obtain ⟨C', b₁, semiconj_complexify_pow⟩ := semiconj_complexify_pow m (c * (C + 1)) _ (hR.E 1) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hm₀) (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 b₀)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hC₀)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done))
  rw [PolynomialMatrix_4.exp_iterate_add] at b₁
  refine ⟨C' * c, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 4 b₀)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 4) b₁)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 4) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), ?_⟩
  clear b₁
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, matrix_map_mul_1, homogeneous_component_function, MatrixNorm_1, M⟩ := semiconj_complexify_pow F S P hP
  have hc : 4 * (spec_sup_to_inverse X * X) + 4 * (X * transformed_component X) + 4 * transformed_component X ≤ X ^ c := hc X (by omega)
  have weierstrass_aux_coordinates : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left MatrixNorm_1 c
  have hA : transformed_component X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : spec_sup_to_inverse X = 8 * (transformed_component X * transformed_component X) := rfl
  generalize transformed_component X = A at *
  have := M.basis.isAlgebraic_field
  choose IndependentResidueFamily product_coordinate_model_of_automorphic_norm h_loc_16674 using M.poly
  have h_mem_1825 : ∀ i, ξ i ∈ divisor_section_space_1 T := fun i => mem_divisor_space_of_nat_mul_mem M.pos (M.hs i).matrix_relation_of_mem
  have : FiniteDimensional (matrix_submodule T) (IntermediateField.adjoin (matrix_submodule T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : finrank_adjoin_le_card_of_galois_labels T (N * ξ i₀) ≤ X := (minpoly_degree_le_finrank (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (matrix_submodule T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, valuation_bound_polynomial_eval, zero_free_polydisc_iff_ring_bifiltration⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have zero_free_polydisc_iff_ring_bifiltration : ∀ k, ClosedProjectiveEmbedding (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (zero_free_polydisc_iff_ring_bifiltration X _ (ist_100 X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((has_normalized_inverse_data.exists_rescaled_parameter_bounds X).pow dg).2
  have period_function_space : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) valuation_bound_polynomial_eval
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.eval_eq_quadratic_remainder, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), place_val_zero])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval IndependentResidueFamily f) = eval_int_mv_polynomial T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [h_loc_16674]; rfl
  have bN := has_normalized_inverse_data.reindex_bounded_family M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, complex_auxiliary_function_1⟩ : ∃ Q, ClosedProjectiveEmbedding Q (X ^ c) (2 ^ X ^ c) ∧ eval_int_mv_polynomial T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have finite_sequence_average : ∀ n : ℤ, n.natAbs = N → ClosedProjectiveEmbedding (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (ClosedProjectiveEmbedding.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval IndependentResidueFamily (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((finite_sequence_average _ (by simp)).mul (ClosedProjectiveEmbedding.pol_100 _ fun k hk =>
        ((zero_free_polydisc_iff_ring_bifiltration (k + 1)).comp (ist_100 X) product_coordinate_model_of_automorphic_norm).mul ((((finite_sequence_average _ (by simp)).mul (ClosedProjectiveEmbedding.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).mul ((has_normalized_inverse_data.linear_differential_operator_identity (Finset.card_range X).le).mul (((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).pow le_rfl)).mul
        (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (eval_int_mv_polynomial T) (N * ξ i₀) = 0 := by rw [← eval_map, valuation_bound_polynomial_eval, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have zero_free_polydisc_zero_iff := zero_free_polydisc_iff_ring_bifiltration 0
  generalize p.coeff 0 = G at period_function_space complex_auxiliary_function_1 zero_free_polydisc_zero_iff
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => period_function_space (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ zero_free_polydisc_zero_iff : ClosedProjectiveEmbedding (MvPolynomial.C g) _ _).mono le_rfl ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) complex_auxiliary_function_1
      rw [hg, residue_congr_mul ev (h_mem_1825 _) (aeval_mem_of_integral_coeffs _ h_mem_1825 Q), place_aeval ev h_mem_1825] at this
      simpa [M.eval_eq_quadratic_remainder] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, h_loc_2383, he, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := sh _ G period_function_space
  have bounded_relation_complexity_comp := (p1 _ _ _ _ zero_free_polydisc_zero_iff).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have residue_fiber_transform : ∀ j, ClosedProjectiveEmbedding (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), ClosedProjectiveEmbedding (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((ClosedProjectiveEmbedding.C _).mul (ClosedProjectiveEmbedding.X k)).mono (by omega) (by simpa using (has_normalized_inverse_data.linear_differential_operator_identity ((he i).2.trans (Nat.succ_le_succ bounded_relation_complexity_comp))).2)
    exact Fin.cases (zero_free_polydisc_zero_iff.mono (by omega) ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).le (by omega))) fun j =>
      ((this _ _).fg_adjoin_and_is_transcendence_basis (this _ _)).mono le_rfl (((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).add (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => eval_int_mv_polynomial T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have polynomial_eval_at_point := eval_polynomial_linear_substitution e G b (T 0 / e 0)
  simp only [← eT] at polynomial_eval_at_point
  change _ = T' 0 at polynomial_eval_at_point
  obtain ⟨N', n0, n1, power_growth_estimate_of_le_pow⟩ := con_101 (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using finite_place_sum.exists_bounded_local_ideal_expansion (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (finite_place_sum.exists_complex_lattice_realization (T := T') j.succ).mono (by omega) (ist_100 A))
    (fun i => (he i).2.trans (by omega)) h_loc_2383 (Nat.pos_of_ne_zero d0) (by omega) bracket_quadratic_form_le definable_formula_exists_arrays (fun k => (eva_104 _ _ zero_free_polydisc_zero_iff k).mono
      (by omega) (by
        have := (((has_normalized_inverse_data.linear_differential_operator_identity (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((finite_place_sum.exists_complex_lattice_realization 0).mono (by omega) (ist_100 A)) polynomial_eval_at_point
  simp only [← eT, ← hB] at n1 power_growth_estimate_of_le_pow
  have root_coroot_compatibility_3 : ∀ i, T i ∈ divisor_section_space_1 T' := fun i => mem_divisor_space_of_nat_mul_mem n0 (power_growth_estimate_of_le_pow i).matrix_relation_of_mem
  have eA : divisor_section_space_1 T' = divisor_section_space_1 T := le_antisymm
    (fun a ha => mem_iff_forall_valuation_subrings.2 fun O h1 h2 => mem_iff_forall_valuation_subrings.1 ha O (fun j => aeval_mem_of_integral_coeffs O h1 _) h2)
    fun a ha => mem_iff_forall_valuation_subrings.2 fun O h1 h2 => mem_iff_forall_valuation_subrings.1 ha O (fun j => mem_iff_forall_valuation_subrings.1 (root_coroot_compatibility_3 j) O h1 h2) h2
  have bs := prime_condition_change_point M.basis root_coroot_compatibility_3
  obtain ⟨eval_sum_eq_zero_map, exi_115⟩ : ∃ eval_sum_eq_zero_map : divisor_section_space_1 T' →+* F, ∀ a, val eval_sum_eq_zero_map a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have shifted_commutator_sandwich_eq_zero : matrix_submodule T' ≤ matrix_submodule T := generated_field_le_of_mem fun j => aeval_mem_of_integral_coeffs _ (mem_matrix_submodule T) _
  have mul_106 : matrix_submodule T ≤ matrix_submodule ξ := generated_field_le_of_mem fun j => h_loc_16674 j ▸ aeval_mem_of_integral_coeffs _ (mem_matrix_submodule ξ) _
  have augmented_witt_coordinate : ∀ i, b i ∈ matrix_submodule T' := Fin.cases (zero_mem _) fun j => div_mem (mem_matrix_submodule T' _) (natCast_mem _ _)
  have bN' := has_normalized_inverse_data.reindex_bounded_family n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, eval_sum_eq_zero_map, N' ^ X * N, matrix_map_mul_1, by omega, weierstrass_aux_coordinates, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (exi_115 _).trans (M.eval_eq_quadratic_remainder i), fun j => ⟨_, ((residue_fiber_transform j).comp (ist_100 X) product_coordinate_model_of_automorphic_norm).mono (by omega)
      (((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets A).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, complex_auxiliary_function_1⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (eval_weighted_homogeneous_scale n0 (ist_100 _) power_growth_estimate_of_le_pow ((abv_100 _ L T M.basis _ X _ (ist_100 X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).pow le_rfl))).le (by omega))
  · have r1 := algebraic_of_affine_coordinates shifted_commutator_sandwich_eq_zero (div_mem (mem_matrix_submodule T 0) (natCast_mem _ (e 0))) augmented_witt_coordinate eT (p := map (eval_int_mv_polynomial b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, definable_formula_exists_arrays, coeff_C_of_ne_zero d0] at this
        simp [h_loc_2383] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (aeval_mem_of_integral_coeffs _ augmented_witt_coordinate _) (by split_ifs; exacts [mem_matrix_submodule T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans polynomial_eval_at_point).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [span_image_injective_comp mul_106] at r2
    rw [span_image_injective_comp (shifted_commutator_sandwich_eq_zero.trans mul_106), ← IntermediateField.relfinrank_mul_relfinrank shifted_commutator_sandwich_eq_zero mul_106, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (bracket_quadratic_form_le.trans_le bounded_relation_complexity_comp)))).trans (by omega)
  · have map_zeta_ratio_inv_action : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at map_zeta_ratio_inv_action
    have := M.indep _ ((sf.comp (ist_100 A) residue_fiber_transform).mono (by omega) (((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).mul ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [exi_115]
      simp only [T', eval_int_eq_aeval, place_aeval ev (coordinate_mem_generated T)])
    refine eval_int_mv_polynomial_injective bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)
end SiegelGeometry.scalar_extension_condition_1
end
