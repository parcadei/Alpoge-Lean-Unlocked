import P.DistLeOfRareResidueError_M13224

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row
open Matrix
theorem exists_coordinate_of_coroot_bound (D : IsHypersurfacePresentation) {c : ℕ} (hc : PolynomialMethods.number_field_polynomial_bound.finite_matrix_coordinates_1 D c) : ∀ (x : complex_coordinate_condition D.n ℝ) (δ : transform_compatible D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.aeval_eq_zero_iff_of_prime_relation δ y = y ↔ y = x) → fib_100.finite_index_span_condition (root_coroot_of_rational_matrix δ) B →
      ∃ t : complex_coordinate_condition D.n ℤ, E.ComplexVectorPairData D ⊤ t x ∧ ∀ i, |t i| ≤ (B + hypersurface_index D + 2) ^ c := by
  classical
  intro x δ B hδ hx hfix h_arg_4336
  have hxV : x ∈ derivation_residue_set (root_coroot_of_rational_matrix δ) := mem_residue_set_iff_fixed.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ root_coroot_of_rational_matrix δ, MvPolynomial.eval a (lie_bracket_polynomial D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, eval_lie_polynomial_ne_zero D 0⟩
  have degree_budget := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, eval_lie_polynomial_ne_zero D 0⟩
  have hei_109 : ∀ j < Nat.find ex, ∀ a ∈ root_coroot_of_rational_matrix δ, MvPolynomial.eval a (lie_bracket_polynomial D.L j) = 0 := by
    intro j hj a ha
    by_contra eva_108
    exact Nat.find_min ex hj ⟨a, ha, eva_108⟩
  have hsub : D.Sub (root_coroot_of_rational_matrix δ) := fun u hu u' hu' => mem_fixed_space_iff_1.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, mem_fixed_space_iff_1.1 hu, mem_fixed_space_iff_1.1 hu'])
  have h_loc_12790 : D.lie_subspace_compatible (root_coroot_of_rational_matrix δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ derivation_residue_set (root_coroot_of_rational_matrix δ), ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field u ∈ derivation_residue_set (root_coroot_of_rational_matrix δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, wed_100, rfl⟩ := hy
        rw [finite_scale_index.local_approximation_bound.ad_rat_cast_2, ← finite_scale_index.local_approximation_bound.map_mul_vec_eq_mul_vec_map_1]
        exact finite_scale_index.local_approximation_bound.mem_real_span_of_rational_duals (hsub v wed_100 u hu)
      | zero => simp [finite_scale_index.L.ad_zero_2]
      | add y z _ _ hy hz =>
        rw [finite_scale_index.L.ad_add_3, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [finite_scale_index.L.ad_smul_of_comm_ring, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (lie_bracket_polynomial D.L (Nat.find ex)).totalDegree ≤ hypersurface_index D :=
    Finset.single_le_sum (f := fun j => (lie_bracket_polynomial D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', h_arg_12684, h_loc_11712, noe_100⟩ := hc (root_coroot_of_rational_matrix δ) x B (hypersurface_index D) _ h_loc_12790 h_arg_4336 hκ degree_budget
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (mem_residue_set_iff_fixed.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, integral_vector_compatibility δ x' (connectedComponentIn_subset _ _ hx) hxV _ hei_109 t h_arg_12684 h_loc_11712, noe_100⟩
end finite_scale_index.indexed_polynomial_row
namespace finite_scale_index.indexed_polynomial_row.PolynomialMatrix_1
open Matrix finite_scale_index.L
open weight_submonoid.E (witt_coordinate_bound_2)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
theorem hypersurface_polynomial_bound {valuation_filtration_piece : ℕ} {D : IsHypersurfacePresentation} (derivation_eq_on_transcendence_basis : PolynomialMethods.number_field_polynomial_bound.ReductionBounds D valuation_filtration_piece) (exists_bounded_integer_kernel_generators : PolynomialMethods.number_field_polynomial_bound.field_integral_degree_bound_condition) {C : ℝ} (_ : ⌈C⌉₊ ≤ valuation_filtration_piece) (c : ℝ) : ∃ b ≤ PolynomialMethods.A 30 valuation_filtration_piece, ∀ P,
    PolynomialMethods.number_field_polynomial_bound.B.matrix_pair_polynomial_bound D P P c C → ∀ x (δ δ' : transform_compatible D.n ℚ) (N : ℕ) A B, D.CompatibleValuationFamily P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → pairing_condition_of_abs_det_le A = (N : ℚ) • δ → pairing_condition_of_abs_det_le B = (N : ℚ) • δ' → (∀ y ∈ D.X, exists_positive_trace_ratio δ *ᵥ y = y ↔ y = x) →
    ∃ t : complex_coordinate_condition D.n ℤ, E.ComplexVectorPairData D ⊤ t x ∧ |t ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  have definable_vector_combination := derivation_eq_on_transcendence_basis.exi_138
  have := derivation_eq_on_transcendence_basis.sz.1
  obtain ⟨c₁, _, h₁⟩ := exists_bounded_integer_kernel_generators D.n valuation_filtration_piece definable_vector_combination this
  obtain ⟨c₂, _, h₂⟩ := derivation_eq_on_transcendence_basis.exists_bounded_coordinate_translates
  replace h₂ := exists_coordinate_of_coroot_bound D h₂
  obtain ⟨b, block_diagonal_adjoint, hb⟩ := PolynomialMethods.number_field_polynomial_bound.B.nat_abs_eval_le_1 (f := fun q => (∑ i, ∑ j, (scaled_mul_mem_filtration D.L ℤ i j).natAbs) *
    (((⌈C⌉₊ * (q * q * (D.n + 1)) + q + 2) ^ c₁ + hypersurface_index D + 2) ^ c₂) ^ 2) (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow)
  refine ⟨b, block_diagonal_adjoint.trans (by
    have := PolynomialMethods.number_field_polynomial_bound.B.sum_nat_abs_structure_constants_le definable_vector_combination derivation_eq_on_transcendence_basis.sz
    have : hypersurface_index D ≤ PolynomialMethods.A 2 valuation_filtration_piece := (PolynomialMethods.number_field_polynomial_bound.B.exists_integral_lift_of_integer D).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
    beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun P hC x δ δ' N A B r m h i is_compatible_lie_extension a a' f => ?_⟩
  have i' : exists_positive_trace_ratio δ * exists_positive_trace_ratio δ' = 1 := by rw [← matrix_transform_mul_1, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have exists_uniform_theta_exponent : (exists_positive_trace_ratio δ)ᵀ * D.exists_exponential_summability (exists_positive_trace_ratio δ *ᵥ x) = D.exists_exponential_summability x * exists_positive_trace_ratio δ' := by
    change _ * -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L _) = -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L x) * _
    rw [SurjectiveParabolicLieEndomorphism.affine_map_intertwines (hom_intertwines_ad h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration (hom_intertwines_ad h) i']
  rw [(f x m).2 rfl] at exists_uniform_theta_exponent
  have bounded_aeval_int : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (coordinate_map_mul_vec B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have norm_sq_mul_pow_le_sum_of_squares := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [sum_mul_vec_smul a, sum_mul_vec_smul a', transpose_smul, smul_mul_assoc, mul_smul_comm, exists_uniform_theta_exponent])
    (by positivity) (by
      rw [bounded_aeval_int, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have matrix_reduction_of_auxiliary_bounds : fib_100.bounded_integral_flat_relation.CutOutInWeight_1 (root_coroot_of_rational_matrix δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : transform_compatible D.n ℤ) : transform_compatible D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (norm_sq_mul_pow_le_sum_of_squares p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [mem_fixed_space_iff_1, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ((A - (N : ℤ) • (1 : transform_compatible D.n ℤ) : transform_compatible D.n ℤ) p) = (N : ℚ) • (δ - 1 : transform_compatible D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ matrix_reduction_of_auxiliary_bounds)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem graded_family_height_estimate {valuation_filtration_piece : ℕ} {D : IsHypersurfacePresentation} (derivation_eq_on_transcendence_basis : PolynomialMethods.number_field_polynomial_bound.ReductionBounds D valuation_filtration_piece) (exists_bounded_integer_kernel_generators : PolynomialMethods.number_field_polynomial_bound.field_integral_degree_bound_condition) :
    ∃ b ≤ PolynomialMethods.A 30 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h : subfield_integrality_condition ∧ polynomial_differentiation_condition_1.has_valuation_pullback_bounds D => h.1 D h.2) b := by
  obtain ⟨c, PP, pow_100, -, -, C, valuation_det_le_of_span, bs⟩ := PolynomialMethods.number_field_polynomial_bound.B.dist_le_of_rare_residue_error derivation_eq_on_transcendence_basis.red
  obtain ⟨b, block_diagonal_adjoint, hb⟩ := hypersurface_polynomial_bound derivation_eq_on_transcendence_basis exists_bounded_integer_kernel_generators valuation_det_le_of_span c
  refine ⟨b, block_diagonal_adjoint, fun x δ N h ⟨is_compatible_lie_extension, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := pow_100 x m
  have u := fib_100.analytic_derivative_condition_6.algebraic_adjoin_of_dimension_gap g
  have u' := fib_100.analytic_derivative_condition_6.algebraic_adjoin_of_dimension_gap (inv_mem g)
  have e : ∀ y, exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ * δ * inv_height_bound_iff_mul_mem γ⁻¹) *ᵥ y = arithmeticAction_1 γ (exists_positive_trace_ratio δ *ᵥ arithmeticAction_1 γ⁻¹ y) := fun y => by
    rw [matrix_transform_mul_1, matrix_transform_mul_1, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (local_approximation_bound.action_matrix_mul_vec γ), congrFun (local_approximation_bound.action_matrix_mul_vec γ⁻¹)]
  have k : ∀ y, arithmeticAction_1 γ⁻¹ (arithmeticAction_1 γ y) = y := fun y => by rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action]
  have k' : ∀ y, arithmeticAction_1 γ (arithmeticAction_1 γ⁻¹ y) = y := fun y => by rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, mul_inv_cancel, local_approximation_bound.one_matrix_action]
  have z : ∀ {A ε}, pairing_condition_of_abs_det_le A = (N : ℚ) • ε → pairing_condition_of_abs_det_le (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (inv_height_bound_iff_mul_mem γ * ε * inv_height_bound_iff_mul_mem γ⁻¹) := fun q => by
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : inv_height_bound_iff_mul_mem γ * inv_height_bound_iff_mul_mem γ⁻¹ = 1 ∧ inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 := lift_mul_inv_and_inv_mul γ
  obtain ⟨t, p, s⟩ := hb P (bs P hP P hP) _ (inv_height_bound_iff_mul_mem γ * δ * inv_height_bound_iff_mul_mem γ⁻¹) (inv_height_bound_iff_mul_mem γ * δ⁻¹ * inv_height_bound_iff_mul_mem γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨SurjectiveParabolicLieEndomorphism.mul (SurjectiveParabolicLieEndomorphism.mul (mul_ad_eq_ad_mul u) h.1) (mul_ad_eq_ad_mul u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (inv_height_bound_iff_mul_mem γ⁻¹), ← mul_assoc (inv_height_bound_iff_mul_mem γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    is_compatible_lie_extension (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) le_rfl)))⟩
  · have := SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul (R := ℚ) u) v (inv_height_bound_iff_mul_mem γ⁻¹ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)
    rw [mulVec_mulVec _ (exists_congruent_lift_of_small_coordinates ℚ γ) (inv_height_bound_iff_mul_mem γ⁻¹), show exists_congruent_lift_of_small_coordinates ℚ γ * inv_height_bound_iff_mul_mem γ⁻¹ = 1 from i.1, one_mulVec, show inv_height_bound_iff_mul_mem γ⁻¹ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = _ from (local_approximation_bound.int_mul_vec_cast_rat _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← lifted_matrix_mul_vec, show exists_positive_trace_ratio (exists_congruent_lift_of_small_coordinates ℚ γ) *ᵥ cartier_operator_of_perfect_field v = _ from congrFun (local_approximation_bound.action_matrix_mul_vec γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul (R := ℝ) u) x (cartier_operator_of_perfect_field v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
end finite_scale_index.indexed_polynomial_row.PolynomialMatrix_1
namespace finite_scale_index.indexed_polynomial_row
open Matrix
theorem coordinate_bound_of_coefficient_norm (S : DerivationEmbeddingInvariance) : PolynomialMethods.number_field_polynomial_bound.square_corner_polynomial_hypothesis S := by
  rintro exists_bounded_integer_kernel_generators D valuation_filtration_piece derivation_eq_on_transcendence_basis ⟨c, _, hc⟩ pt
  have definable_vector_combination := derivation_eq_on_transcendence_basis.exi_138
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  obtain ⟨b, _, hb⟩ := PolynomialMatrix_1.graded_family_height_estimate derivation_eq_on_transcendence_basis exists_bounded_integer_kernel_generators
  obtain ⟨y, k, η, combine_arithmetic_bounds, hh, m, _, hm⟩ : ∃ y k, ∃ η : ℝ, (S.C D).GeneratedFunctionAlgebra k y ∧ (S.C D).arithmetic_point_condition k y η ∧
      ∃ m ≤ PolynomialMethods.A 2 valuation_filtration_piece, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    let ⟨y, k, p, q, d⟩ := pt
    ⟨y, k, _, p, q, valuation_filtration_piece + valuation_filtration_piece + 3, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, by
      exact_mod_cast (Nat.add_le_add_right (Nat.add_le_add_right d valuation_filtration_piece) 3).trans Nat.lt_two_pow_self.le⟩
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  refine ⟨(m + b) * c, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) combine_arithmetic_bounds hh ⟨local_approximation_bound.bot_lie_subspace_properties combine_arithmetic_bounds.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [denominator_bot_eq_top]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [denominator_bot_eq_top]; exact finite_scale_index.L.mem_derivation_residue_set_top⟩ (by rw [denominator_bot_eq_top]; exact hp) ht
  obtain ⟨k', -, hfin, h_le_115, hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have h_le_8419 : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h_le_8419 c
  refine ⟨k', h_le_115, ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX
end finite_scale_index.indexed_polynomial_row
