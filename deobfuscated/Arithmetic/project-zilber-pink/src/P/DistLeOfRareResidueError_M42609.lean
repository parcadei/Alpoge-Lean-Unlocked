import P.MemFixedSpaceIff_M11653
import P.AlgebraicIndependentOfAdjoinEqTop_M79938
import P.IntegerRingCriterionOfSaturation_M57578
import P.HomIntertwinesAd_M13423
import P.AnalyticAtMatrixOf_M36426

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.PolynomialMatrix_1
open Matrix finite_scale_index.L
open weight_submonoid.E (witt_coordinate_bound_2)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)

theorem coordinate_map_mul_vec {n : ℕ} (A B : transform_compatible n ℤ) : pairing_condition_of_abs_det_le (A * B) = pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem sum_mul_vec_smul {n N : ℕ} {A : transform_compatible n ℤ} {δ : transform_compatible n ℚ} (h : pairing_condition_of_abs_det_le A = (N : ℚ) • δ) : SiegelGeometry.real_matrix_of_int A = (N : ℝ) • exists_positive_trace_ratio δ := Matrix.ext fun i j => by
  have : (A i j : ℚ) = N * δ i j := congrFun₂ h i j
  change (A i j : ℝ) = N * (δ i j : ℝ)
  exact_mod_cast this
theorem dist_le_of_rare_residue_error (bs : fib_100.series_evaluation_algebra) (D : IsHypersurfacePresentation) (P : matrix_transformation_group D.n) {c : ℝ} (c0 : 0 < c) : ∃ b : ℕ, ∀ x (δ δ' : transform_compatible D.n ℚ) (N : ℕ) A B, D.CompatibleValuationFamily P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → pairing_condition_of_abs_det_le A = (N : ℚ) • δ → pairing_condition_of_abs_det_le B = (N : ℚ) • δ' → (∀ y ∈ D.X, exists_positive_trace_ratio δ *ᵥ y = y ↔ y = x) →
    ∃ t : complex_coordinate_condition D.n ℤ, E.ComplexVectorPairData D ⊤ t x ∧ |t ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  obtain ⟨C, hC⟩ := bs D P P c c0
  obtain ⟨c₁, h₁⟩ := fib_100.bounded_integral_flat_relation.local_bound_matrix_image D.n
  obtain ⟨c₂, h₂⟩ := exists_bounded_integral_fixed_point_witness D
  obtain ⟨b, hb⟩ := (witt_coordinate_bound_2.c (∑ i, ∑ j, (scaled_mul_mem_filtration D.L ℤ i j).natAbs)).mul ((((((((((witt_coordinate_bound_2.c ⌈C⌉₊).mul ((witt_coordinate_bound_2.analytic_at_matrix_of.mul witt_coordinate_bound_2.analytic_at_matrix_of).mul (witt_coordinate_bound_2.c (D.n + 1)))).add
    witt_coordinate_bound_2.analytic_at_matrix_of).add (witt_coordinate_bound_2.c 2)).pow c₁).add (witt_coordinate_bound_2.c (hypersurface_index D))).add (witt_coordinate_bound_2.c 2)).pow c₂).pow 2))
  refine ⟨b, fun x δ δ' N A B r m h i is_compatible_lie_extension a a' f => ?_⟩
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
theorem block_perturbation_estimate (re : valuation_reduction_principle) (bs : fib_100.series_evaluation_algebra) : subfield_integrality_condition := fun D _ => by
  obtain ⟨c, PP, c0, pow_100⟩ := re D
  choose b hb using fun P => dist_le_of_rare_residue_error bs D P c0
  refine ⟨∑ P ∈ PP, b P, fun x δ N h ⟨is_compatible_lie_extension, d, A, B, a, a'⟩ m f => ?_⟩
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
  obtain ⟨t, p, s⟩ := hb P _ (inv_height_bound_iff_mul_mem γ * δ * inv_height_bound_iff_mul_mem γ⁻¹) (inv_height_bound_iff_mul_mem γ * δ⁻¹ * inv_height_bound_iff_mul_mem γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨SurjectiveParabolicLieEndomorphism.mul (SurjectiveParabolicLieEndomorphism.mul (mul_ad_eq_ad_mul u) h.1) (mul_ad_eq_ad_mul u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (inv_height_bound_iff_mul_mem γ⁻¹), ← mul_assoc (inv_height_bound_iff_mul_mem γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    is_compatible_lie_extension (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hP))))⟩
  · have := SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul (R := ℚ) u) v (inv_height_bound_iff_mul_mem γ⁻¹ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)
    rw [mulVec_mulVec _ (exists_congruent_lift_of_small_coordinates ℚ γ) (inv_height_bound_iff_mul_mem γ⁻¹), show exists_congruent_lift_of_small_coordinates ℚ γ * inv_height_bound_iff_mul_mem γ⁻¹ = 1 from i.1, one_mulVec, show inv_height_bound_iff_mul_mem γ⁻¹ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = _ from (local_approximation_bound.int_mul_vec_cast_rat _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← lifted_matrix_mul_vec, show exists_positive_trace_ratio (exists_congruent_lift_of_small_coordinates ℚ γ) *ᵥ cartier_operator_of_perfect_field v = _ from congrFun (local_approximation_bound.action_matrix_mul_vec γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (mul_ad_eq_ad_mul (R := ℝ) u) x (cartier_operator_of_perfect_field v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end finite_scale_index.indexed_polynomial_row.PolynomialMatrix_1
