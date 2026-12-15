import P.ExistsResidueSpecialization_M10322
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
open Matrix Finset Polynomial

def approximate_orbit_set (m c : ℕ) : Prop := ∀ (ψ e : Matrix (Fin m) (Fin m) ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → auxiliary_matrix_minor B ψ → auxiliary_matrix_minor B ψ⁻¹ → auxiliary_matrix_minor B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin m) ℚ) (σ' : Matrix (Fin m) (Fin g ⊕ Fin g) ℚ), σ * σ' = 1 ∧
    σ' * σ = e ∧ σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ auxiliary_matrix_minor ((B + 2) ^ c) σ ∧ auxiliary_matrix_minor ((B + 2) ^ c) σ'
variable {m c g d T T' : ℕ} {a π ψ : Matrix (Fin m) (Fin m) ℚ} {Q j : Matrix (Fin m) (Fin m) ℝ}
theorem rat_cast_symplectic_form : R (J (Fin g) ℚ) = J (Fin g) ℝ := map_J (Fin g) (Rat.castHom ℝ)
theorem maximal_valuation_difference {n n' : Type} [Fintype n] [DecidableEq n'] {Y : Matrix n' n ℚ} {K : Matrix n n' ℚ} (h : Y * K = 1) : R Y * R K = 1 := by
  simpa using congrArg R h
theorem analytic_growth_of_local_bounds {n n' : Type} [Fintype n] [Fintype n'] [DecidableEq n'] {Y : Matrix n' n ℝ} {K : Matrix n n' ℝ} (h : Y * K = 1)
    {A B : Matrix n' n' ℝ} (e : K * A = K * B) : A = B := by
  simpa [← Matrix.mul_assoc, h] using congrArg (Y * ·) e
theorem matrix_pair_compatibility_1.exists_simple_lie_algebra_realization {F n n' : Type} [CommRing F] [Fintype n] [Fintype n'] {G A : Matrix n n F} {K : Matrix n n' F} {C : Matrix n' n' F}
    (s : matrix_pair_compatibility_1 G A (-A)) (e : A * K = K * C) : matrix_pair_compatibility_1 (Kᵀ * G * K) C (-C) := by
  rw [matrix_pair_compatibility_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← e, transpose_mul, Matrix.mul_assoc Kᵀ, s, mul_neg, mul_neg,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc _ K, ← e]
  simp only [Matrix.mul_assoc]
theorem exists_branched_fibers_and_pullback [NeZero (coefficient_bound_of_algebraic_independence a)] {C : Matrix (Fin (coefficient_bound_of_algebraic_independence a)) (Fin (coefficient_bound_of_algebraic_independence a)) ℚ} (auxiliary_polynomial_substitution_1 : approximate_orbit_set m c) (ir : Irreducible (minpoly ℚ a)) (adjoin_bound_of_polynomial_relation : auxiliary_matrix_minor 1 a) (k : ψᵀ = -ψ)
    (u : ψ.det ≠ 0) (uniform_bound_self_adjoint_integral_matrix : matrix_pair_compatibility_1 ψ a (-a)) (g2 : coefficient_bound_of_algebraic_independence a = 2 * g) (dot_product_ad_eq : ∀ v, a * vector_column_matrix a v = vector_column_matrix a v * C) (exists_residue_unit_generator : PermutationTripleEncoding (R C))
    (t : -(R C * R C).trace ≤ T) (h_loc_16586 : auxiliary_matrix_minor T ψ) (h_arg_856 : auxiliary_matrix_minor T ψ⁻¹) (l1 : coefficient_bound_of_algebraic_independence a * 4 ≤ T) (exists_square_decomposition_of_quartic : (coefficient_bound_of_algebraic_independence a).factorial ≤ T) (ja : j * R a = R a * j) (h : BoundedMatrixComparison Q)
    (x : OrthogonalIdempotentDecomposition ψ a Q j T π) (p0 : 0 < π.rank) (l : π.rank ≤ coefficient_bound_of_algebraic_independence a) : ∃ (K : Matrix (Fin m) (Fin (coefficient_bound_of_algebraic_independence a)) ℚ) (Y : Matrix (Fin (coefficient_bound_of_algebraic_independence a)) (Fin m) ℚ)
      (t : Matrix (Fin (coefficient_bound_of_algebraic_independence a)) (Fin (coefficient_bound_of_algebraic_independence a)) ℝ), BranchedFiberData (((T + 2) ^ (c + (coefficient_bound_of_algebraic_independence a + 2))) ^ (6 * coefficient_bound_of_algebraic_independence a + 8)) ψ π K Y ∧
      a * K = K * C ∧ Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  have d0 := NeZero.pos (coefficient_bound_of_algebraic_independence a)
  obtain ⟨v, v0⟩ := not_forall.1 fun z : ∀ v, π *ᵥ v = 0 => p0.ne' (by rw [matrix_eq_zero_of_mul_vec_eq_zero z, rank_zero])
  obtain ⟨-, -, r, -⟩ := monotone_scale_operator_estimate ir x.i x.c v0 (by rw [mulVec_mulVec, x.i])
  obtain ⟨σ, σ', s1, s2, mul_vec_eq_zero_of_det_ne_zero, -, determinant_product_equations_of_pos⟩ := auxiliary_polynomial_substitution_1 ψ π g T k u h_loc_16586 h_arg_856 x.d x.i x.s (by omega)
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, -⟩ := x.exists_residue_specialization s1 s2
  have : Nonempty (Fin g ⊕ Fin g) := ⟨.inl ⟨0, by omega⟩⟩
  obtain ⟨w, wei_121, tez_100⟩ := (h.pull (maximal_valuation_difference s1)).invariant_subspace_isometry (by
    rw [mem_subfield_of_algebraic_sequence, mul_vec_eq_zero_of_det_ne_zero, rat_cast_symplectic_form, det_mul, mul_pow, sq, sq, ← det_mul, ← det_mul, J_squared, u1, ← det_mul]; simp)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, -, y2⟩ := monotone_scale_operator_estimate ir x.i x.c (v := σ' *ᵥ fun i => w i) (fun z => wei_121 (funext fun i => by
    simpa [s1] using congrFun (congrArg (σ *ᵥ ·) z) i)) (by rw [mulVec_mulVec, ← s2, Matrix.mul_assoc, s1, Matrix.mul_one])
  have scaled_product_le : auxiliary_matrix_minor ((T + 2) ^ c) (vector_column_matrix a (σ' *ᵥ fun i => w i)) := singleton_minor_iff_exists_multiplier.2 ((singleton_minor_iff_exists_multiplier.1 determinant_product_equations_of_pos).imp fun q z => ⟨z.1, z.2.1, fun i l => by
    simp only [vector_column_matrix, of_apply, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun r _ => sum_mem fun s _ => by
      rw [mul_left_comm, ← mul_assoc (q : ℚ)]; exact mul_mem (unit_denominator_iff_integral_entries.1 (adjoin_bound_of_polynomial_relation.pow l) i r) (mul_mem (z.2.2 r s) (intCast_mem _ _))⟩)
  have com_109 : R (vector_column_matrix a (σ' *ᵥ fun i => w i)) *ᵥ Pi.single 0 1 = R σ' *ᵥ fun i => w i := funext fun i => by
    rw [mulVec_single_one]; simp [R, vector_column_matrix, -mulVec_mulVec]; simp [mulVec, dotProduct]
  have dot_product_ad_eq := dot_product_ad_eq (σ' *ᵥ fun i => w i)
  generalize vector_column_matrix a (σ' *ᵥ fun i => w i) = K at *
  obtain ⟨s, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := x.exists_residue_specialization mixed_anticommutator_eq_scaled_delta (y2 l)
  have exists_bounded_integer_kernel_generators : R a * R K = R K * R C := by simpa using congrArg R dot_product_ad_eq
  have cm : Commute s (R C) := analytic_growth_of_local_bounds (maximal_valuation_difference mixed_anticommutator_eq_scaled_delta) (by
    rw [← Matrix.mul_assoc, ← matrix_submodule_bound_combined, Matrix.mul_assoc, ← exists_bounded_integer_kernel_generators, ← Matrix.mul_assoc, ja, Matrix.mul_assoc, matrix_submodule_bound_combined, ← Matrix.mul_assoc, exists_bounded_integer_kernel_generators, Matrix.mul_assoc])
  have p := h.pull (maximal_valuation_difference mixed_anticommutator_eq_scaled_delta)
  have b : matrix_pair_compatibility_1 ((R K)ᵀ * Q * R K) (R C) (-R C) := by
    rw [t2, matrix_pair_compatibility_1, ← mul_assoc, (uniform_bound_self_adjoint_integral_matrix.exists_simple_lie_algebra_realization dot_product_ad_eq).R, realize_neg_1, mul_assoc, mul_assoc, cm.neg_right.eq]
  have multivariate_polynomial_condition_29 : (4 : ℝ) ≤ T := by exact_mod_cast (by omega : 4 ≤ T)
  have exi_119 : T ≤ (T + 2) ^ (c + (coefficient_bound_of_algebraic_independence a + 2)) := (Nat.le_add_right T 2).trans (Nat.le_self_pow (by omega) _)
  refine ⟨K, Y, s, branched_fiber_of_entry_bounds ((isUnit_iff_isUnit_det ψ).2 u.isUnit) x.s mixed_anticommutator_eq_scaled_delta (y2 l) (h_loc_16586.mono exi_119) (scaled_product_le.mono (Nat.pow_le_pow_right (by omega) (by omega)))
    (fun i i' => ?_) (exists_square_decomposition_of_quartic.trans exi_119), dot_product_ad_eq, cm, matrix_submodule_bound_combined, integral_base_of_positive_level⟩
  have := exists_residue_unit_generator.exists_uniform_residue_bound p b (by linarith) t (BoundedMatrixComparison.symplectic_similitude_product_transport (exists_residue_unit_generator.exists_nonzero_unit_weight_parametrization p b cm t1).1 t1).exi_106 zero_le_one (E := T) (by
    rw [exists_uniform_residue_bound (_ * R K), pull, com_109, ← pull]
    exact tez_100.trans (by rw [Fintype.card_sum, Fintype.card_fin]; exact_mod_cast (by omega : (g + g) * 4 ≤ T))) i i'
  rw [t2, mul_assoc, mul_neg, t1, neg_neg, mul_one] at this
  have f : (1 + 1) * ((T : ℝ) ^ coefficient_bound_of_algebraic_independence a * T) ≤ ((T + 2) ^ (c + (coefficient_bound_of_algebraic_independence a + 2)) : ℕ) := by
    push_cast
    calc _ ≤ (T + 2 : ℝ) * ((T + 2) ^ coefficient_bound_of_algebraic_independence a * (T + 2)) := by gcongr <;> linarith
      _ = (T + 2 : ℝ) ^ (coefficient_bound_of_algebraic_independence a + 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact_mod_cast (show |(((Kᵀ * ψ * K) i i' : ℚ) : ℝ)| ≤ _ from this.trans f)

theorem map_polynomial_atlas {C : Matrix (Fin d) (Fin d) ℚ} (k : ℕ) : R (Pol_101 C k) = Pol_101 (R C) k := by unfold Pol_101; split_ifs <;> simp
theorem auxiliary_minor_atlas {C : Matrix (Fin d) (Fin d) ℚ} (h : auxiliary_matrix_minor 1 C) (k : ℕ) : auxiliary_matrix_minor 1 (Pol_101 C k) := by
  unfold Pol_101
  split_ifs
  exacts [h.pow k, unit_denominator_iff_integral_entries.2 fun _ _ => zero_mem _]
theorem lifted_constraint_subspace [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (auxiliary_polynomial_substitution_1 : approximate_orbit_set d c) (g2 : d = 2 * g) (bounded_relation_complexity_of_projection : auxiliary_matrix_minor 1 C)
    (exists_residue_unit_generator : PermutationTripleEncoding (R C)) (h : BoundedMatrixComparison G) (b : matrix_pair_compatibility_1 G (R C) (-R C)) (t : -(R C * R C).trace ≤ T) (l1 : d * 4 ≤ T) (exists_square_decomposition_of_quartic : d.factorial ≤ T)
    (u : Matrix (Fin d) (Fin d) ℝ) (e : Commute u (R C) ∧ u * u = -1) : ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ)
      (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ), BranchedFiberData (((((T ^ d) ^ 7) ^ (2 * d + 2) + 2) ^ (c + 1)) ^ (6 * d + 8))
      (-J (Fin g) ℚ) 1 σ σ' ∧ BoundedMatrixComparison (-(J (Fin g) ℝ * (R σ * u * R σ'))) ∧ ∀ k, matrix_pair_compatibility_1 (J (Fin g) ℚ) (σ * Pol_101 C k * σ') (-(σ * Pol_101 C k * σ')) := by
  have d0 := NeZero.pos d
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_residue_unit_generator.matrix_bound_of_compatible_representation h b (by exact_mod_cast (by omega : 1 ≤ T)) t (by exact_mod_cast (by omega : 2 ≤ T))
    (by exact_mod_cast (by omega : d ≤ T)) e.1 e.2
  obtain ⟨h, b⟩ := exists_residue_unit_generator.aeval_mem_span_of_quotient_span h b
  have r1 : R (aeval_mem_span_of_quotient_span C) = aeval_mem_span_of_quotient_span (R C) := Matrix.ext fun k l => (trace_transport (a := (-C) ^ k.1 * C ^ l.1)).symm.trans (by simp [aeval_mem_span_of_quotient_span])
  have r2 : R (∑ k : Fin d, (z k : ℚ) • Pol_101 C k) = ∑ k : Fin d, (z k : ℝ) • Pol_101 (R C) k :=
    (map_sum (Rat.castHom ℝ).mapMatrix _ _).trans (sum_congr rfl fun k _ => (realize_rat_smul _).trans (by simp [map_polynomial_atlas]))
  have h' : (aeval_mem_span_of_quotient_span C)ᵀ = aeval_mem_span_of_quotient_span C := fst_eq_of_pair_image_eq (by simpa [r1] using h.1)
  have b' : matrix_pair_compatibility_1 (aeval_mem_span_of_quotient_span C) C (-C) := fst_eq_of_pair_image_eq (by simpa [r1, matrix_pair_compatibility_1] using b)
  have cm : Commute C (∑ k : Fin d, (z k : ℚ) • Pol_101 C k) := Commute.sum_right _ _ _ fun k _ => (commute_polynomial_of_commute (Commute.refl C) k).smul_right _
  have k : (aeval_mem_span_of_quotient_span C * ∑ k : Fin d, (z k : ℚ) • Pol_101 C k)ᵀ = -(aeval_mem_span_of_quotient_span C * ∑ k : Fin d, (z k : ℚ) • Pol_101 C k) := by
    rw [transpose_mul, h', matrix_pair_compatibility_1.pol_100 fun k : Fin d => (matrix_pair_compatible_neg b' k).smul (z k : ℚ)]; simp
  have s : matrix_pair_compatibility_1 (aeval_mem_span_of_quotient_span C * ∑ k : Fin d, (z k : ℚ) • Pol_101 C k) C (-C) := by rw [matrix_pair_compatibility_1, ← mul_assoc, b', mul_assoc, mul_assoc, cm.neg_left.eq]
  have h_loc_8828 : auxiliary_matrix_minor 1 (aeval_mem_span_of_quotient_span C * ∑ k : Fin d, (z k : ℚ) • Pol_101 C k) := auxiliary_matrix_minor.mul (T := 1) (T' := 1)
    (unit_denominator_iff_integral_entries.2 fun k l => sum_mem (t := univ) fun i _ => unit_denominator_iff_integral_entries.1 ((bounded_relation_complexity_of_projection.exi_106.pow k).mul (bounded_relation_complexity_of_projection.pow l)) i i) (unit_denominator_iff_integral_entries.2 fun i j => by
      rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (intCast_mem _ _) (unit_denominator_iff_integral_entries.1 (auxiliary_minor_atlas bounded_relation_complexity_of_projection k) i j))
  rw [← r1, ← r2, ← relation_mul] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  generalize aeval_mem_span_of_quotient_span C * ∑ k : Fin d, (z k : ℚ) • Pol_101 C k = Ω at *
  have u0 : Ω.det ≠ 0 := fun z => (pos_def_iff_bounded_comparison.2 map_zeta_ratio_inv_action).det_pos.ne' (by
    rw [← mul_neg, det_mul, show (R Ω).det = (Ω.det : ℚ) from ((Rat.castHom ℝ).map_det Ω).symm, z, Rat.cast_zero, zero_mul])
  have exi_119 : T ≤ (T ^ d) ^ 7 := (Nat.le_self_pow d0.ne' T).trans (Nat.le_self_pow (by omega) _)
  have unit_equation_ratio_height_le : ∀ i j, |Ω i j| ≤ ((T ^ d) ^ 7 : ℕ) := fun i j => by exact_mod_cast (show |((Ω i j : ℚ) : ℝ)| ≤ _ from determinant_product_equations_of_fintype i j)
  have i := ((h_loc_8828.mono (by omega)).exi_104 (mul_nonsing_inv Ω u0.isUnit) unit_equation_ratio_height_le (by simpa using exists_square_decomposition_of_quartic.trans exi_119)).1
  rw [Fintype.card_fin] at i
  have exists_affine_fourth_power_repr := Nat.le_self_pow (n := 2 * d + 2) (by omega) ((T ^ d) ^ 7)
  generalize ((T ^ d) ^ 7) ^ (2 * d + 2) = B at *
  have count_le_succ_height_mul_pi := Nat.le_self_pow (n := c + 1) (by omega) (B + 2)
  obtain ⟨σ, σ', s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, -⟩ := auxiliary_polynomial_substitution_1 Ω 1 g B k u0 (h_loc_8828.mono (by omega)) i (identity_auxiliary_minor.mono (by omega)) (mul_one 1) matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer (by simpa using g2)
  refine ⟨σ, σ', branched_fiber_of_entry_bounds ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).neg matrix_pair_compatibility_1.tendsto_of_flat_valuation_transfer s2 s1 ((map_J (Fin g) (algebraMap ℤ ℚ) ▸ auxiliary_minor_int_cast (J (Fin g) ℤ) : auxiliary_matrix_minor 1 (J (Fin g) ℚ)).exi_106.mono (by omega))
    (determinant_product_equations_of_pos.mono (Nat.pow_le_pow_right (by omega) (by omega))) (fun i j => ?_) (by omega), ?_, fun k => mul_vec_eq_zero_of_det_ne_zero ▸ (matrix_pair_compatible_neg s k).exists_simple_lie_algebra_realization (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, s2, one_mul])⟩
  · rw [show σᵀ * -J (Fin g) ℚ * σ = -Ω by
      rw [← mul_vec_eq_zero_of_det_ne_zero, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, s2]; simp,
      Matrix.neg_apply, abs_neg]
    exact (unit_equation_ratio_height_le i j).trans (Nat.cast_le.2 (by omega))
  · convert map_zeta_ratio_inv_action.pull (maximal_valuation_difference s1) using 1
    simp only [← rat_cast_symplectic_form, ← mul_vec_eq_zero_of_det_ne_zero, relation_mul, lift_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), maximal_valuation_difference s2, Matrix.one_mul]
end finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
