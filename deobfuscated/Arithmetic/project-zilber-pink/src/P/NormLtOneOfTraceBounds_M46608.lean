import P.EvalEqZeroOfAevalEqZeroOfIndep_M57877

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.fin_orthonormal_basis
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Finset IsUltrametricDist
open IsNilpotent (exp)
open indexed_polynomial_row (recursive_degree_bound_1 polynomial_base exists_spanning_field_generators local_bracket_compatibility)
open A (recursive_bound_iff_norm_le padic_norm_mul_vec_le norm_mul_vec_le_of_norm_le_one prime_linear_presentation_add norm_sub_le_of_ultrametric norm_add_le_of_ultrametric mem_normalizer_iff_1 centralizer_commutes_of_adjoin projection_fixes_subspace_1 spectral_projection_mem_eigenspace scaled_projection_self_adjoint exists_ball_differentiable_scaled_chart)
variable {n l : ℕ} [Fact l.Prime] {L : IntegralLieBracket n} {a x : complex_coordinate_condition n ℚ_[l]} {g N N' : transform_compatible n ℚ_[l]} {t : ℚ_[l]}

theorem norm_pow_sub_pow_le_3 (a : ‖N‖ ≤ 1) (b : ‖N'‖ ≤ 1) (j : ℕ) : ‖N ^ j - N' ^ j‖ ≤ ‖N - N'‖ := by
  induction j with
  | zero => simp
  | succ j i =>
    rw [show N ^ (j + 1) - N' ^ (j + 1) = N * (N ^ j - N' ^ j) + (N - N') * N' ^ j by rw [pow_succ', pow_succ']; noncomm_ring]
    exact norm_add_le_of_ultrametric ((padic_value_prime_zpow a _).trans i) (galois_valuation_estimate (pow_mem (S := exists_ball_differentiable_scaled_chart n l) b j) _)
theorem geometrically_prime_presentation_pow (h : IsNilpotent N) : N ^ (n + 1) = 0 := by
  have := aeval_self_charpoly N
  rw [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero] at this
  exact pow_eq_zero_of_le n.le_succ (by simpa using this)
theorem exp_ad_and_neg_eq (h : IsNilpotent N) (t : ℚ_[l]) : exp (t • N) = ∑ k ∈ range (n + 1), (t ^ k / k.factorial) • N ^ k := by
  rw [IsNilpotent.exp_eq_sum (geometrically_prime_presentation_pow (h.smul t))]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_pow, ← Rat.cast_smul_eq_qsmul ℚ_[l], smul_smul, div_eq_inv_mul]
  simp
theorem norm_exp_partial_sum_le (ln : n < l) (h : ‖t‖ ≤ l) {M : ℕ → transform_compatible n ℚ_[l]} {r : ℝ} (b : ∀ k, ‖M k‖ ≤ r) :
    ‖∑ k ∈ range (n + 1), (t ^ k / k.factorial) • M k‖ ≤ l ^ n * r := by
  have tendsto_inv_pow_at_top_zero := (norm_nonneg _).trans (b 0)
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k m => ?_
  rw [mem_range_succ_iff] at m
  rw [norm_smul, norm_div, valuation_eq_one_of_not_dvd_2 fun d => ((Fact.out : l.Prime).dvd_factorial.1 d).not_gt (m.trans_lt ln), div_one, norm_pow]
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) h k).trans (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) m)) (b k)
    (norm_nonneg _) (by positivity)
theorem norm_lt_one_of_trace_bounds (d : ‖(scaled_mul_mem_filtration L ℚ_[l]).det‖ = 1) (h : ∀ y, ‖y‖ ≤ 1 → ‖(ad L ℚ_[l] y * ad L ℚ_[l] x).trace‖ < 1) : ‖x‖ < 1 := by
  have a : ‖(scaled_mul_mem_filtration L ℚ_[l]).adjugate‖ ≤ 1 := by
    rw [← map_scaled_matrix (Int.castRingHom ℚ_[l]), ← RingHom.map_adjugate]
    exact (padic_inv_norm_le_of_dvd zero_le_one).2 fun i j => Padic.norm_int_le_one _
  have := norm_mul_vec_le_of_norm_le_one a (scaled_mul_mem_filtration L ℚ_[l] *ᵥ x)
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, norm_smul, d, one_mul] at this
  refine this.trans_lt ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), dot_killing_mul_vec_eq_trace_2]
  exact h _ (by rw [Pi.norm_single, norm_one])
theorem norm_trace_lt_one_of_pow (h : ‖N‖ ≤ 1) {k : ℕ} (h' : ‖N ^ k‖ < 1) : ‖N.trace‖ < 1 := symmetric_transform_components ((padic_inv_norm_le_of_dvd zero_le_one).1 h) ((matrix_norm_lt_iff one_pos).1 h')

theorem valuation_comparison_of_local_bound (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1) (is : exists_nonzero_bracket_with_nilpotent_ad) : bounded_padic_conjugation_separation := by
  rintro n L l _ ⟨J, blo_104⟩ ln d a π V g s t pj nonarchimedean_sum_le_one_mul group_preserves_bilinear_form translated_coordinate_estimate fx derivation_residue_set weierstrass_invariants_and_torsion_mem
  have l1 : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  have h_loc_25009 : n < l := by omega
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem, meromorphic_data⟩ := proj base_bound_of_witness blo_104 t group_preserves_bilinear_form (fun x m => (fx x m).1) (r := ((l : ℝ) ^ (2 * n))⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)))
  have com_109 : ∀ x : complex_coordinate_condition n ℚ_[l], (∀ y, y ⬝ᵥ scaled_mul_mem_filtration L ℚ_[l] *ᵥ x = 0) → x = 0 := fun x e =>
    eq_zero_of_mulVec_eq_zero (killing_det_ne_zero blo_104) (funext fun i => (single_one_dotProduct i _).symm.trans (e _))
  have c := closed_pair_orbit_bound π (ext_of_mulVec_single fun i => sub_eq_zero.1 (com_109 _ fun y => by
    have e := fun x => projection_fixes_subspace_1 pj (mem_normalizer_iff_1.1 nonarchimedean_sum_le_one_mul _ (spectral_projection_mem_eigenspace pj x))
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVec_sub, dotProduct_sub, ← scaled_projection_self_adjoint pj, ← scaled_projection_self_adjoint pj, sub_eq_zero, ← neg_inj, ← ad_skew_adjoint, ← ad_skew_adjoint,
      ← scaled_projection_self_adjoint pj, e]))
  have q : IsScaledOrthogonalProjection L (P * π) (V ⊓ LinearMap.eqLocus P.mulVecLin .id) := ⟨(recursive_bound_iff_norm_le zero_le_one).2 ((padic_value_prime_zpow p1 _).trans ((recursive_bound_iff_norm_le zero_le_one).1 pj.1)),
    by rw [c.symm.mul_mul_mul_comm, p2, pj.2.1], by rw [transpose_mul, mul_assoc, projection_eq_of_bracket_eq_zero, ← mul_assoc, pj.2.2.1, mul_assoc, c.eq],
    le_antisymm (by
      rintro _ ⟨x, rfl⟩
      exact ⟨by rw [c.eq, mulVecLin_apply, ← mulVec_mulVec]; exact spectral_projection_mem_eigenspace pj _, (mulVec_mulVec x P (P * π)).trans (by rw [← mul_assoc, p2]; rfl)⟩)
      fun x m => ⟨x, (mulVec_mulVec x P π).symm.trans (by rw [projection_fixes_subspace_1 pj m.1]; exact m.2)⟩,
    fun x u y w => ⟨pj.2.2.2.2 x u.1 y w.1, transpose_mul_form_eq_form_mul x y u.2 w.2⟩⟩
  obtain ⟨x, u, z, w, frame_residual, mixed_anticommutator_eq_scaled_delta⟩ := is n L l ⟨J, blo_104⟩ h_loc_25009 d _ _ q (by_contra fun e => weierstrass_invariants_and_torsion_mem fun x m => by
    have m' := spectral_projection_mem_eigenspace q x
    rw [← mulVec_mulVec, projection_fixes_subspace_1 pj m] at m'
    refine ⟨_, ⟨m'.1, com_109 (ad L ℚ_[l] a *ᵥ P *ᵥ x) fun y => ?_⟩, inv_inv ((l : ℝ) ^ (2 * n)) ▸ meromorphic_data x⟩
    have f : P *ᵥ ad L ℚ_[l] a *ᵥ P *ᵥ x = ad L ℚ_[l] a *ᵥ P *ᵥ x := by
      rw [mulVec_mulVec, (closed_pair_orbit_bound _ (.refl _)).eq, ← mulVec_mulVec, show P *ᵥ P *ᵥ x = P *ᵥ x from m'.2]
    rw [← projection_fixes_subspace_1 q (x := ad L ℚ_[l] a *ᵥ P *ᵥ x) ⟨mem_normalizer_iff_1.1 nonarchimedean_sum_le_one_mul _ m'.1, f⟩, ← scaled_projection_self_adjoint q, ad_mul_vec_eq_neg_swap, mulVec_neg, dotProduct_neg, ← ad_skew_adjoint,
      A.mem_fixed_kernel_iff.1 (not_not.1 (fun k => e ⟨_, m', k⟩) (spectral_projection_mem_eigenspace q y)), zero_dotProduct])
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ : ∃ Z ∈ V ⊓ LinearMap.eqLocus P.mulVecLin .id, IsNilpotent (ad L ℚ_[l] Z) ∧ ‖Z‖ = 1 := by
    obtain ⟨j, -⟩ := Function.ne_iff.1 frame_residual
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖(ad L ℚ_[l] x *ᵥ z) i‖) ⟨j, mem_univ j⟩
    refine ⟨_, Submodule.smul_mem _ ((ad L ℚ_[l] x *ᵥ z) i)⁻¹ (q.2.2.2.2 x u z w), by rw [ad_smul_of_comm_ring]; exact mixed_anticommutator_eq_scaled_delta.smul _, ?_⟩
    rw [norm_smul, norm_inv, (norm_le_pi_norm _ i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (mem_univ j))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 frame_residual)
  have n1 := (prime_linear_presentation_add (L := L) Z).trans unit_equation_ratio_height_le.le
  have exists_uniform_adjoint_residual_bound : ∀ t : ℚ_[l], exp (-t • ad L ℚ_[l] Z) * exp (t • ad L ℚ_[l] Z) = 1 := fun t => by
    rw [neg_smul]; exact (determinant_product_equations_of_fintype.smul t).exp_neg_mul_exp_self
  have norm_sq_mul_pow_le_sum_of_squares : ∀ t : ℚ_[l], ‖t‖ ≤ l → ‖exp (t • ad L ℚ_[l] Z)‖ ≤ l ^ n := fun t e => by
    rw [exp_ad_and_neg_eq determinant_product_equations_of_fintype]; exact (norm_exp_partial_sum_le h_loc_25009 e fun k => pow_mem (S := exists_ball_differentiable_scaled_chart n l) n1 k).trans_eq (mul_one _)
  have tendsto_coeff_sum_smul : ∀ c : ℕ, ‖(c : ℚ_[l]) / l‖ ≤ l := fun c => by
    rw [norm_div, Padic.norm_p, div_inv_eq_mul]; exact mul_le_of_le_one_left l1.le (norm_natCast_le_one _ c)
  by_contra e
  replace e : ∀ c : ℕ, ‖exp (-((c : ℚ_[l]) / l) • ad L ℚ_[l] Z) * s * exp (((c : ℚ_[l]) / l) • ad L ℚ_[l] Z)‖ ≤ 1 := fun c => by_contra fun k =>
    e ⟨_, V.smul_mem ((c : ℚ_[l]) / l) map_zeta_ratio_inv_action.1, by
      have b := norm_sq_mul_pow_le_sum_of_squares _ ((norm_neg _).trans_le (tendsto_coeff_sum_smul c))
      rw [ad_smul_of_comm_ring]
      refine ⟨determinant_product_equations_of_fintype.smul _, ?_⟩
      intro u
      rw [inv_eq_left_inv (exists_uniform_adjoint_residual_bound _)]
      refine ⟨(recursive_bound_iff_norm_le (by positivity)).2 (norm_sq_mul_pow_le_sum_of_squares _ (tendsto_coeff_sum_smul c)), (recursive_bound_iff_norm_le (by positivity)).2 b, (recursive_bound_iff_norm_le zero_le_one).2 ?_, fun k' => k ((recursive_bound_iff_norm_le zero_le_one).1 k')⟩
      have : g * u = (u + ∑ k ∈ range (n + 1), (((c : ℚ_[l]) / l) ^ k / k.factorial) • (ad L ℚ_[l] (g *ᵥ Z) ^ k - ad L ℚ_[l] Z ^ k)) * g := by
        simp only [u, exp_ad_and_neg_eq determinant_product_equations_of_fintype, smul_sub, sum_sub_distrib, add_sub_cancel, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
        exact sum_congr rfl fun k _ => congrArg _ (SemiconjBy.pow_right (group_preserves_bilinear_form.1.2 Z) k)
      rw [mul_assoc, this, ← mul_assoc, mul_add, exists_uniform_adjoint_residual_bound]
      refine (galois_valuation_estimate ((recursive_bound_iff_norm_le zero_le_one).1 group_preserves_bilinear_form.2.1) _).trans (norm_add_le_of_ultrametric (exists_ball_differentiable_scaled_chart n l).one_mem ((norm_mul_le_of_le b (norm_exp_partial_sum_le h_loc_25009 (tendsto_coeff_sum_smul c) fun k =>
        (norm_pow_sub_pow_le_3 ((prime_linear_presentation_add _).trans ((norm_mul_vec_le_of_norm_le_one ((recursive_bound_iff_norm_le zero_le_one).1 group_preserves_bilinear_form.2.1) _).trans unit_equation_ratio_height_le.le)) n1 k).trans (le_trans ?_ mul_vec_mem))).trans_eq ?_))
      · have := padic_norm_mul_vec_le ((g - 1) * P) Z
        rw [unit_equation_ratio_height_le, mul_one, ← mulVec_mulVec, show P *ᵥ Z = Z from map_zeta_ratio_inv_action.2, sub_mulVec, one_mulVec] at this
        rw [← ad_sub_1]
        exact (prime_linear_presentation_add _).trans this
      · rw [← mul_assoc, ← pow_add, ← two_mul, mul_inv_cancel₀ (by positivity)]⟩
  obtain _ | n := n
  · exact frame_residual (Subsingleton.elim _ _)
  have e1 : ‖ad L ℚ_[l] (s *ᵥ Z - Z)‖ < 1 := by
    rw [← mul_one (ad _ _ _), ← mul_nonsing_inv s ((isUnit_iff_isUnit_det s).1 translated_coordinate_estimate.1.1), ← mul_assoc, ad_sub_1, sub_mul, ← translated_coordinate_estimate.1.2]
    refine (galois_valuation_estimate ((recursive_bound_iff_norm_le zero_le_one).1 translated_coordinate_estimate.2.2) _).trans_lt ((matrix_norm_lt_iff one_pos).2 fun i j => ?_)
    have := norm_linear_coeff_sum_le_one (fun k m => (-(l : ℚ_[l])⁻¹) ^ k / (k.factorial : ℚ_[l]) * ((l : ℚ_[l])⁻¹ ^ m / (m.factorial : ℚ_[l]) *
      (ad L ℚ_[l] Z ^ k * s * ad L ℚ_[l] Z ^ m) i j)) ln fun c => by
        convert (padic_inv_norm_le_of_dvd zero_le_one).1 (e c) i j using 2
        simp only [exp_ad_and_neg_eq determinant_product_equations_of_fintype, sum_mul]
        simp only [mul_sum, smul_mul_assoc, mul_smul_comm, smul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
        rw [neg_pow, neg_pow (_ / _)]
        ring
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul, mul_one, neg_mul, neg_add_eq_sub,
      ← mul_sub, norm_mul, norm_inv] at this
    exact ((inv_mul_le_one₀ tendsto_inv_pow_at_top_zero).1 this).trans_lt intertwine_and_conjugate_hom
  obtain ⟨x₀, ⟨-, x1⟩, deformed_anticommutator⟩ := derivation_residue_set Z trivial
  rw [pow_zero, one_mul] at deformed_anticommutator
  replace deformed_anticommutator := deformed_anticommutator.trans_lt (norm_lt_one_of_trace_bounds d fun y e => norm_trace_lt_one_of_pow ((padic_value_prime_zpow ((prime_linear_presentation_add y).trans e) _).trans e1.le) (k := 1) (by
    rw [pow_one]; exact (padic_value_prime_zpow ((prime_linear_presentation_add y).trans e) _).trans_lt e1))
  have cubic_parameter_bound : ‖ad L ℚ_[l] x₀‖ ≤ 1 := (prime_linear_presentation_add _).trans (sub_sub_cancel Z x₀ ▸ norm_sub_le_of_ultrametric unit_equation_ratio_height_le.le deformed_anticommutator.le)
  have delta_le_initial_mul_pow_two := norm_pow_sub_pow_le_3 n1 cubic_parameter_bound (n + 1 + 1)
  rw [geometrically_prime_presentation_pow determinant_product_equations_of_fintype, zero_sub, norm_neg, ← ad_sub_1] at delta_le_initial_mul_pow_two
  obtain ⟨E, Q, bracket_quadratic_form_le, definable_formula_exists_arrays, -, eva_104, -⟩ := exists_ad_projection_and_partial_inverse t
  have differential_criterion_of_chordal_bounds := norm_lt_one_of_trace_bounds (x := x₀) d fun y e => by
    have mixed_anticommutator_eq_scaled_delta := (prime_linear_presentation_add (L := L) _).trans ((norm_mul_vec_le_of_norm_le_one bracket_quadratic_form_le y).trans e)
    have c : Commute (ad L ℚ_[l] x₀) (ad L ℚ_[l] (E *ᵥ y)) := sub_eq_zero.1 (by
      rw [← ad_mul_vec_eq_commutator, centralizer_commutes_of_adjoin (t.2.1 _ x1) x1 (by rw [mulVec_mulVec, definable_formula_exists_arrays, zero_mulVec]), ad_zero_2])
    rw [← dot_killing_mul_vec_eq_trace_2, ← one_mulVec y, ← eva_104, add_mulVec, add_dotProduct, ← mulVec_mulVec, ad_skew_adjoint, A.mem_fixed_kernel_iff.1 x1, mulVec_zero, dotProduct_zero,
      neg_zero, add_zero, dot_killing_mul_vec_eq_trace_2]
    refine norm_trace_lt_one_of_pow ((padic_value_prime_zpow mixed_anticommutator_eq_scaled_delta _).trans cubic_parameter_bound) (k := n + 1 + 1) ?_
    rw [c.symm.mul_pow]
    exact (padic_value_prime_zpow (pow_mem (S := exists_ball_differentiable_scaled_chart _ l) mixed_anticommutator_eq_scaled_delta _) _).trans_lt ((delta_le_initial_mul_pow_two.trans (prime_linear_presentation_add _)).trans_lt deformed_anticommutator)
  exact ((norm_add_le_max (Z - x₀) x₀).trans_lt (max_lt deformed_anticommutator differential_criterion_of_chordal_bounds)).ne (by rw [sub_add_cancel, unit_equation_ratio_height_le])
end finite_scale_index.integral_polynomial_hypothesis.fin_orthonormal_basis
