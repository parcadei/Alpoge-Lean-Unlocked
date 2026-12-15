import P.MatrixFieldConditionHolds_M57956
import P.MatrixFieldExtensionCondition_M28022
import P.MapBilinearExpression_M85870
import P.FinitePrimeConditionOfMaxValuationDiff_M86707
import P.IntegralPolynomialHypothesisOfAuxCondi_M09995

set_option autoImplicit false
noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem matrix_extension_condition_holds : exists_bounded_rational_period_projection := by
  refine fun ι _ _ R₀ hR hκ => ⟨Fintype.card ι ^ 3 + 2, PolynomialMatrix_4.valuation_comparison_of_relations hR (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters), fun E J W X cont_diff_and_polynomial_of_linear_generators hE blo_104 r st => ?_⟩
  clear hκ hR
  obtain ⟨P, p1, p2⟩ := exists_trace_ratio_separator cont_diff_and_polynomial_of_linear_generators r st
  obtain ⟨f1, f2⟩ := cont_diff_and_polynomial_of_linear_generators.gram_form_eq_quadratic_of_sum
  have fix : ∀ x ∈ W, exists_positive_trace_ratio P *ᵥ x = x := fun x hx => by
    by_contra h
    exact (cont_diff_and_polynomial_of_linear_generators.pos _ (sub_ne_zero.2 (Ne.symm h))).ne' (p2 _ (st _ (sub_mem hx (p1 x))) x)
  have o : ∀ x y, exists_integral_adjoint_separator E x y = x ⬝ᵥ exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) *ᵥ y := fun x y => by
    rw [exists_integral_adjoint_separator]
    congr 2
  have sk : (exists_positive_trace_ratio (pairing_condition_of_abs_det_le E))ᵀ = -exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) := (congrArg (fun x => exists_positive_trace_ratio (pairing_condition_of_abs_det_le x)) cont_diff_and_polynomial_of_linear_generators.ad_kernel_stable).trans (map_neg (rational_matrix_to_real_1.comp matrix_rat_cast) E)
  have sq : exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) * exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) = -1 := by
    rw [← matrix_transform_mul_1, ← coordinate_map_mul_vec, hE.1]
    exact (map_neg (rational_matrix_to_real_1.comp matrix_rat_cast) 1).trans (congrArg _ (map_one _))
  have b : ∀ i j, |exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) i j| ≤ 1 := fun i j => by
    simp only [exists_positive_trace_ratio, pairing_condition_of_abs_det_le, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 i j
  refine ⟨P, p1, fix, ?_⟩
  change _ ∧ J * exists_positive_trace_ratio P = exists_positive_trace_ratio P * J ∧ ∀ i j, |exists_positive_trace_ratio P i j| ≤ _
  simp only [o] at p2 ⊢
  generalize exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) = e at *
  generalize exists_positive_trace_ratio P = p at *
  have a1 : pᵀ * e = pᵀ * e * p := toBilin'.injective (LinearMap.ext₂ fun x y => by
    have := p2 _ (p1 x) y
    rwa [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, dotProduct_sub, mulVec_mulVec, sub_eq_zero,
      ← toBilin'_apply', ← toBilin'_apply'] at this)
  have a2 : pᵀ * e = e * p := by
    have := congrArg transpose a1
    simp only [transpose_mul, transpose_transpose, sk, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    exact a1.trans this.symm
  have a3 : p * (J * p) = J * p := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (st _ (p1 _))]
  have le_one_sub_inv_mul : J * p = p * J := by
    have := congrArg (fun x => e * (xᵀ * e)) a3
    simp only [transpose_mul, mul_assoc, a2] at this
    simp only [← mul_assoc Jᵀ, f1, neg_mul, mul_neg, ← mul_assoc pᵀ, mul_assoc e J, a2] at this
    simp only [← mul_assoc e, sq, neg_mul, one_mul, neg_neg] at this
    exact a3.symm.trans this
  refine ⟨fun x y => by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a2], le_one_sub_inv_mul, fun i j => ?_⟩
  have pp : p * p = p := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, fix _ (p1 _)]
  rw [f1] at f2
  have iterate_two_pow_le_ack : pᵀ * -(e * J) = -(e * J) * p := by rw [mul_neg, ← mul_assoc, a2, mul_assoc, ← le_one_sub_inv_mul, neg_mul, mul_assoc]
  have s1 := f2.posSemidef.conjTranspose_mul_mul_same p
  have s2 := f2.posSemidef.conjTranspose_mul_mul_same (1 - p)
  rw [conjTranspose_eq_transpose_of_trivial] at s1 s2
  rw [iterate_two_pow_le_ack, mul_assoc, pp] at s1
  rw [transpose_sub, transpose_one, sub_mul, iterate_two_pow_le_ack, one_mul, mul_sub, mul_one, sub_mul, mul_assoc _ p, pp, sub_self,
    sub_zero] at s2
  have := abs_matrix_mul_entry_le_2 (abs_matrix_mul_entry_le_2 blo_104 b) (abs_entry_le_of_pos_semidef s1 fun l => (sub_nonneg.1 s2.diag_nonneg).trans
    ((neg_le_abs _).trans (abs_matrix_mul_entry_le_2 b blo_104 l l))) i j
  rw [neg_mul, mul_neg, mul_assoc, mul_assoc, ← mul_assoc e, sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, cont_diff_and_polynomial_of_linear_generators.sq,
    neg_one_mul, Matrix.neg_apply, abs_neg] at this
  have first_variable_not_mem_ideal := (abs_nonneg _).trans (blo_104 i j)
  refine this.trans (le_of_eq_of_le (b := (Fintype.card ι ^ 3 : ℕ) * X ^ 2) (by push_cast; ring) ?_)
  rw [pow_add]
  exact mul_le_mul (nat_cast_le_pow_of_two_le_1 (by linarith) _) (by gcongr; linarith) (by positivity) (by positivity)

theorem intermediate_field_matrix_criterion (P : matrix_field_extension_condition) (valuation_bound_of_zero_free_polydisc : intermediate_field_property_2) : matrix_descent_condition := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, evr_100, P⟩ := P (ι × ι) _ (hR.E 1) (PolynomialMatrix_4.card_self_prod_le hR hκ)
  rw [PolynomialMatrix_4.exp_iterate_add] at evr_100
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, PolynomialMatrix_4.con_101 (k := 3) hR (by have := PolynomialMatrix_4.up (k := 3) evr_100; have := PolynomialMatrix_4.exists_alg_hom_of_relations 3 hκ; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters), ?_⟩
  clear evr_100 hκ hR
  intro E J θ k _ η X C 𝒪 N' T D hE first_variable_not_mem_ideal blo_104 env is_compatible_lie_extension hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have eta_pos := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, hlo_145⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => valuation_nat_eq_one_of_comap_eq (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (valuation_bound_of_zero_free_polydisc ι E J θ).2.2.2.1 T
    have ne : valuation_nat_eq_one_of_comap_eq (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (valuation_nat_eq_one_of_comap_eq (2 • 1)) W T' ((valuation_bound_of_zero_free_polydisc ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨valuation_nat_eq_one_of_comap_eq a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N is_compatible_lie_extension => by
        obtain ⟨u, eventually_one_le_weighted_norm_sq, hu⟩ := G σ hσ N is_compatible_lie_extension
        refine ⟨_, (valuation_bound_of_zero_free_polydisc ι E J θ).2.2.2.2.2 N σ u eventually_one_le_weighted_norm_sq, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((mul_vec_flatten u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * pairing_condition_of_abs_det_le E * pairing_condition_of_abs_det_le a).trace = z) →
        Dual (norm_sq_mul_pow_le_sum_of_squares E) (𝒪.map φ) (valuation_nat_eq_one_of_comap_eq (exists_positive_trace_ratio w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = valuation_nat_eq_one_of_comap_eq (2 • a) from rfl, mixed_monomial_matrix_identity, trace_pairing_eq_matrix_trace valuation_bound_of_zero_free_polydisc, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.cont_diff_and_polynomial_of_linear_generators.pos (mixed_monomial_coordinate (valuation_nat_eq_one_of_comap_eq (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((valuation_nat_eq_one_of_comap_eq (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := matrix_coordinate_bound_of_valuation_bound valuation_bound_of_zero_free_polydisc hE blo_104
      have power_growth_estimate_of_le_pow := nat_cast_le_pow_of_two_le_1 p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize exists_bounded_radical_certificate (norm_sq_mul_pow_le_sum_of_squares E) (norm_sq_mul_pow_le_sum_of_squares J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right power_growth_estimate_of_le_pow (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 first_variable_not_mem_ideal, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) eta_pos, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((hlo_145 _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((hlo_145 _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [trace_pairing_eq_matrix_trace valuation_bound_of_zero_free_polydisc] at hz
      exact ⟨z, by exact_mod_cast hz⟩

theorem finite_matrix_of_valuation_bound (valuation_bound_of_zero_free_polydisc : intermediate_field_property_2) (r1 : maximal_valuation_difference) : matrix_descent_condition_2 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, evr_100, e1⟩ := matrix_extension_condition_holds (ι × ι) _ (hR.E 1) (PolynomialMatrix_4.card_self_prod_le hR hκ)
  rw [PolynomialMatrix_4.exp_iterate_add] at evr_100
  refine ⟨c, PolynomialMatrix_4.up evr_100, fun E J X C cont_diff_and_polynomial_of_linear_generators hE first_variable_not_mem_ideal blo_104 env => ?_⟩
  obtain ⟨W, ⟨⟨tez_100, twm_100, -⟩, -⟩, hlo_145⟩ := env.least
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := e1 _ _ W X ((valuation_bound_of_zero_free_polydisc ι E J 0).2.1 cont_diff_and_polynomial_of_linear_generators) ((valuation_bound_of_zero_free_polydisc ι E J 0).2.2.1 hE) (fun p q => by
    rw [norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply]
    split_ifs
    exacts [blo_104 _ _, abs_zero.trans_le first_variable_not_mem_ideal]) tez_100 twm_100
  obtain ⟨e, Q, e0, hQ⟩ := exists_common_denominator_of_transcendental P
  have fix : ∀ x ∈ C, exists_ball_eventually_regular P x = x := fun x hx => mul_add_eq_iff_of_lt (Matrix.ext fun i j =>
    congrFun ((trace_ratio_matrix_action P x).trans (p2 _ ((hlo_145 _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • exists_ball_eventually_regular P (pairing_condition_of_abs_det_le z) = pairing_condition_of_abs_det_le (exists_ball_eventually_regular Q z) := fun z => by rw [map_matrix_action, ← hQ, homogeneous_family_smul_pow]
  refine ⟨exists_ball_eventually_regular P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((hlo_145 _).1 (trace_ratio_matrix_action P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := projection_eq_of_bracket_eq_zero (valuation_nat_eq_one_of_comap_eq (exists_positive_trace_ratio x)) (valuation_nat_eq_one_of_comap_eq (exists_positive_trace_ratio y))
    rw [← trace_ratio_matrix_action, ← trace_ratio_matrix_action, trace_pairing_eq_matrix_trace valuation_bound_of_zero_free_polydisc, trace_pairing_eq_matrix_trace valuation_bound_of_zero_free_polydisc] at this
    exact_mod_cast this
  · convert closed_pair_orbit_bound (a, b) (i, j)
    simp [exists_ball_eventually_regular, valuation_nat_eq_one_of_comap_eq, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : norm_sq_mul_pow_le_sum_of_squares J * exists_positive_trace_ratio (pairing_condition_of_abs_det_le Q) = exists_positive_trace_ratio (pairing_condition_of_abs_det_le Q) * norm_sq_mul_pow_le_sum_of_squares J := by
      have : exists_positive_trace_ratio (pairing_condition_of_abs_det_le Q) = (e : ℝ) • exists_positive_trace_ratio P := by
        rw [← hQ]
        ext p q
        simp [exists_positive_trace_ratio]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show norm_sq_mul_pow_le_sum_of_squares J * exists_positive_trace_ratio P = _ from transpose_mul_form_eq_form_mul]
    have bracket_quadratic_form_le : exists_ball_eventually_regular Q 1 = (e : ℤ) • 1 := representation_ext (by rw [← int, matrix_cast_smul, det_bound_one, fix 1 C.one_mem, Int.cast_natCast])
    have exists_monic_division_degree_bound : ∀ i j, (e : ℤ) * N ∣ (exists_ball_eventually_regular Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * block_diagonal_adjoint Q j l) i l := by
        rw [show (e : ℤ) • u = u * exists_ball_eventually_regular Q 1 by rw [bracket_quadratic_form_le, Matrix.mul_smul, mul_one], mul_apply]
        simp only [matrix_action_eq_sum_blocks, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, matrix_action_eq_sum_blocks, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (block_diagonal_adjoint Q j l) (commute_block_diagonal_adjoint c1 j l) i l)
    choose m hm using exists_monic_division_degree_bound
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← matrix_cast_smul]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

theorem field_condition_of_matrix_criterion (c0 : uniformized_torsion_subgroup) (map_zeta_ratio_inv_action : rational_matrix_subspace_polynomial_bounds) (determinant_product_equations_of_fintype : projective_field_bounds_for_matrix_subgroups) (height_one_prime_weight : PolynomialMatrix_4.analytic_height_condition_2) (e2 : double_block_equiv) (spe_100 : matrix_descent_condition) (finite_prime_condition_of_max_valuation_diff : matrix_descent_condition_2) : matrix_extension_condition := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨a1, h_le_6287, map_zeta_ratio_inv_action⟩ := map_zeta_ratio_inv_action ι R₀ hR hκ
  obtain ⟨a2, h_le_977, determinant_product_equations_of_fintype⟩ := determinant_product_equations_of_fintype ι R₀ hR hκ
  obtain ⟨c, h_ne_zero_720, height_one_prime_weight⟩ := height_one_prime_weight ι R₀ hR hκ
  obtain ⟨a3, h_le_4920, spe_100⟩ := spe_100 ι R₀ hR hκ
  obtain ⟨le_one_sub_inv_mul, h_le_8825, finite_prime_condition_of_max_valuation_diff⟩ := finite_prime_condition_of_max_valuation_diff ι R₀ hR hκ
  refine ⟨(a3 + le_one_sub_inv_mul + 2) * a2 + (c.factorial + (a3 + (a3 + le_one_sub_inv_mul + 2) * a1)) * c, PolynomialMatrix_4.con_101 (k := 4) hR (by have := PolynomialMatrix_4.up (k := 4) h_ne_zero_720; have := PolynomialMatrix_4.up (k := 4) h_le_6287; have := PolynomialMatrix_4.up (k := 4) h_le_977; have := PolynomialMatrix_4.up (k := 4) h_le_8825; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters), ?_⟩
  clear h_ne_zero_720 h_le_6287 h_le_977 h_le_4920 h_le_8825 hκ hR
  intro E J θ k _ η X 𝔫 q T D hE first_variable_not_mem_ideal blo_104 pf mt exi_145 G
  obtain ⟨C, env⟩ := e2 ι E J T.cont_diff_and_polynomial_of_linear_generators
  obtain ⟨pr, e, e0, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq⟩ := finite_prime_condition_of_max_valuation_diff E J X C T.cont_diff_and_polynomial_of_linear_generators hE first_variable_not_mem_ideal blo_104 env
  have q0 := exi_145.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    integral_matrix_level_condition (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ real_matrix_level_condition J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := spe_100 E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE first_variable_not_mem_ideal blo_104 env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N is_compatible_lie_extension => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, eventually_one_le_weighted_norm_sq, u1, mem_subfield_of_algebraic_sequence⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.cont_diff_and_polynomial_of_linear_generators.exists_universal_support_polynomial eventually_one_le_weighted_norm_sq).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N is_compatible_lie_extension).1 _ p eventually_one_le_weighted_norm_sq, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (wed_100 | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 wed_100
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => congruent_intertwiner_mul (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := mem_subfield_of_algebraic_sequence y hy
        exact ⟨z, hz, congruent_intertwiner_mul h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear spe_100 finite_prime_condition_of_max_valuation_diff G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • pairing_condition_of_abs_det_le l))ᵀ * pairing_condition_of_abs_det_le E * pairing_condition_of_abs_det_le a).trace = z := fun l r aeval_eq_zero_iff_of_prime_relation hl => integral_trace_on_closure fun a ha => by
    have tendsto_inv_pow_at_top_zero : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos aeval_eq_zero_iff_of_prime_relation q0).ne'
    have h_loc_7113 : (r : ℤ) ∣ q := by exact_mod_cast aeval_eq_zero_iff_of_prime_relation
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (pairing_condition_of_abs_det_le a) = pairing_condition_of_abs_det_le b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := linear_independence_eq _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((h_loc_7113.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := core_condition_22 m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, matrix_cast_smul, matrix_cast_smul, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact h_loc_7113.mul_right _
    refine ⟨z, ?_⟩
    rw [ad_cube_apply_eq_ad_apply, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (pairing_condition_of_abs_det_le l)ᵀ = pairing_condition_of_abs_det_le lᵀ from rfl,
      ← coordinate_map_mul_vec, ← coordinate_map_mul_vec, matrix_action_eq_arithmetic_action_2, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (pairing_condition_of_abs_det_le x * pr (pairing_condition_of_abs_det_le y)).trace = r * z := fun x r aeval_eq_zero_iff_of_prime_relation hx y => by
    have tendsto_inv_pow_at_top_zero : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos aeval_eq_zero_iff_of_prime_relation q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r aeval_eq_zero_iff_of_prime_relation fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [ad_cube_apply_eq_ad_apply, dot_product_singleton_words _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (pairing_condition_of_abs_det_le (-(x * E))ᵀ)ᵀ = pairing_condition_of_abs_det_le (-(x * E))ᵀᵀ from rfl, ← coordinate_map_mul_vec, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have eta_pos := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have elimination_ideal : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 elimination_ideal hδ ⊢
  have period_series_value := matrix_coordinate_transfer (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + le_one_sub_inv_mul)) δ0 m1 dot_product_singleton_words (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((number_field_polynomial_data_2 i j a b).trans (pow_le_pow_left₀ (by linarith) elimination_ideal _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [map_matrix_unit, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have self_adjoint_lie_projection_reindex : ∀ n, (p ^ (a3 + le_one_sub_inv_mul) + 2) ^ n ≤ p ^ ((a3 + le_one_sub_inv_mul + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + le_one_sub_inv_mul) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, bounded_relation_complexity_of_projection, hN⟩ := (map_zeta_ratio_inv_action _ _ (by positivity) period_series_value).2 env.nd
  have is_compatible_lie_extension := bounded_relation_complexity_of_projection.1
  refine ⟨(determinant_product_equations_of_fintype _ (by positivity)).1 _ _ ((self_adjoint_lie_projection_reindex a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, ideal_point_of_divisibility (U := 𝔫.toSubmodule) exi_145 (by positivity)
      (height_one_prime_weight 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r aeval_eq_zero_iff_of_prime_relation x hx h i j => ?_), ?_⟩
  · rw [env.exists_common_valuation_denominator]
    exact ((determinant_product_equations_of_fintype _ (by positivity)).2.2 _ ⊥ period_series_value fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := bounded_relation_complexity_of_projection.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r aeval_eq_zero_iff_of_prime_relation h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, map_matrix_unit, trace_single_mul, sub_eq_zero] at this
    rw [dot_product_singleton_words _ hB, trace_mul_comm, ← this] at hz
    simp only [pairing_condition_of_abs_det_le, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (nat_cast_le_pow_of_two_le_1 p2 _) (mul_le_mul hδ (hN.trans (self_adjoint_lie_projection_reindex a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end MatrixSubmoduleGeometry
