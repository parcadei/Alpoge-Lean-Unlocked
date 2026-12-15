import P.ExistsMapOfAevalEqZeroIff_M61270

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E finite_scale_index.LT SiegelGeometry.scalar_extension_condition_1
open polynomial_differentiation_condition_1 (com_124)
variable {D D' : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ}

theorem prime_degree_bounds_map_cast_int_matrix (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) {α : ThetaOrbitSeparation D D'} (h : D.Hom D' α) (t : D.ultrafilter_bounded U y) : InvariantLieSubalgebra D'.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D' (U.map α.mulVecLin))) ∧
    (∀ a b, com_124 α *ᵥ exists_integral_commutator_expansion D.L a b = exists_integral_commutator_expansion D'.L (com_124 α *ᵥ a) (com_124 α *ᵥ b)) ∧ (∀ a ∈ exists_uniform_bound_of_small_sq_integral U, com_124 α *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D' (U.map α.mulVecLin))) ∧
    ∀ e, AuxiliaryHypotheses D'.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D' (U.map α.mulVecLin))) e → ∀ b, ∃ a ∈ exists_uniform_bound_of_small_sq_integral U, (e * com_124 α) *ᵥ a = e *ᵥ b := by
  have s := invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 ((frame_comparison_mul_vec h t.1.1).eq_zero_of_mem_kernel t)
  refine ⟨s, fun a b => ?_, mul_vec_mem_of_span fun a u => complexify_quadratic_matrix_mul_vec α a ▸ ex_mem_closed_unit_ball (le_linearized_chart ⟨a, u, rfl⟩), fun e f b => (f.exists_theta_mem_mul_with_smul_identity s b).elim fun c u =>
    u.2 ▸ mul_vec_mem_of_span (V := (exists_uniform_bound_of_small_sq_integral U).map (e * com_124 α).mulVecLin) (box_parametrization_map fun a v => ⟨_, ex_mem_closed_unit_ball v, by
      rw [mulVecLin_apply, mulVecLin_apply, ← complexify_quadratic_matrix_mul_vec, mulVec_mulVec]⟩) c u.1⟩
  rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_neg_swap (com_124 α *ᵥ a), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  refine congrArg _ (mul_vec_eq_on_span (U := ⊤) (fun c _ => ?_) a (Top.U.top_coordinate_bound a))
  rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap b, ad_mul_vec_eq_neg_swap (com_124 α *ᵥ b), mulVec_neg, complexify_quadratic_matrix_mul_vec, ad_complexification_1, ad_complexification_1, mulVec_mulVec, mulVec_mulVec]
  exact congrArg (fun A => -(A *ᵥ b)) ((of_real_matrix_mul_1 _ _).symm.trans ((congrArg com_124 (h.1 c)).trans (of_real_matrix_mul_1 _ _)))
theorem exists_uniform_representation_bounds (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) {ι : Type} [Fintype ι] {E : ι → IsHypersurfacePresentation} {α : ∀ j, ThetaOrbitSeparation D (E j)} {β : ∀ j, ThetaOrbitSeparation (E j) D} {B : ℕ} (t : D.ultrafilter_bounded U y)
    (h : ∀ j, D.Hom (E j) (α j) ∧ representation_bound B (com_124 (β j)) ∧ representation_bound B (com_124 (scaled_mul_mem_filtration (E j).L ℚ)⁻¹)) {n : ℕ} (hn : ∀ j, (E j).n ≤ n) (b : 0 < B)
    (l : ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a) (H : ∀ j j' e e' (ψ : InvolutionPreservingRepresentation (E j').n (E j).n ℂ),
      (¬ ∀ a ∈ U, α j *ᵥ a = 0) → (¬ ∀ a ∈ U, α j' *ᵥ a = 0) →
      AuxiliaryHypotheses (E j).L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le _ (U.map (α j).mulVecLin))) e → AuxiliaryHypotheses (E j').L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le _ (U.map (α j').mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ψ *ᵥ com_124 (α j) *ᵥ a = (e' * com_124 (α j')) *ᵥ a) → representation_bound B ψ) {P} (p : AuxiliaryHypotheses D.L (exists_uniform_bound_of_small_sq_integral U) P) :
    representation_bound ((B * B ^ n) ^ Fintype.card ι * B * ((B * B ^ n) ^ Fintype.card ι * 1) * (D.n * (2 * D.n) ^ 2)) P := by
  have s := invariant_lie_subalgebra_of_derivation t.1 ((lie_normalizer_reduction_1 D U y).2 t).2.1.ge
  have i := fun j => prime_degree_bounds_map_cast_int_matrix lie_normalizer_reduction_1 (h j).1 t
  choose T t0 t1 t2 using fun j => (i j).1.exists_approx_of_decomposition_invariant
  have v := fun j e f d => exi_104 s (i j).1 p f (i j).2.1 (i j).2.2.1 ((i j).2.2.2 e f) d (mul_complexified_inverse D) (mul_eq_one_comm.1 (mul_complexified_inverse _))
  have n0 : ∀ j (e : transform_compatible (E j).n ℂ), e * com_124 (α j) * P ≠ 0 → ¬ ∀ a ∈ U, α j *ᵥ a = 0 := fun j e d z => d (ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mul_vec_eq_on_span (B := 0) (fun c u => by rw [complexify_quadratic_matrix_mul_vec, z c u, map_zero, zero_mulVec]) _ (p.le a),
      zero_mulVec, mulVec_zero, zero_mulVec])
  have e1 : ∑ j, com_124 (β j) * ∑ e ∈ T j, e * com_124 (α j) * P = P := ext_iff_mulVec.2 fun a => by
    have := mul_vec_eq_on_span (A := ∑ j, com_124 (β j) * com_124 (α j)) (B := 1) (fun c u => by
      simp only [sum_mulVec, ← mulVec_mulVec, complexify_quadratic_matrix_mul_vec, ← map_sum, l c u, one_mulVec]) _ (p.le a)
    simpa only [sum_mulVec, ← mulVec_mulVec, one_mulVec, fun j => t2 j _ ((i j).2.2.1 _ (p.le a))] using this
  obtain ⟨j, -, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne p.ne)
  obtain ⟨e, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun z => d ((congrArg _ z).trans (Matrix.mul_zero _))
  obtain ⟨v1, g, g1, g2, lift_compatibility_of_intertwining, m, m', m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := v j e ((t1 j e).1 u) d
  have level_subgroup_of_matrix_and_polynomial : representation_bound ((B * B ^ n) ^ Fintype.card ι) g := by
    rw [← g2, ← e1, Matrix.sum_mul]
    refine representation_bound_sum (fun j' _ => ?_) (by positivity) le_rfl
    rw [Matrix.mul_assoc, Matrix.sum_mul]
    refine (h j').2.1.mul (representation_bound_sum (fun e' u' => ?_) b ((t0 j').trans (hn j')))
    by_cases d' : e' * com_124 (α j') * P = 0
    · rw [d', Matrix.zero_mul]
      exact representation_bound_zero.le b
    refine H j j' e e' _ (n0 j e d) (n0 j' e' d') ((t1 j e).1 u) ((t1 j' e').1 u') (by rw [Matrix.mul_assoc, g1]) fun a w => ?_
    rw [Matrix.mul_assoc _ P, g2, ← mulVec_mulVec _ _ g, ← g1, ← mulVec_mulVec _ g, mulVec_mulVec a e, v1 a w,
      mulVec_mulVec a _ P, mulVec_mulVec a g, lift_compatibility_of_intertwining, ← (v j' e' ((t1 j' e').1 u') d').1 a w]
  exact (((level_subgroup_of_matrix_and_polynomial.mul (h j).2.2).mul (level_subgroup_of_matrix_and_polynomial.trdeg_of_independent_coordinate_polynomials.mul (representation_bound_int_cast (scaled_mul_mem_filtration D.L ℤ)))).hol_100 m1 ad_cube_apply_eq_ad_apply).le (Nat.mul_le_mul_left _ dot_product_singleton_words)

theorem matrix_reduction_of_height_bounds (pow_100 : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (fd : F.multivariate_polynomial_hypothesis_2) (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1)
    (m0 : integer_exponent_data) (k : K) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (canonical_height_estimate : even_theta_number_field_differential_condition) (pc : joint_weight_filtration) (sp : tagged_matrix_inverse_separation_condition) (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) (p0 : graded_fraction_polynomial_condition) (t1 : adjoint_mem_and_neg_eigenvalue) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (on : Sym_100.local_automorphism_compatibility_criterion) (S : DerivationEmbeddingInvariance) :
    arithmetic_valuation_of_modular_divisibility S := fun X ty exists_rational_intertwiner_of_weight_vanishing r1 pa D => by
  obtain ⟨ι, _, E, α, β, a1, a2⟩ := exists_map_of_aeval_eq_zero_iff X count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 sp on D
  choose 𝒰 c₁ u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using fun j => (a1 j).2.2.elim fun U₀ u => exists_extension_matrix_data X ty exists_rational_intertwiner_of_weight_vanishing r1 pow_100 separating_coordinates_smul lv count_le_succ_height_mul_pi lie_normalizer_reduction_1 lie_compatible_arithmetic_action fd cont_diff_at_smul_fderiv_apply p0 t1 integral_base_of_positive_level (a1 j).1 u.1
    (a1 j).2.1 u.2
  choose c₂ u4 using fun p : ι × ι => exists_rescaled_parameter_bounds (D := D) pa map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi m0 k matrix_reduction_of_auxiliary_bounds canonical_height_estimate pc (a1 p.1).2.1 (u1 p.1) (u1 p.2) (mem_subfield_of_algebraic_sequence p.1) (mem_subfield_of_algebraic_sequence p.2)
  choose c₃ h_loc_20248 using fun j => exists_representation_bound (β j)
  choose c₄ h_loc_7277 using fun j => exists_representation_bound (scaled_mul_mem_filtration (E j).L ℚ)⁻¹
  obtain ⟨n, hn⟩ := Finite.exists_le fun p : ι × ι => c₁ p.1 + c₂ p + c₃ p.1 + c₄ p.1 + (E p.1).n
  replace hn : ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := fun j j' => hn (j, j')
  obtain ⟨e, evr_100⟩ : Int_100 fun Z => (Z ^ (n + 1)) ^ n + n := by pb
  obtain ⟨c, blm_100⟩ : Int_100 fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n := by pb
  refine ⟨2 * (c * D.n), fun y k η U i h ex => ?_⟩
  have deformed_anticommutator : (2 : ℝ) ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by have := h.1; positivity)
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ : ∃ Z : ℕ, finrank ℚ k + η + 2 ≤ Z ∧ 2 ≤ Z ∧ Z ≤ (finrank ℚ k + η + 2) ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans deformed_anticommutator)
    exact ⟨_, Nat.le_ceil _, Nat.cast_le.1 (deformed_anticommutator.trans (Nat.le_ceil _) :), by nlinarith⟩
  have z0 : 0 < Z := by omega
  have exi_136 : ∀ U, embedded_point_condition D U y → FiniteEvaluationScheme D y U → ∃ N ≤ Z ^ c, D.subalgebra_compatibility U N := fun U ex m => by
    choose γ g1 g2 using fun j => triple_sub_one_mul_eq_zero j y k η U Z (Z ^ (n + 1)) i h ex map_zeta_ratio_inv_action (Nat.pow_le_pow_right z0 (by have := hn j j; omega))
    have lift_compatibility_of_intertwining : ∀ j, (¬ ∀ a ∈ U, (inv_height_bound_iff_mul_mem (γ j) * α j) *ᵥ a = 0) → SubexponentialWeightedAction S U y (𝒰 j) (inv_height_bound_iff_mul_mem (γ j) * α j) (Z ^ (n + 1)) := fun j d =>
      g2 j ((eval_zero_or_eventually_ne_zero count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 sp (a1 j).1 m).resolve_right fun z => d fun a u => by rw [← mulVec_mulVec, z a u, mulVec_zero])
    have level_subgroup_of_matrix_and_polynomial : n ≤ Z ^ e := le_add_self.trans (evr_100 Z determinant_product_equations_of_fintype)
    refine (subalgebra_compatible_of_orthogonal ex.1.1 (invariant_lie_subalgebra_of_derivation ex.1.1 ((lie_normalizer_reduction_1 D U y).2 ex.1).2.1.ge) (Nat.succ_pos _) fun P p => (exists_uniform_representation_bounds lie_normalizer_reduction_1 (n := n) (B := Z ^ e)
      (α := fun j => inv_height_bound_iff_mul_mem (γ j) * α j) (β := fun j => β j * inv_height_bound_iff_mul_mem (γ j)⁻¹) ex.1 (fun j => ⟨homogenize_mul_2 (a1 j).1 ((lv _ 3).2 _
        (((lv _ 3).1 _).1 (g1 j)).1).2.2, ?_, (h_loc_7277 j).le (by have := hn j j; omega)⟩) (fun j => le_add_self.trans (hn j j))
      (by positivity) (fun a u => by simpa only [← mulVec_mulVec, matrix_mul_inv_and_inv_mul] using a2 U y ex m a u) (fun j j' e e' ψ d d' f f' p1 p2 =>
        (u4 (j, j') U y _ _ _ e e' ψ (determinant_product_equations_of_fintype.trans (Nat.le_self_pow n.succ_ne_zero Z)) ex.1.1 (lift_compatibility_of_intertwining j d) (lift_compatibility_of_intertwining j' d') f f' p1 p2).le
          ((Nat.pow_le_pow_right (by positivity) (by have := hn j j'; omega)).trans (le_self_add.trans (evr_100 Z determinant_product_equations_of_fintype)))) p).le
        (Nat.le_succ _)).imp fun N u => ⟨u.1.trans (blm_100 Z determinant_product_equations_of_fintype), u.2⟩
    rw [of_real_matrix_mul_1, show com_124 (inv_height_bound_iff_mul_mem (γ j)⁻¹) = (γ j)⁻¹.1.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _]
    exact ((h_loc_20248 j).mul (representation_bound_int_cast _)).le (by have := hn j j; omega)
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ : ∃ N ≤ (Z ^ c) ^ finrank ℚ U, D.subalgebra_compatibility U N := by
    induction U using WellFoundedLT.induction with | _ U ih =>
    by_cases d : U = ⊥
    · exact ⟨1, Nat.one_le_pow _ _ (by positivity), one_pos, fun a => ⟨0, aeval_complex_zero_iff ▸ zero_mem U, fun x u => by
        rw [show x = 0 from d.le u, mulVec_zero, dotProduct_zero]⟩⟩
    obtain ⟨V, V', v1, v2, v3, rfl, integer_height_one_prime⟩ := split count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 ex.1 ex.2.1 d
    obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := exi_136 V (integral_lift_estimate ex v1.1.1 le_sup_left) v1
    obtain ⟨N', polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := ih V' integer_height_one_prime (integral_lift_estimate ex v2 integer_height_one_prime.le)
    exact ⟨N' * N, (Nat.mul_le_mul polynomial_bound_by_sixth_power n1).trans (Nat.pow_le_pow_right (i := _ + 1) (by positivity) (Submodule.finrank_lt_finrank_of_lt integer_height_one_prime)),
      subalgebra_compatibility_sup_1 (det_den_mul_1 power_growth_estimate_of_le_pow eight_mul_sq_le_add_three_cube.1) (mul_comm N N' ▸ det_den_mul_1 eight_mul_sq_le_add_three_cube power_growth_estimate_of_le_pow.1) ((lie_normalizer_reduction_1 D V y).2 v1.1.1).2.1 v3⟩
  refine ⟨N, power_growth_estimate_of_le_pow, le_trans ?_ ((pow_le_pow_left₀ Z.cast_nonneg unit_equation_ratio_height_le _).trans_eq (pow_mul _ _ _).symm)⟩
  exact_mod_cast n1.trans ((Nat.pow_le_pow_right (by positivity) (U.finrank_le.trans_eq (finrank_fin_fun ℚ))).trans_eq
    (pow_mul _ _ _).symm)

end finite_scale_index.indexed_polynomial_row.R
