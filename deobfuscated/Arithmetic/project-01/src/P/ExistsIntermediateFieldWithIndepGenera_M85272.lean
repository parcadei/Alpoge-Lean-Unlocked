import P.HeightLeProjectedHeightAddConst_M72279
import P.WedgeDerivativePullbackSmul_M60958
import P.PolynomialExpressionBoundMapOfMonomial_M42234
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.G
open MvPolynomial ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5 ValuedFieldExtensions_3.EmbeddingParameters Matrix
open ValuedFieldExtensions_3.Moc_101 (scaled_ratio_mem_valuation_subring homogeneous_linear_combination_2 eval_linear_fraction_generators)
attribute [local irreducible] exists_ring_maps_with_nilpotent_images
variable {M κ δ k G : ℕ} {D : OrthogonalMatrixSplitting M κ δ}
def ArithmeticProjectorData (x : number_field_coordinates M) : Prop := ∀ j, ∃ q : ℚ, x j = q

theorem polynomial_expression_bound_map_of_monomials (ok : D.AffineRelationSystem k G) (homogeneous_relation_matrix : D.InvolutionPreservingRepresentation) {a b : Fin (M + 1) → OrthogonalTripotentDecomposition M base_field} (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (norm_bound_operator_action : ∀ j, bind₁ b (a j) = X j) (bounded_aeval_int : ∀ j, bind₁ a (b j) = X j) (bounded_relation_complexity_of_section_coordinate : ∀ x, ArithmeticProjectorData x → ArithmeticProjectorData (exists_ball_eventually_regular a x)) (norm_leading_coeff_mul_le : ∀ x, ArithmeticProjectorData x → ArithmeticProjectorData (exists_ball_eventually_regular b x)) :
    ∃ D' : OrthogonalMatrixSplitting M κ δ, D'.AffineRelationSystem k G ∧ D'.InvolutionPreservingRepresentation ∧ ∀ y ∈ D'.P 1, exists_ball_eventually_regular a y ∈ D.P 1 := by
  obtain ⟨F, hF⟩ : ∃ F : Fin (M + 1) → OrthogonalTripotentDecomposition M base_field, ∀ j, F j = bind₁ a (bind₁ D.F (b j)) := ⟨_, fun _ => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = D.I.comap (bind₁ b) := ⟨_, rfl⟩
  have mem_prime_ideal_iff_dvd : ∀ P, P ∈ I ↔ bind₁ b P ∈ D.I := fun P => by rw [hI, Ideal.mem_comap]
  have upper_half_plane_twist : ∀ (L : Type) [Field L] [Algebra base_field L] (y : Fin (M + 1) → L), exists_ball_eventually_regular a (cont_diff_at_complex_linear_apply F y) = cont_diff_at_complex_linear_apply D.F (exists_ball_eventually_regular a y) := fun L _ _ y => by
    rw [show cont_diff_at_complex_linear_apply F y = exists_ball_eventually_regular b (cont_diff_at_complex_linear_apply D.F (exists_ball_eventually_regular a y)) from funext fun j => by
      rw [cont_diff_at_complex_linear_apply, hF, ← aeval_substitution_eq_aeval_bind, ← aeval_substitution_eq_aeval_bind]; rfl, regular_map_left_inverse norm_bound_operator_action]
  have polynomial_eval_at_point : ∀ y : number_field_coordinates M, I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field y ↔ D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (exists_ball_eventually_regular a y) := fun y => ⟨fun h P p => (aeval_substitution_eq_aeval_bind a y P).trans (h ((mem_prime_ideal_iff_dvd _).2 (by
    rwa [bind_left_inverse norm_bound_operator_action]))), fun h P p => (congrArg (aeval · P) (regular_map_left_inverse bounded_aeval_int y)).symm.trans ((aeval_substitution_eq_aeval_bind b _ P).trans (h ((mem_prime_ideal_iff_dvd P).1 p)))⟩
  have e0 : ∀ y : number_field_coordinates M, exists_ball_eventually_regular a y = 0 → y = 0 := fun y h => by rw [← regular_map_left_inverse bounded_aeval_int y, h, homogeneous_linear_eval_zero hb]
  have := D.prime
  let D' : OrthogonalMatrixSplitting M κ δ := ⟨D.two, D.pos, I, hI ▸ Ideal.IsPrime.comap _, fun P p m => by
      rw [mem_prime_ideal_iff_dvd, ← homogeneous_component_bind_linear hb]; exact D.hom _ ((mem_prime_ideal_iff_dvd P).1 p) m,
    ((Ideal.quotientEquivAlgOfEq base_field (Ideal.ext fun P => (mem_prime_ideal_iff_dvd P).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := (Ideal.Quotient.mkₐ base_field D.I).comp (bind₁ b))
        ((Ideal.Quotient.mkₐ_surjective base_field D.I).comp fun P => ⟨_, bind_left_inverse norm_bound_operator_action P⟩))).trdeg_eq.trans D.dim,
    F, fun j => by
      have := (hb j).aeval D.F D.induced_element_map
      rw [mul_one] at this
      rw [hF]
      exact homogeneous_bind_linear ha this, fun P p => by
      rw [mem_prime_ideal_iff_dvd, bind₁_bind₁, show (fun j => bind₁ b (F j)) = fun j => bind₁ D.F (b j) from funext fun j => by rw [hF, bind_left_inverse norm_bound_operator_action],
        ← bind₁_bind₁]
      exact D.maps _ ((mem_prime_ideal_iff_dvd P).1 p),
    fun y h z => e0 y (D.nd _ ((polynomial_eval_at_point y).1 h) (by rw [← upper_half_plane_twist, z, homogeneous_linear_eval_zero ha]))⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ v : number_field_coordinates M, affineHeight_1 (exists_ball_eventually_regular a v) ≤ affineHeight_1 v + C := height_linear_forms_le a ha
  obtain ⟨C', hC'⟩ : ∃ C : ℝ, ∀ v : number_field_coordinates M, affineHeight_1 (exists_ball_eventually_regular b v) ≤ affineHeight_1 v + C := height_linear_forms_le b hb
  have component_mul_projection_apply : ∀ l y, y ∈ D'.P l ↔ exists_ball_eventually_regular a y ∈ D.P l := fun l y => ⟨fun h => ⟨mt (e0 y) h.1, (polynomial_eval_at_point y).1 h.2.1, bounded_relation_complexity_of_section_coordinate y h.2.2.1,
      h.2.2.2.map (Z := fun v w => exists_ball_eventually_regular a v = w) (C := C) (fun v w e => (upper_half_plane_twist _ v).trans (congrArg _ e)) (fun v w e => by rw [← e]; exact hC v) rfl⟩,
    fun h => ⟨fun z => h.1 (by rw [z, homogeneous_linear_eval_zero ha]), (polynomial_eval_at_point y).2 h.2.1, (congrArg ArithmeticProjectorData (regular_map_left_inverse bounded_aeval_int y)).mp (norm_leading_coeff_mul_le _ h.2.2.1),
      h.2.2.2.map (Z := fun w v => exists_ball_eventually_regular a v = w) (C := C') (fun w v e => (upper_half_plane_twist _ v).trans (congrArg _ e))
        (fun w v e => by rw [← regular_map_left_inverse bounded_aeval_int v, e]; exact hC' w) rfl⟩⟩
  refine ⟨D', ⟨ok.le, fun y h => (polynomial_eval_at_point y).2 (ok.cut _ fun P p d => ?_), fun y h => (ok.trace_span_of_paired_scalars _ ((component_mul_projection_apply _ y).1 h)).imp fun c u => (component_mul_projection_apply _ _).2 (by
      rwa [homogeneous_family_smul_pow ha, pow_one, show D'.F = F from rfl, upper_half_plane_twist]), fun H ⟨u, e, l, v⟩ => ?_⟩, ⟨fun P p l => ?_, fun L _ _ x φ V e t hφ v w => ?_⟩,
    fun y => (component_mul_projection_apply 1 y).1⟩
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun m u => (aeval_substitution_eq_aeval_bind a y _).trans (h _ ((mem_prime_ideal_iff_dvd _).2 (by rw [bind_left_inverse norm_bound_operator_action]; exact D.hom P p m))
      ((homogeneous_bind_linear ha (homogeneousComponent_isHomogeneous m P)).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 u).trans d)))
  · obtain ⟨x, p, q⟩ := ok.dense (bind₁ b H) ⟨mt (mem_prime_ideal_iff_dvd H).2 u, e, l, homogeneous_bind_linear hb v⟩
    exact ⟨exists_ball_eventually_regular b x, (component_mul_projection_apply _ _).2 (by rwa [regular_map_left_inverse norm_bound_operator_action]), (aeval_substitution_eq_aeval_bind b x H).trans_ne q⟩
  · rw [← bind_left_inverse bounded_aeval_int P, homogeneous_relation_matrix.1 _ ((mem_prime_ideal_iff_dvd P).1 p) (homogeneous_bind_linear hb l), map_zero]
  have s : ∀ j, x j ∈ Submodule.span base_field (Set.range (exists_ball_eventually_regular a x)) := fun j => congrFun (regular_map_left_inverse bounded_aeval_int x) j ▸ aeval_mem_span_of_homogeneous_one (hb j) (exists_ball_eventually_regular a x)
  refine (homogeneous_relation_matrix.2 L (exists_ball_eventually_regular a x) φ V (Ideal.ext fun P => (Eq.congr_left (aeval_substitution_eq_aeval_bind a x P)).trans ((Ideal.ext_iff.1 e _).trans ((mem_prime_ideal_iff_dvd _).trans (by
      rw [bind_left_inverse norm_bound_operator_action])))) (eq_top_iff.2 (t.ge.trans (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun j =>
    (Submodule.span_le (p := Subalgebra.toSubmodule (IntermediateField.adjoin base_field (Set.range (exists_ball_eventually_regular a x))).toSubalgebra)).2
      (IntermediateField.subset_adjoin _ _) (s j))))) ?_ (fun c u O o => (v c u O o).trans (Finset.sup_le fun j _ => specialization_mem_span o (s j))) w).trans
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => aeval_mem_span_of_homogeneous_one (ha j) x))
  rw [← upper_half_plane_twist, ← show φ ∘ x = cont_diff_at_complex_linear_apply F x from hφ]
  exact funext fun j => by rw [Function.comp_apply, exists_ball_eventually_regular, comp_aeval_apply]; rfl

theorem exists_intermediate_field_with_indep_generators (A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ) (x : number_field_coordinates M) (h : ArithmeticProjectorData x) : ArithmeticProjectorData (A.map (algebraMap ℚ base_field) *ᵥ x) := fun j => by
  choose q hq using h
  exact ⟨(A *ᵥ q) j, by rw [show x = algebraMap ℚ base_field ∘ q from funext hq, ← RingHom.map_mulVec]; rfl⟩

theorem homogeneous_relations_change_basis (det : modular_matrix_condition_4) : bounded_splitting_with_affine_relations := fun M κ δ D k G ok g U homogeneous_relation_matrix h_loc_3277 symmetric_shear_conjugation dedekind_valuation_condition_1 low => by
  have := ok.le
  have := D.two
  have li : ∀ c : Fin (M + 1) → base_field, ∑ l, C (c l) * X l ∈ D.I → c = 0 := fun c h => funext fun i => by
    simpa [Pi.single_apply] using congrArg (eval (Pi.single i 1)) (homogeneous_relation_matrix.1 _ h (.sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _))
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := pair_indexed_matrix.valuation_comparison_of_linear_forms (isHomogeneous_X base_field) li ok.dense (g := 0) (H := 1) ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, le_rfl,
    isHomogeneous_one _ _⟩ (by omega)
  simp only [eval_X] at y2
  obtain ⟨B, hB⟩ : ∃ B, B = (of y)ᵀ.adjugate := ⟨_, rfl⟩
  have constantZero_1 : B.det ≠ 0 := by rw [hB, det_adjugate, det_transpose]; exact pow_ne_zero _ y2
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := ok.dense _ (pair_indexed_matrix.uniform_polynomial_criterion_mono (pair_indexed_matrix.uniform_polynomial_criterion_prod (g := 1) (H := fun i => ∑ l, C (B i l) * X l) fun i =>
    ⟨fun q => constantZero_1 (det_eq_zero_of_row_eq_zero i (congrFun (li _ q))), 1, le_rfl, .sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _⟩)
      (by rw [Fintype.card_fin]; omega))
  simp only [map_prod, map_sum, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at determinant_product_equations_of_fintype
  replace determinant_product_equations_of_fintype : ∀ i, (B *ᵥ z) i ≠ 0 := determinant_product_equations_of_fintype
  obtain ⟨A, hA⟩ : ∃ A : Matrix _ _ ℚ, A.map (algebraMap ℚ base_field) = diagonal (fun i => ((B *ᵥ z) i)⁻¹) * B := by
    choose q hq using fun i => (mixed_anticommutator_eq_scaled_delta i).1.2.2.1
    have e : B = (of q)ᵀ.adjugate.map (algebraMap ℚ base_field) := by
      rw [hB, show (of y)ᵀ = (algebraMap ℚ base_field).mapMatrix (of q)ᵀ from Matrix.ext fun i j => hq j i, ← RingHom.map_adjugate]; rfl
    choose r hr using exists_intermediate_field_with_indep_generators (of q)ᵀ.adjugate z map_zeta_ratio_inv_action.2.2.1
    exact ⟨of fun i j => (r i)⁻¹ * (of q)ᵀ.adjugate i j, Matrix.ext fun i j => by rw [diagonal_mul, e, hr]; simp⟩
  have exists_preimage_of_mem_degree_zero : IsUnit A.det := Ne.isUnit ((map_ne_zero (algebraMap ℚ base_field)).1 (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (determinant_product_equations_of_fintype i)) constantZero_1))
  have ev : ∀ (N : Matrix (Fin (M + 1)) _ base_field) (x : number_field_coordinates M), exists_ball_eventually_regular (fun i => scaled_ratio_mem_valuation_subring (N i) X) x = N *ᵥ x := fun N x => funext fun i => eval_linear_fraction_generators _ _
  have exists_uniform_adjoint_residual_bound : ∀ N N' : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ, N * N' = 1 → ∀ j, bind₁ (fun i => scaled_ratio_mem_valuation_subring (N'.map (algebraMap ℚ base_field) i) X)
      (scaled_ratio_mem_valuation_subring (N.map (algebraMap ℚ base_field) j) X) = X j := fun N N' e j => MvPolynomial.funext fun x => by
    rw [CompatibleValuationFamily.eval_bind_sum_elim, eval_linear_fraction_generators, eval_X, show CompatibleValuationFamily.exists_ball_eventually_regular (fun i => scaled_ratio_mem_valuation_subring (N'.map (algebraMap ℚ base_field) i) X) x = N'.map (algebraMap ℚ base_field) *ᵥ x from
      funext fun i => eval_linear_fraction_generators _ _]
    exact (congrFun (mulVec_mulVec x _ _) j).trans (by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec])
  obtain ⟨D', o, m, p⟩ := polynomial_expression_bound_map_of_monomials ok homogeneous_relation_matrix (fun j => homogeneous_linear_combination_2 _ (isHomogeneous_X base_field)) (fun j => homogeneous_linear_combination_2 _ (isHomogeneous_X base_field))
    (exists_uniform_adjoint_residual_bound _ _ (nonsing_inv_mul A exists_preimage_of_mem_degree_zero)) (exists_uniform_adjoint_residual_bound _ _ (mul_nonsing_inv A exists_preimage_of_mem_degree_zero)) (fun x h => by rw [ev]; exact exists_intermediate_field_with_indep_generators _ x h) fun x h => by rw [ev]; exact exists_intermediate_field_with_indep_generators _ x h
  refine ⟨D', o, m, fun v h => ?_⟩
  obtain ⟨x, hx, e⟩ : ∃ x ∈ D.P 1, ∀ i, v i = ((B *ᵥ z) i)⁻¹ * (B *ᵥ x) i := ⟨_, p v h, fun i => by
    refine Eq.trans ?_ (mulVec_diagonal (fun i => ((B *ᵥ z) i)⁻¹) _ i)
    rw [mulVec_mulVec, ← hA, ev, mulVec_mulVec, ← Matrix.map_mul, mul_nonsing_inv A exists_preimage_of_mem_degree_zero,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]⟩
  obtain ⟨j, v0⟩ := Function.ne_iff.1 h.1
  replace v0 : v j ≠ 0 := v0
  have threshold_subspace_1 := zero_le_one.trans dedekind_valuation_condition_1
  have exists_monic_division_degree_bound : ∀ w i, (of fun l => if l = i then w else y l).det = (B *ᵥ w) i := fun w i => by
    rw [hB, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
    exact congrArg Matrix.det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [updateRow_apply, e])
  have c : ((M + 1) * (2 * (M + 1) * (1 + (M + 1))) : ℕ) ≤ T 4 k := flat_local_transfer_1 3 0 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0)).mul
    ((Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0))).mul (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0))))
  rw [one_mulVec, ← affine_height_smul v (inv_ne_zero v0)]
  refine ((affine_height_comp_le (Fin.cons 1 ((v j)⁻¹ • v) : Fin (M + 2) → base_field) Fin.succ).trans ((pair_indexed_matrix.height_cons_one_le_sum _).trans (Finset.sum_le_card_nsmul _ _
    (2 * (M + 1 : ℕ) * (U + (1 : ℕ) * (M + 1 : ℕ))) fun i _ => ?_))).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (by linarith)))
  swap
  · rw [Finset.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 dedekind_valuation_condition_1) (show (0 : ℝ) ≤ (M + 1) * (M + 1) * (M + 1) by positivity)]
  by_cases i0 : v i = 0
  · refine le_trans ?_ (show (0 : ℝ) ≤ _ by positivity)
    have := affine_height_pow ![1, (0 : base_field)] 2
    rw [show (fun i => ![1, (0 : base_field)] i ^ 2) = ![1, 0] from funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)] at this
    rw [Pi.smul_apply, i0, smul_zero]
    push_cast at this
    linarith
  have x0 : ∀ i, v i ≠ 0 → (B *ᵥ x) i ≠ 0 := fun i a => right_ne_zero_of_mul ((e i).symm.trans_ne a)
  let ν : Fin 2 × Fin (M + 1) → number_field_coordinates M := fun u => if u = (0, j) then x else if u = (1, i) then z else y u.2
  have n : ∀ k, ν (0, k) = (if k = j then x else y k) ∧ ν (1, k) = (if k = i then z else y k) ∧
      ν (Equiv.swap (0, j) (1, i) (0, k)) = (if k = j then z else y k) ∧ ν (Equiv.swap (0, j) (1, i) (1, k)) = if k = i then x else y k :=
    fun k => ⟨by simp [ν], by simp [ν], by by_cases u : k = j <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have t := det _ 1 (g.submatrix (Equiv.funUnique _ _) (Equiv.funUnique _ _)) (fun _ => ν) (fun _ => Equiv.swap (0, j) (1, i)) U
    (by rwa [det_submatrix_equiv_self]) (fun l => by
      simp only [Fin.forall_fin_two, n, exists_monic_division_degree_bound]
      exact ⟨⟨x0 j v0, determinant_product_equations_of_fintype j⟩, determinant_product_equations_of_fintype i, x0 i i0⟩) (by linarith) fun u => by
      rw [submatrix_mulVec_equiv]
      refine (affine_height_comp_le _ _).trans (le_trans (le_of_eq ?_) (low (ν (u 0)) ?_))
      · exact congrArg (fun w => affineHeight_1 (g *ᵥ w)) (funext fun l => Fin.prod_univ_one _)
      · simp only [ν]
        split_ifs
        exacts [hx, D.dist_le_of_approximates_linear (by omega) map_zeta_ratio_inv_action, D.dist_le_of_approximates_linear (by omega) (mixed_anticommutator_eq_scaled_delta _).1]
  simp only [Fin.prod_univ_two, n, exists_monic_division_degree_bound, Fin.sum_univ_one] at t
  refine le_trans (le_of_eq ?_) t
  rw [← affine_height_smul _ (mul_ne_zero (x0 j v0) (determinant_product_equations_of_fintype i))]
  refine congrArg affineHeight_1 (funext (Fin.forall_fin_two.2 ⟨mul_one _, ?_⟩))
  show (B *ᵥ x) j * (B *ᵥ z) i * ((v j)⁻¹ * v i) = (B *ᵥ z) j * (B *ᵥ x) i
  rw [e i, e j, mul_inv, inv_inv, mul_mul_mul_comm, mul_left_comm ((B *ᵥ x) j), mul_inv_cancel₀ (x0 j v0), mul_one,
    mul_inv_cancel_left₀ (determinant_product_equations_of_fintype i)]

end ValuedPolynomialAlgebra.G
