import P.DerivationEmbeddingInvariance_M42459
import P.MapBilinearExpression_M99624
import P.TangentMinorCrossIdentity_M68913
import P.ExistsLatticeReprOfMem_M83603
set_option autoImplicit false

open DualLieFrames.T ComplexArithmetic.K Matrix
theorem CanonicalHeights_1.P.analytic_estimate_of_local_identity : CanonicalHeights_1.infinite_place_condition := by
  intro g h Λ W N s hl
  obtain ⟨H, hH, k⟩ := CanonicalHeights_1.P.FiniteMatrixSums_2.period_matrix_dot_product s.1 s.2
  replace k (a b) : (weighted_product_bound H (eve_101 W a) (eve_101 W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, e⟩ := SmoothMorphisms.integral_of_derivation_valuation_bounds s hH k
  obtain ⟨Λ', -, t⟩ := projective_lattice_embedding_weierstrass s
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  have p (z w) : weighted_product_bound (Nᴴ * H * N) z w = weighted_product_bound H (N *ᵥ z) (N *ᵥ w) := CanonicalHeights_1.P.FiniteMatrixSums_2.pull H N z w
  have v (a) : Complex.exp (Real.pi / 2 * f (eve_101 W a)) • weierstrass_root_parameters 4 W (eve_101 W a) = Complex.exp (Real.pi / 2 * weighted_product_bound H (eve_101 W a) (eve_101 W a)) • exi_110 4 W a := by
    rw [e, CanonicalHeights_1.P.FiniteMatrixSums_2.map_bilinear_expression, s.four_tuple_congr, smul_smul, ex]
  have integral_exponent_matrix : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z := (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  refine ⟨Nᴴ * H * N, fun z => Complex.exp (Real.pi / 2 * f (N *ᵥ z)) • weierstrass_root_parameters 4 W (N *ᵥ z), ⟨isHermitian_conjTranspose_mul_mul N hH,
    (((d.comp integral_exponent_matrix).const_mul _).cexp).smul (t.diff.comp integral_exponent_matrix), fun l m => ⟨1, norm_one, fun z => ?_⟩⟩, fun z w b b' u u' => by rw [p, ← u, ← u', k],
    fun z b u => ⟨Complex.exp (Real.pi / 2 * weighted_product_bound H (eve_101 W b) (eve_101 W b)), Complex.exp_ne_zero _, by beta_reduce; rw [← u]; exact v b⟩⟩
  obtain ⟨b, m, u⟩ := hl l m
  obtain ⟨l', rfl⟩ := SmoothMorphisms.exists_lattice_repr_of_mem m
  obtain ⟨a, u'⟩ := P.surjective (N *ᵥ z)
  rw [hP] at u'
  beta_reduce
  rw [p, p, mulVec_add, ← u, ← u', v a, ← scale_estimate_add, v, s.even_theta_lattice_translate (by decide), scale_estimate_add, SmoothMorphisms.real_weighted_product_add, SmoothMorphisms.hermitian_pairing_swap_2 hH (eve_101 W a) (eve_101 W (exists_kernel_vector_or_bounded_multiplier l')), smul_smul, smul_smul, ex,
    CanonicalHeights_1.P.FiniteMatrixSums_2.e2 _ _ _ (k _ _)]
