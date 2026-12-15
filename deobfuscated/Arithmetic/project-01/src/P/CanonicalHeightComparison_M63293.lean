import P.DerivationEmbeddingInvariance_M42459
import P.AnalyticActionHypotheses_M12672
import P.ExistsIntermediateFieldWithIndepGenera_M79215
import P.PolynomialExpressionBoundMapOfMonomial_M13383
set_option autoImplicit false

namespace CanonicalHeights_1.P
open int_106 DualLieFrames.T ComplexArithmetic.K
theorem canonical_height_comparison (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (ql : CanonicalHeights_1.quadratic_scaling_and_torsion_invariance) (cmp : CanonicalHeights_1.general_type_finite_sup_condition) (canonical_height_finite_condition : CanonicalHeights_1.height_symmetrization_error_bound) : CanonicalHeights_1.even_theta_height_comparison := by
  intro g G _ e Λ u B I₁ I₂ I _ _ _ H₁ H₂ H y₁ y₂ y j k s₁ s₂ s h a
  obtain ⟨q₁, C₁, b₁⟩ := canonical_height_finite_condition g G e Λ u B I₁ H₁ y₁ s₁
  obtain ⟨q, C₀, b⟩ := canonical_height_finite_condition g G e Λ u B I H y s
  obtain ⟨h_arg_12169, t₁, n₁, v₁⟩ := s₁.ex
  obtain ⟨h_arg_2372, t₂, n₂, v₂⟩ := s₂.ex
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  have f₁ := (MatrixDifferentiation_2.sym (MatrixDifferentiation_2.finite_closure_of_mul_sub_mul H₁) t₁.diff n₁ t₁.eve_101 v₁).compare_compatible_matrix_images j
  have f₂ := MatrixDifferentiation_2.sym (MatrixDifferentiation_2.finite_closure_of_mul_sub_mul H₂) t₂.diff n₂ t₂.eve_101 v₂
  have α := f₁.exists_ring_model_of_product_independence f₂
  have β := (MatrixDifferentiation_2.sym (MatrixDifferentiation_2.finite_closure_of_mul_sub_mul H) t.diff n t.eve_101 v).compare_compatible_matrix_images k
  rw [MatrixDifferentiation_2.polynomial_expression_bound_map_of_monomials h] at α
  obtain ⟨m, Λ', F, le, T⟩ := B.proj_comp_smul_add
  obtain ⟨⟨C, cp, hC⟩, -⟩ := NaturalScalarFamilyCondition.exists_kernel_vector_or_bounded_multiplier B.exists_kernel_vector_or_bounded_multiplier.2
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  obtain ⟨K, hK⟩ := cmp _ _ _ _ e _ _ F C α.diff β.diff (fun z => ⟨α.ne z, β.ne z⟩) ⟨isOpen_univ, isPreconnected_univ, analytic_on_nhd_of_differentiable_on_1 isOpen_univ T.diff.differentiableOn,
    fun z _ => T.ne z, ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, pr z w h.2⟩⟩, fun z _ => T.scalar_eq_zero_of_tangent_relation z⟩ cp fun z => (hC z).imp fun w h => ⟨h.1, (pr z w h.2).elim fun c r => by
      have p := α.eve_101 _ h.2 w
      have p' := β.eve_101 _ h.2 w
      rw [add_sub_cancel] at p p'
      exact ⟨_, c, p, p', r⟩⟩
  have key : ∀ a, j * exists_ring_realization_of_stabilizer (ht ∘ y₁) a ≤ k * exists_ring_realization_of_stabilizer (ht ∘ y) a + (K + j * C₁ + k * C₀) / 2 := fun a => by
    obtain ⟨z, m⟩ := B.exists_theta_mem_mul_with_smul_identity a
    obtain ⟨c, p⟩ := α.val z a m
    obtain ⟨c', p'⟩ := β.val z a m
    have w : |ht (exists_ring_model_of_product_independence (compare_compatible_matrix_images j (exists_ring_model_of_product_independence (y₁ a) (y₁ (-a)))) (exists_ring_model_of_product_independence (y₂ a) (y₂ (-a)))) - ht (compare_compatible_matrix_images k (exists_ring_model_of_product_independence (y a) (y (-a))))| ≤ K := hK z _ _ c c' p p'
    have m' : (-z, -a) ∈ u := neg_mem m
    rw [(hk _ _ (compare_compatible_matrix_images j (exists_ring_model_of_product_independence (y₁ a) (y₁ (-a)))) (exists_ring_model_of_product_independence (y₂ a) (y₂ (-a)))).2.2.2.1 ((f₁.val z a m).elim fun _ r => MatrixDifferentiation_2.ne_zero_of_nonzero_smul_embedding (f₁.ne z) r) ((f₂.val z a m).elim fun _ r => MatrixDifferentiation_2.ne_zero_of_nonzero_smul_embedding (f₂.ne z) r),
      (hk _ I (exists_ring_model_of_product_independence (y₁ a) (y₁ (-a))) 0).2.2.2.2.1, (hk _ I (exists_ring_model_of_product_independence (y a) (y (-a))) 0).2.2.2.2.1,
      (hk _ _ (y₁ a) (y₁ (-a))).2.2.2.1 ((v₁ z a m).elim fun _ r => MatrixDifferentiation_2.ne_zero_of_nonzero_smul_embedding (n₁ z) r) ((v₁ _ _ m').elim fun _ r => MatrixDifferentiation_2.ne_zero_of_nonzero_smul_embedding (n₁ _) r),
      (hk _ _ (y a) (y (-a))).2.2.2.1 ((v z a m).elim fun _ r => MatrixDifferentiation_2.ne_zero_of_nonzero_smul_embedding (n z) r) ((v _ _ m').elim fun _ r => MatrixDifferentiation_2.ne_zero_of_nonzero_smul_embedding (n _) r)] at w
    linarith [(abs_le.1 w).2, (hk _ I (exists_ring_model_of_product_independence (y₂ a) (y₂ (-a))) 0).1, mul_le_mul_of_nonneg_left (abs_le.1 (b₁ a)).1 j.cast_nonneg, mul_le_mul_of_nonneg_left (abs_le.1 (b a)).2 k.cast_nonneg]
  refine MatrixDifferentiation_2.fin (K := (K + j * C₁ + k * C₀) / 2) fun n => ?_
  have w := key (n • a)
  rwa [(ql G _ q₁.2).1, (ql G _ q.2).1, mul_left_comm, mul_left_comm (k : ℝ)] at w
end CanonicalHeights_1.P
