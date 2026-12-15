import P.RationalBoxApproximation_M48317
import P.ExistsIntermediateFieldWithIndepGenera_M67270
set_option autoImplicit false

open CanonicalHeights_1 int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap in
theorem CanonicalHeights_1.P.canonical_height_condition_of_parabolic (canonical_height_matrix_bound_1 : CanonicalHeights_1.arithmetic_geometry_condition_3) (canonical_height_finite_condition : CanonicalHeights_1.height_symmetrization_error_bound) (sub : CanonicalHeights_1.parabolic_automorphism_condition) : CanonicalHeights_1.polarization_eq_of_height_agreement := by
  intro g I G _ _ e Λ u H ϑ x f W ρ I' _ H' z Γ b s d st group_action_of_lie_data q
  have variable_degree_and_coeff_le : DerivationEmbeddingInvariance e Λ u H x := ⟨ϑ, f.aeval_mem_span_of_quotient_span, f.ne, f.val⟩
  obtain ⟨h_loc_19482, t, n, -⟩ := s.ex
  exact MatrixNorm_2.prime_specialization_of_uniformizer (R := fun K a => ∃ (J : Type) (_ : Fintype J) (y : G → J → Q), DerivationEmbeddingInvariance e Λ u K y ∧ a = exists_ring_realization_of_stabilizer (ht ∘ y)) f.base f.aeval_mem_span_of_quotient_span.norm_pairing_le_of_orthogonal t.norm_pairing_le_of_orthogonal
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => v.trans (((canonical_height_matrix_bound_1.2 g G e Λ u f.base J J' _ _ y y' p p').2.1 rfl).trans v'.symm))
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => ⟨_, inferInstance, _, (canonical_height_matrix_bound_1.2 g G e Λ u f.base J J' _ _ y y' p p').1,
      (congrArg₂ _ v v').trans (funext fun a => ((canonical_height_matrix_bound_1.2 g G e Λ u f.base J J' _ _ y y' p p').2.2 a).symm)⟩)
    ⟨I, inferInstance, x, variable_degree_and_coeff_le, rfl⟩ ⟨I', inferInstance, z, s, rfl⟩ (canonical_height_finite_condition g G e Λ u f.base I H x variable_degree_and_coeff_le).1.2
    (fun N m => (canonical_height_matrix_bound_1.1 g I G e Λ u H ϑ x f g I G e Λ u H ϑ x f rfl N m).imp fun k w => ⟨w.1, I, inferInstance, x ∘ k, w.2, MatrixNorm_2.realization_comp _ k⟩)
    (MatrixNorm_2.exists_matrix_of_integral_pairing b.exists_kernel_vector_or_bounded_multiplier b.form fun _ a _ c => MatrixNorm_2.int t (n 0) a c) st group_action_of_lie_data q
    fun U m m0 r w => sub g G e Λ u f.base I H ϑ x U m f.aeval_mem_span_of_quotient_span f.ne f.val f.inj m0 r fun c k p v => d c k p fun a o => v a (w a o)
