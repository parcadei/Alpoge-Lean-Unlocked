import P.SemilinearDegreeTransfer_M63646
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.fib_100.int_102
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
variable {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {α : InvolutionPreservingRepresentation D'.n D.n ℚ} {U : RootCorootAxioms D.n}

theorem mem_transformed_space_iff {G : RootCorootAxioms E.n} (g : GradedFractionGenerators e U α G) {x : complex_coordinate_condition D.n period_map_absolute_value_bound} {x' : complex_coordinate_condition D'.n period_map_absolute_value_bound} :
    thi_100 e x x' ∈ variable_degree_and_coeff_le G ↔ x ∈ variable_degree_and_coeff_le U ∧ x' = map_mod_principal α *ᵥ x := by
  have k : ∀ φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ, φ ∘ thi_100 e x x' ∈ G ↔ φ ∘ x ∈ U ∧ φ ∘ x' = φ ∘ (map_mod_principal α *ᵥ x) := fun φ => by
    rw [integral_realization_map_1, g, map_mul_vec_eq_mul_vec_map]
    exact ⟨fun ⟨_, a, b⟩ => by rw [(frame_precomposition_injective.1 b).1, (frame_precomposition_injective.1 b).2]; exact ⟨a, rfl⟩, fun ⟨a, b⟩ => ⟨_, a, by rw [b]⟩⟩
  exact ⟨fun h => ⟨fun φ => ((k φ).1 (h φ)).1, coefficient_property_of_finite_expansion fun φ => ((k φ).1 (h φ)).2⟩, fun h φ => (k φ).2 ⟨h.1 φ, by rw [h.2]⟩⟩

theorem lattice_product_comparison (m0 : integer_exponent_data) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (hx : analytic_polynomial_bound_condition_1) (canonical_height_estimate : even_theta_number_field_differential_condition) : analytic_polynomial_hypothesis_4 := by
  rintro D D' T T' σ U α y y' u y₁ h_loc_5272 v ⟨E, e, P, h, i, co⟩ r m m'
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := canonical_height_estimate D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ h_loc_5272 v m').1
  have mp := (i σ _ _ fun N => block_diagonal_adjoint e (u N) (v N)).2 ⟨y, y', u, y₁, h_loc_5272, v, m, m', rfl, rfl, fun _ _ => conjugate_period_lattice_refl⟩
  obtain ⟨G', t, c, f, -, k⟩ := matrix_reduction_of_auxiliary_bounds E P σ _ _ _ G co mp (((lift_compatibility_of_intertwining U α G g).2.2 y y₁).2 r)
  rw [prefix_permutation_iff (P.wf _ _ _ _ mp).2.2.2.1, block_adjoint_base_change] at c
  have c' := (adjoin_generator_comparison (g' := block_diagonal_adjoint e (rational_matrix_bound_base u') (rational_matrix_bound_base v')) (by rw [block_diagonal_adjoint_mul, w.i, w'.i, block_diagonal_adjoint_one]) c f.le).1
  obtain ⟨U', β, g'⟩ := g2 G' fun x a => by
    have := c' _ (mem_scalar_extension_iff.2 a)
    rw [show skew_adjoint_of_hermitian_contraction (thi_100 e 0 x) = thi_100 e (skew_adjoint_of_hermitian_contraction 0) (skew_adjoint_of_hermitian_contraction x) from integral_realization_map_1 (algebraMap ℚ period_map_absolute_value_bound), block_diagonal_mul_vec_1, map_zero, mulVec_zero, mem_transformed_space_iff g,
      mulVec_zero] at this
    exact modulus_inj (by rw [← w'.exists_uniform_adjoint_residual_bound (skew_adjoint_of_hermitian_contraction x), this.2, mulVec_zero, map_zero])
  have s : ∀ z ∈ variable_degree_and_coeff_le U, rational_matrix_bound_base u *ᵥ z ∈ variable_degree_and_coeff_le U' ∧ rational_matrix_bound_base v *ᵥ map_mod_principal α *ᵥ z = map_mod_principal β *ᵥ rational_matrix_bound_base u *ᵥ z := fun z a => by
    rw [← mem_transformed_space_iff g', ← block_diagonal_mul_vec_1]; exact c _ ((mem_transformed_space_iff g).2 ⟨a, rfl⟩)
  refine ⟨U', β, ((lift_compatibility_of_intertwining U' β G' g').2.2 _ _).1 t, (prefix_permutation_iff w.c).2 fun z a => (s z a).1,
    (lift_compatibility_of_intertwining U' β G' g').1.symm.trans (f.trans (lift_compatibility_of_intertwining U α G g).1), (reduction_intertwines_mul_vec w.c w'.c).2 fun z a => (s z a).2, fun N p x a => ?_⟩
  obtain ⟨z₀, b₀, w₁, n, q₀⟩ := k (thi_100 e x (y₁ + exists_positive_trace_ratio α *ᵥ (x - y))) ⟨(h.2.1 _ _).2 ⟨a.1, hx D D' U α y y₁ r x a⟩, by
    rw [gluing_exception_measure, add_sub_cancel_left]; exact ((lift_compatibility_of_intertwining U α G g).2.1 _ _).2 ⟨a.2, rfl⟩⟩
  obtain ⟨γ, l, o, q⟩ := q₀ N p
  obtain ⟨z, b, rfl⟩ := o.symm.subset b₀
  obtain ⟨x', x₁, rfl⟩ := exists_frame_coordinates e z
  have n' := ((m0 E P σ _ _ _ n).2.2.1 _ (inv_mem l)).1
  have q' := conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := γ⁻¹.1)) q
  rw [← mul_assoc, γ.inv_mul, one_mul] at q'
  rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action] at n'
  have b' := b.2
  rw [gluing_exception_measure, (lift_compatibility_of_intertwining U' β G' g').2.1] at b'
  refine ⟨x', ⟨((h.2.1 _ _).1 b.1).1, b'.1⟩, ?_⟩
  rw [← b'.2, add_sub_cancel]
  exact conjugate_orbit_of_frame_relations (w := fun N => block_diagonal_adjoint e (u N) (v N)) i p conjugate_period_lattice_refl ⟨_, n', q'⟩

end finite_scale_index.fib_100.int_102
