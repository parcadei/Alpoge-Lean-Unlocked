import P.HomogeneousTripleComparison_M17705

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem small_range_iff_exists_auxiliary (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) : ∃ N₀, ∀ (𝔥 : Lie (g + r)) T₀ N, SmallRangeSequence 𝔥 T₀ → PolynomialExpressionBound 𝔥 N →
    ∃ h_arg_9587, PolynomialExpressionBound h_arg_9587 (N + N₀) ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, SmallRangeSequence h_arg_9587 T ↔ ∃ T' ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T, SmallRangeSequence 𝔥 T' := by
  obtain ⟨a1, -, a3, -⟩ := l.scalar_field_condition g r
  obtain ⟨N₀, γ₀, symmetric_shear_conjugation, g1⟩ := (l.coordinate_polynomial_5 g r).1 (bounded_doubled_coordinates g 𝔲)
  have ce : ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → ∀ A ∈ bounded_doubled_coordinates g 𝔲, exists_derivation_over_algebraic_extension γ.1 * A * exists_derivation_over_algebraic_extension γ⁻¹.1 = A := fun γ h A hA => by
    obtain ⟨S, -, rfl⟩ := (a3 𝔲 A).1 hA
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.group_field_condition g r).2.2.1 γ h
    have := (((l.group_field_condition g r).1 ℚ).2.2 _ ((G.f.matrix_nondegenerate g).2.1 γ₀).1 (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)).2.2 0 0 0 S
      (by simp [PlaceSpecialization])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← germ_value_mul, mul_inv_cancel]
    simp [bilinear_operation_bound, exists_derivation_over_algebraic_extension]
  refine ⟨N₀, fun 𝔥 T₀ N h ⟨γ, s1, s2⟩ => ?_⟩
  have nm := le_normalizer_of_rational_blocks l 𝔲 h.2.1
  obtain ⟨h_arg_9587, e⟩ : ∃ h_arg_9587 : Lie (g + r), h_arg_9587.toSubmodule = (bounded_doubled_coordinates g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((bounded_doubled_coordinates g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : bounded_doubled_coordinates g 𝔲 ≤ h_arg_9587 := fun _ h => e.ge (Submodule.mem_sup_left h)
  have exists_square_decomposition_of_quartic : 𝔥 ≤ h_arg_9587 := fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨𝔭, p1, -⟩ := (l.module_condition_1 g r).2.1
  refine ⟨h_arg_9587, ⟨γ, s1, e.trans_le (sup_le (g1.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨l1 a, B, fun i j =>
    (b i j).trans (by omega), by rw [c, ce _ symmetric_shear_conjugation A a, ce _ s1 A a]⟩)) (s2.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ =>
      ⟨exists_square_decomposition_of_quartic a, B, fun i j => (b i j).trans (by omega), c⟩)))⟩, fun T hT => ⟨fun a => ?_, fun ⟨T', a, b⟩ => ⟨hT, fun A hA =>
        (p1 A).1 (e.trans_le (sup_le (c := 𝔭.toSubmodule) (fun B hB => (p1 B).2 ((((l.module_condition_1 g r).2.2 T hT).2.2.2.2.2 𝔲
          hu).2.1.2.1 B hB)) fun B hB => (p1 B).2 (h.2.1 B hB)) hA), by
      simpa using sub_mem (mem_complexification_mono exists_square_decomposition_of_quartic b.2.2) (mem_complexification_mono l1 a.2)⟩⟩⟩
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, Y', y2, h_le_4472⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := exists_uniform_bound_of_small_sq_integral (bounded_doubled_coordinates g 𝔲) ⊔ exists_uniform_bound_of_small_sq_integral 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show toC (a + b) = toC a + toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) a.2.2)
  have z : ∀ t (S S' : IteratedIdealBounds r ℂ), bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) S + t • bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) S' = bounded_aeval_of_common_denominator 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, evr_100, rfl⟩ : ∃ S : IteratedIdealBounds r ℂ, S.IsSymm ∧ Y = bounded_aeval_of_common_denominator 0 0 0 S := by
    clear h_le_4472
    induction mixed_anticommutator_eq_scaled_delta using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (spe_100 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (spe_100 g r).surjective j <;>
        simp [toC, bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (l.continuous_group_condition g r).2.1 _ hT.2 (elliptic_quotient_parameter T) _ (((l.continuous_group_condition g r).1 T hT).2.1.add (evr_100.smul (I / 2)))
  have curve_point_bound_of_auxiliary_bounds := (l.analytic_matrix_condition_20 g r _ c1).2.2.1
  rw [c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at curve_point_bound_of_auxiliary_bounds
  have valuation_extension_of_approximation := curve_point_bound_of_auxiliary_bounds.trans (Eq.trans (by simp [local_component_lifting]) ((congrArg (· + (-1 : ℂ) • bounded_aeval_of_common_denominator 0 0 0 S) (l.analytic_matrix_condition_20 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [valuation_extension_of_approximation, add_sub_cancel_left]; exact Submodule.smul_mem _ _ mixed_anticommutator_eq_scaled_delta⟩, c1, h.2.1, by
    rw [valuation_extension_of_approximation, ← h_le_4472]; simpa using y2⟩

theorem polynomial_bound_add_smul {g₁ r₁ : ℕ} (s : WittCoordinateLift (g₁ + r₁)) (T Δ : WittCoordinateLift (g + r)) (t : ℂ) : polynomial_sum_bound s (T + t • Δ) = polynomial_sum_bound s T + t • polynomial_sum_bound 0 Δ := by
  ext i j
  obtain ⟨i | i, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective j <;>
    simp [polynomial_sum_bound]
theorem exists_uniform_expression_overhead (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) (g₁ r₁ : ℕ) : ∃ N₀,
    ∀ (𝔥 : Lie ((g₁ + g) + (r₁ + r))) X N, SmallRangeSequence 𝔥 X → PolynomialExpressionBound 𝔥 N → ∃ h_arg_9587, PolynomialExpressionBound h_arg_9587 (N + N₀) ∧ ∀ s ∈ theta_coordinate_value_pow_four_transform g₁ r₁, ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
      SmallRangeSequence h_arg_9587 (polynomial_sum_bound s T) ↔ ∃ T' ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T, SmallRangeSequence 𝔥 (polynomial_sum_bound s T') := by
  have hu' : ∀ S ∈ 𝔲.map (homogeneous_triple_comparison ℚ r₁ r), S.IsSymm := by
    rintro _ ⟨S, h, rfl⟩
    exact (IsSymm.fromBlocks isSymm_zero transpose_zero (hu S h)).submatrix _
  have e1 : extend_matrix_subspace ℂ (𝔲.map (homogeneous_triple_comparison ℚ r₁ r)) = (extend_matrix_subspace ℂ 𝔲).map (homogeneous_triple_comparison ℂ r₁ r) := by
    rw [extend_matrix_subspace, extend_matrix_subspace, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
    refine congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun S => Matrix.ext fun i j => ?_)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [homogeneous_triple_comparison]
  have e2 : ∀ (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) S, polynomial_sum_bound s (T + idempotent_glue_mul g S) = polynomial_sum_bound s T + idempotent_glue_mul (g₁ + g) (homogeneous_triple_comparison ℂ r₁ r S) :=
    fun s T S => by
      rw [← one_smul ℂ (idempotent_glue_mul g S), polynomial_bound_add_smul, one_smul]
      congr 1
      ext i j
      obtain ⟨i | i, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective j <;>
        rw [polynomial_sum_bound, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] <;>
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [homogeneous_triple_comparison, idempotent_glue_mul, cone_add_add_swap]
  refine (small_range_iff_exists_auxiliary G l hu').imp fun N₀ h 𝔥 X N h1 h2 => (h 𝔥 X N h1 h2).imp fun h_arg_9587 h => ⟨h.1, fun s hs T hT => ?_⟩
  have m := ((l.analytic_continuity_1 g₁ r₁ g r).1 s T).1.2 ⟨hs, hT⟩
  rw [h.2 _ m, (((l.module_condition_1 _ _).2.2 _ m).2.2.2.2.2 _ hu').2.2.2, (((l.module_condition_1 _ _).2.2 _ hT).2.2.2.2.2 _ hu).2.2.2, e1]
  exact ⟨fun ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, b⟩ => ⟨_, ⟨S, a, rfl⟩, e2 s T S ▸ b⟩,
    fun ⟨_, ⟨S, a, rfl⟩, b⟩ => ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, e2 s T S ▸ b⟩⟩

end N
end is_admissible_matrix
