import P.PolynomialBoundAddSmul_M31021
import P.ExistsRingMapsWithNilpotentImages_M78705
import P.LocalCongruenceOfIntertwining_M56834

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.MultivariatePolynomialRelations
open Matrix Complex SiegelGeometry Filter Topology Metric MvPolynomial is_admissible_matrix.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem finite_index_span_of_coordinate_map {m n m' n' : Type} (φ : Matrix m n ℚ → Matrix m' n' ℚ)
    (hφ : ∀ i j, (∀ A, φ A i j = 0) ∨ ∃ a b, ∀ A, φ A i j = A a b) {U : Submodule ℚ (Matrix m n ℚ)}
    {U' : Submodule ℚ (Matrix m' n' ℚ)} {N : ℕ} (h : finite_index_span_condition U N) (e : ∀ A', A' ∈ U' ↔ ∃ A ∈ U, A' = φ A) : finite_index_span_condition U' N := by
  have lin : IsLinearMap ℚ φ := ⟨fun A B => Matrix.ext fun i j => by rcases hφ i j with z | ⟨a, b, z⟩ <;> simp [z],
    fun c A => Matrix.ext fun i j => by rcases hφ i j with z | ⟨a, b, z⟩ <;> simp [z]⟩
  intro A' hA'
  obtain ⟨A, hA, rfl⟩ := (e _).1 hA'
  refine (Submodule.mem_comap (f := lin.mk' φ) (x := A)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, b, rfl⟩
  have : ∀ i j, ∃ z : ℤ, |z| ≤ N ∧ (z : ℚ) = φ (B.map Int.cast) i j := fun i j => by
    rcases hφ i j with z | ⟨a, c, z⟩
    exacts [⟨0, by simp, by simp [z]⟩, ⟨B a c, b a c, (z (B.map Int.cast)).symm⟩]
  choose B' evr_100 blm_100 using this
  exact Submodule.subset_span ⟨(e _).2 ⟨_, a, rfl⟩, Matrix.of B', evr_100, Matrix.ext blm_100⟩
theorem expression_bound_of_finite_index_span (l : ComplexMatrixIdentities) (g : ℕ) {𝔲 : Sub r} {N : ℕ} (h : finite_index_span_condition 𝔲 N) : PolynomialExpressionBound (bounded_doubled_coordinates g 𝔲) N := by
  refine ⟨1, germ_computable_of_mem l (M := 0) (one_mem _), le_trans (finite_index_span_of_coordinate_map (U' := (bounded_doubled_coordinates g 𝔲).toSubmodule) (bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℚ))
    (fun i j => ?_) h ((l.scalar_field_condition g r).2.2.1 𝔲)) (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨a, B, b, ?_⟩)⟩
  · obtain ⟨i | i | i, rfl⟩ := (spe_100 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (spe_100 g r).surjective j <;>
      first
      | (refine .inl fun A => ?_; simp [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul]; done)
      | (refine .inr ⟨i, j, fun A => ?_⟩; simp [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul])
  · rw [inv_one, show exists_derivation_over_algebraic_extension (1 : GermExpressionBound (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul,
      Matrix.mul_one]
    exact c

theorem exists_small_range_sequence_1 (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {N₀ : ℕ} (hs : finite_index_span_condition 𝔲 N₀) : ∀ (𝔥 : Lie (g + r)) T₀ N, SmallRangeSequence 𝔥 T₀ → PolynomialExpressionBound 𝔥 N →
    ∃ h_arg_9587, PolynomialExpressionBound h_arg_9587 (N + N₀) ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, SmallRangeSequence h_arg_9587 T ↔ ∃ T' ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T, SmallRangeSequence 𝔥 T' := by
  obtain ⟨a1, -, a3, -⟩ := l.scalar_field_condition g r
  obtain ⟨γ₀, symmetric_shear_conjugation, g1⟩ := expression_bound_of_finite_index_span l g hs
  have ce : ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → ∀ A ∈ bounded_doubled_coordinates g 𝔲, exists_derivation_over_algebraic_extension γ.1 * A * exists_derivation_over_algebraic_extension γ⁻¹.1 = A := fun γ h A hA => by
    obtain ⟨S, -, rfl⟩ := (a3 𝔲 A).1 hA
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.group_field_condition g r).2.2.1 γ h
    have := (((l.group_field_condition g r).1 ℚ).2.2 _ ((G.f.matrix_nondegenerate g).2.1 γ₀).1 (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)).2.2 0 0 0 S
      (by simp [PlaceSpecialization])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← germ_value_mul, mul_inv_cancel]
    simp [bilinear_operation_bound, exists_derivation_over_algebraic_extension]
  intro 𝔥 T₀ N h ⟨γ, s1, s2⟩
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

theorem exists_bounded_polynomial_translate (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {N₀ : ℕ} (hn : finite_index_span_condition 𝔲 N₀) (g₁ r₁ : ℕ) :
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
  have hn' : finite_index_span_condition (𝔲.map (homogeneous_triple_comparison ℚ r₁ r)) N₀ := finite_index_span_of_coordinate_map (homogeneous_triple_comparison ℚ r₁ r) (fun i j => by
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    exacts [.inl fun A => by simp [homogeneous_triple_comparison], .inl fun A => by simp [homogeneous_triple_comparison], .inl fun A => by simp [homogeneous_triple_comparison],
      .inr ⟨i, j, fun A => by simp [homogeneous_triple_comparison]⟩]) hn fun A => exists_congr fun _ => and_congr_right' eq_comm
  refine fun 𝔥 X N h1 h2 => (exists_small_range_sequence_1 G l hu' hn' 𝔥 X N h1 h2).imp fun h_arg_9587 h => ⟨h.1, fun s hs T hT => ?_⟩
  have m := ((l.analytic_continuity_1 g₁ r₁ g r).1 s T).1.2 ⟨hs, hT⟩
  rw [h.2 _ m, (((l.module_condition_1 _ _).2.2 _ m).2.2.2.2.2 _ hu').2.2.2, (((l.module_condition_1 _ _).2.2 _ hT).2.2.2.2.2 _ hu).2.2.2, e1]
  exact ⟨fun ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, b⟩ => ⟨_, ⟨S, a, rfl⟩, e2 s T S ▸ b⟩,
    fun ⟨_, ⟨S, a, rfl⟩, b⟩ => ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, e2 s T S ▸ b⟩⟩

theorem filtered_section_laurent_action (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (X : is_admissible_matrix.B.BlockMatrixModel) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {𝔲 : Sub r}
    (Z : FilteredRationalSection g r M 𝔲) {γ : GermExpressionBound (g + r)} (hγ : laurent_series_compatible γ) : ∃ Z' : FilteredRationalSection g r M 𝔲, (∀ i, (Z'.β' i).degree = 4 * M * (Z.β' i).degree) ∧ ∀ δ ∈ iterated_ratio_analytic_criterion g r M, ∀ T ∈ Z.Pol_101 ∩ Z.Z,
      arithmeticAction_1 (γ * δ).1 T ∈ Z'.Pol_101 ∩ Z'.Z := by
  obtain ⟨π, n, h2⟩ := X.exists_scalar_theta_transform hM hd hγ
  have h1 : ∀ k, ex (n k / (4 * M)) ^ (4 * M) = 1 := fun k => by
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [is_admissible_matrix.B.ex_pow_eq_imaginary_unit, ← is_admissible_matrix.B.quadratic_exp_invariant_int_shift (n k)]
    congr 1
    push_cast
    field_simp
  have e0 : 0 < 4 * M := by omega
  generalize 4 * M = e at h1 e0 ⊢
  have t := is_admissible_matrix.N.exists_ring_maps_with_nilpotent_images (fun _ : analytic_index_space r => π) e
  refine ⟨⟨_, _, fun i => (t _).1.trans ((congrArg _ (Z.deg i)).trans (t _).1.symm), fun S hS a => Z.ind S hS fun i =>
    ⟨Z.deg i, fun S' b => mul_left_cancel₀ (Nat.cast_ne_zero.2 e0.ne') (((t _).2.1 fun o => exi_110 o ⬝ᵥ S' *ᵥ exi_110 o).symm.trans
      (((a i).2 S' b).trans ((t _).2.1 fun o => exi_110 o ⬝ᵥ S' *ᵥ exi_110 o)))⟩⟩, fun i => (t _).1, fun δ hδ T ⟨⟨a, b⟩, c⟩ => ?_⟩
  obtain ⟨d1, d2⟩ := (combine_algebra_blocks.mem δ).1 hδ
  obtain ⟨u, -, d3⟩ := d2 T a
  obtain ⟨s, -, analytic_complexity_bound⟩ := h2 _ (matrix_action_mem_of_maps_le G l d1 a)
  rw [← matrix_mul_action_eq_comp_apply G l d1 hγ a, d3] at analytic_complexity_bound
  have m := matrix_action_mem_of_maps_le G l (germ_condition_mul l hγ d1) a
  have valuation_bound_of_zero_free_polydisc : ∀ k : is_admissible_complex_matrix g r M, co M (arithmeticAction_1 (γ * δ).1 T) (k.1, π k.2) ^ e = (s * u) ^ e * co M T k ^ e := fun k => by
    rw [analytic_complexity_bound, Pi.smul_apply, smul_eq_mul, mul_pow, mul_pow, h1, mul_one, mul_pow, mul_pow, mul_assoc]
  have derivation_six_eq_zero : (s * u) ^ e ≠ 0 := fun z => ((combine_algebra_blocks.off _ m).2 none).elim fun k hk => pow_ne_zero e hk (by
    simpa [z] using valuation_bound_of_zero_free_polydisc (none, π.symm k))
  have h_loc_23559 := fun β => (t β).2.2 _ _ _ valuation_bound_of_zero_free_polydisc
  exact ⟨⟨m, fun i => ⟨(h_loc_23559 _).trans_ne (mul_ne_zero (pow_ne_zero _ derivation_six_eq_zero) (pow_ne_zero _ (b i).1)), (h_loc_23559 _).trans_ne
    (mul_ne_zero (pow_ne_zero _ derivation_six_eq_zero) (pow_ne_zero _ (b i).2))⟩⟩, m, funext fun i => (h_loc_23559 _).trans
      ((congrArg₂ (_ ^ · * · ^ e) (Z.deg i) (congrFun c.2 i)).trans (h_loc_23559 _).symm)⟩

end is_admissible_matrix.MultivariatePolynomialRelations
