import P.SemilinearDegreeTransfer_M63646
import P.IntegralBaseOfPositiveLevel_M95768

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.int_102
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry.F (exists_valuation_comparison_family Alg_100)
open finite_scale_index.fib_100.descends_to_subfield (mem_iff_centralizes ratio_eq_of_homogeneous_elimination_1)
variable {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {y : complex_coordinate_condition D.n ℝ} {y' : complex_coordinate_condition D'.n ℝ}

theorem analytic_matrix_iff_centralizes : D.complex_matrix_function_condition y ↔ y ∈ D.X ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, centralizes_rational_vector D y (φ ∘ y) := and_congr_right fun h => by
  refine ⟨fun c φ => (mem_iff_centralizes h).1 (mem_matrix_centralizer_iff.2 fun x a => Submodule.span_eq_bot.1 c _ ⟨x, a, _, mem_real_span_of_rational_duals.1 (small_range_sequence_of_det h).2.2 φ, rfl⟩),
    fun c => Submodule.span_eq_bot.2 ?_⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  have : D.subobject_of_weighted_submodule y ≤ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) := sInf_le ⟨fun z b w c => mem_matrix_centralizer_iff.2 fun x a => by
    rw [exists_section_derivative_matrix, mem_matrix_centralizer_iff.1 b x a, mem_matrix_centralizer_iff.1 c x a, ad_zero_2, zero_mulVec, mulVec_zero, add_zero], mem_real_span_of_rational_duals.2 fun φ => (mem_iff_centralizes h).2 (c φ)⟩
  exact mem_matrix_centralizer_iff.1 (this b) x a
theorem analytic_matrix_product_iff (h : analytic_polynomial_principle e) : E.complex_matrix_function_condition (thi_100 e y y') ↔ D.complex_matrix_function_condition y ∧ D'.complex_matrix_function_condition y' := by
  simp only [analytic_matrix_iff_centralizes, h.2.1, integral_realization_map_1, centralizes_product_iff h, forall_and]
  exact and_and_and_comm
theorem theta_ratio_algebraic (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (C : D.LevelIndexedCoordinateFamily) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) (h : D.complex_matrix_function_condition y) (i j) :
    C.θ M y i / C.θ M y j ∈ Alg_100 := by
  have c : Countable Alg_100 := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ Alg_100) => mem_algebraicClosure_iff.1 a).to_subtype
  have a : _ ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 ((weighted_projectors_mul_inverse Alg_100 c).2.1 (C.θ M y i / C.θ M y j)
    (((polynomial_continuity_condition_holds_1 D).1.image fun z => C.θ M z i / C.θ M z j).mono (by
      rintro _ ⟨σ, s, rfl⟩
      obtain ⟨a, b⟩ := C.ex M σ p d (s _ (mem_algebraicClosure_iff.2 (C.base M p d).2))
      obtain ⟨z, u, m, k⟩ := a y h.1
      exact ⟨z, (polynomial_elimination_of_local_criteria D C σ y z u m h).1, (ratio_eq_of_homogeneous_elimination_1 (b _ _ _ m k).2.2 i j).trans (map_div₀ σ _ _).symm⟩)))
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at a
  obtain ⟨z, a⟩ := a
  exact a ▸ z.2
theorem analytic_sequence_membership (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (polynomial_matrix_data_5 : F.small_range_lie_subspace_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) {U : RootCorootAxioms D.n} (o : D.lie_subspace_compatible U y) (c : D.complex_matrix_function_condition y) :
    D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ closure {x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y | D.complex_matrix_function_condition x} := by
  obtain ⟨a, b⟩ := (polynomial_matrix_data_5 D U y).2 o
  rw [((polynomial_continuity_condition_holds_1 D).2.1 y c.1).1 c] at b
  rw [((polynomial_continuity_2 D U y o).2.1 _ (lie_compatible_of_small_range a) fun x s => ⟨s.1, local_approximation_bound.derivation_residue_set_mono_1 le_sup_left s.2⟩).2 (by omega)]
  intro x s
  rw [← local_approximation_bound.chart_fiber_eq s.2]
  exact (polynomial_continuity_condition_holds_1 D).2.2 _ x (((polynomial_matrix_data_5 D _ y).1 a).1 x s)

theorem conjugate_projector_intertwining (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (polynomial_matrix_data_5 : F.small_range_lie_subspace_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (ho : RationalBoxApproximation.analytic_differential_condition_7) (base : absolute_value_hypothesis)
    (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (alg : alg_of_size_of_invariant_siegel_quot) (finite_condition_of_analytic_bounds : analytic_polynomial_bounds) (canonical_height_estimate : even_theta_number_field_differential_condition) : matrix_extension_hypothesis := by
  intro D D' E e h C C' M U α G y y₁ p d r g
  have t := (((canonical_height_estimate D D' E e h).2.2 U α G g).2.2 y y₁).2 r
  have k := finite_condition_of_analytic_bounds D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨s, θ, 𝒯, b⟩ := base E M p d
  have z := fun W => (homogeneous_pullback_vanishing E M _ θ 𝒯 p d b W).trans (k W)
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := alg E M _ θ 𝒯 p d b G _ t.1
  refine ⟨⟨(z _).1 a1, a2, fun Y Z i j => a3 Y Z ((z _).2 i) ((z _).2 j)⟩, fun c c' => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ E.X _).2 _ _
    {x ∈ E.analytic_sequence_of_auxiliary_hypotheses G (thi_100 e y y₁) | E.complex_matrix_function_condition x} (fun x a => local_approximation_bound.subset_group_saturation _ _ a.1) (fun x a => ?_) fun f hf pair_eq_code_of_equality => ?_⟩
  · obtain ⟨x, x', rfl⟩ := exists_frame_coordinates e x
    obtain ⟨m, m'⟩ := (analytic_matrix_product_iff h).1 a.2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne x m.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ((C'.base M p d).1.model.ne x' m'.1)
    simp only [SiegelGeometry.F.exists_intermediate_field_with_indep_generators, frame_product_coordinates, mul_div_mul_comm]
    exact ⟨fun q => mul_ne_zero hi hj (congrFun q (i, j)), fun _ _ =>
      mul_mem (theta_ratio_algebraic weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C p d m _ _) (theta_ratio_algebraic weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C' p d m' _ _)⟩
  · obtain ⟨⟨S, s1, s2⟩, o⟩ := (k {x ∈ E.X | f x = 0}).2 ⟨{f}, Set.singleton_subset_iff.2 hf, by simp⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact (o.subset ⟨γ, a, x, s2.symm.subset ⟨b.1, fun q hq => Set.EqOn.of_subset_closure (g := fun _ => 0)
      (fun w m => (s2.subset ⟨m.1.1, pair_eq_code_of_equality w m⟩).2 q hq) (((ho E).2.1 q (s1 hq).1).1.mono fun _ => And.left) continuousOn_const
      (fun _ => And.left) (analytic_sequence_membership polynomial_continuity_2 polynomial_matrix_data_5 polynomial_continuity_condition_holds_1 t.1 ((analytic_matrix_product_iff h).2 ⟨c, c'⟩)) b⟩, rfl⟩).2

end finite_scale_index.fib_100.int_102
