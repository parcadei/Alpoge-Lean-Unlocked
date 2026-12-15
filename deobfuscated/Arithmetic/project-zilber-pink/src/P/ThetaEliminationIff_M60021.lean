import P.EigenvalueValuationEqOfIntegralLeftMul_M02963
import P.ComplexMatrixReductionConsequences_M04322

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator exists_bounded_radical_certificate mixed_monomial_coordinate GeneratedDegreeBound Std period_endomorphism_algebra)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem commutator_mem (𝔩 : Lie g) {a b} (ha : a ∈ 𝔩) (hb : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem ha hb
theorem mem_normalizer_iff_1 (𝔩 : Lie g) (a) : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 := 𝔩.mem_normalizer_iff a

theorem theta_elimination_iff (m1 : block_coordinate_linearity_and_recovery) (core_condition_22 : analytic_continuity_condition_1) (A : upper_half_plane_relation (g + r) ℚ) : A ∈ LieSubalgebra.lieSpan ℚ _ {A : upper_half_plane_relation (g + r) ℚ | rational_block_condition A} ↔
    ∃ c a v S, PlaceSpecialization a ∧ S.IsSymm ∧ A = bounded_aeval_of_common_denominator c a v S := by
  obtain ⟨𝔭, h, -⟩ := (core_condition_22 g r).2.1
  rw [show {A : upper_half_plane_relation (g + r) ℚ | rational_block_condition A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]
  exact ⟨fun ⟨a, c, h⟩ => ⟨-c, ((m1 g r).2.1 ℚ A _).1 ⟨a, by simpa using h⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩

theorem mem_period_algebra_iff_commutes (f : Frame) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (a : upper_half_plane_relation g ℚ) : a ∈ period_endomorphism_algebra (-complex_of_rooted_direction_system τ) ↔ ∀ m ∈ SiegelGeometry.subobject_of_weighted_submodule τ, m * a = a * m := by
  obtain ⟨am, le⟩ := (f.exponential_coordinates g).2.2.2.2 τ hτ
  obtain ⟨𝔷, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (f.exponential_coordinates g).2.2.2.1 {a}
  simp only [Set.mem_singleton_iff, forall_eq] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  simp only [period_endomorphism_algebra, Set.mem_setOf, neg_mul, mul_neg, neg_inj, ← map_zeta_ratio_inv_action]
  exact ⟨fun h => le 𝔷 ((determinant_product_equations_of_fintype _).2 h), fun h => (determinant_product_equations_of_fintype _).1 (Submodule.span_mono (Set.image_mono h) am.2.2)⟩

theorem commutator_stable_iff_exists_lie_element (f : Frame) {τ : WittCoordinateLift g} {𝔩} (h : LieWeightReduction 𝔩 τ) (a : upper_half_plane_relation g ℚ) :
    (∀ m ∈ SiegelGeometry.subobject_of_weighted_submodule τ, a * m - m * a ∈ SiegelGeometry.subobject_of_weighted_submodule τ) ↔ ∃ b ∈ 𝔩, a - b ∈ period_endomorphism_algebra (-complex_of_rooted_direction_system τ) := by
  have hτ := h.1.1.1
  obtain ⟨am, le⟩ := (f.exponential_coordinates g).2.2.2.2 τ hτ
  have en := mem_period_algebra_iff_commutes f hτ
  refine ⟨fun H => ?_, fun ⟨b, hb, e⟩ m hm => ?_⟩
  · have no := ((f.polynomial_matrix_data_4 g τ).2.1 _ am).1
    obtain ⟨N, is_compatible_lie_extension, D⟩ := (f.trace_nondegenerate g _ τ no).2.2.1
    obtain ⟨e, z, e0, hz⟩ := MatrixSubmoduleGeometry.exists_common_denominator_of_transcendental a
    obtain ⟨B, hB, o⟩ := D z
    have hc := (SiegelGeometry.subobject_of_weighted_submodule τ).smul_mem ((N : ℚ) * e)⁻¹ hB
    replace o : ∀ Y ∈ SiegelGeometry.subobject_of_weighted_submodule τ, ((a - ((N : ℚ) * e)⁻¹ • exists_derivation_over_algebraic_extension B) * Y).trace = 0 := fun Y hY => by
      have := congrArg (((N : ℚ) * e)⁻¹ • ·) (o Y hY)
      rwa [show exists_derivation_over_algebraic_extension z = _ from hz.symm, smul_smul, smul_zero, ← trace_smul, ← Matrix.smul_mul, smul_sub,
        inv_smul_smul₀ (by positivity)] at this
    generalize ((N : ℚ) * e)⁻¹ • exists_derivation_over_algebraic_extension B = c at hc o
    obtain ⟨b, hb, e⟩ := (T.continuous_polynomial_of_lie_reduction f.coefficient_norm_4 f.period_coordinates_2 f.exponential_coordinates f.trace_nondegenerate f.polynomial_continuity_10 f.normalizer_reduction_1 f.polynomial_matrix_data_4 g τ hτ).2.2.2.1 𝔩 h c hc
    refine ⟨b, hb, (en _).2 fun m hm => ?_⟩
    have e1 := (en (c - b)).1 ((neg_mul _ _).trans ((congrArg _ e).trans (mul_neg _ _).symm)) m hm
    have e2 := eq_zero_of_residue_pairings f.trace_nondegenerate no ((a - c) * m - m * (a - c)) (by
      rw [show (a - c) * m - m * (a - c) = a * m - m * a - (c * m - m * c) by noncomm_ring]
      exact sub_mem (H m hm) (commutator_mem _ hc hm)) fun y hy => (T.trace_commutator_mul _ _ _).trans (o _ (commutator_mem _ hm hy))
    clear * - e1 e2
    linear_combination (norm := noncomm_ring) e1 - e2
  · convert commutator_mem _ (h.2.1 hb) hm using 1
    linear_combination (norm := noncomm_ring) -(en _).1 e m hm

theorem extension_submodule_condition (x : Ext) : number_field_matrix_condition_7 := by
  obtain ⟨f, -, -, ⟨m1, -, -, -, core_condition_22, -⟩, -⟩ := x
  intro g r τ 𝔩 U L hl exi_200 A
  have mem := ((m1 g r).2.2.2 true _ _ _ exi_200).1
  have exists_integral_commutator_expansion := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  rw [LieSubalgebra.mem_inf, theta_elimination_iff m1 core_condition_22, mem_normalizer_iff_1]
  refine ⟨fun ⟨H, c, a, v, S, sp, _, e⟩ => ?_, fun ⟨c, a, v, wed_100, S, hS, e, sp, no, st⟩ =>
    ⟨fun B hB => ?_, c, a, v, S, sp, exi_200.2.1 S hS, e⟩⟩
  · replace H : ∀ c' : ℚ, ∀ m ∈ SiegelGeometry.subobject_of_weighted_submodule τ, ∀ w ∈ U, a * m - m * a ∈ SiegelGeometry.subobject_of_weighted_submodule τ ∧ a * w - m * v + c' • v - c • w ∈ U ∧
        bilinear_operation_bound v w + (2 * c') • S - (2 * c) • 0 ∈ L := fun c' m hm w hw => by
      have := H _ ((mem _).2 ⟨c', by simp, m, hm, w, hw, 0, zero_mem _, rfl⟩)
      rw [e, exists_integral_commutator_expansion _ _ _ _ _ _ _ _ sp (exi_200.1 m hm)] at this
      obtain ⟨_, -, _, h1, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨h1, h2, h3⟩
    obtain ⟨-, h1, h2⟩ := H 1 0 (zero_mem _) 0 (zero_mem _)
    refine ⟨c, a, v, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [bilinear_operation_bound] using h2), e, sp,
      (commutator_stable_iff_exists_lie_element f hl a).1 fun m hm => (H 0 m hm 0 (zero_mem _)).1, fun w hw => ?_⟩
    simpa using add_mem (H 0 0 (zero_mem _) w hw).2.1 (U.smul_mem c hw)
  · obtain ⟨c', -, m, hm, w, hw, S', hS', rfl⟩ := (mem B).1 hB
    rw [e, exists_integral_commutator_expansion _ _ _ _ _ _ _ _ sp (exi_200.1 m hm)]
    exact (mem _).2 ⟨0, by simp, _, (commutator_stable_iff_exists_lie_element f hl a).2 no m hm, _, sub_mem (add_mem (sub_mem (st w hw)
      (exi_200.2.2.1 m hm v wed_100)) (U.smul_mem _ wed_100)) (U.smul_mem _ hw), _, sub_mem (add_mem (exi_200.2.2.2 v wed_100 w hw)
        (L.smul_mem _ hS)) (L.smul_mem _ hS'), rfl⟩

end is_admissible_matrix.complex_span_of_rational_vectors
