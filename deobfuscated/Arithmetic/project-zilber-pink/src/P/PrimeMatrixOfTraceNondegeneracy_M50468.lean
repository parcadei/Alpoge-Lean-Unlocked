import P.SmoothMollifierCommutatorDerivBound_M20521

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.AnalyticLinearMaps
open Matrix Complex BinaryPolynomial_1 finite_scale_index.L
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)
open Lie (exists_integral_commutator_expansion)

variable {D : IsHypersurfacePresentation} {g g' : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}

theorem mem_real_adjoin_insert (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (h : PeriodIsogenyData y U ρ τ i) : complex_of_rooted_direction_system τ ∈ Algebra.adjoin ℝ (skew_adjoint_of_hermitian_contraction ℝ '' insert i (ρ '' U)) := by
  obtain ⟨a, a1, a2⟩ := (count_le_succ_height_mul_pi D U y h.re.1.1).2.2.1
  refine Algebra.adjoin_le ?_ (h.complex_of_rooted_direction_system a a1 a2)
  rintro _ (rfl | rfl)
  · exact matrix_lattice_mem_adjoin a a1
  · exact Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩

theorem prime_matrix_of_trace_nondegeneracy (l1 : SiegelGeometry.coefficientNorm_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) : prime_matrix_condition_26 := fun D g => ⟨0, fun y U ρ τ i h => by
  have t := h.re.2.1
  have p := ((l1 g).1 _ t).2.2.1
  have coordinate_transform : ∀ b ∈ matrix_radius_condition U ρ i, skew_adjoint_of_hermitian_contraction ℝ b * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * skew_adjoint_of_hermitian_contraction ℝ b ∧ coefficient_bound_of_algebraic_independence b ∈ matrix_radius_condition U ρ i := fun b m =>
    ⟨(commute_of_mem_adjoin (mem_real_adjoin_insert count_le_succ_height_mul_pi h) (by rintro _ ⟨c, n, rfl⟩; rw [← map_mul, ← map_mul, m c n])).symm, fun c n => by
      have := conjugation_intertwines_mul (m c n).symm (generators_skew_adjoint h c n) (generators_skew_adjoint h c n)
      rw [mul_neg, neg_mul, neg_inj] at this
      exact this.symm⟩
  refine ⟨?_, trace_pairing_nondegenerate p fun b m => ⟨_, Algebra.subset_adjoin ⟨_, (coordinate_transform b m).2, algebraic_independence_bound ℝ b⟩, transpose_period_matrix_intertwining l1 t t (coordinate_transform b m).1⟩, coordinate_transform,
    fun m l _ m0 => le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · obtain ⟨π, a, b, c⟩ := exists_trace_preserving_projection (A := (local_transform_compatibility U ρ i).toSubmodule) (trace_pairing_nondegenerate p fun x m => by
      obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_adjoint_in_adjoin (Q := finite_type_of_open_fiber_point τ) (s := skew_adjoint_of_hermitian_contraction ℝ '' insert i (ρ '' U)) (by
        rintro _ ⟨c, n, rfl⟩
        rcases n with rfl | ⟨x, a, rfl⟩
        · refine ⟨_, ?_, transpose_period_matrix_intertwining l1 t t (coordinate_transform _ (mem_radius_of_period_isogeny h)).1⟩
          rw [← algebraic_independence_bound, generators_skew_adjoint h _ (.inl rfl), map_neg]
          exact neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩)
        · have := (exists_hermitian_lie_representation l1 D g U ρ y τ h.re _ (rational_cast_mem_real_span a)).1
          rw [rational_lattice_map_cast, ← mul_neg] at this
          exact ⟨_, neg_mem (matrix_lattice_mem_adjoin _ (affine_map_preserves_subspace h.re.1.1 _ (rational_cast_mem_real_span a))), this⟩)
        (map_adjoin_mem_subalgebra (fun x m => Algebra.subset_adjoin (Set.mem_image_of_mem _ m)) m)
      exact ⟨z, gen_mono_of_span_le map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩)
    exact ⟨_, _, trace_dual_frame_matrix_units π a b c⟩
  · rintro _ (rfl | ⟨x, a, rfl⟩)
    · exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inl rfl), rfl⟩
    · exact Subalgebra.smul_mem _ (gen_mono_of_span_le (matrix_lattice_mem_adjoin x a.1)) _
  · rintro _ ⟨a, n, rfl⟩
    refine map_adjoin_mem_subalgebra ?_ n
    rintro _ (rfl | ⟨x, a, rfl⟩)
    · exact Algebra.subset_adjoin (.inl rfl)
    · obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      have d0 : ((d : ℤ) : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d)
      have k : (m : ℚ_[l]) • matrix_lattice_of_coprime_level ρ ℚ_[l] (fun j => ((((d : ℤ) : ℚ) • x) j : ℚ_[l])) ∈ IndependentResidueFamily U ρ i m l :=
        .inr ⟨_, ⟨cast_mem_coordinate_span (U.smul_mem _ a), fun j => by
          obtain ⟨z, e⟩ := e j
          have : (((d : ℤ) : ℚ) • x) j = (z : ℚ) := by simpa using e.symm
          simp only [this, Rat.cast_intCast]
          exact intCast_mem _ z⟩, rfl⟩
      have k := Subalgebra.smul_mem _ (Algebra.subset_adjoin (R := ℚ_[l]) k) ((m : ℚ_[l]) * (d : ℤ))⁻¹
      rw [matrix_extension_rat_cast, map_smul, show (((d : ℤ) : ℚ) • ρ x).map Rat.cast = _ from rational_matrix_lift_nat_smul (K := ℚ_[l]) _ _, smul_smul, smul_smul,
        Rat.cast_intCast, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 m0.ne') d0), one_smul] at k
      exact k⟩

end finite_scale_index.ClosedProjectiveEmbedding.AnalyticLinearMaps
