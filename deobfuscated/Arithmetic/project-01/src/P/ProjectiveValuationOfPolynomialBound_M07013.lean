import P.ShafarevichOfFieldBounds_M99734
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B ProjectiveVarieties_1.C ProjectiveVarieties_1.K.GeneralPosition_1

namespace ProjectiveVarieties_1.L

theorem projective_valuation_of_polynomial_bound : SharpConductorHypotheses → polynomial_ideal_bound_of_point_transfer → valuation_coloring_condition → F.ring_relation_condition → G.polynomial_valuation_condition_58 → G.valuation_specialization_condition_15 → G.polynomial_valuation_condition_31 → G.local_coordinates_polynomial_valuation_bound →
    ShafarevichVarieties_1.projective_valuation_matrix_condition := by
  rintro o ⟨f, hf, sz⟩ ⟨g, hg, matrix_reduction_of_auxiliary_bounds⟩ nonarchimedean_sum_le_one_mul am exists_injective_matrix_extension ge exists_integral_regular_representation
  refine ⟨fun σ => f σ + g σ, ((o.primitive_recursive _ _).2 hf hg).1, ?_⟩
  rintro N n d K _ _ S _ rfl
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have c0 : 0 ≤ SmoothHypersurfaces_1.EffectiveCase_1.cond_1 S := add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ =>
    Real.log_natCast_nonneg _)) ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)
  have up : ∀ c ≤ f (N + d) + g (N + d), (2 * finrank ℚ K : ℝ) ^ c * SmoothHypersurfaces_1.EffectiveCase_1.cond_1 S ≤
      ((2 * finrank ℚ K) ^ (f (N + d) + g (N + d)) : ℕ) * SmoothHypersurfaces_1.EffectiveCase_1.cond_1 S := fun c l =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right r1 l) c0
  have g_of_lefschetz_and_symmetric_operators : ∀ I : Ideal (is_polynomial_map N K), FieldCase_1.homogeneous_saturation_and_general_type n d I → FieldCase_1.GoodOutside_1 n S I → BirationalCase_1.PointTransferHypotheses n d S I :=
    fun I i h => ⟨i.1, i.2.1, i.2.2, nonarchimedean_sum_le_one_mul N n d K S I i.1 i.2.1 h⟩
  obtain ⟨T, c, h⟩ := matrix_reduction_of_auxiliary_bounds _ N n d K S le_rfl
  have c' := c.trans (Real.exp_le_exp.2 (up _ (Nat.le_add_left _ _)))
  obtain ⟨gen, iso⟩ := G.ideal_bound_of_field_conditions am exists_injective_matrix_extension ge (N := N) (n := n) (d := d) (K := K)
  obtain ⟨T', l, h'⟩ := exists_integral_regular_representation N K {I | GeneralTypeCase_1.linear_forms_subspace_condition n d I ∧ FieldCase_1.GoodOutside_1 n S I} T fun I k => h I (g_of_lefschetz_and_symmetric_operators I (gen I k.1) k.2)
  refine ⟨fun I i k => is_locally_admissible.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (up _ (Nat.le_add_right _ _))
    (sz _ N n d K S le_rfl I (g_of_lefschetz_and_symmetric_operators I i k)), ⟨T, c', fun I i k => h I (g_of_lefschetz_and_symmetric_operators I i k)⟩, T', (Nat.cast_le.2 l).trans c', fun I a b => ?_⟩
  obtain ⟨J, m, k, R, _, _, x, x', e, e'⟩ := h' I ⟨a, b⟩
  exact ⟨J, m, R, _, _, x, x', e, e', iso I J R x x' a k.1 e e'⟩

end ProjectiveVarieties_1.L
