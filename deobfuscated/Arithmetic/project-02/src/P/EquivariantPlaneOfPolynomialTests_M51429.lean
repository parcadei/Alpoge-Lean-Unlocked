import P.ExistsCommonPolynomialDenominator_M75282

namespace w_arith.UniformTestBounds
open ValuationRestriction_5

theorem equivariant_plane_of_polynomial_tests (h : UniformPolynomialTestHypotheses) : GaloisEquivariantPlaneData := by
  intro K L _ _ _ _ _ _ W hW f m Q ν b hb hr hN
  have := exists_block_matrix_of_scale_conditions L h hW
  obtain ⟨z, a, G, p, c⟩ := exists_smooth_monic_plane_frame ν hb hr hN
  exact ⟨⟨f, z, G, p, none⟩, rfl, ⟨c.mem, c.polynomial_adjoin_le_gen, fun _ e => log_height_le_of_local_bounds ν.tr (uniform_frame_bounds_of_polynomial_identity b) (c.ring_le_of_generators_mem ν.tr e)⟩,
    c.eqn.monic, c.eqn.degree, (c.eqn.ker G).2 dvd_rfl, c.eqn.top,
    fun i j => ⟨mem_family_algebra_iff_coeff.1 c.eqn.mem i j, mem_family_algebra_iff_coeff.1 c.hmem i j⟩, c.eval_ne_zero_iff_eventually⟩

end w_arith.UniformTestBounds
