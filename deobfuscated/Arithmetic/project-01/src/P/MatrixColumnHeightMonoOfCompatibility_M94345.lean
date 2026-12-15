import P.ModularScaleParameters_M94511

noncomputable section
namespace w_arith.FixedDegree_1

theorem matrix_column_height_mono_of_compatibility : monotone_column_height_of_compatible_matrix := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨dif_105, stable_subspace_of_commuting_span⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero dif_105
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (stable_subspace_of_commuting_span k).2 _ (stable_subspace_of_commuting_span k').1 (hind.notMem_span_image hout)

end w_arith.FixedDegree_1
