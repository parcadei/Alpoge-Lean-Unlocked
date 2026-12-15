import P.DerivationEmbeddingInvariance_M42459
import P.HomogeneousGradientEstimate_M72288
set_option autoImplicit false

theorem CanonicalHeights_1.P.exists_residue_matrix_witness : CanonicalHeights_1.even_theta_relations_condition_2 := fun _ _ _ k h i => by
  obtain ⟨e, f, n, T, a, b, c, t, p⟩ := CanonicalHeights_1.P.transform_compatible_at.prime_specialization_of_uniformizer k h i
  exact ⟨_, _, n, b, a, c, by simpa only [t] using p⟩
