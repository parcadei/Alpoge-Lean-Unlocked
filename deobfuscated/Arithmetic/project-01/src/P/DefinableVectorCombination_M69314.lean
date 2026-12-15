import P.DerivationEmbeddingInvariance_M42459
import P.PeriodMapEqMulVec_M96398
set_option autoImplicit false

theorem CanonicalHeights_1.P.definable_vector_combination : CanonicalHeights_1.differential_height_condition_3 := by
  intro K _ A e ε g Ω j hε t
  obtain ⟨M, i, X, π, h1, h2, h3⟩ := finite_place_sum.ControlledFiberMap.exists_torsion_uniformization_of_periods t hε
  exact ⟨M, i, X, π, h2, h1, h3⟩
