import P.PairedCoreHypotheses_M72674

theorem CoreConstructions.theta_system_admissible (h : ArithmeticDifferential.FiniteScaleHypotheses) (S : finite_scale_index.DerivationEmbeddingInvariance) : finite_scale_index.is_admissible_theta_system S := CoreConstructions.theta_admissible_of_paired_core ⟨h.valuation_subring_coordinate_criterion, h.ch⟩ S
theorem CoreConstructions.pairing_bound_of_geometric_decay (h : ArithmeticDifferential.FiniteScaleHypotheses) : ∃ S, finite_scale_index.is_admissible_theta_system S :=
  Nonempty.elim (CoreConstructions.valuative_matrix_of_paired_core ⟨h.valuation_subring_coordinate_criterion, h.ch⟩) fun S => ⟨S, CoreConstructions.theta_system_admissible h S⟩
