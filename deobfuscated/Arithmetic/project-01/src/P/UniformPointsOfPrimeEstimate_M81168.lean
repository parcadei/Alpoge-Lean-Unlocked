import P.DifferentialValuationEstimate_M36587
import P.DistLeOfRareResidueError_M64067
import P.ExistsComplexLatticeRealization_M04057

set_option autoImplicit false
namespace UniformPoints_1.RecursiveDegreeBounds
open MvPolynomial
theorem uniform_points_of_prime_estimate (dom : Ana_100.A.local_conjugate_weight_compatibility) (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) (eta_100 : estimate_le_of_index_le.ConvexCoordinateChart.polynomial_relation_condition_18) (exs : estimate_le_of_index_le.phase_coefficient_condition.polynomial_elimination_hypothesis) (finite_condition_of_controlled_fibers : estimate_le_of_index_le.polynomial_substitution_condition_20) (ideal_prime_condition_of_absolute_value : estimate_le_of_index_le.eventually_root_algebra_compatible) : UniformPoints_1.algebraic_specialization_condition_1 := by
  obtain ⟨L⟩ := eta_100
  refine (rational_transform_condition_1.RecursiveDegreeBounds.exists_bounded_graph_polynomials K exs L dom finite_condition_of_controlled_fibers ideal_prime_condition_of_absolute_value fun _ _ _ _ => estimate_le_of_index_le.VanishingIdeal.eventually_bounded_projection).imp fun g h => ⟨h.1, fun σ ι κ _ _ α π q w l hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact Nat.zero_le _) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  exact rational_transform_condition_1.RecursiveDegreeBounds.dist_le_of_rare_residue_error f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ _ le_rfl α _ _ _ (fun a => (totalDegree_rename_le _ _).trans (hq a))
    ((totalDegree_rename_le _ _).trans hw))
end UniformPoints_1.RecursiveDegreeBounds
