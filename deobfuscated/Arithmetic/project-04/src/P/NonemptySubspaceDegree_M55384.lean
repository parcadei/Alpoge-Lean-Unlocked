module

public import P.SubspaceDegree_M33392
import P.ExistsAdjoinCoeffsOfValuationCover_M65603

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 DenseRationalPlaceSystem FiniteMatrixWeights

theorem nonempty_subspace_degree (A : DenseRationalPlaceSystem) : Nonempty (SubspaceDegree A) := by
  classical
  obtain ⟨f, hG, φ, hφ, height_bihomogeneous_le⟩ := exists_separating_vector_over_base A
  refine ⟨{
    deg := fun S => if h : A.GeneratedSublattice S then f (exists_multiple_of_eigenvalue_mem S h) else 0
    summable := fun t S h => matrix_index_ne_top t h
    nonpos := fun S h => ?_
    sum_index_submodule := fun S S' h h' => ?_
    reindex := fun e S h => ?_
    act := fun g _ _ S h => ?_
    step := fun U hU => ?_
    prime_degree_bounds_map_cast_int_matrix := fun g S h hg => ?_
    cut := fun S h => ?_ }⟩
  · have := height_bihomogeneous_le _ _ (.neg (exists_multiple_of_eigenvalue_mem S h))
    rw [map_neg, hφ] at this
    rw [dite_eq_left h]
    linarith
  · have h₁ := height_bihomogeneous_le _ _ (.add (exists_multiple_of_eigenvalue_mem S h) (exists_multiple_of_eigenvalue_mem S' h'))
    have h₂ := height_bihomogeneous_le _ _ (.sub (exists_multiple_of_eigenvalue_mem S h) (exists_multiple_of_eigenvalue_mem S' h'))
    simp only [map_sub, map_add, hφ] at h₁ h₂
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left (generated_sublattice_combine h h'), eigenvalue_multiple_add h h']
    linarith
  · rw [dite_eq_left h, dite_eq_left (generated_sublattice_map_2 _ h), eigenvalue_mem_reindex e h]
  · rw [dite_eq_left h, dite_eq_left (generated_sublattice_act g h), ← smul_generated_sublattice_element g h, hG]
  · rw [dite_eq_left (generated_sublattice_of_mem hU), ← hφ]
    exact height_bihomogeneous_le _ _ (.step hU)
  · have := height_bihomogeneous_le _ _ (.prime_degree_bounds_map_cast_int_matrix hg h)
    rw [map_sub, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (generated_sublattice_map_2 _ h)]
    linarith
  · have := height_bihomogeneous_le _ _ (.cut h)
    rw [map_sub, map_add, hφ, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (generated_sublattice_map_2 _ h), dite_eq_left (generated_sublattice_comap _ h)]
    linarith

end Ari_102
