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
  obtain ⟨f, hf, φ, hφ, hr⟩ := exists_separating_vector_over_base A
  refine ⟨{
    deg := fun S => if h : A.GeneratedSublattice S then f (exists_multiple_of_eigenvalue_mem S h) else 0
    summable := fun t _ => matrix_index_ne_top t
    nonpos := fun S h => by
      have := hr _ _ (.neg (exists_multiple_of_eigenvalue_mem S h)); rw [map_neg, hφ] at this; simp only [dif_pos h]; linarith
    sum_index_submodule := fun S S' h h' => by
      have := hr _ _ (.add (exists_multiple_of_eigenvalue_mem S h) (exists_multiple_of_eigenvalue_mem S' h'))
      have := hr _ _ (.sub (exists_multiple_of_eigenvalue_mem S h) (exists_multiple_of_eigenvalue_mem S' h'))
      simp only [map_sub, map_add, hφ] at *
      simp only [dif_pos h, dif_pos h', dif_pos (generated_sublattice_combine h h'), eigenvalue_multiple_add h h']; linarith
    reindex := fun e S h => by simp only [dif_pos h, dif_pos (generated_sublattice_map_2 _ h), eigenvalue_mem_reindex e h]
    act := @fun g _ _ S h => by simp only [dif_pos h, dif_pos (generated_sublattice_act g h), ← smul_generated_sublattice_element g h, hf]
    step := fun U hU => by simpa only [dif_pos (generated_sublattice_of_mem hU), hφ] using hr _ _ (.step hU)
    prime_degree_bounds_map_cast_int_matrix := fun g S h hg => by
      have := hr _ _ (.prime_degree_bounds_map_cast_int_matrix hg h); rw [map_sub, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (generated_sublattice_map_2 _ h)]; linarith
    cut := fun S h => by
      have := hr _ _ (.cut h); rw [map_sub, map_add, hφ, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (generated_sublattice_comap _ h), dif_pos (generated_sublattice_map_2 _ h)]; linarith }⟩

end Ari_102
