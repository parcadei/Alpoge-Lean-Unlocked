module

public import P.ExistsBoundAfterMatrixMap_M59365
public import P.ExistsCommonExceptionalInteger_M40893
import P.ValCongrOfEqOnSupport_M58202

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FinsetMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

theorem step_mem_configuration_sublattice {I A : Finset prime_measure_index} {y : w.A.M.F} (hy : supported_on_variables I y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset prime_measure_index) (u : w.A.M.F), dist y u ≤ ε ∧ Disjoint J (A \ I) ∧
      ∀ t, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F J) Unit (u.step t) := by
  classical
  obtain ⟨complex_block_matrix, u0, has_matrix_derivative_at_ratio, -, hw0⟩ := Ari_102.PrimeLocalAnalysis.exists_configuration_approximation y hε
  obtain ⟨σ, hσ1, -, h_arg_3587, hfix⟩ := Ari_102.exists_negating_reindexing (complex_block_matrix \ I) (A ∪ I)
  have log_height_le_of_size_bound : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n := by
    intro n
    have h1 := hσ1 n
    obtain ⟨a, b⟩ := n
    rcases hs : σ (a, b) with ⟨a', b'⟩
    rw [hs] at h1
    simp only at h1
    subst h1
    rfl
  have h_loc_25116 : Renaming (FiniteCounting_2.residue_space_permutation σ log_height_le_of_size_bound) ((complex_block_matrix \ I) ∪ (complex_block_matrix \ I).image σ) :=
    FiniteCounting_2.renaming_of_fixed_complement_1 log_height_le_of_size_bound (fun n hn => hfix n hn)
  let g : PrimeLocalAnalysis.residue_coordinate_space := ⟨FiniteCounting_2.residue_space_permutation σ log_height_le_of_size_bound, _, h_loc_25116⟩
  have h_loc_2131 : Disjoint I ((complex_block_matrix \ I) ∪ (complex_block_matrix \ I).image σ) :=
    Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff,
      (h_arg_3587.mono_right (fun x hx => by simp [hx])).symm⟩
  have hgy : g • y = y := hy g _ h_loc_25116 h_loc_2131
  refine ⟨complex_block_matrix.image σ, g • u0, ?_, ?_, ?_⟩
  · calc dist y (g • u0) = dist (g • y) (g • u0) := by rw [hgy]
      _ = dist y u0 := dist_smul g y u0
      _ ≤ ε := has_matrix_derivative_at_ratio
  · rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    rw [Finset.mem_sdiff] at hnA
    by_cases h_ne_zero_553 : m ∈ I
    · have hm' : m ∉ (complex_block_matrix \ I).image σ := fun h_arg_7617 =>
        Finset.disjoint_left.1 h_arg_3587 h_arg_7617 (by simp [h_ne_zero_553])
      have : σ m = m := hfix m (by simp [h_ne_zero_553, hm'])
      exact hnA.2 (by rw [this]; exact h_ne_zero_553)
    · exact Finset.disjoint_left.1 h_arg_3587
        (Finset.mem_image_of_mem σ (Finset.mem_sdiff.2 ⟨hm, h_ne_zero_553⟩)) (by simp [hnA.1])
  · intro t
    rw [smul_step]
    exact int_102.Hom.exists_eventual_affine_exponent _ (fun U hU => int_102.GeneratedSublattice.gen (action_mem_configuration_subspaces (FiniteCounting_2.integral_tuple_move_eq_image log_height_le_of_size_bound complex_block_matrix)
      (FiniteCounting_2.exceptional_integer_move_eq_image log_height_le_of_size_bound complex_block_matrix) hU)) (hw0 t)

end ExtendedRiemannHypothesis_1.FinsetMeasure
