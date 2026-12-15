module
public import P.FieldRangeLeOfRatiosGenerate_M31020
public import P.WeightedIntegerAdmissible_M29594

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem weighted_matrix_condition_character_sum {Ξ h_arg_3910 : W.M.F} (h : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (u i)) : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have hl : ∀ i ∈ s.toList, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.weighted_condition_const 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.weighted_matrix_condition_add_2 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem low_coordinate_estimate (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) (v : marked_geometric_fiber) :
    Mri_100.weighted_witt_matrix_condition (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)))
      (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) v) := by
  obtain ⟨c, N, hN, he⟩ := ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIndexSets.exists_low_residue_weights S (ι := ι) (r := r) hW hUo hUI h_loc_2816 v
  rw [he]
  have h_loc_8599 := (S.low_degree_compatible_and_mem_polar (ι := ι) h_loc_2816 0 (r + 1)).1
  refine Mri_100.weighted_witt_matrix_condition.symm (weighted_matrix_condition_character_sum h_loc_8599 _ _ fun i _ => h_loc_8599.weighted_matrix_condition_smul_2 ?_ _)
  exact S.low_submodule_compatibility (ι := ι) h_loc_2816 (hN i)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
