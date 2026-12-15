module
public import P.FieldRangeLeOfRatiosGenerate_M31020

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIndexSets
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

private theorem prime_projection_eq_smul {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (k : ℕ) {E : characteristic_locus → ZMod (p ^ 1)} (hE : siegel_uniformization_1 E) :
    com_125.sum_filtration_increments S 1 (k • com_125.Cone.pri_103 1 γ) E = (k : ℝ≥0) • S.G γ 1 1 E := by
  unfold com_125.sum_filtration_increments
  rw [Finset.range_one, finset_sum_character_singleton]
  have h1 : (k • com_125.Cone.pri_103 1 γ) 0 - (k • com_125.Cone.pri_103 1 γ) (0 + 1) = (k : ℝ≥0) • γ := by
    funext μ
    simp [com_125.Cone.pri_103, nsmul_eq_mul]
  have h2 : com_125.mat_100 p ((k : ℝ≥0) • γ) = (k : ℝ≥0) • γ := by
    funext μ
    by_cases hμ : μ ∈ ima_100 p
    · simp [com_125.mat_100, hμ]
    · simp [com_125.mat_100, hμ, hγ.2 μ hμ]
  rw [h1, h2]
  exact S.eisenstein_series_scale hγ _ le_rfl hE

omit [Fact p.Prime] in
private theorem base_change_le_low {a : weighted_polynomial_submodule_of_lattice_pairs p 0} {d : ℕ} (ha : a ∈ Ari_102.Pri_101.low p 0 d) :
    Ari_102.Pri_101.homogeneous_gluing_base_change a 1 ≤ Ari_102.Pri_101.low p 0 d := by
  unfold Ari_102.Pri_101.homogeneous_gluing_base_change
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [Fact p.Prime] in
private theorem zero_mem_low {l d : ℕ} (h : l < d) : (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0) ∈ Ari_102.Pri_101.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem cone_coordinate_comparison {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (k : Fin (r + 1) → ℕ) (A : Fin (r + 1) → weighted_polynomial_submodule_of_lattice_pairs p 0)
    (hA : ∀ α, matrix_absolute_value_condition_1 (A α)) (E : characteristic_locus → Fin (r + 1) → ZMod (p ^ 1))
    (hE : ∀ α, (fun ω => E ω α) = exists_valuation_comparison_family ι (A α)) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S 1 (fun α => k α • com_125.Cone.pri_103 1 γ) E =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => (k α : ℝ≥0) • S.irreducibility_scalar γ ι (Ari_102.Pri_101.homogeneous_gluing_base_change (A α) 1) := by
  unfold com_125.Cone.homogeneous_mem_span_of_degree_gt
  congr 1
  funext α
  have h_loc_10509 : siegel_uniformization_1 fun ω => E ω α := by
    rw [hE α]
    exact uniformization_of_residue_condition (hA α)
  rw [prime_projection_eq_smul S hγ _ h_loc_10509, S.gluing_component_eq_comparison hγ (hA α) le_rfl, hE α]

private theorem weighted_integer_admissible (l : ℕ) : matrix_absolute_value_condition_1 (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0) := by
  rw [primitive_iff_reduction_ne_zero]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [reduce_finsupp_mod_prime, admissible_ray_of_local_bounds] at h1

private def weighted_basis_element_1 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : weighted_polynomial_submodule_of_lattice_pairs p 0 :=
  ∑ l : Fin (r + 1), (scalar_step_matrix r (v : ZMod (p ^ (0 + 1))) α l) • (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p 0)

omit [Fact p.Prime] in
private theorem weighted_basis_element_apply (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (weighted_basis_element_1 (p := p) r v α) (α : ℕ) = 1 := by
  unfold weighted_basis_element_1
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [scalar_step_matrix]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem weighted_basis_absolute_value (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : matrix_absolute_value_condition_1 (weighted_basis_element_1 (p := p) r v α) := by
  rw [primitive_iff_reduction_ne_zero]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduce_finsupp_mod_prime, Finsupp.mapRange_apply, weighted_basis_element_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [admissible_ray_of_local_bounds] at h1

omit [Fact p.Prime] in
private theorem weighted_basis_element_eq (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    weighted_basis_element_1 (p := p) r v α ∈ Ari_102.Pri_101.low p 0 (r + 1) := by
  unfold weighted_basis_element_1
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (zero_mem_low l.2)

omit [Fact p.Prime] in
private theorem factorial_weighted_basis_comparison (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => exists_unique_power_series_lift (v : ZMod (p ^ 1)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r ω) α) = exists_valuation_comparison_family ι (weighted_basis_element_1 (p := p) r v α) := by
  funext ω
  unfold weighted_basis_element_1 exists_valuation_comparison_family
  rw [PrimeMeasureTheory_1.transpose_mul_block_diagonal]
  simp [polynomial_expression_bound_map_of_monomials, exists_unique_power_series_lift, Matrix.mulVec, dotProduct, PrimeUltrascale.sum_sq_norm_inner_matrix_mul_vec_eq]

theorem exists_low_residue_weights (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) (v : marked_geometric_fiber) :
    ∃ (c : Fin (r + 1) → ℝ≥0) (N : Fin (r + 1) → WeightedIrreducibilityBounds p 0), (∀ i, N i ≤ low p 0 (r + 1)) ∧
      optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) v = prime_power_fiber_scaling_finset_sum Finset.univ fun i => c i • S.irreducibility_scalar (recursive_weight_bound U) ι (N i) := by
  have hγ : InseparableResidueComparison p (recursive_weight_bound U) := residue_comparison_of_measurable_subset hUo.measurableSet hUI
  cases v with
  | none =>
    refine ⟨fun α => ((r - (Fin.rev α : ℕ) : ℕ) : ℝ≥0), fun α => Ari_102.Pri_101.homogeneous_gluing_base_change (lie_preservation_equations (α : ℕ)) 1,
      fun α => base_change_le_low (zero_mem_low α.2), ?_⟩
    exact cone_coordinate_comparison S hγ (fun α => r - (Fin.rev α : ℕ)) (fun α => lie_preservation_equations (α : ℕ))
      (fun α => weighted_integer_admissible α) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) (fun α => rfl)
  | some v =>
    refine ⟨fun α => ((r - (α : ℕ) : ℕ) : ℝ≥0), fun α => Ari_102.Pri_101.homogeneous_gluing_base_change (weighted_basis_element_1 r v α) 1,
      fun α => base_change_le_low (weighted_basis_element_eq r v α), ?_⟩
    exact cone_coordinate_comparison S hγ (fun α => r - (α : ℕ)) (weighted_basis_element_1 r v) (weighted_basis_absolute_value r v) _ (factorial_weighted_basis_comparison v)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIndexSets
