import P.BoundedPairCoordinates_M09585

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}

def augment_matrix (r : ℕ) (w : Ω) : Matrix (Fin (r + r)) (Fin (r + r)) Ω :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 1 0 (w • 1))

theorem det_transform_eq (w : Ω) : (augment_matrix r w).det = w ^ r := by
  simp [augment_matrix, Matrix.det_fromBlocks_zero₂₁]

theorem splitting_coordinates_eq_sum (f : Fin r → V) (f' : Fin r → V') (w : Ω) (k : Fin (r + r)) :
    splitting_coordinates f f' w k = ∑ l, augment_matrix r w k l • paired_vector_family f f' l := by
  rw [sum_smul_prod_family]
  induction k using Fin.addCases with
  | left i =>
    simp only [splitting_coordinates, augment_matrix, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_left,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    simp [Matrix.one_apply]
  | right i =>
    simp only [splitting_coordinates, augment_matrix, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    simp [Matrix.one_apply]

theorem spanning_family_valuation_comparison (hN : ValuedSubspaceAxioms Ω (V × V') (V × V') b) {μ : V × V' → ℝ≥0}
    (h_loc_1051 : valued_family_condition b μ (splitting_coordinates f f' w)) (hf : valued_family_condition b ν f) (hf' : valued_family_condition b ν' f') (hw0 : w ≠ 0) (n : ℕ)
    (u : Fin n → V × V') (hu : LinearIndependent Ω u)
    (hmem : ∀ i, u i ∈ Submodule.span Ω (Set.range (splitting_coordinates f f' w))) (hn : n = r + r) :
    eta_100 (compact_chart_density_gluing Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u) - eta_100 (compact_chart_density_gluing Ω μ u) = r * eta_100 (b w) := by
  subst hn
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (hmem i)
  have hu' : u = fun i => ∑ k, M i k • splitting_coordinates f f' w k := funext fun i => (hM i).symm
  have h1 : compact_chart_density_gluing Ω μ u = b (Matrix.of M).det := by
    rw [hu', ← hN.log_derivative_eq_derivative_mul_inv_prod μ (r + r) _ (Matrix.of M) h_loc_1051]
    rfl
  have h2 : compact_chart_density_gluing Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u = b (Matrix.of M * augment_matrix r w).det := by
    rw [← hN.log_derivative_eq_derivative_mul_inv_prod _ (r + r) _ _ (valuation_condition_prod_sup hf hf')]
    congr 1
    rw [hu']
    funext i
    simp only [splitting_coordinates_eq_sum, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul, Matrix.of_apply]
    exact Finset.sum_comm
  have dif_105 : (Matrix.of M).det ≠ 0 := by
    intro h
    obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply height_cons_one_le_sum
    funext i
    refine Fintype.linearIndependent_iff.mp hu v ?_ i
    rw [hu']
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun wed_100 k
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [this, zero_smul]
  rw [h1, h2, Matrix.det_mul, det_transform_eq, map_mul, map_pow,
    val_131 ((b.ne_zero_iff).mpr dif_105) (pow_ne_zero _ ((b.ne_zero_iff).mpr hw0)), matrix_bounds_of_pow]
  ring

theorem splitting_coordinates_mem_span (hG : WeightedRingFiltration) (hN : ValuedSubspaceAxioms Ω (V × V') (V × V') b) (hf : valued_family_condition b ν f)
    (hf' : valued_family_condition b ν' f') (hw0 : w ≠ 0) (hw : b w ≤ 1) {A : Set (V × V')}
    (hA₁ : ∀ k, splitting_coordinates f f' w k ∈ A)
    (hA₂ : A ⊆ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')))
    (h_loc_3071 : ∀ p ∈ A, ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧
      ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ b w) :
    Submodule.span Ω A = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      PeriodPairCorrespondence b (affine_relation_bifiltration_transfer b A) ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν p.1 ⊔ ν' p.2) (affine_relation_bifiltration_transfer b A)
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * eta_100 (b w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν p.1 ⊔ ν' p.2 ≤ affine_relation_bifiltration_transfer b A p ∧ b w * affine_relation_bifiltration_transfer b A p ≤ ν p.1 ⊔ ν' p.2 := by
  have h_loc_1051 := bounded_pair_coordinates hG hf hf' hw0 hA₁ h_loc_3071
  have hlo_136 := span_splitting_coordinates f f' hw0
  rw [← hlo_136]
  refine ⟨le_antisymm ((Submodule.span_le.mpr hA₂).trans hlo_136.ge)
    (Submodule.span_mono (Set.range_subset_iff.mpr hA₁)), ⟨r + r, _, rfl, h_loc_1051⟩, ?_, ?_⟩
  · have : FiniteDimensional Ω (Submodule.span Ω (Set.range (splitting_coordinates f f' w))) :=
      FiniteDimensional.span_of_finite Ω (Set.finite_range _)
    unfold drop
    exact spanning_family_valuation_comparison hN h_loc_1051 hf hf' hw0 _ _ (adapted_coordinates_span _).1 (adapted_coordinate_mem _) (PeriodPairCorrespondence.linear_independent_smul_generator h_loc_1051 rfl)
  · intro p hp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
    exact splitting_coordinates_norm_bound h_loc_1051 hf hf' hw c

end w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1
