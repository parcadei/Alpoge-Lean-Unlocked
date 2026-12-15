module
public import P.FieldRangeLeOfRatiosGenerate_M31020
public import P.WeightLeOfValuationLe_M06871
public import P.UniformizationRowSum_M01645
public import P.SumNormDbarSqEqZeroOfNotMemTsupport_M33825

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale.PrimeMeasureSupport
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

section Frame
variable {R : Type} [CommRing R]

private def matrix_action_on_finsupp (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.linearCombination R fun l =>
    if h : l < r + 1 then ∑ k, M ⟨l, h⟩ k • Finsupp.single (k : ℕ) (1 : R) else Finsupp.single l 1

private theorem matrix_action_single_eq_sum (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (l : Fin (r + 1)) :
    matrix_action_on_finsupp M (Finsupp.single (l : ℕ) 1) = ∑ k, M l k • Finsupp.single (k : ℕ) (1 : R) := by
  simp only [matrix_action_on_finsupp, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · rfl
  · exact absurd l.isLt h

private theorem matrix_fixes_single_above_rank (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) {l : ℕ} (hl : r + 1 ≤ l) :
    matrix_action_on_finsupp M (Finsupp.single l 1) = Finsupp.single l (1 : R) := by
  simp only [matrix_action_on_finsupp, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · exact absurd hl (not_le.2 h)
  · rfl

private theorem matrix_action_comp (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    matrix_action_on_finsupp A ∘ₗ matrix_action_on_finsupp B = matrix_action_on_finsupp (B * A) := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [matrix_action_single_eq_sum, matrix_action_single_eq_sum, map_sum]
    simp only [map_smul, matrix_action_single_eq_sum, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  · rw [matrix_fixes_single_above_rank _ (not_lt.1 hl), matrix_fixes_single_above_rank _ (not_lt.1 hl), matrix_fixes_single_above_rank _ (not_lt.1 hl)]

private theorem matrix_action_one : matrix_action_on_finsupp (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [matrix_action_single_eq_sum]
    simp [Matrix.one_apply]
  · exact matrix_fixes_single_above_rank _ (not_lt.1 hl)

end Frame

private def frame_index_map (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) : fib_100 p 0 :=
  ⟨LinearEquiv.ofLinearMap (matrix_action_on_finsupp C) (matrix_action_on_finsupp C⁻¹)
      (by rw [matrix_action_comp, Matrix.nonsing_inv_mul _ hC, matrix_action_one])
      (by rw [matrix_action_comp, Matrix.mul_nonsing_inv _ hC, matrix_action_one]),
    Filter.eventually_atTop.2 ⟨r + 1, fun _ hn => matrix_fixes_single_above_rank C hn⟩⟩

omit [Fact p.Prime] in
private theorem lie_equations_linear_combination (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) : PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (frame_index_map C hC) l = ∑ k, C l k • (lie_preservation_equations (k : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p 0) :=
  matrix_action_single_eq_sum C l

omit [Fact p.Prime] in
private theorem tripotent_decomposition_sum {κ : Type} (s : Finset κ) (f : κ → weighted_polynomial_submodule_of_lattice_pairs p 0) (ω : characteristic_locus) :
    exists_valuation_comparison_family ι (∑ k ∈ s, f k) ω = ∑ k ∈ s, exists_valuation_comparison_family ι (f k) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exists_valuation_comparison_family, gram_form_eq_quadratic_of_sum]
  | insert a s ha ih =>
    simp only [exists_valuation_comparison_family] at ih ⊢
    simp only [Finset.sum_insert ha, form_add_period, ih]

omit [Fact p.Prime] in
private theorem frame_index_eval_eq_mul_vec (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) (ω : characteristic_locus) : exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (frame_index_map C hC) l) ω = (C *ᵥ sum_sq_norm_inner_matrix_mul_vec_eq (p := p) ι r ω) l := by
  rw [lie_equations_linear_combination, tripotent_decomposition_sum]
  simp only [Matrix.mulVec, dotProduct, PrimeUltrascale.sum_sq_norm_inner_matrix_mul_vec_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [exists_valuation_comparison_family, gram_form_smul]

omit [Fact p.Prime] in
private theorem frame_diagonal_eq_low (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) :
    Pri_101.exists_rational_shift_diagonal (frame_index_map C hC) (fun _ : Fin (r + 1) => 1) = low p 0 (r + 1) := by
  have hln : ∀ a : weighted_polynomial_submodule_of_lattice_pairs p 0, homogeneous_gluing_base_change a 1 = Submodule.span _ {a} := fun a => by simp [homogeneous_gluing_base_change]
  simp only [Pri_101.exists_rational_shift_diagonal, hln]
  rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range, low, Finsupp.supported_eq_span_single]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    dsimp only
    rw [lie_equations_linear_combination]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k : ℕ), k.isLt, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    have e : Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)) = ∑ l, C⁻¹ i l • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (frame_index_map C hC) l := by
      have h := congrArg (fun f => f (Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)))) (matrix_action_comp C C⁻¹)
      simp only [LinearMap.comp_apply, Matrix.nonsing_inv_mul _ hC, matrix_action_one, LinearMap.id_apply] at h
      rw [← h, matrix_action_single_eq_sum, map_sum]
      simp only [map_smul]
      rfl
    dsimp only
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem bounded_evaluation_mem_homogeneous_span (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))} (hC : IsUnit C.det) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S 1 (bounded_evaluation_span r 1 (recursive_weight_bound U)) (fun ω => C *ᵥ sum_sq_norm_inner_matrix_mul_vec_eq (p := p) ι r ω) =
      (r : ℝ≥0) • S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) := by
  have hF : (fun ω => C *ᵥ sum_sq_norm_inner_matrix_mul_vec_eq (p := p) ι r ω) =
      fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (frame_index_map C hC) l) ω := by
    funext ω l
    exact (frame_index_eval_eq_mul_vec C hC l ω).symm
  have hU : siegel_uniformization_1 fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (frame_index_map C hC) l) ω :=
    uniformization_of_basis_images (frame_index_map C hC) (r + 1)
  have hV : bounded_evaluation_span r 1 (recursive_weight_bound U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => com_125.Cone.pri_103 1 (recursive_weight_bound U) := by
    funext i k μ
    simp [bounded_evaluation_span, nsmul_eq_mul]
  have hst : ∀ _ : Fin (r + 1), com_125.nonnegative_function_family_bound 1 (com_125.Cone.pri_103 1 (recursive_weight_bound U)) := fun _ =>
    com_125.Cone.PrimeMeasures_2.prime_projection_bound (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [hF, hV, com_125.Cone.weighted_span_nnreal_smul S hst _ hU, ← frame_diagonal_eq_low C hC, S.eval_rational_shift h_loc_2816.pf (fun _ => le_rfl)]
  congr 1
  simp only [com_125.Cone.homogeneous_mem_span_of_degree_gt, DerivationEmbeddingInvariance.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport]
  refine finset_sum_character_congr_1 fun α _ => ?_
  have hc : com_125.mat_100 p (recursive_weight_bound U) = recursive_weight_bound U := by simpa using com_125.Cone.PrimeMeasures_2.recursive_weight_smul_fixed (p := p) hUI 1
  simp [com_125.sum_filtration_increments, com_125.Cone.pri_103, hc]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale.PrimeMeasureSupport
