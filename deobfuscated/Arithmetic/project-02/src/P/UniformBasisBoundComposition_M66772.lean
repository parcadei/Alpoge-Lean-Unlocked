module
public import P.UniformPrimePairIndexBound_M54454
public import P.BivariateDegreeLeIterate_M98661
public import P.QuotientEvalMkX_M20649
public import P.FramePoleRelation_M68148

@[expose] public section

noncomputable section

open Ari_102 has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module w_arith.scalar_extension_condition_1.prime_poly_ring w_arith.V.EffectiveForm_1
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

theorem WeightedBranchData.IsNormalizedClassScaling.uniform_basis_bound_composition {s : WeightedBasisData} {ψ φ A : Type} [CommRing A] {t : WeightedBranchData s ψ φ A}
    {c : PivotPairData s ψ φ} {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} (h : t.IsNormalizedClassScaling c) (hT : FramePoleHypotheses)
    (hs : s.UniformBasisBound (G^[i] b)) (hc : c.UniformBasisBound (G^[i] b)) (exists_weighted_homogeneous_monic_relation : t.UniformBasisBound (weighted_degree_filtration_3 A) (G^[i] b)) :
    indexed_set_condition (G^[i + 60] b) (t.relation_generator_set c) (t.encard_ge_of_short_vector c) := by
  classical
  have hP : ∀ f, ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : chart_finite_index s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∃ r ∈ witt_evaluation_submodule p ((t.pair f).relation_generator_set t.base (c.first f) c.power) (k * p),
        ∀ (x : WittCoordinatePoint p A) (C : BranchCoordinateAlgebra t.base x), C.padic_matrix_coefficient j j' m = r x := fun f =>
    (h.pair f).exists_bounded_scaling_index hG c.power_pos hc.power hs exists_weighted_homogeneous_monic_relation.base (exists_weighted_homogeneous_monic_relation.pair f)
  choose polynomial_degree_bound_1 h_arg_4426 ultrafilter_prime_weight using hP
  obtain ⟨trace_ad_mul_ad_eq_dot_product, h_arg_14219, h_mem_1543⟩ := h.uniform_prime_index_bound hG hT hs hc exists_weighted_homogeneous_monic_relation
  have hg := s.σ.two_le
  have h_loc_6184 : s.σ.eight_times_genus_sub_one ≤ G^[i + 60] b := hG.up (hs.model.genus_expression_le_iterate_add_three hG) (by omega)
  have h_ne_zero_472 : 4 * (8 * s.σ.g - 8) + 2 ≤ G^[i + 60] b := by
    have e1 : 4 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
      hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) (eight_mul_genus_sub_eight_le_iterate hG hs.model.prime_matrix_condition_of_siegel_geometry)
    have e2 : 2 ≤ G^[i + 4] b := hG.exists_uniform_auxiliary_threshold (i := i + 2) (by norm_num)
    exact hG.up (hG.lev_100 e1 e2) (by omega)
  have h_le_363 : trace_ad_mul_ad_eq_dot_product ≤ G^[i + 60] b := hG.up h_arg_14219 (by omega)
  have hKP : ∀ f, polynomial_degree_bound_1 f + 1 ≤ G^[i + 60] b := fun f => hG.up (hG.step_succ_le_step (h_arg_4426 f)) (by omega)
  intro p _ hp x₀
  have hpd : s.σ.eight_times_genus_sub_one < p := lt_of_le_of_lt h_loc_6184 hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt h_ne_zero_472 hp
  have hpT : trace_ad_mul_ad_eq_dot_product < p := lt_of_le_of_lt h_le_363 hp
  obtain ⟨m, j, h1, h2, h3, h4⟩ :=
    exists_decomposition_with_bounded_remainder (n := 4 * (8 * s.σ.g - 8)) (p := p) (by omega) (by omega)
  let w : ValuationUnitChart s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  let C : ∀ x : WittCoordinatePoint p A, BranchCoordinateAlgebra t.base x := fun x => Classical.choice (h.base.nonempty_branch_coordinate_algebra hpd x)
  obtain ⟨a, ha⟩ := (C x₀).exists_nonzero_branch_coefficient h.base c.pivot_index w (m := m) h1 h2
  refine ⟨fun x => (C x).padic_matrix_coefficient c.pivot_index ⟨w, a⟩ m, ha, ?_⟩
  rintro (f | f)
  · obtain ⟨r, hr, hrx⟩ := ultrafilter_prime_weight f p c.pivot_index ⟨w, a⟩ m h2
    refine ⟨constant_degree_atlas p t.base.U ^ p * r, ?_, ?_⟩
    · have hU : t.base.U ∈ t.relation_generator_set c (.inl f) := Set.mem_insert _ _
      have hmem := mul_mem_witt_evaluation_submodule (pow_mem_witt_evaluation_submodule_1 (constant_mem_witt_submodule (p := p) hU) p) hr
      refine witt_evaluation_submodule_mono subset_rfl ?_ hmem
      calc p * 1 + polynomial_degree_bound_1 f * p = (polynomial_degree_bound_1 f + 1) * p := by ring
        _ ≤ G^[i + 60] b * p := Nat.mul_le_mul_right          p (hKP f)
    · rw [show t.encard_ge_of_short_vector c (.inl f) = t.base.size_le_2 from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.size_le_2 t.base.U, h.base.mul_inverse_eq_one, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := h_mem_1543 p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    exact ⟨r, witt_evaluation_submodule_mono subset_rfl (Nat.mul_le_mul_right p h_le_363) hr, hrx⟩

end w_arith.scalar_extension_condition_1
