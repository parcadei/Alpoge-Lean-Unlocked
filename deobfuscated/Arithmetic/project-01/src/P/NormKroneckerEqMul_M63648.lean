import P.DifferentialValuationEstimate_M36587

set_option autoImplicit false
namespace UniformPoints_1.AlgebraicSpecialization
open MvPolynomial IntermediateField Set

theorem norm_kronecker_eq_mul {σ σ' : ℕ} (h : σ ≤ σ') {k K : Type} [Field k] [Field K] [Algebra k K] (l : IterateUpperBound σ k K) : IterateUpperBound σ' k K := by
  obtain ⟨n, z, D, m, g, a, b, c, d, e⟩ := l
  exact ⟨n, z, D, m, g, a, b, c, d.trans h, e⟩

theorem mat_100 {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 δ X) : UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 δ' X :=
  Exists.imp (fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩) c

theorem prime_quotient_substitution_relations {k : Type} [Field k] {N δ : ℕ} (σ : ℕ) {X : Set (Fin N → k)} (c : UniformPoints_1.Dominates_1 δ X) : UniformPoints_1.Dominates_1 (δ + σ) X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, abv_100⟩ := c
  have l := Nat.le_add_right δ σ
  refine ⟨L, inferInstance, inferInstance, ξ, Fin.append a fun _ => 0, b, W, h1, fun i => ?_, h3.trans l, h4.trans (le_antisymm ?_ ?_), h5, norm_kronecker_eq_mul l abv_100⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (h2 j).trans l
    · rw [Fin.append_right, totalDegree_zero]
      exact Nat.zero_le _
  · exact adjoin.mono _ _ _ (range_subset_iff.2 fun j => ⟨Fin.castAdd σ j, by simp only [Fin.append_left]⟩)
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact subset_adjoin _ _ ⟨j, rfl⟩
    · rw [Fin.append_right, map_zero, zero_div]
      exact IntermediateField.zero_mem _

theorem exists_bounded_polynomial_constant : UniformPoints_1.intermediate_field_polynomial_condition_85 := by
  rintro ⟨c, cc, bne⟩ ⟨G, cG, un⟩ field_coordinate_relations_map
  obtain ⟨G', h_loc_16877, commuting_span_involution_bound⟩ := field_coordinate_relations_map c cc
  refine ⟨⟨fun σ => G (c σ + σ), cG.comp (Primrec.nat_add.to_comp.comp cc Computable.id), fun k _ _ _ σ N hN t ht K hK X hX on => ?_⟩,
    G', h_loc_16877, fun k _ _ _ σ N hN t ht K hK X hX => ?_⟩
  · have l := Nat.le_add_left σ (c σ)
    exact un k (c σ + σ) N (hN.trans l) t ht K (hK.trans (Nat.cast_le.2 l)) X (mat_100 l hX) (prime_quotient_substitution_relations σ (bne σ k N hN X hX on))
  · obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := commuting_span_involution_bound k σ N hN t ht K hK X hX
    refine ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, fun Y hY => ?_⟩
    obtain ⟨i, e, l, l', u, n⟩ := unit_equation_ratio_height_le Y hY
    refine ⟨i, mat_100 l u, fun o => ?_⟩
    obtain ⟨L, _, _, ξ, W, a, b, d, v⟩ := o
    exact n (bne e k N (hN.trans l') Y u ⟨L, inferInstance, inferInstance, ξ, W, a, b, d, norm_kronecker_eq_mul l' v⟩)
end UniformPoints_1.AlgebraicSpecialization
