module
public import P.ValuationComparisonOfLinearForms_M58130
public import P.EncardLeIterateOfLe_M77105

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R : Type} [CommRing R] {ν : WeightedRingFiltration R} {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {s : WeightedBasisData} {ψ φ : Type}
include hG

theorem AdjoinedPolynomialFamily.UniformBasisBound.generated_set_encard_le {t : AdjoinedPolynomialFamily (dimension_indexed_polynomial_indices s.σ.g) s.scaled_genus_degree_succ R}
    (ht : t.UniformBasisBound ν (G^[i] b)) (hs : s.UniformBasisBound (G^[i] b)) : t.exists_sum_mul_of_mem_gen.encard ≤ (G^[i + 15] b : ℕ) := by
  have hκ : Nat.card (dimension_indexed_polynomial_indices s.σ.g) ≤ G^[i + 12] b := hG.up (card_polynomial_index_le hG hs.model.prime_matrix_condition_of_siegel_geometry) (by omega)
  have hχ : (⋃ c, specialization_set (t.χ c)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.encard_union_le_iterate hκ fun c => hG.encard_le_iterate_of_le (ν.specialization_encard_le_iterate hG (ht.eqn c)) (by omega)
  have hτ : (⋃ γ, complex_coeff_set (t.τ γ)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.encard_union_le_iterate (WeightedBasisData.UniformBasisBound.card_polynomial_index_functions_le hG hs) fun γ =>
      hG.encard_le_iterate_of_le (ν.encard_complex_coeff_set_le hG (ht.trace γ)) (by omega)
  exact hG.encard_le_iterate_of_le (hG.encard_union_le_iterate_succ hχ hτ) (by omega)

theorem WeightedCoefficientTable.UniformBasisBound.encard_relation_generator_set_le {t : WeightedCoefficientTable s φ R} (ht : t.UniformBasisBound ν (G^[i] b))
    (hs : s.UniformBasisBound (G^[i] b)) (c : WeightedLineSystem s φ) (u : BranchCoordinateData s R) (f : φ) :
    (t.relation_generator_set c u f).encard ≤ (G^[i + 18] b : ℕ) := by
  have hL : Nat.card s.polynomial_family_index_1 ≤ G^[i + 16] b := hG.up (WeightedBasisData.UniformBasisBound.card_polynomial_index_le_2 hG hs) (by omega)
  have hU : (⋃ η ∈ c.lines f, (t.table f η).exists_sum_mul_of_mem_gen).encard ≤ (G^[i + 17] b : ℕ) :=
    hG.encard_bi_union_le_iterate hL _ fun η =>
      hG.encard_le_iterate_of_le (AdjoinedPolynomialFamily.UniformBasisBound.generated_set_encard_le hG (ht.table f η) hs) (by omega)
  exact hG.encard_insert_le_iterate _ hU

theorem PrimitiveElementDerivationData.UniformBasisBound.encard_relation_generator_set_le {P : PrimitiveElementDerivationData R} {u : BranchCoordinateData s R} (hP : P.UniformBasisBound ν (G^[i] b))
    (hu : u.UniformBasisBound ν (G^[i] b)) (hs : s.UniformBasisBound (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    (P.relation_generator_set u A e).encard ≤ (G^[i + 36] b : ℕ) := by
  have hE := BranchCoordinateData.UniformBasisBound.presentation_growth_bound hG hu hs A
  have hN := ν.map_pow_and_aeval_of_map_mul_right.pow_le_span_bounded_monomials hG (i := i + 2) (PrimitiveElementDerivationData.UniformBasisBound.auxiliary_poly_size_le hG hP) (hG.up he (by omega))
  have hB : Nat.card (chart_finite_index s.σ.g) ≤ G^[i + 23] b := hG.up (card_polynomial_index_le_1 hG hs.model.prime_matrix_condition_of_siegel_geometry) (by omega)
  have hI : (⋃ k, specialization_set (u.auxiliary_variable_polynomial_transform A (s.basis k) %ₘ u.exists_local_hypersurface_presentation A)).encard ≤ (G^[i + 24] b : ℕ) :=
    hG.encard_union_le_iterate hB fun k =>
      ν.specialization_encard_le_iterate hG (ν.map_pow_and_aeval_of_map_mul_right.size_mod_by_monic_le hG (BranchCoordinateData.UniformBasisBound.auxiliary_transform_iterate_bound hG hu hs A (s.basis k)) hE)
  have h₁ := ν.specialization_encard_le_iterate hG hE
  have h₂ := hG.encard_union_le_iterate_succ h₁ (hG.encard_le_iterate_of_le (ν.specialization_encard_le_iterate hG hP.num) (by omega))
  have h₃ := hG.encard_union_le_iterate_succ h₂ (hG.encard_le_iterate_of_le (ν.specialization_encard_le_iterate hG hP.den) (by omega))
  have h₄ := hG.encard_union_le_iterate_succ h₃ (hG.encard_le_iterate_of_le (ν.specialization_encard_le_iterate hG hP.size_le_4) (by omega))
  have h₅ := hG.encard_union_le_iterate_succ h₄ (hG.encard_le_iterate_of_le (ν.specialization_encard_le_iterate hG hP.size_le_1) (by omega))
  have h₆ := hG.encard_union_le_iterate_succ h₅ (hG.encard_le_iterate_of_le (ν.encard_complex_coeff_set_le hG hP.poly) (by omega))
  have h₇ := hG.encard_union_le_iterate_succ h₆ (hG.encard_le_iterate_of_le (ν.encard_complex_coeff_set_le hG hP.inverse) (by omega))
  have h₈ := hG.encard_union_le_iterate_succ h₇ (hG.encard_le_iterate_of_le (ν.encard_complex_coeff_set_le hG hN) (by omega))
  have h₉ := hG.encard_union_le_iterate_succ (hG.encard_le_iterate_of_le h₈ (by omega)) hI
  exact hG.encard_le_iterate_of_le (hG.encard_insert_le_iterate _ h₉) (by omega)

theorem WeightedThetaTable.UniformBasisBound.encard_relation_generator_set_le {t : WeightedThetaTable s φ R} (ht : t.UniformBasisBound ν (G^[i] b))
    (hs : s.UniformBasisBound (G^[i] b)) (c : PivotLineSystem s φ) (f : φ) : (t.relation_generator_set c f).encard ≤ (G^[i + 40] b : ℕ) := by
  have hd : Nat.card (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) ≤ G^[i + 18] b :=
    hG.card_fin_le_iterate (hG.up (polynomial_index_le_iterate hG (i := i + 2) (hG.up hs.model.prime_matrix_condition_of_siegel_geometry (by omega))
      (hG.exists_uniform_auxiliary_threshold (by norm_num))) (by omega))
  have h₁ := hG.encard_union_le_iterate_succ (WeightedCoefficientTable.UniformBasisBound.encard_relation_generator_set_le hG ht.classes hs c.toWeightedLineSystem t.base f)
    (hG.encard_range_le_iterate hd (t.θ f))
  have h₂ := hG.encard_union_le_iterate_succ h₁ (hG.encard_le_iterate_of_le (hG.encard_range_le_iterate hd (t.M f)) (by omega))
  exact hG.encard_le_iterate_of_le h₂ (by omega)

theorem WeightedBranchData.UniformBasisBound.encard_relation_generator_set_le {t : WeightedBranchData s ψ φ R} (ht : t.UniformBasisBound ν (G^[i] b))
    (hs : s.UniformBasisBound (G^[i] b)) {c : PivotPairData s ψ φ} (hc : c.UniformBasisBound (G^[i] b)) (f : ψ ⊕ φ) :
    (t.relation_generator_set c f).encard ≤ (G^[i + 40] b : ℕ) := by
  rcases f with f | f
  · exact hG.encard_le_iterate_of_le (PrimitiveElementDerivationData.UniformBasisBound.encard_relation_generator_set_le hG (ht.pair f) ht.base hs (c.first f) hc.power) (by omega)
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.card_fin_le_iterate hs.branch.values
    have hq : Nat.card (admissible_support_index (Fin s.β.r)) ≤ G^[i + 18] b :=
      hG.up (WeightedBasisData.UniformBasisBound.card_admissible_support_le hG hs) (by omega)
    have h_loc_5812 : Nat.card (Fin s.β.r × Fin s.β.r) ≤ G^[i + 19] b := hG.up (hG.card_prod_finset_le hr hr) (by omega)
    have h₁ := hG.encard_union_le_iterate_succ (WeightedCoefficientTable.UniformBasisBound.encard_relation_generator_set_le hG ht.classes hs c.toWeightedLineSystem t.base f)
      (hG.encard_image_le_growth hq t.base.tangent_minor_cross_identity (c.index_sets f))
    have h₂ := hG.encard_union_le_iterate_succ h₁ (hG.encard_range_le_iterate h_loc_5812 fun weighted_polynomial_degree => t.part f weighted_polynomial_degree.1 weighted_polynomial_degree.2)
    have h₃ := hG.encard_union_le_iterate_succ h₂ (hG.encard_le_iterate_of_le (hG.encard_range_le_iterate h_loc_5812 fun weighted_polynomial_degree => t.size_le_3 f weighted_polynomial_degree.1 weighted_polynomial_degree.2) (by omega))
    exact hG.encard_le_iterate_of_le (hG.encard_insert_le_iterate (t.small c f) h₃) (by omega)

end w_arith.scalar_extension_condition_1
