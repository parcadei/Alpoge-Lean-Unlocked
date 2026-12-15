module
public import P.ValuationComparisonOfLinearForms_M58130

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R : Type} [CommRing R] {ν : WeightedRingFiltration R} {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {s : WeightedBasisData} {ψ φ : Type}
include hG

theorem WeightedRingFiltration.coeff_size_le_iterate {q : R[X]} (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) {z : R} (hz : z ∈ complex_coeff_set q) :
    ν.size z ≤ G^[i + 1] b := by
  obtain ⟨k, rfl⟩ := hz
  exact ν.exp_bound_of_scale_separation hG hq k

theorem WeightedRingFiltration.specialization_size_le_1 {q : R[X][Y]} (hq : ν.energy_gap_le_perturbed_norm_sq.size q ≤ G^[i] b) {z : R} (hz : z ∈ specialization_set q) :
    ν.size z ≤ G^[i + 2] b := by
  obtain ⟨⟨k, l⟩, rfl⟩ := hz
  exact ν.exp_bound_of_scale_separation hG (ν.map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG hq l) k

private theorem size_pow_le_of_exponent_le_one {x : R} {n : ℕ} (hx : ν.size x ≤ G^[i] b) (hn : n ≤ 1) :
    ν.size (x ^ n) ≤ G^[i + 2] b :=
  ν.pow_le_span_bounded_monomials hG (i := i + 1) (hG.up hx (by omega)) (hn.trans hG.one_le_log_norm_discr_sum)

theorem WeightedCoefficientTable.UniformBasisBound.relation_generator_size_bound {t : WeightedCoefficientTable s φ R} {u : BranchCoordinateData s R} (ht : t.UniformBasisBound ν (G^[i] b))
    (hu : u.UniformBasisBound ν (G^[i] b)) (c : WeightedLineSystem s φ) (f : φ) : ∀ z ∈ t.relation_generator_set c u f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [WeightedCoefficientTable.relation_generator_set, AdjoinedPolynomialFamily.exists_sum_mul_of_mem_gen, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ⟨η, -, ⟨c', hz⟩ | ⟨γ, hz⟩⟩
  · exact hG.up (size_pow_le_of_exponent_le_one hG hu.computable_inv (c.epsilon_le_one_div_hundred f)) (by omega)
  · exact hG.up (WeightedRingFiltration.specialization_size_le_1 hG ((ht.table f η).eqn c') hz) (by omega)
  · exact hG.up (WeightedRingFiltration.coeff_size_le_iterate hG ((ht.table f η).trace γ) hz) (by omega)

theorem PrimitiveElementDerivationData.UniformBasisBound.relation_generator_size_bound {P : PrimitiveElementDerivationData R} {u : BranchCoordinateData s R} (hP : P.UniformBasisBound ν (G^[i] b))
    (hu : u.UniformBasisBound ν (G^[i] b)) (hs : s.UniformBasisBound (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    ∀ z ∈ P.relation_generator_set u A e, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  have hE := BranchCoordinateData.UniformBasisBound.presentation_growth_bound hG hu hs A
  simp only [PrimitiveElementDerivationData.relation_generator_set, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, or_assoc] at hz
  rcases hz with rfl | h | h | h | h | h | h | h | h | ⟨k, h⟩
  · exact hG.up hu.U (by omega)
  · exact hG.up (WeightedRingFiltration.specialization_size_le_1 hG hE h) (by omega)
  · exact hG.up (WeightedRingFiltration.specialization_size_le_1 hG hP.num h) (by omega)
  · exact hG.up (WeightedRingFiltration.specialization_size_le_1 hG hP.den h) (by omega)
  · exact hG.up (WeightedRingFiltration.specialization_size_le_1 hG hP.size_le_4 h) (by omega)
  · exact hG.up (WeightedRingFiltration.specialization_size_le_1 hG hP.size_le_1 h) (by omega)
  · exact hG.up (WeightedRingFiltration.coeff_size_le_iterate hG hP.poly h) (by omega)
  · exact hG.up (WeightedRingFiltration.coeff_size_le_iterate hG hP.inverse h) (by omega)
  · have hN := ν.map_pow_and_aeval_of_map_mul_right.pow_le_span_bounded_monomials hG (i := i + 2) (PrimitiveElementDerivationData.UniformBasisBound.auxiliary_poly_size_le hG hP) (hG.up he (by omega))
    exact hG.up (WeightedRingFiltration.coeff_size_le_iterate hG hN h) (by omega)
  · have hM := ν.map_pow_and_aeval_of_map_mul_right.size_mod_by_monic_le hG (BranchCoordinateData.UniformBasisBound.auxiliary_transform_iterate_bound hG hu hs A (s.basis k)) hE
    exact hG.up (WeightedRingFiltration.specialization_size_le_1 hG hM h) (by omega)

theorem WeightedThetaTable.UniformBasisBound.relation_generator_size_bound {t : WeightedThetaTable s φ R} (ht : t.UniformBasisBound ν (G^[i] b)) (c : PivotLineSystem s φ) (f : φ) :
    ∀ z ∈ t.relation_generator_set c f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [WeightedThetaTable.relation_generator_set, Set.mem_union, Set.mem_range] at hz
  rcases hz with (hz | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact WeightedCoefficientTable.UniformBasisBound.relation_generator_size_bound hG ht.classes ht.base c.toWeightedLineSystem f z hz
  · exact hG.up (ht.quotient f a) (by omega)
  · exact hG.up (ht.matrix f a) (by omega)

theorem WeightedThetaTable.UniformBasisBound.tensor_subspace_measure_bound {t : WeightedThetaTable s φ R} (ht : t.UniformBasisBound ν (G^[i] b)) (c : PivotLineSystem s φ) (f : φ) :
    ν.size (t.encard_ge_of_short_vector c f) ≤ G^[i + 3] b :=
  ν.mat_101 hG (i := i + 2) (hG.up ht.base.size_le_2 (by omega)) (size_pow_le_of_exponent_le_one hG ht.base.computable_inv (c.epsilon_le_one_div_hundred f))

theorem WeightedBranchData.UniformBasisBound.ultrascale_error_bounds {t : WeightedBranchData s ψ φ R} (ht : t.UniformBasisBound ν (G^[i] b)) (c : PivotPairData s ψ φ) (f : φ) :
    ν.size (t.small c f) ≤ G^[i] b :=
  ν.size_ite_le hG ht.base.U ht.base.size_le_2

theorem WeightedBranchData.UniformBasisBound.relation_generator_size_bound {t : WeightedBranchData s ψ φ R} (ht : t.UniformBasisBound ν (G^[i] b)) (hs : s.UniformBasisBound (G^[i] b))
    {c : PivotPairData s ψ φ} (hc : c.UniformBasisBound (G^[i] b)) (f : ψ ⊕ φ) : ∀ z ∈ t.relation_generator_set c f, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  rcases f with f | f
  · exact PrimitiveElementDerivationData.UniformBasisBound.relation_generator_size_bound hG (ht.pair f) ht.base hs (c.first f) hc.power z hz
  · simp only [WeightedBranchData.relation_generator_set, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range, or_assoc] at hz
    rcases hz with rfl | h | ⟨q, -, rfl⟩ | ⟨⟨k, l⟩, rfl⟩ | ⟨⟨k, l⟩, rfl⟩
    · exact hG.up (WeightedBranchData.UniformBasisBound.ultrascale_error_bounds hG ht c f) (by omega)
    · exact hG.up (WeightedCoefficientTable.UniformBasisBound.relation_generator_size_bound hG ht.classes ht.base c.toWeightedLineSystem f z h) (by omega)
    · exact hG.up (BranchCoordinateData.UniformBasisBound.wei_123 hG ht.base q) (by omega)
    · exact hG.up (ht.part f k l) (by omega)
    · exact hG.up (ht.size_le_3 f k l) (by omega)

theorem WeightedBranchData.UniformBasisBound.tensor_subspace_measure_bound {t : WeightedBranchData s ψ φ R} (ht : t.UniformBasisBound ν (G^[i] b)) (c : PivotPairData s ψ φ)
    (f : ψ ⊕ φ) : ν.size (t.encard_ge_of_short_vector c f) ≤ G^[i + 3] b := by
  rcases f with f | f
  · exact hG.up ht.base.size_le_2 (by omega)
  · have h₁ : ν.size (t.polynomial_component c f) ≤ G^[i + 2] b := hG.up (ν.size_ite_le hG ht.base.size_le_2 ht.base.U) (by omega)
    exact ν.mat_101 hG (i := i + 2) h₁ (size_pow_le_of_exponent_le_one hG ht.base.computable_inv (c.epsilon_le_one_div_hundred f))

end w_arith.scalar_extension_condition_1
