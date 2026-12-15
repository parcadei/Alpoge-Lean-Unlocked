import P.ArithmeticGeometryCondition_M56513
import P.GeneratingPointFieldExtensionCondition_M99338
import P.NumberFieldValuationHypothesis_M82260
import P.LocalFactorCongruence_M15162
import P.CyclotomicCoordinateCriterion_M56503
import P.IntegralRelationOfRelativelyClosed_M48423

namespace AbelianSetting_1.SemiAbelianExtension.geometric_bounds_of_effective_coset_bounds

open CategoryTheory AlgebraicGeometry MonObj Corollaries_1.LogCotangent_1 MvPolynomial

private theorem exists_homogeneous_separator_2 (S : SmoothHomogeneousPresentation) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.FieldValuedPoint K} {p : S.G.FieldValuedPoint S.E} (hp : p ∉ S.binary_witt_polynomials P) :
    ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p' ∈ S.binary_witt_polynomials P, aeval p'.1.rep q = 0) ∧ aeval p.1.rep q ≠ 0 := by
  have h : ¬ S.point_specialization_condition (S.binary_witt_polynomials P) p := fun h => hp ((S.point_condition_iff_specialises P p).1 h)
  unfold SmoothHomogeneousPresentation.point_specialization_condition at h
  push Not at h
  exact h

theorem smooth_presentation_subgroup_condition (S : SmoothHomogeneousPresentation) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.FieldValuedPoint K₀} (int_109 : S.binary_witt_polynomials Z = Set.univ) {H₀ : AddSubgroup (S.G.FieldValuedPoint S.E)}
    (h_loc_107 : S.point_subgroup_condition H₀ ⊤) : H₀ = ⊤ := by
  classical
  obtain ⟨-, hfi, -, K₁, _, _, _, _, Z₀, -, h_le_8020⟩ := h_loc_107
  have hrel : H₀.relIndex ⊤ ≠ 0 := hfi.index_ne_zero
  rw [AddSubgroup.relIndex_top_right] at hrel
  have : H₀.FiniteIndex := ⟨hrel⟩
  let : Fintype (S.G.FieldValuedPoint S.E ⧸ H₀) := Fintype.ofFinite _
  have h_loc_10705 : ∀ c p : S.G.FieldValuedPoint S.E, p ∈ S.binary_witt_polynomials (Z₀ + S.const K₁ c) ↔ -c + p ∈ H₀ := by
    intro c p
    rw [SmoothHomogeneousPresentation.IntermediateNumberFields_2.witt_polynomials_add_const, h_le_8020]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-c + p, h, by simp⟩
  have bounded_field_representation_one : ∃ c : S.G.FieldValuedPoint S.E, ∀ y, -c + y ∈ H₀ := by
    by_contra hno
    push Not at hno
    choose y hyc using hno
    choose q e hq hqc h_loc_14388 using fun c => exists_homogeneous_separator_2 S ((h_loc_10705 c (y c)).not.2 (hyc c))
    let T := (Finset.univ : Finset (S.G.FieldValuedPoint S.E ⧸ H₀)).image Quotient.out
    have hZT : aeval Z.1.rep (∏ c ∈ T, q c) = 0 := by
      refine (S.point_condition_iff_specialises Z Z).2 (fun _ _ _ h0 => h0) _ _
        (IsHomogeneous.prod T q e fun c _ => hq c) fun p _ => ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (p : S.G.FieldValuedPoint S.E ⧸ H₀)))
        (hqc _ p ((h_loc_10705 _ p).2 ?_))
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    rw [map_prod, Finset.prod_eq_zero_iff] at hZT
    obtain ⟨c, -, hc⟩ := hZT
    have hmem : y c ∈ S.binary_witt_polynomials Z := int_109 ▸ Set.mem_univ _
    exact h_loc_14388 c (hmem (q c) (e c) (hq c) hc)
  obtain ⟨c, hc⟩ := bounded_field_representation_one
  have hc0 : -c ∈ H₀ := by simpa using hc 0
  exact eq_top_iff.2 fun y _ => by simpa using H₀.add_mem (H₀.neg_mem hc0) (hc y)

theorem exists_division_point (number_field_condition_holds_1 : abelian_variety_affine_ratio_cover) (uniform_basis_bound : abelian_coordinate_compatibility) (presentation : JacobianSystem)
    (geometric_polynomial_criterion : analytic_derivative_bound) (number_field_valuation_condition_2 : number_field_valuation_hypothesis_2) (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K)
    (m : ℕ) (hm : m ≠ 0) (P : A.FieldValuedPoint (algebraMap K Algebraic_1)) : ∃ Q, Q ^ m = P := by
  obtain ⟨_, ⟨c⟩⟩ := number_field_condition_holds_1 K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (arithmetic_geometry_condition_11.local_factor_congruence c)
  obtain ⟨n, ρ, ω, G', f, hρ, span, closed, hΛ, hf⟩ := arithmetic_geometry_condition_11.homogeneous_empty_support_case uniform_basis_bound presentation c
  have hirr := intermediate_number_field_bound_1.coordinate_criterion_of_compatibility geometric_polynomial_criterion hρ hΛ hf
  obtain ⟨CyclotomicBaseField, _, _, o, ξ, h_loc_23709, h_arg_1709, hadj, hξ⟩ := intermediate_number_field_bound_1.exists_generic_evaluation (E := Algebraic_1) hρ hirr
  have hgen := intermediate_number_field_bound_1.cyclotomic_coordinate_criterion (ω := ω) hρ hΛ h_loc_23709 h_arg_1709 hadj
    fun q e hq => intermediate_number_field_bound_1.homogeneous_point_criterion hρ hirr h_loc_23709 hξ hq
  have : IsAlgClosure K Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : SmoothHomogeneousPresentation :=
    { k := K, r := r, «ι» := Fin n, ρ := ρ, homogeneous := hρ, ω := ω, G := G', spanning := span
      closed := closed, E := Algebraic_1 }
  obtain ⟨K₀, _, _, _, _, Z, -, int_109⟩ := S.exists_intermediate_field_model number_field_valuation_condition_2 (K := CyclotomicBaseField) hgen
  obtain ⟨H₀, h_loc_107⟩ := number_field_valuation_condition_2 S ⊤ fun p _ => AddSubgroup.mem_top p
  have htop := smooth_presentation_subgroup_condition S int_109 h_loc_107
  obtain ⟨-, -, height_ratio_le, -⟩ := h_loc_107
  obtain ⟨s, -, hs⟩ := height_ratio_le m hm (f (.ofMul P)) (htop ▸ AddSubgroup.mem_top _)
  refine ⟨(f.symm s).toMul, Additive.ofMul.injective ?_⟩
  rw [ofMul_pow, ofMul_toMul, ← map_nsmul]
  change f.symm (m • s) = _
  rw [hs, f.symm_apply_apply]

end AbelianSetting_1.SemiAbelianExtension.geometric_bounds_of_effective_coset_bounds
