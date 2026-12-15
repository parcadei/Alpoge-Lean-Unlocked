import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.FieldPolynomials

open w_arith.IntermediateFieldIndependence_2

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

def conjugate_derivation_4 (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) : Derivation Ω F F where
  toFun f := τ (D (τ.symm f))
  map_add' a b := by simp
  map_smul' c f := by
    have hs : τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := by
      apply τ.injective; simp [hτ]
    simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply, Derivation.leibniz,
      Derivation.map_algebraMap]
    simp [hτ]
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

omit [IsCurveFunctionField Ω F] in
theorem conjugate_derivation_apply (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) (f : F) :
    conjugate_derivation_4 D σ τ hτ f = τ (D (τ.symm f)) := rfl

theorem automorphism_preserves_cubic_differentials (L : Bou_101) (X : Frame Ω F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) :
    X.D (τ X.x) ≠ 0 ∧ ∀ q ∈ X.R 3 0, τ q * X.D (τ X.x) ^ 3 ∈ X.R 3 0 := by
  set d := X.D (τ X.x) with hd
  have hD' : conjugate_derivation_4 X.D σ τ hτ (τ X.x) = 1 := by simp [conjugate_derivation_apply, X.hD]
  have bounded_field_representation_one := L.field_algebra_condition_10 Ω F (conjugate_derivation_4 X.D σ τ hτ) X.D (τ X.x) hD'
  have hDf : ∀ f, X.D f = d * τ (X.D (τ.symm f)) := fun f => by
    conv_lhs => rw [bounded_field_representation_one]
    rfl
  have has_matrix_derivative_at_ratio : d ≠ 0 := by
    intro h0
    have := hDf X.x
    rw [X.hD, h0, zero_mul] at this
    exact one_ne_zero this
  refine ⟨has_matrix_derivative_at_ratio, fun q hq => ?_⟩
  have hsymm : ∀ c, τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    apply τ.injective; simp [hτ]
  let φ : SemilinearFieldEquiv Ω F F := ⟨τ.symm, σ.symm, hsymm⟩
  have hE : ∀ (P : Place_1 Ω F), ((3 : ℤ) • X.K + 0 : CartierDivisor Ω F) P = 3 * X.K P := fun P => by
    simp
  have hq' := (L.algebraic_extension_condition_1 Ω F _ q).mp hq
  refine (L.algebraic_extension_condition_1 Ω F _ _).mpr fun P' => ?_
  rw [hE]
  by_cases tan_101 : q = 0
  · rw [tan_101, map_zero, zero_mul]; exact Or.inl rfl
  set P := P'.eventually_siegel_family_estimate φ
  have h_loc_11950 : ∀ g : F, P'.valuation_pow_degree_le_of_total_degree_le (τ g) = P.valuation_pow_degree_le_of_total_degree_le g := fun g => by
    have := (L.intermediate_algebra_condition Ω F F φ P' (τ g)).1
    simpa [φ] using this.symm
  obtain ⟨z, hz⟩ := L.algebraic_extension_condition_3 Ω F P
  have hz' : P'.valuation_pow_degree_le_of_total_degree_le (τ z) = 1 := by rw [h_loc_11950, hz]
  obtain ⟨hDz, hKP⟩ := X.canonical_order_of_uniformizer L.field_algebra_condition L.continuous_polynomial_eq L.field_algebra_condition_10 L.field_extension_condition_11 P hz
  obtain ⟨-, h_arg_1051⟩ := X.canonical_order_of_uniformizer L.field_algebra_condition L.continuous_polynomial_eq L.field_algebra_condition_10 L.field_extension_condition_11 P' hz'
  have h_loc_11105 : X.D (τ z) = d * τ (X.D z) := by rw [hDf]; simp
  have h_ne_zero_50 : τ (X.D z) ≠ 0 := by simpa using hDz
  have h_ne_zero_910 : τ q ≠ 0 := by simpa using tan_101
  have h1 : P'.valuation_pow_degree_le_of_total_degree_le (X.D (τ z)) = P'.valuation_pow_degree_le_of_total_degree_le d + P.valuation_pow_degree_le_of_total_degree_le (X.D z) := by
    rw [h_loc_11105, L.intermediate_field_polynomial_condition_holds_6 Ω F P' _ _ has_matrix_derivative_at_ratio h_ne_zero_50, h_loc_11950]
  have h2 : P'.valuation_pow_degree_le_of_total_degree_le (τ q * d ^ 3) = P.valuation_pow_degree_le_of_total_degree_le q + 3 * P'.valuation_pow_degree_le_of_total_degree_le d := by
    rw [L.intermediate_field_polynomial_condition_holds_6 Ω F P' _ _ h_ne_zero_910 (pow_ne_zero 3 has_matrix_derivative_at_ratio), h_loc_11950, P'.valuation_exponent_pow L.intermediate_field_polynomial_condition_holds_6 has_matrix_derivative_at_ratio]
    push_cast; ring
  have h3 := ((hq' P).resolve_left tan_101)
  rw [hE, hKP] at h3
  right
  rw [h_arg_1051, h1, h2]
  linarith

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.FieldPolynomials
