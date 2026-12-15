module
public import P.UniformBasisBound_M84485
public import P.UniformBasisBound_M24525
public import P.UniformBasisBound_M14239
public import P.LeJumpOfLeIterate_M54223
public import P.ExponentialIntegrabilityBounds_M64703
public import P.RegularAwayFromPoleCriterion_M80922
public import P.ComparisonGeneratorsEq_M90485
public import P.FgAdjoinAndIsTranscendenceBasis_M20980

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ} {Ω : Type}

theorem LocalHeightFamily.UniformBasisBound.exists_bounded_power_expansion (hG : Num_100 G) (hs : s.UniformBasisBound b) (hd : d ≤ b) {V : LocalHeightFamily hT s d Ω}
    (hV : V.UniformBasisBound b) (o : Ω) (η : s.polynomial_family_index_1) {sc : dimension_indexed_polynomial_indices s.σ.g → (V.X o).F}
    (aev_102 : ∀ c, (field_weight_filtration (V.X o).F (V.J o)).size (sc c) ≤ b)
    {t : AdjoinedPolynomialFamily (dimension_indexed_polynomial_indices s.σ.g) s.scaled_genus_degree_succ (V.X o).F}
    (ht : t.ExponentialIntegrabilityBounds ((V.C o).valuation_comparison_of_linear_forms η) fun c => sc c • (V.C o).transformed_coordinate_bound (V.f o) η c) :
    t.UniformBasisBound (field_weight_filtration (V.X o).F (V.J o)) (jump_1^[6] G b) := by
  have hH : Num_100 (jump_1^[5] G) := hG.prime_power_window_iterate_jump_1 5
  have hC : (V.C o).ArithmeticChartSizeBound (V.J o) ((jump_1^[5] G)^[1] b) := by
    rw [Function.iterate_one]
    exact WeightedTranslationFamily.UniformBasisBound.chart_size_of_uniform_basis_bound hG hs hd hV.uniform_basis_bound o
  have h1 : b ≤ (jump_1^[5] G)^[1] b := hH.hei_100 1 le_rfl
  have h12 : (jump_1^[5] G)^[1] b ≤ (jump_1^[5] G)^[12] b := hH.iterate_le_size_add_mul (by norm_num) le_rfl
  have hL : ∀ c, (V.C o).valuation_level (V.J o) (s.standard_chart η) ((jump_1^[5] G)^[2] b)
      ((V.C o).transformed_coordinate_bound (V.f o) η c) := fun c =>
    (LocalPolynomialData.ArithmeticChartSizeBound.transformed_coordinate_bound hG (hs.mono h1) hC (s.standard_chart η) η (fun a => (hV.basis o a).mono h1) c).mono
      (hG.le_iterate_jump_succ (k := 4) (l := 5) (i := 1) (by norm_num) le_rfl)
  have hu : ∀ c, (V.C o).valuation_level (V.J o) (s.standard_chart η) ((jump_1^[5] G)^[12] b)
      (sc c • (V.C o).transformed_coordinate_bound (V.f o) η c) :=
    fun c => (algebraic_approximation_bound.smul hH (hL c) (hH.hei_100 2 (aev_102 c))).up hH (by norm_num)
  have hreg : ∀ c, ((V.C o).valuation_comparison_of_linear_forms η).plane_parametrization_condition (sc c • (V.C o).transformed_coordinate_bound (V.f o) η c) := fun c =>
    (((V.C o).transformed_coordinate_estimate (fun i => (hV.basis o i).mem) η c).smul (sc c)).1
  have h_loc_291 := hC.mono h12
  have h_loc_11355 : s.UniformBasisBound ((jump_1^[5] G)^[12] b) := hs.mono (h1.trans h12)
  have hκ : Nat.card (dimension_indexed_polynomial_indices s.σ.g) ≤ (jump_1^[5] G)^[12] b :=
    hH.up (card_polynomial_index_le hH (i := 0) hs.model.prime_matrix_condition_of_siegel_geometry) (by norm_num)
  have hT : s.scaled_genus_degree_succ ≤ (jump_1^[5] G)^[12] b := hH.up (WeightedBasisData.UniformBasisBound.degree_bound_le_iterate_1 hH (i := 0) hs) (by norm_num)
  refine ⟨fun c => ?_, fun γ => ?_⟩
  · rw [ht.eqn c]
    exact hG.le_jump_succ_of_le_iterate (k := 5) (n := 13) (by norm_num)
      (hG.le_iterate_jump_succ (k := 2) (l := 5) (i := 12) (by norm_num)
        (LocalPolynomialData.ArithmeticChartSizeBound.size_adjoin_relation_le hG h_loc_11355 h_loc_291 η (hu c) (hreg c)))
  · rw [ht.trace γ]
    exact hG.le_jump_succ_of_le_iterate (k := 5) (n := 13) (by norm_num)
      (hG.le_iterate_jump_succ (k := 2) (l := 5) (i := 12) (by norm_num)
        (LocalPolynomialData.ArithmeticChartSizeBound.weight_filtration_bound hG h_loc_291 η hκ hu hreg (γ := fun c => (γ c : ℕ))
          fun c => (γ c).isLt.le.trans hT))

end w_arith.scalar_extension_condition_1
