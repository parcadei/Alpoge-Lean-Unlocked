module
public import P.EvalWeightedHomogeneousScale_M39248

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

theorem MarkedLineFamily.weighted_index_sum_bound {s : WeightedBasisData} (inf good : Bool) {L : Set s.polynomial_family_index_1}
    {c : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → s.polynomial_family_index_1} (hc : ∀ l, c l ∈ L)
    {γ : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → Fin (two_mul_sub_one_mul_pred s.σ.g 4) → ℕ} (hγ : ∀ l, ∑ a, γ l a < s.σ.eight_times_genus_sub_one * s.β.d)
    {i : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.unimodular_tuple_pair_height_weight) :
    ∃ t : MarkedLineFamily s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : dimension_indexed_polynomial_indices s.σ.g → K) l,
        ∏ j, u j ^ (t.exists_polynomial_gl_curve_of_nilpotent l j : ℕ) = ∏ a, u (s.weighted_basis_entry a) ^ γ l a := by
  let e : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → dimension_indexed_polynomial_indices s.σ.g → ℕ :=
    fun l j => ∑ a, if j = s.weighted_basis_entry a then γ l a else 0
  have he : ∀ l j, e l j < s.σ.eight_times_genus_sub_one * s.β.d := fun l j =>
    (Finset.sum_le_sum fun a _ => by split_ifs <;> omega).trans_lt (hγ l)
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            exists_polynomial_gl_curve_of_nilpotent := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            exists_smooth_cutoff_ball := fun l a j => ⟨e l j + if j = s.weighted_basis_entry a then 1 else 0, by
              have := he l j
              show _ < s.σ.eight_times_genus_sub_one * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            shifted_point_mem_ball := hc
            map_compatibility_1 := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (∑ a, if j = s.weighted_basis_entry a then γ l a else 0) = _
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [pow_ite]

theorem MarkedLineFamily.exists_ltwo_coordinate {s : WeightedBasisData} (inf good : Bool) {L : Set s.polynomial_family_index_1}
    {c : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → s.polynomial_family_index_1} (hc : ∀ l, c l ∈ L) {γ : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → ℕ}
    (hγ : ∀ l, γ l < s.σ.eight_times_genus_sub_one * s.β.d) {i : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.unimodular_tuple_pair_height_weight) :
    ∃ t : MarkedLineFamily s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : dimension_indexed_polynomial_indices s.σ.g → K) l, ∏ j, u j ^ (t.exists_polynomial_gl_curve_of_nilpotent l j : ℕ) = u (.inr false) ^ γ l := by
  let e : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → dimension_indexed_polynomial_indices s.σ.g → ℕ := fun l j => if j = .inr false then γ l else 0
  have he : ∀ l j, e l j < s.σ.eight_times_genus_sub_one * s.β.d := fun l j => by
    have := hγ l
    show (if j = .inr false then γ l else 0) < _
    split_ifs <;> omega
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            exists_polynomial_gl_curve_of_nilpotent := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            exists_smooth_cutoff_ball := fun l a j => ⟨e l j + if j = s.weighted_basis_entry a then 1 else 0, by
              have := he l j
              show _ < s.σ.eight_times_genus_sub_one * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            shifted_point_mem_ball := hc
            map_compatibility_1 := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (if j = .inr false then γ l else 0) = _
  simp [pow_ite]

theorem WeightedBasisData.pair_weight_lower_bound (s : WeightedBasisData) :
    s.σ.eight_times_genus_sub_one * s.β.d * (4 * s.j_invariant_height_bound) ≤ s.unimodular_tuple_pair_height_weight ∧
      4 * s.j_invariant_height_bound + s.σ.eight_times_genus_sub_one * s.β.d ≤ s.unimodular_tuple_pair_height_weight ∧
      s.σ.eight_times_genus_sub_one * s.β.d * ((8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound) ≤ s.unimodular_tuple_pair_height_weight := by
  have hk : 1 ≤ Fintype.card (dimension_indexed_polynomial_indices s.σ.g) := by
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have hP : 8 ≤ s.σ.eight_times_genus_sub_one := by
    have := s.σ.two_le
    unfold ValuativeRankOneBounds.eight_times_genus_sub_one
    omega
  have hy : 1 ≤ s.j_invariant_height_bound := by
    have : 1 ≤ s.σ.eight_times_genus_sub_one ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold WeightedBasisData.j_invariant_height_bound
    omega
  have hW : 4 * s.j_invariant_height_bound ≤ (8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound := Nat.mul_le_mul_right _ (by omega)
  show s.σ.eight_times_genus_sub_one * s.β.d * (4 * s.j_invariant_height_bound) ≤ Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * (s.σ.eight_times_genus_sub_one * s.β.d + 1) *
      ((8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound) ∧
    4 * s.j_invariant_height_bound + s.σ.eight_times_genus_sub_one * s.β.d ≤ Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * (s.σ.eight_times_genus_sub_one * s.β.d + 1) *
      ((8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound) ∧
    s.σ.eight_times_genus_sub_one * s.β.d * ((8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound) ≤
      Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * (s.σ.eight_times_genus_sub_one * s.β.d + 1) * ((8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound)
  generalize (8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound = W at hW ⊢
  generalize s.σ.eight_times_genus_sub_one * s.β.d = x
  generalize s.j_invariant_height_bound = y at hy hW ⊢
  generalize Fintype.card (dimension_indexed_polynomial_indices s.σ.g) = k at hk ⊢
  have h1 : (x + 1) * W ≤ k * (x + 1) * W := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ hk
  have h2 : x * W ≤ (x + 1) * W := Nat.mul_le_mul_right W (Nat.le_succ x)
  have h3 : x * (4 * y) ≤ x * W := Nat.mul_le_mul_left x hW
  have h4 : (x + 1) * (4 * y) ≤ (x + 1) * W := Nat.mul_le_mul_left (x + 1) hW
  have h5 : x ≤ x * (4 * y) := Nat.le_mul_of_pos_right x (by omega)
  refine ⟨by omega, ?_, by omega⟩
  have : (x + 1) * (4 * y) = x * (4 * y) + 4 * y := by ring
  omega

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e) {f : chart_finite_index s.σ.g → X.K}

theorem marked_line_trivialization_estimate (hf : ∀ i, f i ∈ X.exists_etale_factorization_1 i.1.1) (t : MarkedLineFamily s) (sc : dimension_indexed_polynomial_indices s.σ.g → X.F)
    (l a : Fin (two_mul_sub_one_mul_pred s.σ.g 4)) :
    C.period_matrix f t sc l a = ((C.valuation_comparison_of_linear_forms (t.line l)).polynomial_of_adjoin_element
      ((C.valuation_comparison_of_linear_forms (t.line l)).triv 4 (f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.transformed_coordinate_bound f (t.line l) c) ^ (t.exists_polynomial_gl_curve_of_nilpotent l c : ℕ))).coeff (t.index l) * sc (s.weighted_basis_entry a) := by
  have height_bound_prod : ∏ c, (sc c • C.transformed_coordinate_bound f (t.line l) c) ^ (t.exists_smooth_cutoff_ball l a c : ℕ) =
      sc (s.weighted_basis_entry a) • ((C.valuation_comparison_of_linear_forms (t.line l)).triv 4 (f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.transformed_coordinate_bound f (t.line l) c) ^ (t.exists_polynomial_gl_curve_of_nilpotent l c : ℕ)) := by
    simp_rw [t.map_compatibility_1, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm, smul_mul_assoc]
    rfl
  have hreg : (C.valuation_comparison_of_linear_forms (t.line l)).plane_parametrization_condition ((C.valuation_comparison_of_linear_forms (t.line l)).triv 4 (f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) *
      ∏ c, (sc c • C.transformed_coordinate_bound f (t.line l) c) ^ (t.exists_polynomial_gl_curve_of_nilpotent l c : ℕ)) :=
    ((C.transformed_coordinate_estimate hf (t.line l) (s.weighted_basis_entry a)).mul
      (Frame.local_value_prod_pow (fun c => (C.transformed_coordinate_estimate hf (t.line l) c).smul (sc c)) _)).1
  show ((C.valuation_comparison_of_linear_forms (t.line l)).polynomial_of_adjoin_element (∏ c, (sc c • C.transformed_coordinate_bound f (t.line l) c) ^ (t.exists_smooth_cutoff_ball l a c : ℕ))).coeff
    (t.index l) = _
  rw [height_bound_prod, Frame.polynomial_of_adjoin_smul hreg, coeff_smul, smul_eq_mul, mul_comm]

theorem marked_line_matrix_relation (hf : ∀ i, f i ∈ X.exists_etale_factorization_1 i.1.1) (t : MarkedLineFamily s) {sc : dimension_indexed_polynomial_indices s.σ.g → X.F}
    (aev_102 : ∀ a, sc (s.weighted_basis_entry a) ≠ 0) {M : Matrix (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) X.F}
    (hM : M * (Matrix.of fun l a => ((C.valuation_comparison_of_linear_forms (t.line l)).polynomial_of_adjoin_element
      ((C.valuation_comparison_of_linear_forms (t.line l)).triv 4 (f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.transformed_coordinate_bound f (t.line l) c) ^ (t.exists_polynomial_gl_curve_of_nilpotent l c : ℕ))).coeff (t.index l)) = 1) :
    ∃ N, N * C.period_matrix f t sc = 1 ∧ ∀ a j, sc (s.weighted_basis_entry a) * N a j = M a j := by
  have hlo_166 : C.period_matrix f t sc = (Matrix.of fun l a => ((C.valuation_comparison_of_linear_forms (t.line l)).polynomial_of_adjoin_element
      ((C.valuation_comparison_of_linear_forms (t.line l)).triv 4 (f ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.transformed_coordinate_bound f (t.line l) c) ^ (t.exists_polynomial_gl_curve_of_nilpotent l c : ℕ))).coeff (t.index l) :
        Matrix (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) X.F) *
      Matrix.diagonal fun a => sc (s.weighted_basis_entry a) := by
    ext l a
    rw [Matrix.mul_diagonal, C.marked_line_trivialization_estimate hf]
    rfl
  refine ⟨Matrix.diagonal (fun a => (sc (s.weighted_basis_entry a))⁻¹) * M, ?_, fun a j => ?_⟩
  · rw [hlo_166, Matrix.mul_assoc, ← Matrix.mul_assoc M]
    erw [hM]
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (aev_102 a)
  · rw [Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (aev_102 a), one_mul]

end LocalPolynomialData

end w_arith.scalar_extension_condition_1
