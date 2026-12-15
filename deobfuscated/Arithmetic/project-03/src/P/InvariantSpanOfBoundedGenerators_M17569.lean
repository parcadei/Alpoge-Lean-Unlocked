module
public import P.SmallPolynomialMatrixLift_M96245

public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open MvPolynomial Matrix w_arith.AbelianHeights_1.curve_open_pair_data

private structure IntegerWeightPair (c B : Type) [CommRing B] where
  exists_complementary_rank_minor : ℕ
  exists_independent_test_columns : ℕ
  integer_coordinates : Fin exists_complementary_rank_minor → ℤ
  integer_coordinates_1 : Fin exists_independent_test_columns → ℤ
  mat : Matrix (Fin exists_complementary_rank_minor) (Fin exists_independent_test_columns) (MvPolynomial c B)
  isHomogeneous : matrix_weighted_homogeneous_condition integer_coordinates integer_coordinates_1 mat

namespace IntegerWeightPair

variable {c B : Type} [CommRing B] {r : ℕ}
  {P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) → Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop}
  (hP : ∀ j a b ta tb D, P j a b ta tb D → matrix_weighted_homogeneous_condition ta tb D)
  (exists_square_parameter_configuration : ∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n scaled_matrix_product_expansion D', P (j + 1) b n tb scaled_matrix_product_expansion D' ∧
    ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v)

include hP exists_square_parameter_configuration in
private theorem invariant_span_of_bounded_generators (j : ℕ) (M : IntegerWeightPair c B) :
    ∃ (n : ℕ) (scaled_matrix_product_expansion : Fin n → ℤ) (D' : Matrix (Fin M.exists_independent_test_columns) (Fin n) (MvPolynomial c B)),
      matrix_weighted_homogeneous_condition M.integer_coordinates_1 scaled_matrix_product_expansion D' ∧ M.mat * D' = 0 ∧
        (j < r → P j M.exists_complementary_rank_minor M.exists_independent_test_columns M.integer_coordinates M.integer_coordinates_1 M.mat →
          P (j + 1) M.exists_independent_test_columns n M.integer_coordinates_1 scaled_matrix_product_expansion D' ∧ ∀ v, M.mat *ᵥ v = 0 → ∃ z, D' *ᵥ z = v) := by
  by_cases h : j < r ∧ P j M.exists_complementary_rank_minor M.exists_independent_test_columns M.integer_coordinates M.integer_coordinates_1 M.mat
  · obtain ⟨n, scaled_matrix_product_expansion, D', hD', exists_det_difference_representation⟩ := exists_square_parameter_configuration j h.1 _ _ _ _ _ h.2
    refine ⟨n, scaled_matrix_product_expansion, D', hP _ _ _ _ _ _ hD', ext_of_mulVec_single fun l => ?_,
      fun _ _ => ⟨hD', fun v => (exists_det_difference_representation v).1⟩⟩
    rw [← mulVec_mulVec, (exists_det_difference_representation _).2 ⟨_, rfl⟩, zero_mulVec]
  · exact ⟨0, Fin.elim0, 0, fun _ l => l.elim0, Matrix.ext fun _ l => l.elim0,
      fun hj h_loc_21592 => (h ⟨hj, h_loc_21592⟩).elim⟩

private def next (j : ℕ) (M : IntegerWeightPair c B) : IntegerWeightPair c B where
  exists_complementary_rank_minor := M.exists_independent_test_columns
  exists_independent_test_columns := (invariant_span_of_bounded_generators hP exists_square_parameter_configuration j M).choose
  integer_coordinates := M.integer_coordinates_1
  integer_coordinates_1 := (invariant_span_of_bounded_generators hP exists_square_parameter_configuration j M).choose_spec.choose
  mat := (invariant_span_of_bounded_generators hP exists_square_parameter_configuration j M).choose_spec.choose_spec.choose
  isHomogeneous := (invariant_span_of_bounded_generators hP exists_square_parameter_configuration j M).choose_spec.choose_spec.choose_spec.1

private theorem integer_weight_matrix_test (j : ℕ) (M : IntegerWeightPair c B) :
    M.mat * (show Matrix (Fin M.exists_independent_test_columns) (Fin (next hP exists_square_parameter_configuration j M).exists_independent_test_columns) (MvPolynomial c B) from
      (next hP exists_square_parameter_configuration j M).mat) = 0 ∧
      (j < r → P j M.exists_complementary_rank_minor M.exists_independent_test_columns M.integer_coordinates M.integer_coordinates_1 M.mat →
        P (j + 1) M.exists_independent_test_columns (next hP exists_square_parameter_configuration j M).exists_independent_test_columns M.integer_coordinates_1 (next hP exists_square_parameter_configuration j M).integer_coordinates_1
          (next hP exists_square_parameter_configuration j M).mat ∧
        ∀ v, M.mat *ᵥ v = 0 → ∃ z, (next hP exists_square_parameter_configuration j M).mat *ᵥ z = v) :=
  (invariant_span_of_bounded_generators hP exists_square_parameter_configuration j M).choose_spec.choose_spec.choose_spec.2

private def iterate_syzygy_pair (M : IntegerWeightPair c B) : ℕ → IntegerWeightPair c B
  | 0 => M
  | j + 1 => next hP exists_square_parameter_configuration j (iterate_syzygy_pair M j)

private theorem iterate_syzygy_pair_preserves_predicate (M : IntegerWeightPair c B)
    (hM : P 0 M.exists_complementary_rank_minor M.exists_independent_test_columns M.integer_coordinates M.integer_coordinates_1 M.mat) :
    ∀ j ≤ r, P j (iterate_syzygy_pair hP exists_square_parameter_configuration M j).exists_complementary_rank_minor (iterate_syzygy_pair hP exists_square_parameter_configuration M j).exists_independent_test_columns
      (iterate_syzygy_pair hP exists_square_parameter_configuration M j).integer_coordinates (iterate_syzygy_pair hP exists_square_parameter_configuration M j).integer_coordinates_1
      (iterate_syzygy_pair hP exists_square_parameter_configuration M j).mat
  | 0, _ => hM
  | j + 1, hj => ((integer_weight_matrix_test hP exists_square_parameter_configuration j _).2 hj (iterate_syzygy_pair_preserves_predicate M hM j (by omega))).1

private def affine_point_base_change (M : IntegerWeightPair c B) : GradedFreeComplex c B where
  rank j := (iterate_syzygy_pair hP exists_square_parameter_configuration M j).exists_complementary_rank_minor
  twist j := (iterate_syzygy_pair hP exists_square_parameter_configuration M j).integer_coordinates
  diff j := (iterate_syzygy_pair hP exists_square_parameter_configuration M j).mat
  homogeneous j := (iterate_syzygy_pair hP exists_square_parameter_configuration M j).isHomogeneous
  diff_mul_diff j := (integer_weight_matrix_test hP exists_square_parameter_configuration j _).1

end IntegerWeightPair

open IntegerWeightPair in
theorem polynomial_presentation_property_1 : exists_complex_with_kernel_lifts := by
  intro c B _ r P hP exists_square_parameter_configuration a b ta tb D hD
  let M : IntegerWeightPair c B := ⟨a, b, ta, tb, D, hP 0 a b ta tb D hD⟩
  refine ⟨affine_point_base_change hP exists_square_parameter_configuration M, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun j hj v wed_100 => ?_,
    iterate_syzygy_pair_preserves_predicate hP exists_square_parameter_configuration M hD⟩
  exact ((integer_weight_matrix_test hP exists_square_parameter_configuration j _).2 hj (iterate_syzygy_pair_preserves_predicate hP exists_square_parameter_configuration M hD j hj.le)).2 v wed_100

end w_arith.AbelianHeights_1.ExplicitInequalities_1
