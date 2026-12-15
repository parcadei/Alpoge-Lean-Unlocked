module
public import P.HomogeneousKernelPresentationCondition_M15964

public section

noncomputable section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial

private structure IntegerWeightPair (ι B : Type u) [CommRing B] where
  exists_complementary_rank_minor : ℕ
  exists_independent_test_columns : ℕ
  integer_coordinates : Fin exists_complementary_rank_minor → ℤ
  integer_coordinates_1 : Fin exists_independent_test_columns → ℤ
  mat : Matrix (Fin exists_complementary_rank_minor) (Fin exists_independent_test_columns) (MvPolynomial ι B)
  isHomogeneous : ∀ k l, mat k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = integer_coordinates_1 l - integer_coordinates k ∧ (mat k l).IsHomogeneous n

namespace IntegerWeightPair

variable {ι B : Type u} [Fintype ι] [CommRing B] [IsNoetherianRing B]

private def test_column_count (hS : homogeneous_kernel_presentation_condition.{u}) (M : IntegerWeightPair ι B) : ℕ :=
  (hS ι B M.exists_complementary_rank_minor M.exists_independent_test_columns M.mat M.integer_coordinates M.integer_coordinates_1 M.isHomogeneous).choose

private theorem exists_homogeneous_syzygy_matrix (hS : homogeneous_kernel_presentation_condition.{u}) (M : IntegerWeightPair ι B) :
    ∃ (scaled_matrix_product_expansion : Fin (M.test_column_count hS) → ℤ) (D' : Matrix (Fin M.exists_independent_test_columns) (Fin (M.test_column_count hS)) _),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = scaled_matrix_product_expansion l - M.integer_coordinates_1 k ∧ (D' k l).IsHomogeneous n) ∧
      M.mat * D' = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, D'.mulVec u = v :=
  (hS ι B M.exists_complementary_rank_minor M.exists_independent_test_columns M.mat M.integer_coordinates M.integer_coordinates_1 M.isHomogeneous).choose_spec

private def integer_weight_sequence (hS : homogeneous_kernel_presentation_condition.{u}) (M : IntegerWeightPair ι B) :
    Fin (M.test_column_count hS) → ℤ :=
  (M.exists_homogeneous_syzygy_matrix hS).choose

private def polynomial_test_matrix (hS : homogeneous_kernel_presentation_condition.{u}) (M : IntegerWeightPair ι B) :
    Matrix (Fin M.exists_independent_test_columns) (Fin (M.test_column_count hS)) (MvPolynomial ι B) :=
  (M.exists_homogeneous_syzygy_matrix hS).choose_spec.choose

private theorem homogeneous_kernel_matrix_spec (hS : homogeneous_kernel_presentation_condition.{u}) (M : IntegerWeightPair ι B) :
    (∀ k l, M.polynomial_test_matrix hS k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = M.integer_weight_sequence hS l - M.integer_coordinates_1 k ∧
      (M.polynomial_test_matrix hS k l).IsHomogeneous n) ∧
    M.mat * M.polynomial_test_matrix hS = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, (M.polynomial_test_matrix hS).mulVec u = v :=
  (M.exists_homogeneous_syzygy_matrix hS).choose_spec.choose_spec

private def exists_syzygy_factor (hS : homogeneous_kernel_presentation_condition.{u}) (M : IntegerWeightPair ι B) :
    IntegerWeightPair ι B where
  exists_complementary_rank_minor := M.exists_independent_test_columns
  exists_independent_test_columns := M.test_column_count hS
  integer_coordinates := M.integer_coordinates_1
  integer_coordinates_1 := M.integer_weight_sequence hS
  mat := M.polynomial_test_matrix hS
  isHomogeneous := (M.homogeneous_kernel_matrix_spec hS).1

private def iterate_syzygy_pair (hS : homogeneous_kernel_presentation_condition.{u}) (M : IntegerWeightPair ι B) :
    ℕ → IntegerWeightPair ι B
  | 0 => M
  | j + 1 => (M.iterate_syzygy_pair hS j).exists_syzygy_factor hS

private def affine_point_base_change (hS : homogeneous_kernel_presentation_condition.{u}) (M : IntegerWeightPair ι B) :
    GradedFreeComplex ι B where
  rank j := (M.iterate_syzygy_pair hS j).exists_complementary_rank_minor
  twist j := (M.iterate_syzygy_pair hS j).integer_coordinates
  diff j := (M.iterate_syzygy_pair hS j).mat
  homogeneous j := (M.iterate_syzygy_pair hS j).isHomogeneous
  diff_mul_diff j := ((M.iterate_syzygy_pair hS j).homogeneous_kernel_matrix_spec hS).2.1

end IntegerWeightPair

theorem projective_polynomial_bound_4 : projective_coordinate_property.{u} := by
  intro hS ι B _ _ _ a b D ta tb hD
  let M : IntegerWeightPair ι B := ⟨a, b, ta, tb, D, hD⟩
  refine ⟨M.affine_point_base_change hS, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro j _ _ _ v _ wed_100
  exact ((M.iterate_syzygy_pair hS j).homogeneous_kernel_matrix_spec hS).2.2 v wed_100

end w_arith.AbelianHeights_1.curve_open_pair_data
