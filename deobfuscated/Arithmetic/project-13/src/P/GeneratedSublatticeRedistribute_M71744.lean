import P.GaloisEquivariantPlaneData_M04525

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

namespace NumberFieldMatrices_1

private theorem matrix_image_sum_submodule {R : Type} [CommRing R] {M : int_102.{0} R} {ι κ ι' κ' : Type} [Fintype ι]
    [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ)
        (X' : M.Sub κ') :
    (X.exi_108 a).sum_index_submodule (X'.exi_108 a') = int_102.Sub.exi_108 (Matrix.fromBlocks a 0 0 a') (X.sum_index_submodule X') :=
  int_102.Sub.ext fun x => by
    simp only [int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_matrix_preimage_iff, matrix_action_from_blocks, zero_matrix_action, add_zero, zero_add]
    rfl

variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : PrimeLocalModels A F} (valuation_extension_data_2 : IntegralBasisRealization (ω := ω) B) (e : Basis (GaloisEquivariantPlaneData F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

def redistribute_residue_weights (S : B.M.Sub ι) : A.M.Sub (ι × GaloisEquivariantPlaneData F) :=
  DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (integral_coordinate_matrix ω e ι) (DenseRationalPlaceSystem.is_big_o_finset_sum (valuation_extension_data_2.st.e ι S) (valuation_extension_data_2.st.e ι S))

omit [Fintype κ] in
private theorem coordinate_matrix_map_bot :
    int_102.Sub.exi_108 (cast_int_matrix ℚ (integral_coordinate_matrix ω e ι)) (⊥ : A.M.Sub (ι × GaloisEquivariantPlaneData F)) = ⊥ := by
  classical
  exact int_102.Sub.map_bot_of_left_inverse (by rw [← has_hilbert_growth.rat_cast_matrix_mul, plane_mul_coordinate, has_hilbert_growth.map_int_cast_one_matrix])

omit [Fintype κ] in
private theorem plane_matrix_map_bound (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    int_102.Sub.map (cast_int_matrix ℚ (integral_coordinate_matrix ω e ι)) Z =
        int_102.Sub.exi_108 (cast_int_matrix ℚ (integral_plane_matrix ω e ι)) Z := by
  classical
  exact int_102.Sub.map_eq_comap_of_inverse_2 (by rw [← has_hilbert_growth.rat_cast_matrix_mul, coordinate_mul_plane, has_hilbert_growth.map_int_cast_one_matrix])
    (by rw [← has_hilbert_growth.rat_cast_matrix_mul, plane_mul_coordinate, has_hilbert_growth.map_int_cast_one_matrix]) Z

private theorem block_diagonal_preserves_space {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    DenseRationalPlaceSystem.is_big_o_finset_sum (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t X) (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t X) =
        DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (Matrix.fromBlocks t 0 0 t) (DenseRationalPlaceSystem.is_big_o_finset_sum X X) := by
  dsimp only [DenseRationalPlaceSystem.is_big_o_finset_sum, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix]
  rw [has_hilbert_growth.cast_block_diagonal, int_102.Sub.map_sum_index_block_diagonal]

theorem block_matrix_residue_weights (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    redistribute_residue_weights valuation_extension_data_2 e (S.map (integer_matrix_to_field t) : B.M.Sub κ) =
        DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (integral_block_matrix e t) (redistribute_residue_weights valuation_extension_data_2 e S) := by
  unfold redistribute_residue_weights
  rw [valuation_extension_data_2.st.map, NumberFieldIntegrality_1.lift_integer_matrix_eq_cast ω valuation_extension_data_2.b_eq, ← has_hilbert_growth.arithmetic_action_mul_image,
      ← coordinate_matrix_action,
    has_hilbert_growth.arithmetic_action_mul_image]
  exact congrArg _ (block_diagonal_preserves_space _ _)

theorem residue_weight_transfer (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    redistribute_residue_weights valuation_extension_data_2 e (S.map (cast_int_matrix F t) : B.M.Sub κ) =
        DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (matrix_tensor_identity (GaloisEquivariantPlaneData F) t) (redistribute_residue_weights valuation_extension_data_2 e S) := by
  have h : (cast_int_matrix F t : Matrix κ ι F) = integer_matrix_to_field (cast_int_matrix (𝓞 F) t) := by ext; simp [integer_matrix_to_field, cast_int_matrix]
  rw [h, block_matrix_residue_weights, block_matrix_cast_eq_tensor_identity]

theorem redistribute_reindex (f : ι ≃ κ) (S : B.M.Sub ι) :
    redistribute_residue_weights valuation_extension_data_2 e (S.map (reindexing_matrix F f) : B.M.Sub κ) =
      DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (f.prodCongr (Equiv.refl (GaloisEquivariantPlaneData F))) (redistribute_residue_weights valuation_extension_data_2 e S) := by
  rw [← NumberFieldIntegrality_1.cast_reindexing_matrix, residue_weight_transfer, NumberFieldIntegrality_1.tensor_identity_reindexing_matrix, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix,
    NumberFieldIntegrality_1.cast_reindexing_matrix]

theorem redistribute_matrix_map (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    redistribute_residue_weights valuation_extension_data_2 e (S.exi_108 (cast_int_matrix F t) : B.M.Sub ι) =
      int_102.Sub.exi_108 (cast_int_matrix ℚ (matrix_tensor_identity (GaloisEquivariantPlaneData F) t)) (redistribute_residue_weights valuation_extension_data_2 e S) := by
  classical
  have hV := coordinate_matrix_action ω e (cast_int_matrix (𝓞 F) t)
  rw [lift_cast_int_matrix, block_matrix_cast_eq_tensor_identity] at hV
  have hN : Matrix.fromBlocks (matrix_tensor_identity (Fin (finrank ℚ F)) t) 0 0 (matrix_tensor_identity (Fin (finrank ℚ F)) t) *
      integral_plane_matrix ω e ι = integral_plane_matrix ω e κ * matrix_tensor_identity (GaloisEquivariantPlaneData F) t := by
    calc _ = integral_plane_matrix ω e κ * (integral_coordinate_matrix ω e κ * Matrix.fromBlocks
          (matrix_tensor_identity (Fin (finrank ℚ F)) t) 0 0
            (matrix_tensor_identity (Fin (finrank ℚ F)) t)) * integral_plane_matrix ω e ι := by
          rw [← Matrix.mul_assoc, plane_mul_coordinate, Matrix.one_mul]
      _ = integral_plane_matrix ω e κ * matrix_tensor_identity (GaloisEquivariantPlaneData F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, coordinate_mul_plane,
              Matrix.mul_one]
  unfold redistribute_residue_weights
  dsimp only [DenseRationalPlaceSystem.is_big_o_finset_sum, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix]
  rw [valuation_extension_data_2.st.comap, NumberFieldIntegrality_1.cast_tensor_identity, matrix_image_sum_submodule, ← has_hilbert_growth.cast_block_diagonal,
      plane_matrix_map_bound,
    plane_matrix_map_bound, int_102.Sub.matrix_pullback_comp, int_102.Sub.matrix_pullback_comp, ← has_hilbert_growth.rat_cast_matrix_mul, ← has_hilbert_growth.rat_cast_matrix_mul, hN]

theorem residue_weights_matrix_image (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    redistribute_residue_weights valuation_extension_data_2 e (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field t) (⊥ : B.M.Sub κ)) =
      DenseRationalPlaceSystem.local_bound_matrix_image (integral_block_matrix e t) (redistribute_residue_weights valuation_extension_data_2 e S) := by
  have hX : valuation_extension_data_2.st.e ι (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field t) (⊥ : B.M.Sub κ)) =
      DenseRationalPlaceSystem.local_bound_matrix_image (exists_lift_of_reduction ω t) (valuation_extension_data_2.st.e ι S) := by
    rw [map_inf, valuation_extension_data_2.st.comap, map_bot, NumberFieldIntegrality_1.lift_integer_matrix_eq_cast ω valuation_extension_data_2.b_eq]
    rfl
  have int_109 : DenseRationalPlaceSystem.is_big_o_finset_sum (DenseRationalPlaceSystem.local_bound_matrix_image (exists_lift_of_reduction ω t) (valuation_extension_data_2.st.e ι S))
      (DenseRationalPlaceSystem.local_bound_matrix_image (exists_lift_of_reduction ω t) (valuation_extension_data_2.st.e ι S)) =
      DenseRationalPlaceSystem.local_bound_matrix_image (integral_coordinate_matrix ω e κ * Matrix.fromBlocks (exists_lift_of_reduction ω t) 0 0 (exists_lift_of_reduction ω t))
        (DenseRationalPlaceSystem.is_big_o_finset_sum (valuation_extension_data_2.st.e ι S) (valuation_extension_data_2.st.e ι S)) := by
    dsimp only [DenseRationalPlaceSystem.is_big_o_finset_sum, DenseRationalPlaceSystem.local_bound_matrix_image]
    rw [has_hilbert_growth.rat_cast_matrix_mul, ← int_102.Sub.matrix_pullback_comp, coordinate_matrix_map_bot,
      has_hilbert_growth.cast_block_diagonal, has_hilbert_growth.sum_index_inf_block_kernel]
  unfold redistribute_residue_weights
  rw [hX, int_109, coordinate_matrix_action, has_hilbert_growth.local_matrix_image_mul]

theorem ratio_multiplier_extension (S : B.M.Sub ι) : Fin_101.eta_100 (redistribute_residue_weights valuation_extension_data_2 e S) =
    2 * (finrank ℚ F : ℝ) * Fin_101.eta_100 S := by
  have h := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ (integral_coordinate_matrix ω e ι)) (DenseRationalPlaceSystem.is_big_o_finset_sum (valuation_extension_data_2.st.e ι S) (valuation_extension_data_2.st.e ι S))
  rw [coordinate_matrix_map_bot, inf_bot_eq, Fin_101.bottom_weight_eq_zero, add_zero, Fin_101.measure_sum_index_submodule, valuation_extension_data_2.st.eta_100,
    Fintype.card_fin] at h
  rw [redistribute_residue_weights, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, ← h]
  ring

theorem generated_sublattice_redistribute {S : B.M.Sub ι} (hS : B.GeneratedSublattice S) : A.GeneratedSublattice (redistribute_residue_weights valuation_extension_data_2 e S) :=
  DenseRationalPlaceSystem.generated_sublattice_map_2 _ (DenseRationalPlaceSystem.generated_sublattice_combine (valuation_extension_data_2.word ι S hS) (valuation_extension_data_2.word ι S hS))

end NumberFieldMatrices_1

end w_arith.AllDegreesForm_1
