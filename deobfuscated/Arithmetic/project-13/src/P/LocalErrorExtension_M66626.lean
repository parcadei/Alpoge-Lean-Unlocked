import P.GeneratedSublatticeRedistribute_M71744

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

namespace NumberFieldMatrices_1

variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : PrimeLocalModels A F} (valuation_extension_data_2 : IntegralBasisRealization (ω := ω) B) (e : Basis (GaloisEquivariantPlaneData F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem local_error_extension (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.local_matrix_error ℓ (integral_block_matrix e t) (redistribute_residue_weights valuation_extension_data_2 e S) =
        2 * A.local_matrix_error ℓ (exists_lift_of_reduction ω t) (valuation_extension_data_2.st.e ι S) := by
  classical
  have hV : integral_plane_matrix ω e ι * integral_coordinate_matrix ω e ι = 1 := plane_mul_coordinate ω e
  have hV' : integral_coordinate_matrix ω e ι * integral_plane_matrix ω e ι = 1 := coordinate_mul_plane ω e
  have h_loc_19596 : integral_plane_matrix ω e κ * integral_coordinate_matrix ω e κ = 1 := plane_mul_coordinate ω e
  have h_loc_1222 : cast_int_matrix ℚ (integral_plane_matrix ω e ι) * cast_int_matrix ℚ (integral_coordinate_matrix ω e ι) = 1 := by
    rw [← has_hilbert_growth.rat_cast_matrix_mul, hV, has_hilbert_growth.map_int_cast_one_matrix]
  have h_loc_19588 : cast_int_matrix ℚ (integral_coordinate_matrix ω e ι) * cast_int_matrix ℚ (integral_plane_matrix ω e ι) = 1 := by
    rw [← has_hilbert_growth.rat_cast_matrix_mul, hV', has_hilbert_growth.map_int_cast_one_matrix]
  have h_loc_24991 : cast_int_matrix ℚ (integral_plane_matrix ω e κ) * cast_int_matrix ℚ (integral_coordinate_matrix ω e κ) = 1 := by
    rw [← has_hilbert_growth.rat_cast_matrix_mul, h_loc_19596, has_hilbert_growth.map_int_cast_one_matrix]
  have hc := coordinate_matrix_action ω e t
  set Z := DenseRationalPlaceSystem.is_big_o_finset_sum (valuation_extension_data_2.st.e ι S) (valuation_extension_data_2.st.e ι S)
  have ha := DenseRationalPlaceSystem.auxiliary_space_error_bound ℓ (integral_block_matrix e t) (integral_coordinate_matrix ω e ι) Z
  have hb := DenseRationalPlaceSystem.auxiliary_space_error_bound ℓ (integral_coordinate_matrix ω e κ)
      (Matrix.fromBlocks (exists_lift_of_reduction ω t) 0 0 (exists_lift_of_reduction ω t)) Z
  rw [DenseRationalPlaceSystem.matrix_defect_eq_zero_of_left_inverse ℓ hV, add_zero] at ha
  rw [DenseRationalPlaceSystem.matrix_defect_eq_zero_of_left_inverse ℓ h_loc_19596, zero_add] at hb
  have residue_matrix_finset_property : DenseRationalPlaceSystem.local_bound_matrix_image (integral_coordinate_matrix ω e κ)
      (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (Matrix.fromBlocks (exists_lift_of_reduction ω t) 0 0 (exists_lift_of_reduction ω t)) Z) = ⊥ := by
    rw [DenseRationalPlaceSystem.local_bound_matrix_image, int_102.Sub.map_bot_of_left_inverse h_loc_24991, inf_bot_eq]
  rw [residue_matrix_finset_property, DenseRationalPlaceSystem.local_image_bot, (A.pl ℓ).T.ree_100 bot_le, add_zero, hc] at hb
  have hka : DenseRationalPlaceSystem.local_bound_matrix_image (integral_block_matrix e t) (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (integral_coordinate_matrix ω e ι) Z) =
      DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (integral_coordinate_matrix ω e ι) (DenseRationalPlaceSystem.local_bound_matrix_image (integral_block_matrix e t * integral_coordinate_matrix ω e ι) Z) := by
    rw [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, int_102.Sub.map_eq_comap_of_inverse_2 h_loc_19588 h_loc_1222, int_102.Sub.map_eq_comap_of_inverse_2 h_loc_19588 h_loc_1222, DenseRationalPlaceSystem.local_bound_matrix_image,
        DenseRationalPlaceSystem.local_bound_matrix_image,
      int_102.Sub.comap_inf_1, int_102.Sub.matrix_pullback_comp, has_hilbert_growth.rat_cast_matrix_mul, Matrix.mul_assoc, h_loc_19588, Matrix.mul_one]
  rw [hka, DenseRationalPlaceSystem.map_split_matrix_image ℓ hV, (A.pl ℓ).T.ree_100 le_rfl, add_zero] at ha
  show A.local_matrix_error ℓ (integral_block_matrix e t) (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (integral_coordinate_matrix ω e ι) Z) = _
  rw [← ha, hb, DenseRationalPlaceSystem.local_matrix_error_block_add, two_mul]

theorem local_matrix_error_tensor_redistribute (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.local_matrix_error ℓ (matrix_tensor_identity (GaloisEquivariantPlaneData F) t) (redistribute_residue_weights valuation_extension_data_2 e S) = 2 * finrank ℚ F * B.local_matrix_error ℓ t S := by
  have h := local_error_extension valuation_extension_data_2 e ℓ (cast_int_matrix (𝓞 F) t) S
  rw [block_matrix_cast_eq_tensor_identity, lift_cast_int_matrix, ← valuation_extension_data_2.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]

omit valuation_extension_data_2 e in
theorem integral_basis_span_bound (exists_uniform_valuation_bound_of_is_algebraic : IntegralBasisLocalModel (ω := ω) B) (ℓ : Nat.Primes)
    (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.local_matrix_mass ℓ t S =
        A.local_matrix_error ℓ (exists_lift_of_reduction ω t) (exists_uniform_valuation_bound_of_is_algebraic.st.e ι S) := by
  have hp := (exists_uniform_valuation_bound_of_is_algebraic.pow ℓ).rel (B.disjoint_average_norm_dist_bounds ℓ (S.map (integer_matrix_to_field t))) (B.op ℓ t (B.disjoint_average_norm_dist_bounds ℓ S))
  rw [Fintype.card_fin, exists_uniform_valuation_bound_of_is_algebraic.prime_family_eq, exists_uniform_valuation_bound_of_is_algebraic.e_op, exists_uniform_valuation_bound_of_is_algebraic.prime_family_eq, exists_uniform_valuation_bound_of_is_algebraic.st.map,
      NumberFieldIntegrality_1.lift_integer_matrix_eq_cast ω exists_uniform_valuation_bound_of_is_algebraic.b_eq] at hp
  exact hp

end NumberFieldMatrices_1

end w_arith.AllDegreesForm_1
