import P.GeneratedSublatticeRedistribute_M71744

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

namespace NumberFieldMatrices_1

section Helpers
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (GaloisEquivariantPlaneData F) ℤ (𝓞 F × 𝓞 F)) {W : Type} [AddCommGroup W] [Module ℚ W] {ι ι' : Type}
      [Fintype ι]
  [Fintype ι']

private theorem integral_plane_matrix_apply_inl (f : ι → ι') (y : ι' × GaloisEquivariantPlaneData F → W)
    (a : ι × Fin (finrank ℚ F)) :
    arithmeticAction_1 W (cast_int_matrix ℚ (integral_plane_matrix ω e ι')) y (Sum.inl (f a.1, a.2)) =
      arithmeticAction_1 W (cast_int_matrix ℚ (integral_plane_matrix ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inl a) := by
  classical
  simp only [binary_map_apply_eq_sum, cast_int_matrix, Matrix.map_apply, integral_plane_matrix, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem integral_plane_matrix_apply_inr (f : ι → ι') (y : ι' × GaloisEquivariantPlaneData F → W)
    (a : ι × Fin (finrank ℚ F)) :
    arithmeticAction_1 W (cast_int_matrix ℚ (integral_plane_matrix ω e ι')) y (Sum.inr (f a.1, a.2)) =
      arithmeticAction_1 W (cast_int_matrix ℚ (integral_plane_matrix ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inr a) := by
  classical
  simp only [binary_map_apply_eq_sum, cast_int_matrix, Matrix.map_apply, integral_plane_matrix, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem integral_plane_matrix_bound {M : int_102.{0} ℚ}
    (Z : M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    int_102.Sub.map (cast_int_matrix ℚ (integral_coordinate_matrix ω e ι)) Z =
        int_102.Sub.exi_108 (cast_int_matrix ℚ (integral_plane_matrix ω e ι)) Z := by
  classical
  exact int_102.Sub.map_eq_comap_of_inverse_2 (by rw [← has_hilbert_growth.rat_cast_matrix_mul, coordinate_mul_plane, has_hilbert_growth.map_int_cast_one_matrix])
    (by rw [← has_hilbert_growth.rat_cast_matrix_mul, plane_mul_coordinate, has_hilbert_growth.map_int_cast_one_matrix]) Z

end Helpers

private theorem arithmetic_action_mem_submodule {M : int_102.{0} ℚ} {n m : Type} [Fintype n] (U : M.Sub Unit)
    (t : Matrix m n ℚ)
    (z : n → M.W) (hz : ∀ j, (fun _ : Unit => z j) ∈ U.1) (k : m) :
        (fun _ : Unit => arithmeticAction_1 M.W t z k) ∈ U.1 := by
  have h : (fun _ : Unit => arithmeticAction_1 M.W t z k) = ∑ j, t k j • fun _ : Unit => z j := by
    funext u
    simp [binary_map_apply_eq_sum, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)

variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : PrimeLocalModels A F} (valuation_extension_data_2 : IntegralBasisRealization (ω := ω) B) (e : Basis (GaloisEquivariantPlaneData F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem redistribute_sum_submodule (S : B.M.Sub ι) (S' : B.M.Sub κ) :
    redistribute_residue_weights valuation_extension_data_2 e (S.sum_index_submodule S' : B.M.Sub (ι ⊕ κ)) =
      DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib ι κ (GaloisEquivariantPlaneData F)).symm
          (DenseRationalPlaceSystem.is_big_o_finset_sum (redistribute_residue_weights valuation_extension_data_2 e S) (redistribute_residue_weights valuation_extension_data_2 e S')) := by
  unfold redistribute_residue_weights
  rw [NumberFieldIntegrality_1.extension_sum_index_submodule valuation_extension_data_2.st]
  dsimp only [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, DenseRationalPlaceSystem.is_big_o_finset_sum]
  rw [integral_plane_matrix_bound, integral_plane_matrix_bound, integral_plane_matrix_bound]
  refine int_102.Sub.ext_apply_of_mem fun y => ?_
  rw [has_hilbert_growth.mem_reindex_iff, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_matrix_preimage_iff,
      int_102.Sub.mem_sum_index_submodule_iff,
    int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_sum_index_submodule_iff, has_hilbert_growth.mem_reindex_iff, has_hilbert_growth.mem_reindex_iff, int_102.Sub.mem_sum_index_submodule_iff,
        int_102.Sub.mem_sum_index_submodule_iff]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    integral_plane_matrix_apply_inl ω e (Sum.inl : ι → ι ⊕ κ),
        integral_plane_matrix_apply_inl ω e (Sum.inr : κ → ι ⊕ κ),
    integral_plane_matrix_apply_inr ω e (Sum.inl : ι → ι ⊕ κ),
        integral_plane_matrix_apply_inr ω e (Sum.inr : κ → ι ⊕ κ)]
  exact and_and_and_comm

theorem redistribute_galois_action (g : configuration_permutation_subgroup prime_measure_index) (S : B.M.Sub ι) :
    redistribute_residue_weights valuation_extension_data_2 e ((B.act.hom g).app ι S) = (A.act.hom g).app _ (redistribute_residue_weights valuation_extension_data_2 e S) := by
  unfold redistribute_residue_weights
  rw [valuation_extension_data_2.act, ← FiniteMatrixWeights.map_finset_sum_3]
  exact ((A.act.hom g).map_polynomial_action _ _).symm

theorem redistribute_ext_eq_weighted_product (U : A.M.Sub Unit) : redistribute_residue_weights valuation_extension_data_2 e (B.ext U) = int_102.Sub.wei_100 fun _ :
    GaloisEquivariantPlaneData F => U := by
  classical
  unfold redistribute_residue_weights
  rw [valuation_extension_data_2.ext_of_sum_coordinates]
  dsimp only [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, DenseRationalPlaceSystem.is_big_o_finset_sum]
  rw [integral_plane_matrix_bound]
  refine int_102.Sub.ext_apply_of_mem fun y => ?_
  rw [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_weighted_product_iff, int_102.Sub.mem_weighted_product_iff, int_102.Sub.mem_weighted_product_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    have hz : ∀ j, (fun _ : Unit => arithmeticAction_1 A.M.W (cast_int_matrix ℚ (integral_plane_matrix ω e Unit)) y j) ∈ U.1 := by
      rintro (⟨u, q⟩ | ⟨u, q⟩)
      · exact h₁ q
      · exact h₂ q
    have hy : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (integral_coordinate_matrix ω e Unit))
        (arithmeticAction_1 A.M.W (cast_int_matrix ℚ (integral_plane_matrix ω e Unit)) y) = y := by
      rw [matrix_action_comp_1, ← has_hilbert_growth.rat_cast_matrix_mul, coordinate_mul_plane, has_hilbert_growth.map_int_cast_one_matrix, one_matrix_action]
    rw [← hy]
    exact arithmetic_action_mem_submodule U _ _ hz ((), p)
  · intro h
    have hz : ∀ j, (fun _ : Unit => y j) ∈ U.1 := fun ⟨u, p⟩ => h p
    exact ⟨fun q => arithmetic_action_mem_submodule U _ y hz (Sum.inl ((), q)),
      fun q => arithmetic_action_mem_submodule U _ y hz (Sum.inr ((), q))⟩

end NumberFieldMatrices_1

end w_arith.AllDegreesForm_1
