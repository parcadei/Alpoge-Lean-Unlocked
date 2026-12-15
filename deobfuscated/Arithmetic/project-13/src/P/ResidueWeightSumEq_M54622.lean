import P.IntegralPlaneMatrixBound_M72821
import P.LocalErrorExtension_M66626
import P.LogIntegralBlockSizeLe_M95301

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

namespace NumberFieldMatrices_1

section Cut
variable {A : DenseRationalPlaceSystem} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

private theorem map_inr_tensor_eq_flat (X : A.M.Sub ((ι ⊕ κ) × n)) :
    int_102.Sub.exi_108 (cast_int_matrix ℚ (matrix_tensor_identity n (inr_matrix ι κ))) X = DenseRationalPlaceSystem.flat (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib ι κ n) X) := by
  refine int_102.Sub.ext_apply_of_mem fun y => ?_
  simp only [int_102.Sub.mem_matrix_preimage_iff, NumberFieldIntegrality_1.integer_tensor_action_apply, has_hilbert_growth.right_inclusion_matrix_action, has_hilbert_growth.mem_reindex_iff]
  refine Iff.of_eq (congrArg (fun z => z ∈ X.1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

private theorem project_fst_tensor_eq_height_bound (X : A.M.Sub ((ι ⊕ κ) × n)) :
    DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (matrix_tensor_identity n (left_projection_matrix ι κ)) X = DenseRationalPlaceSystem.height_bound_of_log_estimate (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib ι κ n) X) := by
  refine int_102.Sub.ext_apply_of_mem fun y => ?_
  dsimp only [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix]
  rw [int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.variable_pow_eq_sum_iff_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), has_hilbert_growth.mem_reindex_iff.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [NumberFieldIntegrality_1.integer_tensor_action_apply, has_hilbert_growth.projection_action_eq_comp_inl]
  · rintro ⟨x, hx, rfl⟩
    rw [has_hilbert_growth.mem_reindex_iff] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [NumberFieldIntegrality_1.integer_tensor_action_apply, has_hilbert_growth.projection_action_eq_comp_inl]
end Cut

variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : PrimeLocalModels A F} (valuation_extension_data_2 : IntegralBasisRealization (ω := ω) B) (e : Basis (GaloisEquivariantPlaneData F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

private theorem residue_weight_sum_eq (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.local_component_lifting (matrix_tensor_identity (GaloisEquivariantPlaneData F) t) (redistribute_residue_weights valuation_extension_data_2 e S) = 2 * finrank ℚ F * B.local_component_lifting t S := by
  simp only [DenseRationalPlaceSystem.local_component_lifting, DenseRationalPlaceSystem.matrix_weight_eq_to_real, local_matrix_error_tensor_redistribute, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, PrimeLocalModels.local_component_lifting, ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

def local_model_degree_of_bound (d : SubspaceDegree A) (he : ring_of_integers_pair_basis_condition e) : LocalModelDegree d B where
  deg S := d.deg (redistribute_residue_weights valuation_extension_data_2 e S) / (2 * finrank ℚ F)
  summable t S hS := NumberFieldIntegrality_1.matrix_index_ne_top valuation_extension_data_2 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (generated_sublattice_redistribute valuation_extension_data_2 e hS)) (by positivity)
  sum_index_submodule S S' hS hS' := by
    rw [redistribute_sum_submodule, d.reindex _ _ (DenseRationalPlaceSystem.generated_sublattice_combine (generated_sublattice_redistribute valuation_extension_data_2 e hS) (generated_sublattice_redistribute valuation_extension_data_2 e hS')),
      d.sum_index_submodule _ _ (generated_sublattice_redistribute valuation_extension_data_2 e hS) (generated_sublattice_redistribute valuation_extension_data_2 e hS'), add_div]
  reindex f S hS := by
    rw [redistribute_reindex, d.reindex _ _ (generated_sublattice_redistribute valuation_extension_data_2 e hS)]
  act g := fun S hS => by
    rw [redistribute_galois_action, d.act _ _ (generated_sublattice_redistribute valuation_extension_data_2 e hS)]
  prime_degree_bounds_map_cast_int_matrix g S hS hg := by
    have hD := NumberFieldIntegrality_1.finrank_rat_pos (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have : Nonempty (GaloisEquivariantPlaneData F) := ⟨Sum.inl ⟨0, Module.finrank_pos⟩⟩
    have h := d.prime_degree_bounds_map_cast_int_matrix (matrix_tensor_identity (GaloisEquivariantPlaneData F) g) (redistribute_residue_weights valuation_extension_data_2 e S) (generated_sublattice_redistribute valuation_extension_data_2 e hS)
      (NumberFieldIntegrality_1.mul_vec_injective_tensor_identity hg)
    rw [← residue_weight_transfer, NumberFieldIntegrality_1.valued_linear_size_tensor_identity, NumberFieldIntegrality_1.integer_matrix_height_tensor_identity,
      residue_weight_sum_eq, ratio_multiplier_extension, Fintype.card_sum, Fintype.card_fin] at h
    push_cast at h
    rw [div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  cut S hS := by
    have hD := NumberFieldIntegrality_1.finrank_rat_pos (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have hX := generated_sublattice_redistribute valuation_extension_data_2 e hS
    have h := d.cut _ (DenseRationalPlaceSystem.generated_sublattice_map_2 (reindexing_matrix ℚ (Equiv.sumProdDistrib _ _ (GaloisEquivariantPlaneData F))) hX)
    rw [d.reindex _ _ hX, NumberFieldIntegrality_1.local_lifting_sum_prod_distrib, residue_weight_sum_eq, ← map_inr_tensor_eq_flat,
      ← project_fst_tensor_eq_height_bound, ← redistribute_matrix_map, ← residue_weight_transfer] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  generated_sublattice_map_bound g S c hS hg hc := redistributed_degree_bound valuation_extension_data_2 e d he g S c hS hg hc
  degree_ext_eq U hU := by
    rw [redistribute_ext_eq_weighted_product, has_hilbert_growth.degree_product_eq_sum d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    have hD := NumberFieldIntegrality_1.finrank_rat_pos (𝔽 := F)
    push_cast
    field_simp
    ring

theorem transported_degree_eq_div (d : SubspaceDegree A) (he : ring_of_integers_pair_basis_condition e) (S : B.M.Sub ι) :
    (local_model_degree_of_bound valuation_extension_data_2 e d he).deg S = d.deg (redistribute_residue_weights valuation_extension_data_2 e S) / (2 * finrank ℚ F) :=
  rfl

end NumberFieldMatrices_1

end w_arith.AllDegreesForm_1
