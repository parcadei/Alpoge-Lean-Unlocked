import P.AbelianFrameBound_M06780
import P.UniformizationKernelComparison_M31842
import P.DegreeBoundOfUniformization_M23438
import P.TrdegQuotientOfKerAeval_M47104
import P.FieldConditionOfIntegral_M00081

namespace NumberFieldEmbeddings_1

open Eff_100

variable [Primcodable Alg_100]

theorem lattice_matrix_height_condition.exists_computable_polynomial_bound (field : algebraic_numbers_coding_condition) {β : ℕ → ℕ} (h : lattice_matrix_height_condition β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → bounded_field_list_1 R b := by
  have covers := field_coordinate_relations_of_computable residue_matrix_bound_1 (h.computable_bound_of_matrix_height hβ)
  obtain ⟨q, H, hq, hH, q₀, exists_integral_tuple_of_valuation_bound⟩ := exists_computable_orbit_bounds hβ residue_matrix_bound_1 number_field_matrix_spec covers
    (computable_ring_condition hβ (h.period_height_of_matrix_condition hβ)) number_field_extension_condition_holds_15 number_field_prime_condition_holds_1 submodule_group_property
  obtain ⟨B, hB, small⟩ := exists_computable_binary_matrix_map hβ (computable_of_matrix_height hβ h)
  exact algebraic_number_encoding_bound field (D := fun n q => 4 ^ B n (q * q))
    (ind_102.val_166.pow (.const 4) (hB.comp .fst (ind_102.val_166.mul .snd .snd))) hH hq q₀ covers number_field_theta_table_hypothesis_holds small.number_field_bound_of_matrix_bound exists_integral_tuple_of_valuation_bound

theorem exists_computable_height_bound (field : algebraic_numbers_coding_condition) (h : NumberFieldPolynomials_2.ValuationIntegralityCriterion ∨ w_arith.AbelianHeights_1.number_field_arithmetic_condition_5) (b : ℕ) :
    ∃ R, Computable R ∧ bounded_field_list_1 R b :=
  have ⟨_, _, h, level⟩ := exists_polynomial_growth_multiple_1 h
  ((matrix_height_const h level b).exists_computable_polynomial_bound field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable Alg_100] in
theorem computable_shafarevich_bound : number_field_extension_condition_138 := fun field => ⟨fun h => exists_computable_height_bound field (.inl h), fun h =>
  ((matrix_height_id h).exists_computable_polynomial_bound field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end NumberFieldEmbeddings_1

theorem shafarevich_finiteness_3.computable_shafarevich_bound : shafarevich_finiteness_3.number_field_extension_condition_138 :=
  shafarevich_finiteness_3.computable_bound_of_number_field_embeddings NumberFieldEmbeddings_1.computable_shafarevich_bound
