import P.CastTensorIdentity_M31448

open scoped BigOperators ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

section h_arg_9496
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem reduction_select_option {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    exists_lift_of_reduction b (complexity_select_option 𝔽 f) = complexity_select_option ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [exists_lift_of_reduction, complexity_select_option, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end h_arg_9496

namespace SubobjectReindexing
variable {T T' : Closed_1} {n : Type} [Fintype n] [DecidableEq n] (h : SubobjectReindexing T T' n) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem principal_part_basis_iff_transport (S : T'.Sub ι) : T'.PrincipalPartBasis S ↔ T.PrincipalPartBasis (h.e ι S) := by
  unfold Closed_1.PrincipalPartBasis
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.exists_uniform_valuation_bound_of_is_algebraic, ← h.exists_uniform_valuation_bound_of_is_algebraic, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem transported_rank_eq_card_mul_rank (S : T'.Sub ι) : T.exi_111 (h.e ι S) = Fintype.card n * T'.exi_111 S := by
  unfold Closed_1.exi_111
  rw [← h.o ι, ← h.exists_uniform_valuation_bound_of_is_algebraic, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem prime_condition_of_integral_family {ℓ : ℕ} (hT : T.matrix_measure_condition ℓ) : T'.matrix_measure_condition ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, matrix_tensor_identity_smul_one, h.exists_uniform_valuation_bound_of_is_algebraic]
  exact hT _ ((h.mem S).1 hS) q hq

theorem extension_sum_index_submodule (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.sum_index_submodule S') = (h.e ι S).exi_108 (complexity_select_option ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').exi_108 (complexity_select_option ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [int_102.Sub.sum_index_submodule_eq_inf, (h.e _).map_inf, h.comap, h.comap, select_option_prod_map, select_option_prod_map]

theorem map_origin_eq_pow : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [int_102.Sub.pow_unit_1] using h.o Unit

end SubobjectReindexing

namespace RestrictionOfScalarsMeasure
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽} {M : Fin_101.{0} ℚ}
  {N : Fin_101.{0} 𝔽} (st : RestrictionOfScalarsMeasure b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem extension_sum_index_submodule (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.sum_index_submodule S') = (st.e ι S).exi_108 (complexity_select_option ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').exi_108 (complexity_select_option ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [int_102.Sub.sum_index_submodule_eq_inf, map_inf, st.comap, st.comap, reduction_select_option, reduction_select_option]

theorem transport_matrix_tensor_identity (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (cast_int_matrix 𝔽 t)) = (st.e ι S).map (cast_int_matrix ℚ (matrix_tensor_identity n t)) := by
  rw [st.map, cast_tensor_identity]

theorem transport_commutes_with_tensor_preimage (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.exi_108 (cast_int_matrix 𝔽 t)) = (st.e κ S).exi_108 (cast_int_matrix ℚ (matrix_tensor_identity n t)) := by
  rw [st.comap, cast_tensor_identity]

end RestrictionOfScalarsMeasure

theorem map_smul_one_eq_self {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type} [Fintype ι] [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [int_102.Sub.coe_map_eq_map_arithmetic_action, arithmetic_action_smul, arithmetic_action_one_eq_id, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end w_arith.AllDegreesForm_1
