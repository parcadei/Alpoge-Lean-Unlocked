import P.PrimeConditionOfIntegralFamily_M68079

open scoped BigOperators ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed_1}
  (h : SubobjectReindexing (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def NumberFieldScalarExtension.subobject_order_map (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.disjoint_average_norm_dist_bounds ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.disjoint_average_norm_dist_bounds ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace NumberFieldScalarExtension

@[simp] theorem embedding_map_compatibility (S : E.B.M.Sub ι) : h.e ι (E.subobject_order_map ℓ h ι S) = A.disjoint_average_norm_dist_bounds ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem subobject_order_map_preserves_measure (S : E.B.M.Sub ι) : T'.PrincipalPartBasis (E.subobject_order_map ℓ h ι S) ∧ T'.exi_111 (E.subobject_order_map ℓ h ι S) = Fin_101.eta_100 S := by
  refine ⟨(h.principal_part_basis_iff_transport _).2 (by rw [embedding_map_compatibility]; exact (A.prime_congruence_1 ℓ _).1), ?_⟩
  have key := h.transported_rank_eq_card_mul_rank (E.subobject_order_map ℓ h ι S)
  rw [embedding_map_compatibility, (A.prime_congruence_1 ℓ _).2, E.st.eta_100] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem subobject_map_sum (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subobject_order_map ℓ h (ι ⊕ κ) (S.sum_index_submodule S') = (E.subobject_order_map ℓ h ι S).sum_index_submodule (E.subobject_order_map ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.extension_sum_index_submodule, embedding_map_compatibility, embedding_map_compatibility, embedding_map_compatibility, E.st.extension_sum_index_submodule, ← top_inf_eq ((E.st.e ι S).exi_108 _),
    ← FiniteMatrix_5.cast_int_selection_matrix (R := ℚ), ← FiniteMatrix_5.cast_int_selection_matrix (R := ℚ), A.local_lattice_map_eq_inf, A.local_lattice_map_eq_inf,
    show A.disjoint_average_norm_dist_bounds ℓ ⊤ = _ from (A.prime_measure_data_1 ℓ).image_top_eq_power A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [int_102.Sub.le_iff_pointwise]
  intro x hx
  have h1 := (int_102.Sub.mem_selection_preimage_iff.1 hx.1)
  have h2 := (int_102.Sub.mem_selection_preimage_iff.1 hx.2)
  rw [int_102.Sub.aeval_mem_submodule_pow]
  rintro ⟨j | j, m⟩
  · exact int_102.Sub.aeval_mem_submodule_pow.1 ((A.prime_congruence_1 ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact int_102.Sub.aeval_mem_submodule_pow.1 ((A.prime_congruence_1 ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem subobject_map_inf (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subobject_order_map ℓ h ι (S ⊓ S'.exi_108 (cast_int_matrix 𝔽 t)) = E.subobject_order_map ℓ h ι S ⊓ (E.subobject_order_map ℓ h κ S').exi_108 t := by
  apply (h.e ι).injective
  rw [embedding_map_compatibility, map_inf, E.st.transport_commutes_with_tensor_preimage, A.local_lattice_map_eq_inf, map_inf, h.comap, embedding_map_compatibility, embedding_map_compatibility]

theorem action_subobject_map (a : T'.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.exists_universal_polynomial_system ℓ).app g (h.e ι S)) (g : configuration_permutation_subgroup prime_measure_index) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.subobject_order_map ℓ h ι S) = E.subobject_order_map ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, embedding_map_compatibility, embedding_map_compatibility, A.finite_set_identity_at_prime, E.act]

theorem relative_matrix_error_bound (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.subobject_order_map ℓ h κ (S.map (cast_int_matrix 𝔽 t))) ((E.subobject_order_map ℓ h ι S).map t) =
      A.local_matrix_error ℓ (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.subobject_order_map ℓ h κ (S.map (cast_int_matrix 𝔽 t))) ((E.subobject_order_map ℓ h ι S).map t)
  rw [Fintype.card_fin, embedding_map_compatibility, h.map, embedding_map_compatibility, E.st.transport_matrix_tensor_identity] at key
  exact key

end NumberFieldScalarExtension
end w_arith.AllDegreesForm_1
