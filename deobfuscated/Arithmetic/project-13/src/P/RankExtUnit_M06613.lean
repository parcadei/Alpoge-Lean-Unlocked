import P.ValuationPatchCover_M24180
import P.PrimeConditionOfIntegralFamily_M08717

open scoped BigOperators ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

private theorem rank_ext_unit {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω) (U : A.M.Sub Unit) :
    Fin_101.eta_100 (E.ext Unit U) = Fin_101.eta_100 U := by
  have key := E.st.eta_100 (E.ext Unit U)
  rw [E.ext_of_sum_coordinates, Fin_101.product_dimension_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem integers_prime_property : ring_of_integers_condition := by
  intro power act A 𝔽 _ _ ω E differential_membership_iff scalar h_arg_12913 finite_matrix_condition_53 h_arg_11177
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, SubobjectReindexing (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.exists_universal_polynomial_system ℓ)
  have prime_parameter_eq : ∀ U, Fin_101.eta_100 (E.ext Unit U) = Fin_101.eta_100 U := rank_ext_unit E
  refine ⟨{ toNormalizedMeasureAction := E.B
            pl := fun ℓ => Place_1.place_of_closed_set (T' ℓ) E.B.mass (E.subobject_order_map ℓ (h ℓ) Unit)
              (fun S => (E.subobject_order_map_preserves_measure ℓ (h ℓ) S).1)
                  (fun S => (E.subobject_order_map_preserves_measure ℓ (h ℓ) S).2.trans (Fin_101.val_eq_ratio_multiplier S).symm)
            pointwise_refl := fun _ => rfl
            exists_monic_annihilator_of_commute := fun ℓ => (h ℓ).prime_condition_of_integral_family (A.prime_condition_of_integral_family ℓ)
            disjoint_average_norm_dist_bounds := fun ℓ ι _ => E.subobject_order_map ℓ (h ℓ) ι
            pointwise_eq := fun _ _ => rfl
            prime_congruence_1 := fun ℓ _ _ S => E.subobject_order_map_preserves_measure ℓ (h ℓ) S
            prime_comparison_eq := fun ℓ _ _ _ _ S S' => E.subobject_map_sum ℓ (h ℓ) S S'
            local_lattice_map_eq_inf := fun ℓ _ _ _ _ t S S' => E.subobject_map_inf ℓ (h ℓ) t S S'
            exists_universal_polynomial_system := a
            finite_set_identity_at_prime := fun ℓ g ι _ S => E.action_subobject_map ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).matrix_image ω t X
            matrix_identity_at_prime := fun ℓ _ _ _ _ t X => (h ℓ).matrix_image_int_cast ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).matrix_image_mul ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).matrix_image_sup ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).matrix_image_add_le ω t t' X
            matrix_bound := fun ℓ _ _ _ _ t S => E.matrix_image_subobject_map_le ℓ (h ℓ) t S
            scalar_test_bound := fun ℓ b S hb => E.scalar_index_eq_norm_valuation ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.dist_le_of_rare_residue_error π S, fun _ _ hS =>
              int_102.Sub.map_monomial_1 _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            eventually_exists_bounded_ratio_multiplier_1 := fun π ι _ S => h_arg_12913 π ι S
            specialize_action := fun π g ι _ S => (finite_matrix_condition_53 π).1 g ι S
            scalar_extension_subspace_comparison := fun π ι κ _ _ S S' => (finite_matrix_condition_53 π).2.1 ι κ S S'
            prime_family_compatibility := fun π ι κ _ _ t S => (finite_matrix_condition_53 π).2.2.1 ι κ t S
            relation_bound_map_int_matrix := fun P s ι κ _ _ t S =>
              (h_arg_11177 P s ι κ t S).trans_eq (E.relative_matrix_error_bound P (h P) t S).symm
            ext := E.ext Unit
            prime_parameter_eq := prime_parameter_eq
            ext_top := CompleteValuedLattice.eq_top_of_le_val (((prime_parameter_eq ⊤).trans A.mass).trans E.B.mass.symm).ge
            unit_differential_membership := fun U hU => differential_membership_iff.2.1 Unit U hU
            prime_set_condition := fun π U => (finite_matrix_condition_53 π).2.2.2 U },
    ⟨{ toIntegralBasisRealization := ⟨E.b, E.b_eq, E.st, E.act, differential_membership_iff.1, E.ext_of_sum_coordinates Unit,
          fun ℓ _ _ _ _ t S => E.relative_matrix_error_bound ℓ (h ℓ) t S⟩
       pow := h
       prime_family_eq := fun ℓ _ _ S => E.embedding_map_compatibility ℓ (h ℓ) S
       e_op := fun ℓ _ _ _ _ t X => OrderIso.apply_symm_apply _ _ }⟩⟩

end w_arith.AllDegreesForm_1
