import P.IsDedekindOrder_M64888
import P.PolynomialRelationOfIndependentSubfami_M19208

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.valued_extension_condition Module NumberField DynamicalSetting_1 MvPolynomial
open scoped Classical

theorem intermediate_field_dedekind_property : ideal_generator_condition_1 := by
  intro hL
  refine ⟨fun p => p.1 * p.2.factorial, by fun_prop, fun d s => ⟨d * s.factorial, rfl, ?_⟩⟩
  intro F _ _ _ hd b hb
  classical
  set S : Finset base_field := Finset.univ.image b with h_loc_17124
  have hS : ∀ (γ : base_field ≃ₐ[F] base_field), ∀ a ∈ S, γ a ∈ S := by
    intro γ a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj⟩ := hb.der_100 γ i
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩
  obtain ⟨p, hp⟩ := split_of_adjoint_spectral_condition.polynomial_relation_of_independent_subfamily hL.plain S hS
  have hsplit : (p.map (algebraMap F base_field)).Splits := IsAlgClosed.splits _
  set K : IntermediateField F base_field := IntermediateField.adjoin F (p.rootSet base_field) with hK
  have : Polynomial.IsSplittingField F K p :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal F K := Normal.of_isSplittingField p
  have : FiniteDimensional F K := Polynomial.IsSplittingField.finiteDimensional K p
  have hroots : p.rootSet base_field = S := by
    rw [Polynomial.rootSet_def, Polynomial.aroots_def, hp, Polynomial.roots_prod_X_sub_C S]
    simp
  have tan_101 : (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a).ne_zero
  have hsep : p.Separable := by
    rw [← Polynomial.separable_map (algebraMap F base_field), hp]
    refine (Polynomial.nodup_roots_iff_of_splits tan_101 (IsAlgClosed.splits _)).1 ?_
    rw [Polynomial.roots_prod_X_sub_C S]
    exact S.nodup
  have : Fact (p.map (algebraMap F base_field)).Splits := ⟨hsplit⟩
  have exists_weighted_homogeneous_monic_relation : Module.finrank F K ≤ s.factorial := by
    rw [(Polynomial.IsSplittingField.algEquiv K p).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable hsep]
    refine (Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective p base_field)).trans ?_
    rw [Nat.card_perm]
    apply Nat.factorial_le
    rw [Nat.card_eq_card_toFinset, Set.toFinset_congr hroots, Finset.toFinset_coe]
    exact Finset.card_image_le.trans (by simp)
  have : FiniteDimensional ℚ K := Module.Finite.trans F K
  have : NumberField K := ⟨⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [← Module.finrank_mul_finrank ℚ F K]
    exact Nat.mul_le_mul hd exists_weighted_homogeneous_monic_relation
  · rintro a ⟨c, rfl⟩
    exact ⟨algebraMap F K c, (IsScalarTower.algebraMap_apply F K base_field c).symm⟩
  · intro i
    refine ⟨⟨b i, IntermediateField.subset_adjoin F _ ?_⟩, rfl⟩
    rw [hroots]
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  · intro γ
    refine ⟨((γ.restrictNormal K : K ≃ₐ[F] K) : K →+* K), fun a => ?_⟩
    exact AlgEquiv.restrictNormal_commutes γ K a

end w_arith.EffectiveForm_1
