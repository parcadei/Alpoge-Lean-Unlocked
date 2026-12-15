import P.RadicalModuleHypotheses_M20782
import P.AlgebraicIndependentOfFieldTower_M13823

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties_1

theorem field_property_of_radical_module : RadicalModuleHypotheses → cone_transform_of_field_points := by
  intro exists_map_of_projective_relations s N n d a b A E _ _ _ _ _ _ F mu
  obtain ⟨⟨e, -, he⟩, tb⟩ := exists_map_of_projective_relations.exists_ratio_generators s N d
  have sum_vanishes_iff_on_uniqueness_sets : ∀ (L : Type) [Field L] (φ : A →+* L), exists_ratio_generators d (map φ F) = eval_eq_zero_of_aeval_eq_zero_of_indep φ (exists_ratio_generators d F) := fun L _ φ => funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [he, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, coeff_map, he]
  have ms := (exists_map_of_projective_relations.matrix_action_on_polynomial s N A F).2.2.2.2.2.1
  have dt : ∀ (L : Type) [Field L] (φ : A →+* L) I, (weighted_partial_coeff_matrix I (map φ F)).det = φ (weighted_partial_coeff_matrix I F).det := fun L _ φ I => by
    rw [(ms L φ).2.2.1, φ.map_det]
    rfl
  obtain ⟨u₁, n₁, h₁⟩ := analytic_slice_decomposition.prod_linear_combinations_eq_det_smul F (fun π : Equiv.Perm (Fin (s + 1)) => Prod.map π id) fun π => Equiv.Perm.sign π
  obtain ⟨finite_index_system_data, n₂, h₂⟩ := analytic_slice_decomposition.finrank_add_one_of_cyclic_ker E (exists_ratio_generators d F)
  obtain ⟨u₃, n₃, h₃⟩ := exists_map_of_projective_relations.field_of_equivariant_domain_map N n d a b A E _ (exists_ratio_generators d F) (tb A F mu).1
  refine ⟨u₁ * finite_index_system_data * u₃, mul_ne_zero (mul_ne_zero n₁ n₂) n₃, fun L _ φ u0 h => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at u0
  have r := h.rank
  have c := h.nice
  rw [sum_vanishes_iff_on_uniqueness_sets] at r c
  refine ⟨h.pos, (map_ne_zero_iff _ (map_injective _ (IsFractionRing.injective A E))).2 fun z => h.ne (by rw [z, map_zero]),
    (ms E _).2.2.2.2 d mu, h₁ L φ u0.1.1 h.alt E _, ?_, ?_, h.trans.imp fun I hI => ?_⟩
  · rw [sum_vanishes_iff_on_uniqueness_sets]
    exact (h₂ L φ u0.1.2).trans r
  · rw [sum_vanishes_iff_on_uniqueness_sets]
    exact h₃ L φ u0.2 c
  · rw [dt] at hI ⊢
    exact (map_ne_zero_iff _ (IsFractionRing.injective A E)).2 fun z => hI (by rw [z, map_zero])

end ProjectiveVarieties_1
