import P.RadicalModuleHypotheses_M20782
import P.FinrankLeSumLocalContributions_M50345
import P.Value_M22024

set_option autoImplicit false
namespace ProjectiveVarieties_1
open SmoothHypersurfaces_1.PadicLieComparison MvPolynomial

theorem dedekind_condition_of_valuation_bounds : RadicalModuleHypotheses → SmoothHypersurfaces_1.vector_family_size_laws_and_bound → log_derivative_valuation_condition → dedekind_ideal_condition_13 := by
  intro exists_map_of_projective_relations gb lb s N n d a b p c θ k E _ _ _ _ F₀ hθ hF
  obtain ⟨T, fin, hT⟩ := exists_map_of_projective_relations.finite_field_of_ideal_conditions N n d a b E _ _ hF
  obtain ⟨ε, -, scaled_matrix_product_expansion⟩ := (exists_map_of_projective_relations.exists_ratio_generators s N d).1
  have bounded_polynomial_projection := fun (A : Type) [CommRing A] [Algebra k A] (F : matrix_coordinate_polynomial s N A) D => ((exists_map_of_projective_relations.matrix_action_on_polynomial s N A F).2.2.2.2.2.2.2.2.2 k D).1
  refine ⟨(Set.range fun α => F₀.coeff α) ∪ T, (finite_range_coeff_1 _).union fin, ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hA, hD⟩ le hi h_mem_1663 hM
  have mem : ∀ t, e * t ∈ A' → t ∈ continuous_polynomial_bound.localization_relation_of_weighted_sum_eq_zero A' eA := fun t h => ⟨1, by rwa [pow_one]⟩
  obtain ⟨G, hG⟩ := exists_prime_le_of_derivative_det_not_mem (continuous_polynomial_bound.localization_relation_of_weighted_sum_eq_zero A' eA) F₀ fun α => mem _ (hA _ (Or.inl ⟨α, rfl⟩))
  have cG : ∀ α, F₀.coeff α = ((G.coeff α : continuous_polynomial_bound.localization_relation_of_weighted_sum_eq_zero A' eA) : E) := fun α => by rw [← hG, coeff_map]; rfl
  have cF : ∀ α, F₀.coeff α = ((F.coeff α : A) : E) := fun α => by rw [← h_mem_1663, coeff_map]; rfl
  have pro_100 := hT _ (continuous_polynomial_bound.localization_relation_of_weighted_sum_eq_zero A' eA).val.toRingHom (exists_ratio_generators d G) Subtype.val_injective (fun t ht => ⟨⟨t, mem _ (hA _ (Or.inr ht))⟩, rfl⟩)
    (_root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, scaled_matrix_product_expansion, scaled_matrix_product_expansion, cG]; rfl)
  obtain ⟨q, y, frame_residual, hy⟩ := exists_finite_bihomogeneous_relations A' fg
  let _ := (Subalgebra.inclusion (continuous_polynomial_bound.le A' eA)).toRingHom.toAlgebra
  have : IsScalarTower k A' (continuous_polynomial_bound.localization_relation_of_weighted_sum_eq_zero A' eA) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := continuous_polynomial_bound.exists_column_choice_for_det_product A' eA e0
  choose m B hB using fun j => lb s N n d a b c θ k A' (continuous_polynomial_bound.localization_relation_of_weighted_sum_eq_zero A' eA) _ y ⟨e, eA⟩ ⟨_, (hD j).2⟩ (exists_residue_specialization A' (D j) (hD j).1)
    (exists_residue_specialization _ (D j) (continuous_polynomial_bound.der_100 A' eA e0 _ (hD j).1 (hD j).2)) G hθ hy (Subtype.ext (mul_div_cancel₀ (D j e) e0).symm) (fun _ => rfl) pro_100
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ ((∑ j, m j) * p)), p.factorial * (∑ j, |B j|) ^ (2 * p),
    fun i => (y i ^ ((∑ j, m j) * p)).2, fun φ => ?_⟩
  have le' := continuous_polynomial_bound.finrank_le_sum_local_contributions A' eA le e0 hi
  have h1 : eval_eq_zero_of_aeval_eq_zero_of_indep (φ.comp (Subalgebra.inclusion le') : continuous_polynomial_bound.localization_relation_of_weighted_sum_eq_zero A' eA →+* ℂ) (exists_ratio_generators d G) = eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) (exists_ratio_generators d F) :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [eval_eq_zero_of_aeval_eq_zero_of_indep, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, coeff_map, scaled_matrix_product_expansion, scaled_matrix_product_expansion]
      exact congrArg φ (Subtype.ext ((cG _).symm.trans (cF _)))
  have h2 : ∀ j, eval_eq_zero_of_aeval_eq_zero_of_indep (φ.comp (Subalgebra.inclusion le') : continuous_polynomial_bound.localization_relation_of_weighted_sum_eq_zero A' eA →+* ℂ) (exists_ratio_generators d (derive_matrix_polynomial (exists_residue_specialization _ (D j) (continuous_polynomial_bound.der_100 A' eA e0 _ (hD j).1 (hD j).2)) G)) =
      ∑ i, φ (M j i) • eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) (exists_ratio_generators d (derive_matrix_polynomial (δ i) F)) := fun j => _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
    have h3 : ((∑ i, φ (M j i) • eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) (exists_ratio_generators d (derive_matrix_polynomial (δ i) F))) β).coeff α = φ (∑ i, M j i * δ i (F.coeff (ε β α))) := by
      rw [Finset.sum_apply, coeff_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, coeff_smul, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, scaled_matrix_product_expansion, bounded_polynomial_projection, map_mul, smul_eq_mul]
      rfl
    have h4 : ((∑ i, M j i * δ i (F.coeff (ε β α)) : A) : E) = D j (F.coeff (ε β α) : A) := by
      rw [hM j]; push_cast; rfl
    rw [h3, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, scaled_matrix_product_expansion, bounded_polynomial_projection]
    exact congrArg φ (Subtype.ext ((congrArg (D j) ((cG _).symm.trans (cF _))).trans h4.symm))
  have h5 := (gb p _ fun i => derivation_parameter d θ F φ (δ i)).2.2.1 (M.map φ)
  have abv_100 : φ M.det = (M.map φ).det := φ.map_det M
  rw [exists_bounded_degree_map, mul_comm, abv_100, ← h5]
  have h7 := bound m B (fun i => φ.comp (Subalgebra.inclusion le) (y i)) (by rw [frame_residual, map_one]) _ _
    (fun R hR hy j => hB j (φ.comp (Subalgebra.inclusion le')) R hR hy) (gb p _ _).2.2.2
  simp only [← map_pow] at h7
  refine le_trans (le_of_eq (congrArg SmoothHypersurfaces_1.vector_family_size (_root_.funext fun j => ?_))) h7
  simp only [derivation_parameter]
  rw [h1, h2, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

end ProjectiveVarieties_1
