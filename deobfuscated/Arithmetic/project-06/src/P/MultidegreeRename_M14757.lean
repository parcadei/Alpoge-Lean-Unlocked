import P.QuadraticGrowthSequence_M47429

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)

namespace arithmetic_scale_of_surjective_germ_embedding

theorem mul_108 {σ τ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : projective_point_field_condition X b P) {f : σ → τ}
    (hf : Function.Injective f) : projective_point_field_condition X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : coefficient_height (rename f P) = coefficient_height P := by
    unfold coefficient_height
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

end arithmetic_scale_of_surjective_germ_embedding

theorem polynomial_height_condition_holds_14 : arithmetic_scale_of_surjective_germ_embedding := by
  intro F _ _ 𝒢 𝒢' ε a X L k he h
  classical
  let σ : Fin 𝒢.s ≃ Fin 𝒢'.s := Equiv.ofBijective ε.e ⟨ε.e.injective, he⟩
  have hs : 𝒢'.s = 𝒢.s := by simpa using (Fintype.card_congr σ).symm
  have com_102 : ∀ i, 𝒢'.z.val (𝒢'.T (σ i)) = algebraMap ℚ F (𝒢.z.val (𝒢.T i)) := fun i => by
    change 𝒢'.z.val (𝒢'.T (ε.e i)) = _
    rw [ε.coord]
    exact (ε.val _ (𝒢.mem i)).2
  have hcomp : 𝒢'.z.val ∘ 𝒢'.T = algebraMap ℚ F ∘ ((𝒢.z.val ∘ 𝒢.T) ∘ σ.symm) := by
    funext i'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    simp [com_102]
  refine ⟨hs ▸ h.1, h.2.1, h.2.2.1, fun H hH eval2_smul_of_is_homogeneous h0 => ?_⟩
  have h_le_7456 : rename σ.symm H ≠ 0 := fun h' =>
    hH (rename_injective _ σ.symm.injective (by rw [h', map_zero]))
  refine h.2.2.2 _ h_le_7456 (arithmetic_scale_of_surjective_germ_embedding.mul_108 eval2_smul_of_is_homogeneous σ.symm.injective) ?_
  apply (algebraMap ℚ F).injective
  rw [map_zero, aeval_rename, ← h0, hcomp]
  exact MvPolynomial.comp_aeval_apply _ (algebraMap ℚ F).toIntAlgHom H

end w_arith.V.number_field_polynomial_2
