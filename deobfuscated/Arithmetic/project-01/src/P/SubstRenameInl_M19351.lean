module
public import P.ExistsGeometricBoundOfGenerators_M09459
public import P.MapEvalNestedMvPolynomial_M23190
public import P.ExistsEmbeddingTranscendentalImage_M66545
public import P.HeightZero_M11140

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial NumberField AbcStatement_1 w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst section_frame_intermediate_field_condition)
open Fintype (card)
open ArithmeticPolynomials_8 CoprimeHeightEstimates
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (intermediate_number_field_generator_bound.ht_nonneg_of_number_field)

namespace NumberFieldForms

theorem subst_rename_inl {γ ι κ F : Type} [CommRing F] (c : γ → F) (f : ι → κ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (rename (Sum.map id f) P) = rename f (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k <;> simp [subst, hp]

theorem arithmetic_polynomial_condition_valid : arithmetic_polynomial_condition_41 := by
  intro σ _ _ r 𝓛 x V A h_loc_14065
  classical
  have hT : ∀ i, Sum.inl (𝓛.e i) ∈ Finset.univ.map (exists_embedding_transcendental_image 𝓛) := fun i =>
    Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
  have h_iff_20 : ∀ i, Sum.inl i ∈ Finset.univ.map (exists_embedding_transcendental_image 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [exists_embedding_transcendental_image]
  have h_loc_8922 : ∀ k, Sum.inr k ∉ Finset.univ.map (exists_embedding_transcendental_image 𝓛) := fun k => by simp [exists_embedding_transcendental_image]
  have h_loc_12913 : ∀ i, subst 𝓛.c (presentation_relation 𝓛 (.inl i)) = rename Sum.inl (subst 𝓛.c (𝓛.R i)) := fun i =>
    subst_rename_inl _ _ _
  have h_loc_22515 : ∀ (y : σ ⊕ Fin r → ℚ) (P : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ),
      aeval y (subst 𝓛.c P) = eval_nested_mv_polynomial 𝓛.c y P := fun y P => by
    exact (eval_nested_algebra_map (S := ℚ) 𝓛.c y P).symm
  refine ⟨?_, fun v h_loc_17048 wed_100 => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [h_loc_12913, aeval_rename]
      exact h_loc_14065.etale.1 i (by rwa [← h_iff_20])
    · beta_reduce
      exact (h_loc_22515 x _).trans (h_loc_14065.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine h_loc_14065.etale.2 (v ∘ Sum.inl) (fun l hl => h_loc_17048 _ ((h_iff_20 l).2 hl)) (fun i hi => ?_)
    have h := wed_100 (.inl i) (by rwa [h_iff_20])
    beta_reduce at h ⊢
    rw [h_loc_12913, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst 𝓛.c (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) ℚ) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst 𝓛.c (𝓛.ρ j)))
    have hM : M.det ≠ 0 := by
      have h := h_loc_14065.jacobian_ne_zero
      rw [complement_jacobian, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
      exact h
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun j => ?_)
    have h := wed_100 (.inr j) (h_loc_8922 j)
    beta_reduce at h
    rw [Fintype.sum_sum_type] at h
    simp only [show ∀ l, v (.inl l) = 0 from fun l => congrFun hl l, zero_mul, Finset.sum_const_zero,
      zero_add] at h
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact congrFun hl l
  · exact congrFun hr l

end NumberFieldForms
end w_arith.V.CoprimeSumHypotheses
