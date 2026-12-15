module
public import P.GrowthDualityHypotheses_M48503
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_local_valuation_bound
open MvPolynomial Pointwise

theorem smooth_presentation_scalar_extension (S : SmoothHomogeneousPresentation) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {auxiliary_coefficient_polynomial : S.G.FieldValuedPoint Ω} {ξ : Fin (S.r + 1) → Ω} (h_loc_19122 : auxiliary_coefficient_polynomial.BaseChangeCompatibility ξ)
    {exists_recursive_index_condition : S.G.FieldValuedPoint C} {η : Fin (S.r + 1) → C} (h_loc_15488 : exists_recursive_index_condition.BaseChangeCompatibility η) (h_loc_13877 : is_specialization_over C ξ η)
    {H : AddSubgroup (S.G.FieldValuedPoint S.E)}
    (hH : S.binary_witt_polynomials (auxiliary_coefficient_polynomial - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) exists_recursive_index_condition) = H)
    (hstab : H ≤ S.point_subgroup auxiliary_coefficient_polynomial) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous_1 σ)
    (h_arg_11038 : auxiliary_coefficient_polynomial.power_series_evaluation_condition σ) (A : Subalgebra S.E Ω) (φ : A →ₐ[S.E] S.E) (h_mem_2277 : ∀ l, ξ l ∈ A)
    (h_loc_9023 : ∀ l, algebraMap C Ω (η l) ∈ A) {P Q : S.G.FieldValuedPoint S.E} (hP : P.BaseChangeCompatibility fun l => φ ⟨ξ l, h_mem_2277 l⟩)
    (hQ : Q.BaseChangeCompatibility fun l => φ ⟨algebraMap C Ω (η l), h_loc_9023 l⟩) : P - Q ∈ H ∧ ∀ b ∈ H, (Q + b).power_series_evaluation_condition σ := by
  classical
  have h_loc_739 : ∀ (t : Fin (S.r + 1) → A) (q : MvPolynomial (Fin (S.r + 1)) S.E),
      aeval (fun l => (t l : Ω)) q = 0 → aeval (fun l => φ (t l)) q = 0 := by
    intro t q hq
    have h2 : A.val (aeval t q) = aeval (fun l => (t l : Ω)) q :=
      DFunLike.congr_fun (MvPolynomial.comp_aeval t A.val) q
    have h1 : aeval t q = 0 := Subtype.val_injective (by
      change A.val (aeval t q) = A.val 0
      rw [h2, hq, map_zero])
    have h3 : φ (aeval t q) = aeval (fun l => φ (t l)) q := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ) q
    rw [← h3, h1, map_zero]
  have hspec : ∀ {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] (X : S.G.FieldValuedPoint K) (p : S.G.FieldValuedPoint S.E)
      (t : Fin (S.r + 1) → K) (s : Fin (S.r + 1) → S.E), X.BaseChangeCompatibility t → p.BaseChangeCompatibility s →
      (∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval t q = 0 → aeval s q = 0) → X.Specialises_1 S.E p := by
    intro K _ _ _ X p t s hX hp h q e hq h0
    have h_le_3097 : Homogeneous_1 (fun _ : Unit => q) := fun _ => ⟨e, hq⟩
    have h1 := (hX.affine_ratio_cover_compatibility h_le_3097).1 (fun _ => h0) ()
    exact (hp.affine_ratio_cover_compatibility h_le_3097).2 (fun _ => h q h1) ()
  obtain ⟨J, blo_104, -⟩ := S.exists_joint_measure_of_steps A.val Subtype.val_injective φ
  have hPJ : (auxiliary_coefficient_polynomial, P) ∈ J := (blo_104 _ _).2 ⟨fun l => ⟨ξ l, h_mem_2277 l⟩, h_loc_19122, hP⟩
  have h_le_6143 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) exists_recursive_index_condition, Q) ∈ J :=
    (blo_104 _ _).2 ⟨fun l => ⟨algebraMap C Ω (η l), h_loc_9023 l⟩, S.G.base_change_compatibility_map S.homogeneous _ h_loc_15488, hQ⟩
  obtain ⟨t, h_loc_13320, h_arg_2233⟩ := (blo_104 _ _).1 (J.sub_mem hPJ h_le_6143)
  refine ⟨?_, fun b hb => ?_⟩
  · have h : P - Q ∈ S.binary_witt_polynomials (auxiliary_coefficient_polynomial - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) exists_recursive_index_condition) :=
      hspec _ _ _ _ h_loc_13320 h_arg_2233 fun q hq => h_loc_739 t q hq
    rw [hH] at h
    exact h
  ·
    have h_mem_1698 : Q ∈ S.binary_witt_polynomials auxiliary_coefficient_polynomial := by
      refine hspec _ _ _ _ h_loc_19122 hQ fun q hq => h_loc_739 (fun l => ⟨algebraMap C Ω (η l), h_loc_9023 l⟩) q ?_
      have h1 : aeval η (map (algebraMap S.E C) q) = 0 := h_loc_13877 _ (by rw [aeval_map_algebraMap]; exact hq)
      rw [aeval_map_algebraMap] at h1
      change aeval (algebraMap C Ω ∘ η) q = 0
      rw [aeval_algebraMap_apply, h1, map_zero]
    have hbs : b +ᵥ S.binary_witt_polynomials auxiliary_coefficient_polynomial = S.binary_witt_polynomials auxiliary_coefficient_polynomial := AddAction.mem_stabilizer_iff.1 (hstab hb)
    have hQb : Q + b ∈ S.binary_witt_polynomials auxiliary_coefficient_polynomial := by
      rw [← hbs, add_comm]
      exact Set.vadd_mem_vadd_set h_mem_1698
    intro i
    obtain ⟨e, he⟩ := hσ i
    have h := hQb (map (algebraMap S.k S.E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact h_arg_11038 i)
    rwa [aeval_map_algebraMap] at h

end Corollaries_1.LogCotangent_1.growth_duality_local_valuation_bound
