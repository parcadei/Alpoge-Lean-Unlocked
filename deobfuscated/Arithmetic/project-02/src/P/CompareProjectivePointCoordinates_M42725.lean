module
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
open MvPolynomial Pointwise

theorem compare_projective_point_coordinates (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {A : Subalgebra S.E Ω} (φ : A →ₐ[S.E] S.E) {auxiliary_coefficient_polynomial ValuationRestriction_13 : S.G.FieldValuedPoint Ω} {ξ η : Fin (S.r + 1) → Ω} (h_loc_19122 : auxiliary_coefficient_polynomial.BaseChangeCompatibility ξ)
    (hQW : ValuationRestriction_13.BaseChangeCompatibility η) (h_mem_2277 : ∀ l, ξ l ∈ A) (h_loc_9023 : ∀ l, η l ∈ A) {H : AddSubgroup (S.G.FieldValuedPoint S.E)}
    (hH : S.binary_witt_polynomials (auxiliary_coefficient_polynomial - ValuationRestriction_13) = H) (hstab : H ≤ S.point_subgroup auxiliary_coefficient_polynomial) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous_1 σ) (h_arg_11038 : auxiliary_coefficient_polynomial.power_series_evaluation_condition σ) {P Q : S.G.FieldValuedPoint S.E}
    (hP : P.BaseChangeCompatibility fun l => φ ⟨ξ l, h_mem_2277 l⟩) (hQ : Q.BaseChangeCompatibility fun l => φ ⟨η l, h_loc_9023 l⟩) :
    P - Q ∈ H ∧ ∀ b ∈ H, (Q + b).power_series_evaluation_condition σ := by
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
  have h_le_6143 : (ValuationRestriction_13, Q) ∈ J := (blo_104 _ _).2 ⟨fun l => ⟨η l, h_loc_9023 l⟩, hQW, hQ⟩
  obtain ⟨t, h_loc_13320, h_arg_2233⟩ := (blo_104 _ _).1 (J.sub_mem hPJ h_le_6143)
  have hPQ : P - Q ∈ H := by
    have h : P - Q ∈ S.binary_witt_polynomials (auxiliary_coefficient_polynomial - ValuationRestriction_13) := hspec _ _ _ _ h_loc_13320 h_arg_2233 fun q hq => h_loc_739 t q hq
    rwa [hH] at h
  refine ⟨hPQ, fun b hb => ?_⟩
  have h_mem_2479 : P ∈ S.binary_witt_polynomials auxiliary_coefficient_polynomial :=
    hspec _ _ _ _ h_loc_19122 hP fun q hq => h_loc_739 (fun l => ⟨ξ l, h_mem_2277 l⟩) q hq
  have hc : b - (P - Q) ∈ H := H.sub_mem hb hPQ
  have hbs : (b - (P - Q)) +ᵥ S.binary_witt_polynomials auxiliary_coefficient_polynomial = S.binary_witt_polynomials auxiliary_coefficient_polynomial := AddAction.mem_stabilizer_iff.1 (hstab hc)
  have hQb : Q + b ∈ S.binary_witt_polynomials auxiliary_coefficient_polynomial := by
    have h : b - (P - Q) + P = Q + b := by abel
    rw [← hbs, ← h]
    exact Set.vadd_mem_vadd_set h_mem_2479
  intro i
  obtain ⟨e, he⟩ := hσ i
  have h := hQb (map (algebraMap S.k S.E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact h_arg_11038 i)
  rwa [aeval_map_algebraMap] at h

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
