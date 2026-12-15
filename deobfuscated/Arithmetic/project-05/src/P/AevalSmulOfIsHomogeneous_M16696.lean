module
public import P.GeneratingPointData_M79251
public import P.OneMatrixAction_M60378
public import P.ExistsProjectiveRelation_M30603
public import P.AevalSmulOfIsHomogeneous_M97458
public import P.EmbeddingOfRelativelyClosedBase_M71876
public import P.ExistsAbsoluteValueExtension_M86579
public import P.ExistsBoundedCounterexampleCondition_M39096

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace generating_point_extension_condition

theorem aeval_comp_alg_hom {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aeval_smul_of_is_homogeneous {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

variable (S : SmoothHomogeneousPresentation)

theorem generating_data_of_normalized (hC : number_field_valuation_hypothesis_2) (h_loc_3500 : theta_embedding_of_point_specialization) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (hgen : S.ω.normalized_at o ξ) :
    Nonempty (S.ω.GeneratingPointData o ξ) := by
  classical
  obtain ⟨combine_arithmetic_bounds, hadj, szp_100⟩ := hgen
  let Ω := AlgebraicClosure K
  let j : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := j.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let K₁ : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range fun l => algebraMap K Ω (ξ l))
  have hmem : ∀ t : K, algebraMap K Ω t ∈ K₁ := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.k (Set.range ξ) := hadj ▸ IntermediateField.mem_top
    have h1 : algebraMap K Ω t ∈ (IntermediateField.adjoin S.k (Set.range ξ)).map
        (IsScalarTower.toAlgHom S.k K Ω) := ⟨t, ht, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have hle : IntermediateField.adjoin S.k (⇑(IsScalarTower.toAlgHom S.k K Ω) '' Set.range ξ) ≤
        K₁.restrictScalars S.k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩
    exact hle h1
  let ι : K →ₐ[S.k] K₁ :=
    { toFun := fun t => ⟨algebraMap K Ω t, hmem t⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      commutes' := fun c => Subtype.ext (by
        change algebraMap K Ω (algebraMap S.k K c) = algebraMap S.k Ω c
        rw [← IsScalarTower.algebraMap_apply]) }
  have h_loc_13027 : S.ω.projective_chart_condition_1 o fun l => ι (ξ l) :=
    ⟨combine_arithmetic_bounds.1, show ι (ξ o) = 1 by rw [combine_arithmetic_bounds.2.1, map_one], fun i => by rw [aeval_comp_alg_hom, combine_arithmetic_bounds.2.2 i, map_zero]⟩
  obtain ⟨P, hP⟩ : ∃ P : S.G.FieldValuedPoint K₁, P.BaseChangeCompatibility fun l => ι (ξ l) :=
    HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous h_loc_13027.2.2 ⟨o, combine_arithmetic_bounds.1, by rw [h_loc_13027.2.1]; exact one_ne_zero⟩
  have h_loc_15400 : S.projective_polynomial_condition P := by
    refine ⟨o, _, h_loc_13027, hP, ?_⟩
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.FieldValuedPoint S.E, aeval p.1.rep q = 0 := by
    intro q m hq h0 p
    obtain ⟨u, hu, hx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image hP (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P)
    rw [hx, aeval_smul_of_is_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), aeval_comp_alg_hom,
      map_eq_zero_iff ι ι.toRingHom.injective] at h0
    exact szp_100 S.E p q m hq h0
  obtain ⟨H, hH, h_loc_22745⟩ := exists_subgroup_of_polynomial_vanishing S hC hk
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.binary_witt_polynomials P, S.arithmeticAction_1 τ p ∈ S.binary_witt_polynomials P := by
    rw [hH]
    exact h_loc_22745
  have halg : ∀ c : K, IsAlgebraic S.k c → c ∈ Set.range (algebraMap S.k K) :=
    fun c hc => mem_range_of_is_algebraic S hstab ι combine_arithmetic_bounds hadj hP hc
  have h_loc_17145 : S.ThetaRelationEmbedding P P := by
    refine h_loc_3500 S K₁ K₁ P P h_loc_15400 fun q e hq h0 => ?_
    refine (S.point_condition_iff_specialises P P).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p ?_
    rw [SetLike.mem_coe, S.mem_point_subgroup_iff]
    intro p' hp'
    rw [hH] at hp hp' ⊢
    exact H.add_mem hp' hp
  obtain ⟨n, D, e, he, com_102, ring_hom_ext_of_surjective_mod⟩ := base_change_of_generators S h_loc_17145 ι combine_arithmetic_bounds hadj hP halg
  refine ⟨⟨combine_arithmetic_bounds, hadj, n, D, e, he, com_102, ?_⟩⟩
  intro b hb i l
  by_cases h_mem_1352 : ξ b = 0
  · rw [h_mem_1352, div_zero, map_zero]
    exact Subalgebra.zero_mem _
  obtain ⟨D', hD'⟩ := ring_hom_ext_of_surjective_mod i
  have h_loc_21805 : S.point_derivation_coordinate D' P = fun a => algebraMap S.E K₁ (algebraMap S.k S.E (e i a)) := by
    funext a
    have h1 := congrArg ι (com_102 i a)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S.k S.E K₁] at h1
    rw [← h1]
    change S.G.gram_form_eq_quadratic_of_sum S.homogeneous a (D'.restrictScalars S.k) P = _
    rw [HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.sum_assignment_terms S.G S.homogeneous a _ hP h_loc_13027]
    simp only [HomogeneousCoefficientSystem.value_1, map_sum, map_mul, aeval_comp_alg_hom, Derivation.coe_restrictScalars, hD']
  have h_ne_zero_569 : ι (ξ b) ≠ 0 := (map_ne_zero ι).2 h_mem_1352
  have hreg := point_derivation_descent S h_loc_15400 H hH D' _ h_loc_21805 hP hb h_ne_zero_569 l
  simp only [← map_div₀, hD'] at hreg
  exact algebraic_embedding_extension ι halg (fun j => ξ j / ξ b) hreg

end generating_point_extension_condition

theorem number_field_extension_condition_128 : generating_point_extension_condition := by
  intro hC h_loc_3500 k _ _ r ι ρ hρ ω G commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently K _ _ o ξ hgen
  exact generating_point_extension_condition.generating_data_of_normalized
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := commuting_matrix_polynomial_relation, closed := nonvanishing_on_closed_ball_of_frequently,
      E := AlgebraicClosure k } hC h_loc_3500 hgen

end Corollaries_1.LogCotangent_1
