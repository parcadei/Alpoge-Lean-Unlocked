module
public import P.ExistsChartForParameterFiber_M04861
public import P.IntermediateFieldCondition_M54019
public import P.ExistsAlgebraicallyClosedLift_M63108
public import P.ProjectiveChartGeneration_M70351
public import P.ZeroLocusOfPositiveDifferentialRank_M45221

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Module MvPolynomial

namespace subfield_comparison
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}

theorem homogeneous_point_base_change_compatibility [CharZero k] (h_loc_10705 : intermediate_field_condition_108) (hρ : Homogeneous_1 ρ)
    (hσ : Homogeneous_1 σ) (G : ω.CompleteProjectiveAdditionLaws) (hω : ω.IntegralSubsetMonomials) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E]
    {z : Fin (r + 1) → E} {P : G.FieldValuedPoint E} (hP : P.BaseChangeCompatibility z) (hs : (exists_algebraically_closed_lift ω σ).dyadic_derivation_condition z) :
    ∃ H : AddSubgroup (G.FieldValuedPoint E), Infinite H ∧ ∀ b ∈ H, (P + b).power_series_evaluation_condition σ := by
  classical
  obtain ⟨o, K, _, _, ξ, hΛ, h_ne_208, h_loc_23709, hadj, h_loc_8589, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hξ : ω.projective_chart_condition_1 o ξ :=
    ⟨hΛ, h_loc_23709, fun i => by simpa [aeval_map_algebraMap] using h_loc_8589 (Sum.inl i)⟩
  obtain ⟨Ξ, h_loc_23822⟩ : ∃ Ξ : G.FieldValuedPoint K, Ξ.BaseChangeCompatibility ξ :=
    HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ hξ.2.2 ⟨o, hΛ, by rw [h_loc_23709]; exact one_ne_zero⟩
  have hsub := h_loc_10705 k r ι ρ hρ ω G hω E K o ξ Ξ hξ h_loc_23822 hadj (projective_chart_generation hω hξ hadj hpos hrank)
  have hP1 : P.BaseChangeCompatibility fun l => z l / z o := by
    convert hP.smul (inv_ne_zero h_ne_208) using 1
    funext l
    simp [div_eq_inv_mul]
  have h_loc_5620 : Ξ.Specialises_1 E P :=
    (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing h_loc_23822 hP1 h_loc_23709 (div_self h_ne_208)).2 fun q hq => hspec q hq
  let H : AddSubgroup (G.FieldValuedPoint E) :=
    { carrier := {b | Ξ.Specialises_1 E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact h_loc_5620
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha h_loc_5620 hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P h_loc_5620 ha h_loc_5620
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have hS := zero_locus_of_positive_differential_rank (E := E) hadj hpos
    set S := zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with h_loc_17124
    have hmem : ∀ x ∈ S, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ S, ∃ p : G.FieldValuedPoint E, p.BaseChangeCompatibility x ∧ Ξ.Specialises_1 E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [h_loc_23709])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.FieldValuedPoint E, p.BaseChangeCompatibility x :=
        HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ (fun i => by
          have := hmem x hx _ (h_loc_8589 (Sum.inl i))
          simpa [aeval_map_algebraMap] using this) ⟨o, hΛ, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing h_loc_23822 hp h_loc_23709 hxo).2 (hmem x hx), hxo⟩
    choose! pt exists_ad_nilpotent_eigenvector_of_row_pairings using hex
    have hinj : Set.InjOn pt S := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings x hx
      obtain ⟨hpy, -, hyo⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.exists_nonzero_smul_of_common_image hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have h_mem_1577 : ∀ x ∈ S, pt x - P ∈ H := fun x hx => by
      have h := (exists_ad_nilpotent_eigenvector_of_row_pairings x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite S := hS.to_subtype
    exact Infinite.of_injective (fun x : S => (⟨pt x - P, h_mem_1577 x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    have h_loc_13581 : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
      (h_loc_23822.affine_ratio_cover_compatibility hσ).2 fun i => by simpa [aeval_map_algebraMap] using h_loc_8589 (Sum.inr i)
    have hb' : Ξ.Specialises_1 E (P + b) := hb
    intro i
    obtain ⟨e, he⟩ := hσ i
    have := hb' (map (algebraMap k E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact h_loc_13581 i)
    rwa [aeval_map_algebraMap] at this

theorem evaluation_condition_map (hρ : Homogeneous_1 ρ) (hσ : Homogeneous_1 σ) (G : ω.CompleteProjectiveAdditionLaws) {L L' : Type} [Field L] [Field L']
    [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L') {Q : G.FieldValuedPoint L} (h : Q.power_series_evaluation_condition σ) : (G.map hρ f Q).power_series_evaluation_condition σ := by
  have hQ := HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep Q
  refine ((G.base_change_compatibility_map hρ f hQ).affine_ratio_cover_compatibility hσ).2 fun i => ?_
  rw [← MvPolynomial.comp_aeval_apply, (hQ.affine_ratio_cover_compatibility hσ).1 h i, map_zero]

end subfield_comparison

open subfield_comparison in
theorem subfield_comparison_holds : subfield_comparison := by
  intro h_loc_10705 A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω nonvanishing_on_closed_ball_of_frequently hsize σ hσ hcard h_ne_zero_788 F E _ _ _ _ _ _ _ _ z P hP h_loc_9292
  have h_loc_8389 : ∀ i, aeval (fun l => algebraMap F E (z l)) (Sum.elim ρ σ i) = 0 := by
    rintro (i | i)
    · exact hP.polynomial_window_estimate hρ i
    · exact (hP.affine_ratio_cover_compatibility hσ).1 h_loc_9292 i
  have hz : ∀ i, aeval z (Sum.elim ρ σ i) = 0 := fun i => by
    have := h_loc_8389 i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.interior_of_base_change
  have h_ne_208 : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : Interior_1 ω.Λ z := ⟨o, hΛ, h_ne_208⟩
  by_cases hs : (exists_algebraically_closed_lift ω σ).dyadic_derivation_condition fun l => algebraMap F (AlgebraicClosure F) (z l)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz (Sum.inl i))
    obtain ⟨P', hP'⟩ : ∃ P' : G.FieldValuedPoint (AlgebraicClosure F), P'.BaseChangeCompatibility z' :=
      HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 h_ne_208⟩
    obtain ⟨H', h_arg_8888, h_arg_4709⟩ := homogeneous_point_base_change_compatibility h_loc_10705 hρ hσ G hω hP' hs
    let f : AlgebraicClosure F →ₐ[k] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E).restrictScalars k
    have hPf : G.map hρ f P' = P := by
      refine HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (G.base_change_compatibility_map hρ f hP') ?_
      convert hP using 2 with l
      simp [f, z']
    refine ⟨H'.map (G.map hρ f), ?_, fun b hb => ?_⟩
    · haveI := h_arg_8888
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.map_injective_1 hρ f))
        (AddSubgroup.equivMapOfInjective H' _ (G.map_injective_1 hρ f)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      exact evaluation_condition_map hρ hσ G f (h_arg_4709 b' hb')
  · right
    exact hoff g k θ r (ι ⊕ ι') (Sum.elim ρ σ) (homogeneous_sum_elim hρ hσ) (exists_algebraically_closed_lift ω σ)
      (integral_subset_monomials_lift σ hω) (closed_pullback_1 σ nonvanishing_on_closed_ball_of_frequently) (homogeneous_family_size_bound_1 hsize hcard h_ne_zero_788) F z hz hint hs

end Corollaries_1.LogCotangent_1
