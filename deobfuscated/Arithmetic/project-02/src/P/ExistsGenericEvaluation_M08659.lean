module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem exceptional_of_injective_map {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) {e : ℕ} {v : σ → A} (h : Exceptional_1 e fun i => f (v i)) : Exceptional_1 e v := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  rw [map_zero, ← hz]
  exact (intermediate_field_condition_108.aeval_alg_hom_apply f.toIntAlgHom v H).symm

theorem exists_generic_evaluation (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k} (hA : S.number_field_parameter_condition g θ) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.FieldValuedPoint K₀) (h_loc_18639 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀ ∧ S.binary_witt_polynomials Z = Set.univ ∧ IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := by
  obtain ⟨-, -, K, _, _, _, _, Z, h_loc_18639, ζ, T₀, int_109, hloc⟩ := hA
  let K₀ := IntermediateField.adjoin S.E (Set.range ζ)
  let h_loc_4676 : Fin (S.r + 1) → K₀ := fun l => ⟨ζ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have h_loc_21922 : S.ω.projective_chart_condition_1 h_loc_18639 h_loc_4676 := by
    refine ⟨int_109.1.1, Subtype.ext int_109.1.2.1, fun i => Subtype.val_injective ?_⟩
    have := intermediate_field_condition_108.aeval_alg_hom_apply (K₀.val.restrictScalars S.k) h_loc_4676 (S.ρ i)
    exact this.symm.trans (int_109.1.2.2 i)
  obtain ⟨Z₀, h_le_8020⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous h_loc_21922.2.2
    ⟨h_loc_18639, h_loc_21922.1, by rw [h_loc_21922.2.1]; exact one_ne_zero⟩
  have is_unit_of_matrix_base_change : S.G.map S.homogeneous (K₀.val.restrictScalars S.k) Z₀ = Z :=
    HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous _ h_le_8020) int_109.2.1
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, Z₀, h_loc_18639, h_loc_4676, T₀,
    ⟨h_loc_21922, h_le_8020, AlgebraicIndependent.of_comp K₀.val int_109.2.2.1, fun l => ?_⟩, ?_, ?_⟩
  · refine exceptional_of_injective_map K₀.val.toRingHom K₀.val.toRingHom.injective ?_
    have h := int_109.2.2.2 l
    unfold Alg_102 at h
    convert h using 2 with o
    rcases o with _ | o <;> rfl
  · rw [← S.witt_polynomials_map_invariant K₀.val Z₀, is_unit_of_matrix_base_change, hloc]
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem chart_compatible_base_change (S : SmoothHomogeneousPresentation) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.FieldValuedPoint K₀} {h_loc_18639 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    (hζ : S.ω.projective_chart_condition_1 h_loc_18639 ζ) (int_109 : Z.BaseChangeCompatibility ζ) (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤)
    (h_loc_8499 : S.binary_witt_polynomials Z = Set.univ) (Ω : Type) [Field Ω] [Algebra K₀ Ω] [IsAlgClosure K₀ Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω]
    (c : S.G.FieldValuedPoint S.E) :
    ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
      S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω c := by
  have hc : c ∈ S.point_subgroup Z := (S.mem_point_subgroup_iff Z c).2 fun p _ => by rw [h_loc_8499]; exact Set.mem_univ _
  obtain ⟨τ, hτ⟩ := SmoothHomogeneousPresentation.projective_polynomial_condition.exists_translation_action S ⟨h_loc_18639, ζ, hζ, int_109, hgen⟩
  set t : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨c, hc⟩)
  have ht : S.G.map S.homogeneous ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ c := hτ _
  let e : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (t : K₀ ≃+* K₀)
  have he : ∀ x : K₀, e (algebraMap K₀ Ω x) = algebraMap K₀ Ω (t x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω _ x
  let σ : Ω ≃ₐ[S.E] Ω := AlgEquiv.ofRingEquiv (f := e) fun a => by
    rw [IsScalarTower.algebraMap_apply S.E K₀ Ω, he, t.commutes]
  refine ⟨σ, ?_⟩
  have hcomp : ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k K₀ Ω) =
      (IsScalarTower.toAlgHom S.k K₀ Ω).comp ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
    AlgHom.ext fun x => he x
  have hconst : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) (S.const K₀ c) = S.const Ω c := by
    have e : (IsScalarTower.toAlgHom S.k K₀ Ω).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
        IsScalarTower.toAlgHom S.k S.E Ω :=
      AlgHom.ext fun a => (IsScalarTower.algebraMap_apply S.E K₀ Ω a).symm
    unfold SmoothHomogeneousPresentation.const
    rw [S.G.ring_map_comp_compatible, e]
  rw [S.G.ring_map_comp_compatible, hcomp, ← S.G.ring_map_comp_compatible, ht, map_add, hconst]

end Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
