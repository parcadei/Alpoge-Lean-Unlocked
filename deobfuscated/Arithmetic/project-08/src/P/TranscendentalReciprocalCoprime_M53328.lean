import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace pole_bound_data_1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K)

abbrev transformed_component : Spec (.of ↥(exists_seq_lift_with_algebraic_extension R φ ⊔ exists_seq_lift_with_algebraic_extension R φ⁻¹)) ⟶ Spec (.of (exists_seq_lift_with_algebraic_extension R φ)) :=
  spec (Subalgebra.inclusion (le_sup_left (a := exists_seq_lift_with_algebraic_extension R φ) (b := exists_seq_lift_with_algebraic_extension R φ⁻¹))).toRingHom

abbrev spec_sup_to_inverse : Spec (.of ↥(exists_seq_lift_with_algebraic_extension R φ ⊔ exists_seq_lift_with_algebraic_extension R φ⁻¹)) ⟶ Spec (.of (exists_seq_lift_with_algebraic_extension R φ⁻¹)) :=
  spec (Subalgebra.inclusion (le_sup_right (a := exists_seq_lift_with_algebraic_extension R φ) (b := exists_seq_lift_with_algebraic_extension R φ⁻¹))).toRingHom

theorem spec_inclusion_sup_left (A B : Subalgebra R K) :
    spec (Subalgebra.inclusion (le_sup_left (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R A) =
    spec (Subalgebra.inclusion (le_sup_right (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R B) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl


theorem fiber_of_bijective_sections : transformed_component R φ ≫ spec (algebraMap R (exists_seq_lift_with_algebraic_extension R φ)) =
    spec_sup_to_inverse R φ ≫ spec (algebraMap R (exists_seq_lift_with_algebraic_extension R φ⁻¹)) :=
  spec_inclusion_sup_left R _ _

theorem transcendental_reciprocal_coprime [IsOpenImmersion (transformed_component R φ)] [IsOpenImmersion (spec_sup_to_inverse R φ)] : Nonempty (ReciprocalAffineCharts R φ) := by
  have ha : IsOpenImmersion (pushout.inl (transformed_component R φ) (spec_sup_to_inverse R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (transformed_component R φ) (spec_sup_to_inverse R φ)) WalkingSpan.left))
  have hb : IsOpenImmersion (pushout.inr (transformed_component R φ) (spec_sup_to_inverse R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (transformed_component R φ) (spec_sup_to_inverse R φ)) WalkingSpan.right))
  refine ⟨{
    X := pushout (transformed_component R φ) (spec_sup_to_inverse R φ)
    t := pushout.desc (spec (algebraMap R (exists_seq_lift_with_algebraic_extension R φ))) (spec (algebraMap R (exists_seq_lift_with_algebraic_extension R φ⁻¹)))
      (fiber_of_bijective_sections R φ)
    a := pushout.inl (transformed_component R φ) (spec_sup_to_inverse R φ)
    b := pushout.inr (transformed_component R φ) (spec_sup_to_inverse R φ)
    first_chart_condition := ha
    second_chart_condition := hb
    cover := ?_
    reduced_period_matrix_estimate := pushout.inl_desc _ _ _
    inr_desc_1 := pushout.inr_desc _ _ _
    meet := ?_ }⟩
  · change Set.range (colimit.ι (span (transformed_component R φ) (spec_sup_to_inverse R φ)) WalkingSpan.left) ∪
      Set.range (colimit.ι (span (transformed_component R φ) (spec_sup_to_inverse R φ)) WalkingSpan.right) = Set.univ
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hermitian_pairing_eq_twice_norm_sq, rfl⟩ :=
      Scheme.IsLocallyDirected.ι_jointly_surjective (span (transformed_component R φ) (spec_sup_to_inverse R φ)) x
    rcases i with _ | _ | _
    · refine Or.inl ⟨transformed_component R φ hermitian_pairing_eq_twice_norm_sq, ?_⟩
      rw [← Scheme.Hom.comp_apply]
      exact congrArg (fun h ↦ h hermitian_pairing_eq_twice_norm_sq) (colimit.w (span (transformed_component R φ) (spec_sup_to_inverse R φ))
        (WidePushoutShape.Hom.init WalkingPair.left))
    · exact Or.inl ⟨hermitian_pairing_eq_twice_norm_sq, rfl⟩
    · exact Or.inr ⟨hermitian_pairing_eq_twice_norm_sq, rfl⟩
  · refine IsOpenImmersion.isPullback (transformed_component R φ) (spec_sup_to_inverse R φ) _ _ pushout.condition.symm ?_
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage,
      Scheme.Hom.mem_opensRange, Scheme.Hom.mem_opensRange]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, group_action_of_lie_data, fj, z, rfl, rfl⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (span (transformed_component R φ) (spec_sup_to_inverse R φ)) (i := WalkingSpan.left) (j := WalkingSpan.right)).mp hy
      rcases k with _ | _ | _
      · change WidePushoutShape.Hom _ _ at group_action_of_lie_data fj
        cases group_action_of_lie_data; cases fj; exact ⟨z, rfl⟩
      · change WidePushoutShape.Hom _ _ at fj
        cases fj
      · change WidePushoutShape.Hom _ _ at group_action_of_lie_data
        cases group_action_of_lie_data
    · rintro ⟨y, rfl⟩
      refine ⟨transformed_component R φ y, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pushout.condition]

end pole_bound_data_1

theorem pole_bound_data_1 : pole_bound_data_of_witt_specialization := by
  intro h_arg_13599 R K _ _ _ φ hφ
  obtain ⟨-, h1, h2⟩ := h_arg_13599 R K φ hφ
  open w_arith.SmoothCurve_1.pole_bound_data_1 in exact transcendental_reciprocal_coprime R φ

end w_arith.SmoothCurve_1
